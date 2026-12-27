module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Quote
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Flex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.SectionLen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GraphTools

/-! Calculations for sensor Euler lengths. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Fintype I] [LinearOrder I] (S : Sense R p I)

namespace Pruning

open LegTwist

variable {ps : List (Cut (STw p I))} {s : Finset I} {c : ℝ} {i j : I}

theorem length (h : Pruning ps s c) : ps.length + s.card = Fintype.card I := by
  induction h with
  | nil => simp
  | pin _ hi _ ih | leg _ hi _ ih | seam _ hi _ _ _ ih =>
    rwa [List.length_cons, add_right_comm, add_assoc,
      Finset.card_erase_add_one hi]
  | perm _ h ih => rwa [← h.length_eq]

private def ranks (s : Finset I) (ps : List (Cut (STw p I))) : Prop :=
  ∀ f : I → ℕ, ∃ (r : I → ℕ) (vs : List I),
    Oriented (Mark true) (Edge (fun q => q.val.Capped)) r ps vs ∧
    (∀ i ∈ s, i ∉ vs ∧ r i = f i) ∧
    (∀ i ∉ s, r i < ps.length)


omit [Fintype I] in
private lemma ranks_cons (h : ranks s ps) (hi : i ∈ s) {q}
    (ha : ∀ r, (∀ j ∉ s, r j < r i) →
        ArrowOK (Mark true) (Edge (fun q => q.val.Capped)) r i q) :
    ranks (s.erase i) (q :: ps) := by
  intro f
  obtain ⟨r,vs,hv,h₁,h₂⟩ := h (Function.update f i ps.length)
  have e : r i = ps.length := by simpa using (h₁ i hi).2
  refine ⟨r,i::vs,Oriented.cons (ha r (by simpa [e])) (h₁ i hi).1 hv, ?_, ?_⟩
  · simp only [Finset.mem_erase]
    rintro j ⟨hne,hj⟩
    simpa [hne] using h₁ j hj
  · intro j hj
    obtain rfl | hne := eq_or_ne j i
    · simp [e]
    · simp [hne] at hj
      exact (h₂ j hj).trans (by simp)

private lemma ranks_of (h : Pruning ps s c) : ranks s ps := by
  induction h with
  | nil => exact fun f => ⟨f,[],.nil,by simp⟩
  | pin _ hi _ ih => exact ranks_cons ih hi (fun _ _ => .mark (.pin _))
  | leg _ hi _ ih => exact ranks_cons ih hi (fun _ _ => .mark (.leg _ rfl))
  | seam _ hi hj _ h ih =>
    exact ranks_cons ih hi (fun _ hr => .edge _ (hr _ hj) (.seam _ h))
  | perm _ h ih =>
    intro f
    obtain ⟨r,vs,hv,h₁,h₂⟩ := ih f
    obtain ⟨ws,he,hw⟩ := hv.perm h
    exact ⟨r,ws,hw, by simpa only [← he.mem_iff], by simpa only [← h.length_eq]⟩


theorem forest (h : Pruning ps s c) :
    LegTwist.Forest true (fun q => q.val.Capped) ps :=
  let ⟨_,_,hv,_⟩ := h.ranks_of (fun _ => 0)
  ⟨_,_,hv⟩

@[expose] def charge (i : I) (q : Cut (STw p I)) : ℝ :=
  q.val.twist.width i + Leg.charge (q.val.leg i)

omit [Fintype I] [LinearOrder I] in
@[simp] theorem charge_pin (i : I) (q : Cut (RefinedPole p)) :
    charge i (pinCut i q) = mass q.val := by
  simp [charge]

omit [Fintype I] [LinearOrder I] in
@[simp] theorem charge_leg (i : I) (q : Cut Leg) :
    charge (p := p) i (legCut i q) = Leg.charge q.val := by
  simp [charge]

omit [Fintype I] [LinearOrder I] in
@[simp] theorem charge_seam (hne : i ≠ j) (q : Cut Seam) :
    charge (p := p) i (edgeCut i j q) = mass q.val := by
  simp [charge,hne]

theorem mark {b} (h : Pruning ps s c) (hi : i ∈ s)
    {q} (hq : Mark b i q) :
    Pruning (q :: ps) (s.erase i) (c * charge i q) := by
  cases hq with
  | pin q => simpa using h.pin hi q
  | leg q _ => simpa using h.leg hi q


/-- Box of unary marks. -/
theorem box {b} (is : List I) (hn : is.Nodup)
    (hs : ∀ i, i ∈ is ↔ i ∉ s)
    (q : I → Cut (STw p I)) (hq : ∀ i ∈ is, Mark b i (q i)) :
    Pruning (is.map q) s (∏ i ∈ sᶜ, charge i (q i)) := by
  induction is generalizing s with
  | nil =>
    obtain rfl : s = Finset.univ := by ext; simp; simpa using hs _
    simpa using (nil (I := I) (p := p))
  | cons i is ih =>
    obtain ⟨hi,hd⟩ := List.nodup_cons.mp hn
    have hi' : i ∉ s := (hs i).mp List.mem_cons_self
    have h : ∀ j, j ∈ is ↔ j ∉ insert i s := by
      intro j
      obtain rfl | he := eq_or_ne j i
      · simp [hi]
      · simpa [he] using hs j
    have h' := ih hd h (fun j hj => hq j (List.mem_cons_of_mem _ hj))
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_compl.mpr hi')]
    simpa [hi'] using h'.mark (Finset.mem_insert_self ..) (hq _ List.mem_cons_self)

end Pruning


variable (x : Wrd I) (D : STw p I)

omit [Fintype I] in
@[simp] theorem meanMatrix_diag (i : I) :
    meanMatrix x D i i = D.twist.width i + x.bias (Letter.mean p) D.leg i := by
  simp [meanMatrix]

omit [Fintype I] in
theorem meanMatrix_off {i j} (hne : i ≠ j) :
    meanMatrix x D i j = √(rrEnergy (D.twist.seam i j)) := by
  simp [meanMatrix,hne,D.twist.rrMatrix_off hne]

variable {x D} {ps : List (Cut (STw p I))} {s : Finset I} {d c : ℝ}

namespace Quoted

variable {S} {L : LocalLen (Obj S.P)} (t : S.Quoted L d x)
include t

theorem rr_nil (hd : D.twist.graph.IsAcyclic) :
    (S.stats L x).euler [] D =
      d / R.b ^ Fintype.card I * Fintype.card x.ι * (meanMatrix x D).det := by
  rw [t.rr .nil (hd.induce _), mul_one, principalDet.univ]

theorem rr_null (h : Pruning ps s c) (hd : D.twist.seam.NullOn s) :
    (S.stats L x).euler ps D =
      d / R.b ^ Fintype.card I * Fintype.card x.ι * c *
        ∏ i ∈ s, (D.twist.width i + x.bias (Letter.mean p) D.leg i) := by
  rw [t.rr h (Twist.acyclic_of_null hd), principalDet.diagonal]
  · simp
  · intro i hi j hj hne
    rw [meanMatrix_off _ _ hne.symm, RREnergy.eq_zero.mpr (hd _ hi _ hj), Real.sqrt_zero]


theorem rr_empty (h : Pruning ps ∅ c) (D : STw p I) :
    (S.stats L x).euler ps D = d / R.b ^ Fintype.card I * Fintype.card x.ι * c := by
  rw [t.rr_null h (by simp), Finset.prod_empty, mul_one]

theorem rr_singleton {i} (h : Pruning ps {i} c) (D : STw p I) :
    (S.stats L x).euler ps D =
      d / R.b ^ Fintype.card I * Fintype.card x.ι * c *
        (D.twist.width i + x.bias (Letter.mean p) D.leg i) := by
  rw [t.rr_null h (by simp), Finset.prod_singleton]

theorem rr_one_seam (h : Pruning ps s c) {i j} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (h₁ : D.twist.seam.StarOn s i) (h₂ : D.twist.seam.StarOn s j) :
    (S.stats L x).euler ps D =
      d / R.b ^ Fintype.card I * Fintype.card x.ι * c *
        (((D.twist.width i + x.bias (Letter.mean p) D.leg i) *
           (D.twist.width j + x.bias (Letter.mean p) D.leg j) - rrEnergy (D.twist.seam i j)) *
          ∏ k ∈ (s.erase i).erase j, (D.twist.width k + x.bias (Letter.mean p) D.leg k)) := by
  have diag (u) (hu : u ⊆ s.erase i) :
      principalDet (meanMatrix x D) u =
        ∏ k ∈ u, (D.twist.width k + x.bias (Letter.mean p) D.leg k) := by
    rw [principalDet.diagonal]
    · simp

    · intro a ha b hb hne'
      obtain ⟨ha', ha''⟩ := Finset.mem_erase.mp (hu ha)
      obtain ⟨hb', hb''⟩ := Finset.mem_erase.mp (hu hb)
      rw [meanMatrix_off _ _ hne'.symm, RREnergy.eq_zero.mpr (h₁ _ ⟨ha'',ha'⟩ _ ⟨hb'',hb'⟩),
        Real.sqrt_zero]
  rw [t.rr h (Twist.acyclic_of_star h₁), principalDet.leaf hi hj hne]
  · rw [diag _ (Finset.erase_subset ..), diag _ (Finset.Subset.refl _),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm,hj⟩),
      meanMatrix_diag, meanMatrix_off _ _ hne, meanMatrix_off _ _ hne.symm,
      ← D.twist.seam.rrEnergy_symm i j,
      Real.mul_self_sqrt (RREnergy.nonneg _)]
    ring
  · intro k hk hki hkj
    rw [meanMatrix_off _ _ hki.symm, meanMatrix_off _ _ hki, ← D.twist.seam.rrEnergy_symm i k,
      RREnergy.eq_zero.mpr (h₂ _ ⟨hi,hne⟩ _ ⟨hk,hkj⟩), Real.sqrt_zero]
    exact ⟨rfl,rfl⟩

theorem rr_pair {i j} (hne : i ≠ j) (h : Pruning ps {i,j} c) (D : STw p I) :
    (S.stats L x).euler ps D =
      d / R.b ^ Fintype.card I * Fintype.card x.ι * c *
        ((D.twist.width i + x.bias (Letter.mean p) D.leg i) *
           (D.twist.width j + x.bias (Letter.mean p) D.leg j) - rrEnergy (D.twist.seam i j)) := by
  rw [t.rr_one_seam h (by simp) (by simp) hne (by simp)
    (by rw [Finset.pair_comm]; simp)]
  simp [hne]

end Quoted

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
