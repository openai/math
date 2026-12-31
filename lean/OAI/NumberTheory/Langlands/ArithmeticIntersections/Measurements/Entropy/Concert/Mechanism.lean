module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Pi
public import OAI.NumberTheory.Langlands.AbelRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Connection

/-!
Interpolation engine for Lemma Y:record. Supplying a rational copying identity at one
scale gives exact record extension (with the price loss dictated by that identity's
diagonal size).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Concert

open Analysis.Langlands

set_option autoImplicit false

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type} [Zero H]
variable {p : Scene C H good}

variable [QLinear C]

def Cheap (p : Scene C H good) : Prop :=
  ∀ q : ℚ, q ≠ 0 → p.scalar (q • aid (tUnit C)) = 0

variable {L M : Type} [Finite L] [Finite M]

def mark (p : Scene C H good) (f : L → ℚ) : Probe p.data L :=
  p.arrow .one .one (fun l => f l • aid (tUnit C))

variable (p)

lemma mark_mul (f g : L → ℚ) :
    mark p (fun l => f l * g l) ≤ mark p f * mark p g := by
  unfold mark
  refine le_trans ?_ (p.arrow_seq (.scalar ..) (.scalar ..))
  simp [smul_smul, mul_comm]

lemma mark_one : mark p (fun _ : L => 1) = 1 := by
  simp [mark]

lemma pull_mark (g : M → L) (f : L → ℚ) : (mark p f).pull g = mark p (fun m => f (g m)) :=
  p.pull_arrow (.scalar ..) _

variable {p}

lemma Cheap.nonpos (h : Cheap p) (q : ℚ) :
    p.scalar (q • aid (tUnit C)) ≤ 0 := by
  by_cases hq : q = 0
  · rw [hq, zero_smul]
    apply le_trans _ bot_le
    exact (p.law.zero (A := Ports.one) (B := Ports.one)
      (F := .triv (α := Unit)) (fun i => i.elim) (fun i => i.elim) (.const 0)).le
  · exact (h q hq).le

lemma mark_price (h : Cheap p) (t) (f : L → ℚ) :
    ((p.record t id).val * mark p f).price ≤ 0 := by
  rw [mul_comm, p.val_record, Scene.score, mark,
    p.price_arrow_tag_id (.scalar ..) (.single ..), p.law.single, ← wExtend_zero]
  apply wExtend_mono
  simpa using (ciSup_le' (f := fun i => p.scalar (f i • aid (tUnit C))) fun i =>
    h.nonpos _)


lemma mark_le (h : Cheap p) (t) (f : L → ℚ) :
    mark p f ≤ (p.record t id).val := by
  let R := p.record (L := L) t id
  let S := R.pull Prod.fst ⊔ R.pull Prod.snd
  let δ (l : L) := (l, l)
  have hs : p.record (L := L × L) t id ≤ S := by
    simp only [S, R, p.pull_record, id_eq, ← Scene.record_prod]
    exact le_rfl
  have he := p.record_select hs (r := δ) (fun _ _ e => congrArg Prod.fst e)
    (fun l m e => ⟨m,e.symm⟩)
  let F := (mark p f).pull (@Prod.snd L L)
  have hh := Probe.push_mono Prod.fst (mul_le_mul_left he F)
  rw [← Probe.projection, ← Probe.push_comp, show Prod.fst ∘ δ = id by rfl, Probe.push_id,
    show F.pull δ = mark p f from (Probe.pull_comp ..).symm.trans (Probe.pull_id _)] at hh
  unfold S F at hh
  rw [State.val_sup, State.val_pull, State.val_pull, mul_assoc _ _ ((mark p f).pull _),
    ← Probe.pull_mul, Probe.push_fst_prod] at hh
  refine le_trans ?_ (hh.trans ((Probe.shift_mono le_rfl (mark_price h t f)).trans
    (Probe.shift_zero _).le))
  rw [← State.val_pull, ← State.val_pull, ← State.val_sup, ← State.val_pull]
  exact le_mul_of_one_le_left' (State.one_le _)


lemma stamp (h : Cheap p) {R : State p.data L} {t} {x : L → M}
    (hx : p.record t x ≤ R) (f : M → ℚ) :
    mark p (fun l => f (x l)) ≤ R.val := by
  refine le_trans ?_ (State.val_mono hx)
  simpa only [pull_mark, ← State.val_pull, Scene.pull_record] using!
    Probe.pull_mono x (mark_le h t f)

lemma stamp_prod {R : State p.data L} {ι : Type} {f : ι → L → ℚ}
    (h : ∀ i, mark p (f i) ≤ R.val) (s : Finset ι) :
    mark p (fun l => ∏ i ∈ s, f i l) ≤ R.val := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, mark_one]
    exact R.one_le
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (mark_mul ..).trans ((mul_le_mul' (h i) ih).trans R.mul_self.le)

open Classical in
/-- General simulation. If summing over a fresh alphabet realizing `D` can express
an indicator for an embedded subset, using cheap marks, then `D` pays to select it. -/
lemma simulate {R : State p.data L} {Z : Type} [Fintype Z] {D : State p.data Z}
    {f : L × Z → ℚ} {ι : M → L} (hi : Function.Injective ι)
    (hm : mark p f ≤ (R.pull Prod.fst ⊔ D.pull Prod.snd).val)
    (hf : ∀ l, ∑ z, f (l,z) = if l ∈ Set.range ι then 1 else 0) :
    (R.pull ι).val.push ι ≤ R.val.shift D.val.price := by
  classical

  have hpush : (mark p f).push Prod.fst = Probe.push ι 1 := by
    rw [mark, ← p.arrow_one, p.push_arrow (.scalar ..), p.push_arrow (.scalar ..)]
    congr 1
    funext l
    have eq : ∀ a : L × Z → Mor (tUnit C) (tUnit C),
        gather Prod.fst a l = ∑ z, a (l,z) := by
      intro a
      rw [gather_finsum, finsum_prod, finsum_eq_single _ l]
      · simp [finsum_eq_sum_of_fintype]
      · intro l' hl
        simp [hl]
    rw [eq, ← Finset.sum_smul, hf]
    split
    · next h =>
        obtain ⟨m, rfl⟩ := h
        rw [one_smul, gather_single m rfl fun _ e n => (n (hi e)).elim]
    · next h => rw [zero_smul, gather_zero fun m e => (h ⟨m,e⟩).elim]
  rw [State.val_pull, ← mul_one (R.val.pull _), Probe.projection', ← hpush,
    ← Probe.projection', ← Probe.push_fst_prod]
  apply Probe.push_mono
  let S := R.pull Prod.fst ⊔ D.pull Prod.snd
  exact (mul_le_mul' (State.val_mono (show R.pull Prod.fst ≤ S from le_sup_left))
    hm).trans S.mul_self.le


section Scheme

variable {S I Z : Type}

/-- Copying pattern: `S` old sites know `x` and also an independent `y s` each;
new site knows `v`; `z` is an additional alphabet sent to all. Selecting the copying
relation `v = x ∧ all y s equal` by summing products of local rational functions over
`z`. -/
structure Parts (S I Z : Type) where
  a : S → I → I → Z → ℚ
  b : I → Z → ℚ

variable [Fintype S]

def Parts.weight (P : Parts S I Z) (x : I) (y : S → I) (v : I) (z : Z) : ℚ :=
  (∏ s, P.a s x (y s) z) * P.b v z

open Classical in
def Perfect [Fintype Z] (P : Parts S I Z) : Prop :=
  ∀ x y v, ∑ z, P.weight x y v z =
    if v = x ∧ (∃ h, ∀ s, y s = h) then 1 else 0

end Scheme

section Sites

variable {s : Finset (H × ℝ)} {t : H × ℝ} {I : Type} [Finite I]

def solos (p : Scene C H good) (s : Finset (H × ℝ)) (I : Type) [Finite I] :
    State p.data (s → I) :=
  ⨆ i : s, p.record i (fun y => y i)

omit [QLinear C] in
lemma solos_price [Nonempty I] : (solos p s I).val.price = 0 := by
  have := State.price_pi (X := fun _ : s => I) (fun i => p.record i id)
  simpa [Scene.price_record_id, solos] using this


omit [QLinear C] in
lemma pull_solos (x : L → I) :
    (solos p s I).pull (fun l _ => x l) = p.records s x := by
  simp only [solos, State.pull_iSup, Scene.pull_record]
  exact le_antisymm (iSup_le fun i => p.record_mem i.property _)
    (Finset.sup_le fun _ hi => le_iSup (fun i : s => p.record i x) ⟨_,hi⟩)

def ensemble (p : Scene C H good) (s : Finset (H × ℝ)) (t : H × ℝ) (I : Type) [Finite I] :
    State p.data (I × (s → I) × I) :=
  (p.records s id).pull Prod.fst ⊔
  ((solos p s I).pull Prod.fst ⊔ (p.record t id).pull Prod.snd).pull Prod.snd

def copy (s : Finset (H × ℝ)) (i : I × I) : I × (s → I) × I :=
  (i.1, (fun _ => i.2), i.1)

omit [QLinear C] in
lemma ensemble_price [Nonempty I] :
    (ensemble p s t I).val.push Prod.fst = (p.records s id).val := by
  simp only [ensemble, State.val_sup, State.val_pull, Probe.push_fst_prod, Probe.price_prod,
    solos_price, Scene.price_record_id, add_zero, Probe.shift_zero]

variable [DecidableEq (H × ℝ)]

omit [QLinear C] in
lemma copy_pull :
    (ensemble p s t I).pull (copy s) =
      (p.records (insert t s) id).pull Prod.fst ⊔ (p.records s id).pull Prod.snd := by
  simp only [ensemble, State.pull_sup, ← State.pull_comp, copy, Function.comp_def,
    Scene.pull_records, Scene.pull_record, id_eq, pull_solos, Scene.records_insert]
  rw [← sup_assoc, sup_comm _ (p.record _ _), ← sup_assoc]


lemma ensemble_stamp (h : Cheap p) {Z : Type} [Finite Z] (P : Parts s I Z) :
    mark p (fun a : (I × (s → I) × I) × Z => P.weight a.1.1 a.1.2.1 a.1.2.2 a.2) ≤
      ((ensemble p s t I).pull Prod.fst ⊔
        (p.records (insert t s) id).pull Prod.snd).val := by
  let A := (I × (s → I) × I) × Z
  unfold Parts.weight
  simp only [ensemble, State.pull_sup, solos, State.pull_iSup,
    Scene.pull_records, Scene.pull_record, id_eq]
  refine (mark_mul ..).trans ((mul_le_mul' ?_ ?_).trans (State.mul_self _).le)
  · refine stamp_prod (f := fun i (a : A) => P.a i a.1.1 (a.1.2.1 i) a.2) (fun i => ?_) _
    refine stamp h (t := i) (x := fun a : A => (a.1.1, a.1.2.1 i, a.2)) ?_
      (fun a => P.a i a.1 a.2.1 a.2.2)
    rw [p.record_prod, p.record_prod]
    exact sup_le (le_sup_of_le_left (le_sup_of_le_left (p.record_mem i.property _)))
      (sup_le_sup (le_sup_of_le_right (le_sup_of_le_left
        (le_iSup (fun j : s => p.record j (fun a : A => a.1.2.1 j)) i)))
        (p.record_mem (Finset.mem_insert_of_mem i.property) _))
  · refine stamp h (t := t) (x := fun a : A => (a.1.2.2, a.2)) ?_ (fun a => P.b a.1 a.2)
    rw [p.record_prod]
    exact sup_le_sup (le_sup_of_le_right le_sup_right)
      (p.record_mem (Finset.mem_insert_self ..) _)


lemma Perfect.extend [Nonempty I] {Z : Type} [Fintype Z] [Nonempty Z]
    {P : Parts s I Z} (ok : Perfect P) (hs : s.Nonempty) (h : Cheap p) (t : H × ℝ) :
    (p.records (L := I) (insert t s) id).val ≤
      (p.records s id).val.shift
        (p.width (insert t s) * Real.log (Nat.card Z) -
         p.width s * Real.log (Nat.card I) : ℝ) := by
  classical
  have hi : Function.Injective (copy (I := I) s) := by
    obtain ⟨i,hi⟩ := hs
    exact fun _ _ e => Prod.ext (congrArg (@Prod.fst I ((s → I) × I)) e)
      (congrArg (fun l => l.2.1 ⟨i,hi⟩) e)
  have hh := simulate hi (ensemble_stamp (t := t) h P) (by
    rintro ⟨x,y,v⟩
    rw [ok]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨rfl,w,hw⟩
      exact ⟨(v,w), Prod.ext rfl (Prod.ext (funext hw).symm rfl)⟩
    · rintro ⟨⟨_,w⟩, e⟩
      cases e
      exact ⟨rfl,w,fun _ => rfl⟩)
  have hg := Probe.push_mono Prod.fst hh
  rw [Probe.push_shift, ensemble_price, ← Probe.push_comp, copy_pull, State.val_sup,
    State.val_pull, State.val_pull, show Prod.fst ∘ copy (I := I) s = Prod.fst by rfl,
    Probe.push_fst_prod, p.price_records_id s hs,
    p.price_records_id _ (Finset.insert_nonempty ..), Probe.shift_le_iff,
    Probe.shift_shift] at hg
  simpa [sub_eq_add_neg] using! hg

end Sites

end Concert

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
