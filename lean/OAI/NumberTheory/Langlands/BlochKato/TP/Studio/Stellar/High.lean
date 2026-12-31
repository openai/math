module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stellar.Buttons
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# Clearing the upper corner

High vanishing and generation from vertex; quantitative thresholds
that accommodate uniformity over all permitted pencils.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

namespace Stellar

open Fabric Function

section

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {J : Set D} {a d : D} {i : ℤ}

omit [IsOrderedAddMonoid D] in
private lemma res_base :
    Surjective ((F.res (Set.empty_subset ∅) d).H i) := by
  have e : F.res (Set.empty_subset ∅) d = (F.slot ∅ d).id :=
    DC.Hom.ext (LinearMap.ext ((F.to_res (Set.empty_subset ∅) d).map_self))
  rw [e]
  simpa using (surjective_id : Surjective (id : (F.slot ∅ d).H i → _))

private lemma res_step (h : Surjective ((F.res (Set.empty_subset J) d).H i))
    (reg : F.Reg (insert a J))
    (hv : (F.slot J (d-a)).Van (i+1)) :
    Surjective ((F.res (Set.empty_subset (insert a J)) d).H i) := by
  by_cases ha : a ∈ J
  · rw [Set.insert_eq_of_mem ha]
    exact h
  have e : F.res (Set.empty_subset (insert a J)) d =
      (F.cut J a d).comp (F.res (Set.empty_subset J) d) := by
    symm
    apply DC.Hom.ext
    apply LinearMap.ext
    exact (F.to_res (Set.empty_subset J) d).map_trans (F.to_res (Set.subset_insert a J) d)
  rw [e, DC.Hom.comp_H]
  have epic : Surjective ((F.cut J a d).H i) := fun w =>
    (((reg.monic ha).short d).exact_H_δ _ _ rfl w).mp (hv.elim ..)
  rw [LinearMap.coe_comp]
  exact epic.comp h

end

variable {I : Batch} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {p : Panel K} {x y : ℕ} {s : Finset ℕ} {J : Set (HD I K)}
variable {W : HB I} {R : Type} [Ring R] {F : Fabric R (HD I K)}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma headroom_eq (p : Panel K) (d : HD I K) :
    headroom (p.bed I) true d = (p.bed I).w d := by
  funext i
  exact sub_zero _

variable [ForestTheorem]

private lemma upper {d c : HD I K} {s' : Finset ℕ}
    (use : p.Use F) (hu : d.2 = 0) (Z : Finset ℕ)
    (stock : F.Stock (p.bed I) (hRoad I K) true Set.univ
      ((p.bed I).w d) x J c s s' ((p.bed I).w d x))
    (room : ∀ i ∉ Z, i ≠ x → i ∉ s → 0 ≤ (p.bed I).w d i) :
    (F.slot J (d+c)).AtMost Z.card := by
  rw [← headroom_eq] at stock room
  exact stock.at_most use.loom.bounds hu Z room

omit [ForestTheorem] [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma leaf_cost {d : HD I K} (h : High p x s 1 d) (i) (hi : i ∈ s) :
    -(p.bed I).w d i ≤ 1 :=
  (neg_nonpos.mpr (zero_le_one.trans (h i (Finset.mem_insert_of_mem hi)))).trans zero_le_one

omit [ForestTheorem] in
private lemma one_nano : (1 : HB I) ≪ₙ 1 := Nano.of_le le_rfl zero_le_one

variable [PaletteAPI K]

lemma high_target (hf : Fanout p x y s J) :
    ∃ t, t ≪ₙ 1 ∧ ∀ {W d}, Angle p x y W s d → High p x s t d →
      ∀ {R : Type} [Ring R] {F : Fabric R (HD I K)}, p.Use F →
        (F.slot J d).Van 2 := by
  obtain ⟨k,hk,steer⟩ := hf.steer
  refine ⟨_, one_nano.max_left hk, ?_⟩
  intro W d ha h _ _ F use
  have leaf := leaf_cost (h.mono le_sup_left)
  have budget : k * 1 ≤ (p.bed I).w d x := by
    rw [mul_one]
    exact le_sup_right.trans h.root
  rw [← add_zero d]
  exact upper use ha.unary {y} ((steer use).account le_rfl leaf budget)
    (fun _ hi hx => ha.watch hx (by simpa using hi)) _ (by simp)

lemma high_epic (hf : Fanout p x y s J) :
    ∃ t, t ≪ₙ 1 ∧ ∀ {W d}, Angle p x y W s d → High p x s t d →
      ∀ {R : Type} [Ring R] {F : Fabric R (HD I K)}, p.Use F →
        Surjective ((F.res (Set.empty_subset J) d).H 1) := by
  induction hf with
  | nil => exact ⟨_, one_nano, by intros; exact res_base⟩
  | @leaf s J z E hf hx hy hz hl he ih =>
    obtain ⟨t,ht,epic⟩ := ih
    obtain ⟨k,hk,steer⟩ := hf.steer
    obtain ⟨a,b,ha,hb,bid⟩ := he.bid_reverse
    refine ⟨max (max t 1) (max (k+a) b),
      (ht.max_left one_nano).max_left ((hk.add_left ha).max_left hb), ?_⟩
    intro W d hd h _ _ F use
    have hz' := h z (by simp)
    have h' : High p x s (max t 1) d := fun i hi =>
      le_sup_left.trans (h i (by simp only [Finset.mem_insert] at hi ⊢; tauto))
    have hd' := hd.drop (zero_le_one.trans (le_sup_right.trans (le_sup_left.trans hz')))
    apply res_step (epic hd' (h'.mono le_sup_left) use)
      (use.loom.reg (hf.leaf hx hy hz hl he).tree.forest)
    have leaf := leaf_cost (h'.mono le_sup_right)
    have budget : k * 1 ≤ (p.bed I).w d x - a := by
      rw [mul_one, le_sub_iff_add_le]
      exact le_sup_left.trans (le_sup_right.trans h.root)
    rw [sub_eq_add_neg, ← map_neg, ← zero_add (seam _ _ _)]
    exact upper use hd.unary {y}
      (((steer use).account le_rfl leaf budget).plus_free use.loom.ok hx hz bid
        (le_sup_right.trans (le_sup_right.trans hz')))
      (fun _ hi hx => hd.watch hx (by simpa using hi)) _ (by simp)

open scoped Studio.RowGrowth

lemma high_source (hf : Fanout p x y s J) (hxy : x ≠ y)
    {r : HP I K} (hr : r.width ≪ₙ 1) :
    ∃ t, t ≪ₙ 1 ∧ ∀ {W d}, Angle p x y W s d → High p x s t d →
      ∀ {R : Type} [Ring R] {F : Fabric R (HD I K)}, p.Use F →
        ∀ {π E}, Pencil π p.P E →
          (F.slot (insert (seam x y E) J) (d - mark x r + seam x y E)).Van 1 := by
  obtain ⟨k,hk,steer⟩ := hf.steer
  let M : HB I := 1 ⊔ (p.bed I).b y
  have h1 : 1 ≤ M := le_sup_left
  have h0 : 0 ≤ M := zero_le_one.trans h1
  have hM : M ≪ₙ 1 := one_nano.max_left (HB.const_nano_one (p.b y))
  have cost : (k+1)*M ≪ₙ 1 := by
    simpa using (hk.add_left one_nano).mul hM h0
  refine ⟨_, one_nano.max_left (cost.add_left hr), ?_⟩
  intro W d hd h _ _ F use π E he
  have clear := h.mono le_sup_left
  have away {i} (hi : i ≠ x) :
      (p.bed I).w (d - mark x r) i = (p.bed I).w d i := by
    rw [Bed.w_sub, Bed.shift_mark, Finsupp.single_eq_of_ne hi, sub_zero]
  have leaf (i) (hi : i ∈ insert y s) :
      -(p.bed I).w (d - mark x r) i ≤ M := by
    rcases Finset.mem_insert.mp hi with rfl|hs
    · rw [away hxy.symm, hd.cool, neg_neg]
      exact le_sup_right
    · rw [away (by rintro rfl; exact hf.not_x hs)]
      exact (leaf_cost clear i hs).trans h1
  have budget : (k+1)*M ≤ (p.bed I).w (d - mark x r) x := by
    rw [Bed.w_sub, Bed.shift_mark, Finsupp.single_eq_same, le_sub_iff_add_le]
    exact le_sup_right.trans h.root
  have pencil : Guided p x y E 1 := (he.guided hxy).mono (by row_growth [])
  have s₀ := (steer use (hot := true)).add_leaf (pencil.ending use) hf.not_y
  rw [zero_add] at s₀
  apply upper use _ ∅ (s₀.account h1 leaf budget)
  · intro i _ hx hi
    rw [away hx]
    simp only [Finset.mem_insert, not_or] at hi
    exact hd.watch hx hi.1 hi.2
  · simp
  · change d.2 - 0 = 0
    rw [hd.unary, sub_zero]

variable (p) in
/-- Facts reached at high widths. -/
structure Peak (x y : ℕ) (J : Set (HD I K)) (d : HD I K) (r : HP I K)
    (F : Fabric R (HD I K)) : Prop where
  target : (F.slot J d).Van 2
  source {π E} : Pencil π p.P E →
    (F.slot (insert (seam x y E) J) (d - mark x r + seam x y E)).Van 1
  epic : Surjective ((F.res (Set.empty_subset J) d).H 1)

lemma peak (hf : Fanout p x y s J) (hxy : x ≠ y) {r : HP I K} (hr : r.width ≪ₙ 1) :
    ∃ t, 1 ≤ t ∧ t ≪ₙ 1 ∧ ∀ {W d}, Angle p x y W s d → High p x s t d →
      ∀ {R : Type} [Ring R] {F : Fabric R (HD I K)}, p.Use F →
        Peak p x y J d r F := by
  obtain ⟨a,ha,h⟩ := high_target hf
  obtain ⟨b,hb,k⟩ := high_source hf hxy hr
  obtain ⟨c,hc,m⟩ := high_epic hf
  refine ⟨1 ⊔ (a ⊔ (b ⊔ c)), le_sup_left, one_nano.max_left (ha.max_left (hb.max_left hc)), ?_⟩
  intro W d hd ht _ _ _ f
  have hk := ht.mono le_sup_right
  have hl := hk.mono le_sup_right
  exact ⟨h hd (hk.mono le_sup_left) f, k hd (hl.mono le_sup_left) f,
    m hd (hl.mono le_sup_right) f⟩

end Stellar

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
