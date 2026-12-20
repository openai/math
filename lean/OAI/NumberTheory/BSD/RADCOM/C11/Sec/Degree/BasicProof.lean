module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Basic
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Compare
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Mask
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.IntQuad

/-! Basic section-degree properties from scalar degree and quadraticity. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open C11EC Sheet Energy OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] [C.Ab]
  {V : C.Ob} {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
  [CodeFacts] [DeltaQuad]

namespace Grid

variable (g : Grid V I Λ) (A : Atlas I Λ)
local notation "δ" => g.delta A
local notation "D" => g.d A
local notation "β" => (1 : Beta)

omit [CodeFacts] in
private lemma dot {Y} (h : (D).Reg Y) (x : I → ℤ) :
    ((β).sq (fun i ↦ x i)).dot ((D).deg Y) = (δ x).deg Y := by
  rw [Beta.sq_dot, DeltaQuad.quad h]

omit [CodeFacts] in
private lemma cert {Y F}
    (h : ∀ x : I → ℤ, (δ x).Reg Y ∧
      (δ x).deg Y = ((β).sq (fun i ↦ x i)).dot F) :
    (D).Reg Y ∧ (D).deg Y = F := by
  have hr : (D).Reg Y := fun x ↦ (h x).1
  exact ⟨hr,QuadInt.eq_of_sq fun x ↦ (g.dot A hr x).trans (h x).2⟩

private lemma law : (D).Law := by
  have hz : (D).Reg ⊥ ∧ (D).deg ⊥ = 0 := cert g A fun x ↦ by
    rw [map_zero]; exact g.delta_bot A x
  have inf {X Y} (hx : (D).Reg X) (hy : (D).Reg Y) : (D).Reg (X ⊓ Y) :=
    fun x ↦ (delta_super (hx x) (hy x)).1
  have sup {X Y} (hx : (D).Reg X) (hy : (D).Reg Y) : (D).Reg (X ⊔ Y) :=
    fun x ↦ (delta_super (hx x) (hy x)).2.1
  refine ⟨sup,inf,hz.1,hz.2, fun hx hy ↦ QuadInt.le_of_sq fun x ↦ ?_⟩
  rw [map_add, map_add, g.dot A hx, g.dot A hy, g.dot A (inf hx hy), g.dot A (sup hx hy)]
  exact (delta_super (hx x) (hy x)).2.2

private lemma projector {p : V.End} (hc : g.Commutes p) (hp : p * p = p) :
    (D).Reg p.arr.im ∧
      (D).deg p.arr.im = ∑ i, len (p.arr.im ⊓ g.lane.cut {i}) • A.cost i :=
  cert g A fun x ↦ by
    simp only [map_sum, map_smul, Beta.sq_dot, Atlas.cost_quad, smul_eq_mul]
    exact g.delta_projector A x hc hp

private lemma lanes (s : Finset Λ) :
    (D).Reg (g.lane.cut s) ∧
      (D).deg (g.lane.cut s) = ∑ i ∈ s, len (g.lane.cut {i}) • A.cost i := by
  have h := projector g A (g.commutes_lane s)
    (by rw [← g.lane.event_inter, Set.inter_self])
  refine ⟨h.1,h.2.trans ?_⟩
  change (∑ i, len (g.lane.cut s ⊓ g.lane.cut {i}) • A.cost i) = _
  simp only [← Selector.cut_inter]
  rw [← Finset.sum_subset (Finset.subset_univ s)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hi)]
  · intro i _ hi
    rw [Set.inter_singleton_eq_empty.mpr hi, Selector.cut_empty, Cut.len_bot, zero_smul]

private lemma le_lane {Y} (hy : (D).Reg Y) {i} (hi : Y ≤ g.lane.cut {i}) :
    (D).deg Y ≤ len Y • A.cost i :=
  QuadInt.le_of_sq fun x ↦ by
    rw [g.dot A hy, map_smul, Beta.sq_dot, Atlas.cost_quad]
    exact g.deg_le_lane A x (hy x) hi

private lemma bound {X : (β).Form I} (hX : 0 ≤ X) (r : ℝ) {Y} (hy : (D).Reg Y) :
    X.dot ((D).deg Y) - len Y * r ≤
      ∑ i, len (g.lane.cut {i}) * max (X.dot (A.cost i) - r) 0 := by
  classical
  let f Y := X.dot ((D).deg Y) - len Y * r
  let L (s : Finset Λ) := g.lane.cut s
  let c i := X.dot (A.cost i) - r
  let m i := len (g.lane.cut {i})
  have top s : (D).Reg (L s) := (lanes g A s).1
  have ft s : f (L s) = ∑ i ∈ s, m i * c i := by
    simp [f,L,(lanes g A s).2, Selector.len_cut_finset, Finset.sum_mul, m, c, mul_sub]
  have law := law g A
  have super {U W} (hu : (D).Reg U) (hw : (D).Reg W) :
      f U + f W ≤ f (U ⊓ W) + f (U ⊔ W) := by
    have h := Form.monotone_dot hX (law.supermod hu hw)
    rw [map_add, map_add] at h
    unfold f
    rw [sub_add_sub_comm, sub_add_sub_comm _ _ _ (len (U ⊔ W) * r), ← add_mul, ← add_mul, len_val]
    exact sub_le_sub h le_rfl
  have one i W (hw : (D).Reg W) (hs : W ≤ L {i}) :
      f W ≤ m i * max (c i) 0 := by
    have hs' : W ≤ g.lane.cut {i} := by simpa [L] using hs
    have h := Form.monotone_dot hX (le_lane g A hw hs')
    rw [map_smul, smul_eq_mul] at h
    refine le_trans (b := len W * c i) ?_
      (mul_le_mul_of_nonneg (len_mono hs') (le_max_left ..) (Cut.len_nonneg W) (le_max_right ..))
    rw [show c i = X.dot (A.cost i) - r from rfl, mul_sub]
    exact sub_le_sub h le_rfl
  suffices ∀ (s : Finset Λ) U, (D).Reg U → U ≤ L s → f U ≤ ∑ i ∈ s, m i * max (c i) 0 from
    this Finset.univ Y hy (by simpa [L] using d_le hy)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro U _ hs
    rw [show U = L ∅ from le_antisymm hs (by simp [L]), ft]
    simp
  | @insert i s hi ih =>
    intro U hu hs
    have eq : L s ⊔ L {i} = L (insert i s) := by simp [L, ← Selector.cut_union]
    have join : U ⊔ L s ⊔ L {i} = L (insert i s) := by
      rw [sup_assoc, eq, sup_eq_right.mpr hs]
    have h₁ := super hu (top s)
    have h₂ := super (law.sup hu (top s)) (top {i})
    rw [ft] at h₁
    rw [join, ft, ft, Finset.sum_insert hi, Finset.sum_singleton] at h₂
    have ha := ih _ (law.inf hu (top s)) inf_le_right
    have hb := one i _ (law.inf (law.sup hu (top s)) (top {i})) inf_le_right
    rw [Finset.sum_insert hi]
    linarith only [h₁,h₂,ha,hb]

private lemma full :
    (D).Reg V.full ∧
      (D).deg V.full = ∑ i, len (g.lane.cut {i}) • A.cost i := by
  simpa using lanes g A Finset.univ

private lemma basic : g.DFacts A where
  law := law g A
  reg_full := (full g A).1
  deg_full := (full g A).2
  reg_lane s := by
    classical
    simpa using (lanes g A s.toFinset).1
  deg_lane s _ := by
    refine Eq.trans ?_ (Finset.sum_subtype s.toFinset (fun _ ↦ Set.mem_toFinset)
      (fun i ↦ len (g.lane.cut {i}) • A.cost i))
    simpa using (lanes g A s.toFinset).2
  deg_singleton i := by simpa using (lanes g A {i}).2
  projector := projector g A
  le_lane := le_lane g A
  bound {Y} hy {X} hX {r} hr := by
    simpa [fun i ↦ max_eq_right (sub_nonpos.mpr (hr i))] using bound g A hX r hy
  bound' {Y} hy {X} hX {r} hr := by
    have h := bound g A hX r hy
    simp only [fun i ↦ max_eq_left (sub_nonneg.mpr (hr i)), mul_sub,
      Finset.sum_sub_distrib] at h
    rw [← Finset.sum_mul, Selector.sum_len_cut] at h
    simp only [(full g A).2, map_sum, map_smul, smul_eq_mul]
    linarith
  invariant hc hp _ hy := cert g A fun x ↦ by
    rw [g.dot A hy]
    exact g.delta_invariant A x hc hp (hy x)
  shift B {Y} hy {s} hs hz hL F hF := by
    rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · rw [show Y = ⊥ by simpa using hs, (law g A).deg_bot, Cut.len_bot, zero_smul, add_zero]
      exact ⟨(law g B).bot,(law g B).deg_bot⟩
    exact cert g B fun x ↦ by
      rw [← hF i hi, map_add, g.dot A hy, map_smul, map_sub,
        Beta.sq_dot, Beta.sq_dot, Atlas.cost_quad, Atlas.cost_quad]
      exact g.delta_shift A B x (hy x) hs hz i (fun j hj ↦ hL j hj i hi)

end Grid

public theorem sectionBasic : SectionBasic where
  main := Grid.basic
  zero g _ hy hs := Grid.cert g 0 fun x ↦ by
    rw [map_zero]
    exact g.delta_zero x hy hs

end OAI.NumberTheory.BSD.RADCOM.C11
