module

public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.Cy.Expected

/-!
# Flat pull on cycles

Dimensions of fibers, positivity and functoriality.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space CycleAPI

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
variable {X Y Z : Space k}

/-- Flat pullback of cycles (specified for good spaces and `BFlat`). -/
def Cy.pull (f : Y ⟶ X) : Cy X →ₗ[ℚ] Cy Y :=
  Cy.cut (flatOp f)

variable (k) in
/-- Flat cycles API. -/
class FlatCyclesAPI : Prop extends FlatBasic k, CycleAPI k where
  dim_le {X Y : Space k} [Good X] [Good Y] {f : Y ⟶ X} {d : ℕ} (hf : BFlat f d) (y : Y.Pt) :
    iDim y ≤ iDim (ptMap f y) + d
  exists_pt {X Y : Space k} [Good X] [Good Y] {f : Y ⟶ X} {d : ℕ} (hf : BFlat f d)
      {x : X.Pt} {y : Y.Pt} (h : x ≤ ptMap f y) :
    ∃ v ≤ y, ptMap f v = x ∧ iDim v = iDim x + d
  pull_pos {X Y : Space k} [Good X] [Good Y] {f : Y ⟶ X} {d : ℕ} (hf : BFlat f d)
      {x : X.Pt} {y : Y.Pt} (h : ptMap f y = x) (hd : iDim y = iDim x + d) :
    0 < Cy.pull f (Cy.gen x) y

variable [FlatCyclesAPI k] [Good X] [Good Y] [Good Z]
variable {f : Y ⟶ X} {g : Z ⟶ Y} {d e : ℕ}

lemma BFlat.dim_le (hf : BFlat f d) (y : Y.Pt) :
    iDim y ≤ iDim (ptMap f y) + d := FlatCyclesAPI.dim_le hf y

lemma BFlat.dimLE_pre (hf : BFlat f d) {s : Set X.Pt} {i : ℤ} (h : s ⊆ dimLE X i) :
    ptMap f ⁻¹' s ⊆ dimLE Y (i - -d) := by
  rw [sub_neg_eq_add]
  exact fun y hy => (hf.dim_le y).trans (by gcongr; exact h hy)

namespace Cy

variable {z : Cy X} {i : ℤ}

lemma pull_graded (hf : BFlat f d) (hi : z ∈ graded X i) :
    pull f z ∈ graded Y (i + d) := by
  simpa only [pull, sub_neg_eq_add] using cut_graded hf.degree hi

lemma pull_id (z : Cy X) : pull (𝟙 X) z = z := by rw [pull, flatOp_id, cut_unit]

lemma pull_comp (hf : BFlat f d) (hg : BFlat g e) (z : Cy X) :
    pull (g ≫ f) z = pull g (pull f z) := by
  simp only [pull]
  induction z using Cy.inductionOn with
  | gen x =>
    rw [cut_cut rfl hf.degree hg.degree (gen_mem_graded.mpr rfl), flatOp_thenAs hf hg]
    rw [carrier_gen]
    simpa using (hg.comp hf).dimLE_pre (dimLE_closurePt (dim_finite X) x)
  | _ => simp [*]

lemma classMap_pull (f : Y ⟶ X) (z : Cy X) :
    classMap Y (pull f z) = (flatOp f).eval (classMap X z) :=
  classMap_cut _ _

/-- Proper-flat base change, for cycles. -/
lemma pull_push {U : Space k} [Good U]
    {a : Z ⟶ X} {b : U ⟶ Y} {p : U ⟶ Z}
    (s : IsPullback b p f a) (ha : BProper a) (hf : BFlat f d) (z : Cy Z) :
    pull f (push a z) = push b (pull p z) := by
  simp only [pull]
  rw [← flatOp_base hf s]
  induction z using Cy.inductionOn with
  | gen x =>
    apply cut_push s ha hf.degree (gen_mem_graded.mpr rfl)
      (isClosed_closure (s := {ptMap a x})) (gen_supported.mpr (subset_closure rfl))
    exact hf.dimLE_pre ((dimLE_closurePt (dim_finite X) _).trans
      (dimLE_mono (ptMap_le a x)))
  | _ => simp [*]

lemma mem_support_pull_gen (hf : BFlat f d) (x : X.Pt) (y : Y.Pt) :
    y ∈ (pull f (gen x)).support ↔ ptMap f y = x ∧ iDim y = iDim x + d := by
  refine ⟨fun hy => ?_, fun ⟨e,h⟩ =>
    Finsupp.mem_support_iff.mpr (FlatCyclesAPI.pull_pos hf e h).ne'⟩
  have hd := mem_graded.mp (pull_graded hf (gen_mem_graded.mpr rfl)) y hy
  have hx : x ≤ ptMap f y := pt_le_iff.mpr <|
    (cut_supported (flatOp f) (isClosed_closure (s := {x}))
      (gen_supported.mpr (subset_closure rfl))) hy
  refine ⟨?_, hd⟩
  have := t0 X
  rcases hx.eq_or_lt with h|h
  · exact h.symm
  · have := iDim_lt (dim_finite X) h
    have := hf.dim_le y
    omega

/-- Pointwise formula. -/
lemma pull_apply (hf : BFlat f d) (z : Cy X) (y : Y.Pt) :
    pull f z y = z (ptMap f y) * pull f (gen (ptMap f y)) y := by
  induction z using Cy.inductionOn with
  | gen x =>
    by_cases h : ptMap f y = x
    · simp [h]
    rw [gen_of_ne h, zero_mul]
    by_contra e
    exact h ((mem_support_pull_gen hf x y).mp (Finsupp.mem_support_iff.mpr e)).1
  | zero => simp
  | add a b ha hb => simp [ha, hb, add_mul]
  | smul r a ha => simp [ha, mul_assoc]

lemma mem_support_pull (hf : BFlat f d) (z : Cy X) (y : Y.Pt) :
    y ∈ (pull f z).support ↔
      ptMap f y ∈ z.support ∧ iDim y = iDim (ptMap f y) + d := by
  rw [Finsupp.mem_support_iff, pull_apply hf, mul_ne_zero_iff,
    ← Finsupp.mem_support_iff, ← Finsupp.mem_support_iff, mem_support_pull_gen hf]
  simp

lemma pull_supported (hf : BFlat f d) {s : Set X.Pt} (hz : z ∈ supported s) :
    pull f z ∈ supported (ptMap f ⁻¹' s) :=
  fun y hy => hz ((mem_support_pull hf z y).mp hy).1

lemma pull_nonneg (hf : BFlat f d) (hz : 0 ≤ z) : 0 ≤ pull f z := by
  intro y
  by_cases h : pull f z y = 0
  · exact h.ge
  have hy := ((mem_support_pull hf z y).mp (Finsupp.mem_support_iff.mpr h)).2
  rw [pull_apply hf]
  exact mul_nonneg (hz _) (FlatCyclesAPI.pull_pos hf rfl hy).le

lemma pull_mono (hf : BFlat f d) : Monotone (pull f) := by
  intro z w h
  have := pull_nonneg hf (sub_nonneg.mpr h)
  rwa [map_sub, sub_nonneg] at this

lemma carrier_pull (hf : BFlat f d) (z : Cy X) :
    carrier (pull f z) = ptMap f ⁻¹' carrier z := by
  refine (carrier_cut _ _).antisymm ?_
  intro y hy
  obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨v,hv,rfl,e⟩ := FlatCyclesAPI.exists_pt hf (pt_le_iff.mpr hxy)
  exact Set.mem_iUnion₂.mpr ⟨v,(mem_support_pull hf z v).mpr ⟨hx,e⟩,pt_le_iff.mp hv⟩

end Cy
end OAI.NumberTheory.Langlands.AG
