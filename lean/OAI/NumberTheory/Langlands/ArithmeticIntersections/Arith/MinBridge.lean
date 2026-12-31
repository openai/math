module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RowCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BoundedSlopes
public import OAI.NumberTheory.Langlands.LMS.ArithSetup.ArithStrong
public import OAI.NumberTheory.Langlands.LMS.JAPI
public import OAI.NumberTheory.Langlands.CenterDefs
import OAI.NumberTheory.Langlands.LMS.ArithMix
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarPatch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Minimization with specialization

For bounded references at full weight, cost after charging is Lovász
(negative) for a simultaneous patch. Thus convexity and the product
projection lemma for ordinary Lovász imply minimization with charges
at arbitrary places. We use continuity, then weighted mixing to deal
with fractional references anywhere. We make the reduction precise
here using a kit; we supply the kit separately.
-/

noncomputable section

open Filter Topology
open OAI.NumberTheory.Langlands.LMS

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- The setup with arbitrary specializations. -/
public abbrev minSetup {R : Arith} [Coherent R] {V : Type}
    [CompletionTheory.{0}] {p : V → R.Place} (s : ∀ i, Specialization (p i))
    [∀ i, (s i).Good] :
    ArithSetup R.B V where
  G := R.generic
  L i := (p i).system
  sun i := (s i).solar
  wt i := (p i).weight
  height := R.rowCost
  Neutral A := A.bdl.Neutral

public abbrev tensorScores {R : Arith} [Coherent R] (A B : R.Bundle) :
    Set (Score2 (A.tensor B).Cut) :=
  {z | ∃ x : Score2 A.Cut, ∃ y : Score2 B.Cut, x.tensor y = z}

public structure MinBridge (R : Arith) [Coherent R] : Prop where
  lsc {A : Row R.B} : A.bdl.Neutral → LowerSemicontinuous (R.rowCost (A := A))
  act {A B : Row R.B} : A.bdl.Neutral → B.bdl.Neutral → ∀ (e : A.Iso B) (x : R.generic A),
    R.rowCost (R.generic.act e x) = R.rowCost x
  mul {A B : Row R.B} : A.bdl.Neutral → B.bdl.Neutral →
    ∀ (x : R.generic A) (y : R.generic B),
      R.rowCost (R.generic.mul x y) = R.rowCost x + R.rowCost y
  convex {A : R.Bundle} : A.BoundedSlopes → EGeoConvex A.degree.cost
  supermod {A : R.Bundle} : A.BoundedSlopes → Supermodular (fun x => -A.degree.cost x)
  projects {A B : R.Bundle} : A.BoundedSlopes → B.BoundedSlopes → ∀ x y,
    IsGeoProj (tensorScores A B) x y →
      (A.tensor B).degree.cost y ≤ (A.tensor B).degree.cost x

namespace MinBridge

private lemma convex_mul {X : Type*} [MetricSpace X] {f : X → EReal}
    (h : EGeoConvex f) {d : ℝ} (hd : 0 < d) :
    EGeoConvex (fun x => ↑(d⁻¹) * f x) := by
  have mul (x : X) (a : ℝ) (hx : ↑(d⁻¹) * f x ≤ (a : EReal)) : f x ≤ ↑(d * a) := by
    have g := mul_le_mul_of_nonneg_left hx (EReal.coe_nonneg.mpr hd.le)
    rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hd.ne', EReal.coe_one, one_mul,
      ← EReal.coe_mul] at g
  intro x a hx y b hy t ht ht'
  refine le_trans (mul_le_mul_of_nonneg_left (h (mul x a hx) (mul y b hy) ht ht')
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr hd.le))) ?_
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
  apply le_of_eq
  field_simp

private lemma supermod_mul {X : Type*} [Lattice X] {f : X → EReal}
    (h : Supermodular (fun x => -f x)) {d : ℝ} (hd : 0 < d) :
    Supermodular (fun x => -(↑(d⁻¹) * f x)) := by
  have hd' := EReal.coe_nonneg.mpr (inv_nonneg.mpr hd.le)
  intro x y
  simp only [← mul_neg,
    ← EReal.left_distrib_of_nonneg_of_ne_top hd' (EReal.coe_ne_top _)]
  exact mul_le_mul_of_nonneg_left (h x y) hd'

variable {R : Arith} [Coherent R] {V : Type}
  [CompletionTheory.{0}] [JTheory.{0}]
  {p : V → R.Place} (s : ∀ i, Specialization (p i)) [∀ i, (s i).Good]
  (hp : Pairwise fun i j => (p i).Coprime (p j))
  {A B : Row R.B} (S : Finset V)

include hp in
private lemma patch (x : ∀ i, (p i).Lat A.bdl) (y : R.generic A) :
    (minSetup s).base S (fun i => (x i).pt) y =
      ↑(A.dim⁻¹) * (A.bdl.patch p x S).rep.degree.cost (A.toScore y) := by
  rw [Bundle.cost_patch_solar s A x (hp.set_pairwise _)]
  simp only [ArithSetup.base, EN.baseCost]
  refine congrArg (fun t : ℝ => R.rowCost y - ↑t) (Finset.sum_congr rfl (fun i _ => ?_))
  exact congrArg ((p i).weight * ·) <|
    (minSetup s).sunMap_J_eq (.loc i) y (x i).pt

omit [Coherent R] [JTheory.{0}] in
private lemma approx (z : ∀ i, (p i).system A) :
    ∃ x : ℕ → ∀ i, (p i).Lat A.bdl, ∀ i, Tendsto (fun n => (x n i).pt) atTop (𝓝 (z i)) := by
  suffices H : ∀ i, ∃ x : ℕ → (p i).Lat A.bdl, Tendsto (fun n => (x n).pt) atTop (𝓝 (z i)) by
    choose x hx using H
    exact ⟨fun n i => x i n, hx⟩
  intro i
  obtain ⟨y, hy, ht⟩ := mem_closure_iff_seq_limit.mp ((p i).denseRange_pt A (z i))
  choose x hx using hy
  exact ⟨x, ht.congr (fun n => (hx n).symm)⟩

variable (h : MinBridge R)
include hp h

private lemma base_properties (ha : A.bdl.Neutral) (z : ∀ i, (p i).system A) :
    EGeoConvex ((minSetup s).base S z) ∧ Supermodular (fun x => -(minSetup s).base S z x) := by
  obtain ⟨w, hw⟩ := approx z
  let D := minSetup s
  let C (n : ℕ) := (A.bdl.patch p (w n) S).rep
  let f (n : ℕ) (x : R.generic A) := ↑(A.dim⁻¹) * (C n).degree.cost (A.toScore x)
  have hc (n) : (C n).BoundedSlopes := ha.boundedSlopes.patch_form p (w n) S
  have ht (x : R.generic A) : Tendsto (fun n => f n x) atTop (𝓝 (D.base S z x)) :=
    (D.tendsto_base S (r := fun n i => (w n i).pt) hw x).congr (fun n => patch s hp S (w n) x)
  constructor
  · apply ArithSetup.eGeoConvex_of_tendsto ht
    intro n x a hx y b hy t ht₀ ht₁
    unfold f
    rw [Row.toScore_interp]
    exact convex_mul (h.convex (hc n)) A.dim_pos hx hy ht₀ ht₁
  · refine ArithSetup.supermodular_of_tendsto (g := fun n x => -f n x) (fun x => (ht x).neg) ?_ ?_
    · intro x
      have hx := (lt_of_lt_of_le EReal.bot_lt_zero (R.rowCost_nonneg ha x)).ne'
      simpa [ArithSetup.base, EN.baseCost, sub_eq_add_neg, minSetup] using hx
    intro n x y
    dsimp only [f]
    rw [A.toScore.map_sup, A.toScore.map_inf]
    exact supermod_mul (h.supermod (hc n)) A.dim_pos (A.toScore x) (A.toScore y)

omit h hp [JTheory.{0}] [CompletionTheory.{0}] in
private lemma proj_toScore (x y : R.generic (A * B))
    (hy : IsGeoProj (R.generic.productSet A B) x y) :
    IsGeoProj (tensorScores A.bdl B.bdl) ((A * B).toScore x) ((A * B).toScore y) := by
  constructor
  · obtain ⟨z, w, rfl⟩ := hy.mem
    exact ⟨_, _, (Row.toScore_mul z w).symm⟩
  · rintro _ ⟨z, w, rfl⟩
    obtain ⟨z, rfl⟩ := A.toScore.surjective z
    obtain ⟨w, rfl⟩ := B.toScore.surjective w
    rw [← Row.toScore_mul]
    erw [Row.dist_toScore_sq, Row.dist_toScore_sq, Row.dist_toScore_sq, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hy.obtuse _ ⟨z, w, rfl⟩) (A * B).dim_pos.le

omit h in
private lemma patch_mul (z : ∀ i, (p i).Lat A.bdl) (w : ∀ i, (p i).Lat B.bdl)
    (x : R.generic (A * B)) :
    (minSetup s).base S (fun i => (p i).system.mul (z i).pt (w i).pt) x =
      ↑((A * B).dim⁻¹) *
        ((A.bdl.patch p z S).rep.tensor (B.bdl.patch p w S).rep).degree.cost
          ((A * B).toScore x) := by
  simp only [Place.Lat.mul_pt]
  rw [patch s hp S (A := A * B)]
  let r : ∀ i, (p i).Lat (A * B).bdl := fun i => (z i).tensor (w i)
  let C := (A.bdl.patch p z S).rep.tensor (B.bdl.patch p w S).rep
  have eq : (A * B).bdl.patch p r S = C.form := by
    rw [show C.form = _ from (Bundle.tensor_form _ _).symm, Form.form_rep, Form.form_rep]
    exact A.bdl.patch_tensor (hp.set_pairwise _) B.bdl z w
  have ed : ((A * B).bdl.patch p r S).rep.degree = C.degree := by
    rw [eq]
    exact Degree.ext C.d_form
  rw [ed]

private lemma base_projects (ha : A.bdl.Neutral) (hb : B.bdl.Neutral)
    (z : ∀ i, (p i).system A) (w : ∀ i, (p i).system B) (x y : R.generic (A * B))
    (hy : IsGeoProj (R.generic.productSet A B) x y) :
    (minSetup s).base S (fun i => (p i).system.mul (z i) (w i)) y ≤
    (minSetup s).base S (fun i => (p i).system.mul (z i) (w i)) x := by
  obtain ⟨u, hu⟩ := approx z
  obtain ⟨v, hv⟩ := approx w
  let r (n : ℕ) (i) := (p i).system.mul (u n i).pt (v n i).pt
  have hr i : Tendsto (r · i) atTop (𝓝 ((p i).system.mul (z i) (w i))) :=
    (((p i).system.continuous_mul A B).tendsto _).comp ((hu i).prodMk_nhds (hv i))
  have ht := (minSetup s).tendsto_base S (r := r) hr
  refine le_of_tendsto_of_tendsto' (ht y) (ht x) (fun n => ?_)
  unfold r
  rw [patch_mul s hp, patch_mul s hp]
  exact mul_le_mul_of_nonneg_left (h.projects
    (ha.boundedSlopes.patch_form p (u n) S) (hb.boundedSlopes.patch_form p (v n) S)
    _ _ (proj_toScore x y hy)) (EReal.coe_nonneg.mpr (inv_nonneg.mpr (A * B).dim_pos.le))

public theorem strong [NeutralTensor R] : (minSetup s).StrongTheory := by
  let D := minSetup s
  have good : D.Good := {
    cone := inferInstance
    pure := inferInstance
    neutral_mul := fun ha hb => Bundle.Neutral.tensor ha hb
    goodHeight := fun ha => {
      wt_nonneg := fun v => (p v).weight_pos.le
      nonneg := R.rowCost_nonneg ha
      zero := R.rowCost_zero _
      lsc := h.lsc ha
      hom := fun x {_} hc => R.rowCost_dilate hc.le x
      convex := fun S z => (base_properties s hp S h ha z).1
      concaveGen := D.concave_gen }
    height_act := h.act
    height_shift := R.rowCost_shift
    height_mul := h.mul }
  have clip : D.ClipStable :=
    ⟨fun ha x t => (R.rowCost_clip ha x t).1, fun ha x t => (R.rowCost_clip ha x t).2⟩
  have hp' : D.Projects := ArithSetup.projects (D := D) (fun {A B} ha hb S z w x =>
    base_projects s hp S h (A := A) (B := B) ha hb z w x
      (geoProj (D.G.productSet A B) x) (D.G.productMetric.proj x))
  exact ⟨good.optimizer.theory clip hp', fun ha S z => (base_properties s hp S h ha z).2⟩

end MinBridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
