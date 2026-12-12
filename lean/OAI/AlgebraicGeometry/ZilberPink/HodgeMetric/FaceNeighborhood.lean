module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Semialgebraic
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Slice
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Displacement
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Evaluation
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic

/-!
# Face neighborhoods
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open FlagGeneration.GrowthBounds MatrixAnalytic
open scoped unitInterval

structure FaceChart (B : BoundaryPair E ι) (y : B.D.Mark) (a : ι → ℂ) (d : Depth) (r : ℝ) :
    Prop where
  pos : 0 < r
  good (s : ℂ) (h : ‖s‖ < r) :
    center B y + s • a ∈ B.face.good ∧ size B (center B y + s • a) ≤ 2 * d.scale.val

theorem cabin (B : BoundaryPair E ι) : BoundExists fun q =>
    ∀ m (d : Depth) y a, bulk B y ≤ d.scale.val → ‖a‖ ≤ d.scale.val →
      ∃ r, FaceChart B y a d r ∧ WithinBound (d.jar m) r⁻¹ q := by
  obtain ⟨n,_,p⟩ := perturb_mass B
  start_ticket
  intro m d y a hy ha
  have pos : 0 < d.scale.val := (bulk_pos B y).trans_le hy
  let r := (d.scale.val ^ (n + 1))⁻¹
  apply Exists.intro r; apply And.intro
  · refine ⟨by unfold r; positivity,fun s hs => ?_⟩
    have h : ‖s‖ * ‖a‖ ≤ (d.scale.val ^ n)⁻¹ := by
      apply (mul_le_mul hs.le ha (norm_nonneg _) (inv_nonneg.mpr (by positivity))).trans
      unfold r; rw [pow_succ]; apply le_of_eq; field_simp
    obtain ⟨g,l⟩ := p _ (good_center B y) (splice (center B y + s • a) 0) (by
      simp only [norm_splice_sub,add_sub_cancel_left,norm_smul,sub_zero,norm_zero,
        max_eq_left (mul_nonneg (norm_nonneg s) (norm_nonneg a))]
      apply h.trans
      change _ ≤ 2 * (bulk B y ^ n)⁻¹
      have u := bulk_pos B y
      apply le_trans _ (le_mul_of_one_le_left (by positivity) one_le_two)
      gcongr)
    exact ⟨(B.good_face _).mpr g, l.trans (mul_le_mul_of_nonneg_left hy (by norm_num))⟩
  · rw [show r⁻¹ = _ from inv_inv _]
    exact (WithinBound.scale (r := d.jar m)).pow WithinBound.fixed

namespace FaceChart
open Metric

variable {y : B.D.Mark} {a} {d : Depth} {r : ℝ} (k : FaceChart B y a d r)
include k

variable {s : ℂ}

lemma radial (h : ‖s‖ < r) (i : I) :
    size B (center B y + ((i:ℝ) * s : ℂ) • a) ≤ 2*d.scale.val :=
  (k.good _ (by rw [norm_mul,Complex.norm_of_nonneg i.property.1]
                exact (mul_le_of_le_one_left (norm_nonneg _) i.property.2).trans_lt h)).2

lemma clear (h : ‖s‖ < r) : corridor B y a s :=
  fun i => (k.good _ (by rw [norm_mul,Complex.norm_of_nonneg i.property.1]
                         exact (mul_le_of_le_one_left (norm_nonneg _) i.property.2).trans_lt h)).1

lemma leg_slice (h : ‖s‖ < r) : Slice B.face (leg B y a) s := by
  have o : IsOpen {s : ℂ | ‖s‖ < r} := isOpen_lt continuous_norm (continuous_const (y := r))
  exact ⟨(continuousOn_leg B y a (fun _ hs => k.clear hs)).continuousAt (o.mem_nhds h),
    fun i => (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).congr
      ((o.eventually_mem h).mono fun z hz => (congrFun (center_leg B y a z (k.clear hz)) i).symm)⟩

omit k in
lemma light_bulk (m) (h : bulk B y ≤ 2*d.scale.val) :
    WithinBound (d.jar m) (bulk B y) (.const 2) := by
  change |_| ≤ _
  rw [abs_of_pos (bulk_pos ..),GrowthTerm.eval,sq]
  exact h.trans (mul_le_mul_of_nonneg_right d.scale.prop d.scale.nonneg)

lemma light (h : ‖s‖ < r) (m) : WithinBound (d.jar m) (bulk B (leg B y a s)) (.const 2) := by
  exact light_bulk m (by rw [bulk,center_leg B _ _ _ (k.clear h)]; exact (k.good _ h).2)

omit [DecidableEq n] in
lemma vary (h : ‖s‖ < r) (g : Matrix n n B.A) :
    AnalyticAt ℂ (fun z => g.map (faceVal B (leg B y a z))) s :=
  analyticAt_matrix_iff.mpr fun i j => (k.leg_slice h).hol (B.base.ψ (g i j))

end FaceChart

lemma face_price (B : BoundaryPair E ι) {s t} : BoundExists fun u =>
    ∀ {r} {n : Type} [Fintype n] {y} {g : Matrix n n B.A},
      WithinBound r (bulk B y) s → WithinBound r g t → WithinBound r (g.map (faceVal B y)) u := by
  start_ticket
  intro r n _ y g h k
  have v := h
  rw [bulk,size,center,← B.coord_base] at v
  exact WithinBound.mat (fun i j => (afford_eval B).pay v (k.entry i j))

private lemma stay_recover {A C : Matrix n n ℂ} (u : IsUnit A)
    (w : IsUnit (C * A⁻¹) ∧ ‖(C * A⁻¹)⁻¹‖ ≤ 2) :
    IsUnit C ∧ ‖C⁻¹‖ ≤ Fintype.card n * (‖A⁻¹‖ * 2) := by
  nth_rw 1 [show C = (C * A⁻¹) * A by
    rw [mul_assoc,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp u),mul_one]]
  refine ⟨w.1.mul u,?_⟩
  rw [show C = (C * A⁻¹) * A by
    rw [mul_assoc,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp u),mul_one],Matrix.mul_inv_rev]
  apply (debit ..).trans; gcongr; exact w.2

theorem stay (B : BoundaryPair E ι) {q t u v} : Generous fun m K =>
    ∀ {n : Type} [DecidableEq n] [Fintype n] {d : Depth}
      {y a r}, FaceChart B y a d r →
      WithinBound (d.jar m) (Fintype.card n) q → WithinBound (d.jar m) r⁻¹ t →
      ∀ {g : Matrix n n B.A}, WithinBound (d.jar m) g u →
      IsUnit (g.map (faceVal B y)) →
      WithinBound (d.jar m) (g.map (faceVal B y))⁻¹ v →
      ∀ {s : ℂ}, ‖s‖ ≤ Real.exp (-(K * d.u)) →
        IsUnit (g.map (faceVal B (leg B y a s))) ∧
        ‖(g.map (faceVal B (leg B y a s)))⁻¹‖ ≤ Fintype.card n * (‖(g.map (faceVal B y))⁻¹‖ * 2) := by
  start_wallet 1
  intro m K w n _ _ d y a r k hc hr g lg uy ly s hs
  let A z := g.map (faceVal B z)
  have id : A (leg B y a 0) * (A y)⁻¹ = 1 := by
    rw [leg_start]
    exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp uy)
  exact stay_recover uy ((wink.use w) le_rfl (Depth.raise hc _) k.pos (Depth.raise hr _)
    (fun s => A (leg B y a s) * (A y)⁻¹) id
    (fun z hz => ⟨((k.vary hz g).matrix_mul analyticAt_const).differentiableAt,
      Depth.raise (WithinBound.matMul hc ((face_price B).pay (k.light hz m) lg) ly) _⟩) s hs).2

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
