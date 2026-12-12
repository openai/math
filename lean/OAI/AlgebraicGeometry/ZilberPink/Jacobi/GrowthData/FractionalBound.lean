module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.CircleGrowth
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.Interior

/-!
# Circle three-quarter tunes

On either slit, bounds from the interior. Cf Jacobi.FJ.Const.soft_slit.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData

open OAI.NumberTheory.Transcendence Analytic Geo AG Set Filter _root_.Topology

open Groups Pink PurePeriod Matrix
open scoped Plot PointedDomain Matrix.Norms.Operator Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s} {sng : JacobiPresentation s J S B}
  {k : GeometricPeriods B} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

variable (r : Scene E sng k)

variable {Y : Type} [SACoord Y] {b : Y → ℝ} {p : Y → r.X.Pt} {q : Y → ℂ}

lemma slit_soft (m : Mild r.X.H b p) (d : ∀ y, ‖q y‖ = dial r (p y)) (s : Bool) :
    Soft ⊤ b (fun y => slitLog s (q y)) := by
  refine ((Soft.const (1:ℝ)).add
    ((Soft.const (2*Real.pi)⁻¹).mul (dial_soft_inv r m))).of_le (.of_forall fun y => ?_)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (re_slitLog _ _) ?_)
  have pos := dial_pos r (p y)
  have ne := norm_pos_iff.mp ((d y).symm ▸ pos)
  have n := Real.log_nonpos pos.le (dial_le r _)
  rw [im_slit _ ne, d, abs_of_nonneg (mul_nonneg (by positivity) (neg_nonneg.mpr n)),
    ← Real.log_inv]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)

omit [SACoord Y] in
lemma stream_soft (h : Soft ⊤ b q) :
    Soft ⊤ b (fun y => (sng.E.f (q y)).val) := by
  simp only [sng.E.expanded, div_eq_mul_inv]
  exact Soft.sum fun i _ => ((h.pow _).mul (Soft.const _)).smul (.const _)


variable [TopologicalSpace Y] [SASpace univ Y] {x : Y → J.dom}
  (h : ∀ y, sng.π (x y) = r.j (p y))

lemma listen_soft (bpos : ∀ y, 2 ≤ b y) (m : Mild r.X.H b p)
    (cx : Continuous x) (cp : Continuous p)
    (d : ∀ y, ‖q y‖ = dial r (p y)) (sq : SA univ q) (cq : Continuous q)
    (s : Bool) (slit : ∀ y, phase s * q y ∈ Complex.slitPlane) :
    Soft ⊤ b (fun y => song r (h y) (q y)) ∧ Soft ⊤ b (fun y => (song r (h y) (q y))⁻¹) := by
  let z y := slitLog s (q y)
  let t y := (p y ∘ r.w, z y)
  have eq y : e (z y) = q y := e_slit _ (norm_pos_iff.mp ((d y).symm ▸ dial_pos ..))
  have dz y : ‖e (z y)‖ = dial r (p y) := by rw [eq,d]
  have mt y : t y ∈ loft r (p y) :=
    loft_small r (by rw [dz]; linarith [dial_pos r (p y)])
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun y =>
    (analytic_slitLog s (slit y)).continuousAt.comp cq.continuousAt
  have ct : Continuous t := ((pole_cont r).comp cp).fst.prodMk cz
  obtain ⟨v,mv,ev⟩ := wind r bpos m d sq
  obtain ⟨u,w⟩ := inside r.L bpos mv (glide_cont r h cx cp ct mt)
    (fun y => by
      rw [(float r (h y)).down (mt y),ev]
      unfold roof skyDown t
      simp only [Function.comp_apply,eq])
  have l y : k.P.e (glide r (h y) (t y)) =
      (sng.E.f (z y)).val * song r (h y) (q y) := by
    simpa only [eq] using (music r (h y)).listen (dz y)
  have hz : Soft ⊤ b z := slit_soft r m d s
  constructor
  · refine ((stream_soft (sng := sng) hz.neg).mul u).congr (.of_forall fun y => ?_)
    simp only [Function.comp_apply]
    rw [l,sng.E.neg,← mul_assoc,Units.inv_mul,one_mul]
  · refine (w.mul (stream_soft (sng := sng) hz)).congr (.of_forall fun y => ?_)
    beta_reduce
    rw [l, Matrix.mul_inv_rev,mul_assoc,← Matrix.coe_units_inv,Units.inv_mul,mul_one]
