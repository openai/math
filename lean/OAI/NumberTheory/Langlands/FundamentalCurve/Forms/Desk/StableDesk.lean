module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsPinching
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Projection
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
import OAI.NumberTheory.Langlands.FundamentalCurve.CrossMap

/-!
# Stable recovery on a desk

Projection satisfies the scalar recovery criterion if chart points densely
generate stable height and are power bounded (as for the unary chart).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk

open CategoryTheory Global
open scoped InnerProductSpace

variable {k : Type} [Field k] [Points k] (X : Desk k)

abbrev St := X.meter.St X.D

/-- Chart vector in stable height. -/
abbrev v := X.meter.v X.D X.act

/-- Chart point in P. -/
abbrev point : Phi X.R →ₗ[ℚ] X.P := X.board.whole.val

variable [Points.HeightAPI k] [X.meter.HasSt X.D]

section

variable [X.Valid]

omit [Points k] [Points.HeightAPI k] [X.meter.HasSt X.D] in
lemma evalRat : X.meter.Rational X.eval := Probe.rational_eval X.rat

/-- Projection to stable height. -/
def proj : X.P →L[ℂ] X.St := X.evalRat.projC X.D

omit [Points.HeightAPI k] in
lemma proj_of (p) : X.proj (X.q.of p) = X.meter.v X.D X.eval p :=
  X.evalRat.proj_of X.D p

omit [Points.HeightAPI k] in
lemma proj_point (p) : X.proj (X.point p) = X.v p := by
  change X.proj (X.q.of (Phi.map X.inc p)) = _
  rw [X.proj_of, ← X.evalRat.v_comp,
    show X.eval.comp X.inc.hom = X.act from AlgHom.ext X.probe.eval_inc]

omit [X.meter.HasSt X.D] in
lemma norm_point_sq (p) : ‖X.point p‖^2 = X.meter.q X.act p :=
  (X.q.norm_of_sq _).trans (Probe.q_inc X.rat p)

abbrev travel (r) := (X.row_maps r).travel

omit [Points k] [Points.HeightAPI k] [X.meter.HasSt X.D] in
lemma eval_row (r) (x) :
    X.eval ((X.row_maps r).total x) = X.D.move (X.B.rowMove r) (X.eval x) :=
  (X.row_maps r).eval_total (X.s.through_move _) (fun _ => rfl) x

lemma proj_travel (r x) : X.proj (X.travel r x) = X.proj x := by
  induction x using X.q.denseRange_of.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih p =>
    unfold travel
    rw [Maps.travel_of, X.proj_of, X.proj_of, ← X.evalRat.v_comp]
    rw [show X.eval.comp (X.row_maps r).total.hom = (X.D.move _).comp X.eval from
      AlgHom.ext (X.eval_row r)]
    exact X.evalRat.v_move ..

lemma re_inner_travel (r s : X.B.Rows) (h : ∀ i j, r i ≠ s j) (x y) :
    (⟪X.travel r x, X.travel s y⟫_ℂ).re = (⟪X.proj x, X.proj y⟫_ℂ).re := by
  induction x using X.q.denseRange_of.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih p =>
    induction y using X.q.denseRange_of.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih p' =>
      unfold travel
      rw [Maps.travel_of, Maps.travel_of, X.proj_of, X.proj_of,
        X.evalRat.v_inner _ X.evalRat X.evalRat _ _ (X.B.rowMove r) (X.B.rowMove s)
          h (X.eval_row r) (X.eval_row s)]
      exact X.q.inner_of _ _

lemma inner_travel (r s : X.B.Rows) (h : ∀ i j, r i ≠ s j) (x y) :
    ⟪X.travel r x, X.travel s y⟫_ℂ = ⟪X.proj x, X.proj y⟫_ℂ := by
  apply Complex.ext (X.re_inner_travel r s h x y)
  simpa [inner_smul_right] using X.re_inner_travel r s h x (Complex.I • y)

end

variable [X.Working] [RatPSD.StepAction] [HaveOmega k]

lemma scalar_criterion (h : X.Features)
    (dense : Dense (X.v '' (X.board.whole.Pb : Set (Phi X.R)))) :
    ScalarCriterion X.move X.proj where
  natural := X.proj_travel
  dense := dense.mono (by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨_, h.dmem p hp, X.proj_point p⟩)
  independent := by
    obtain ⟨c,hc⟩ := X.B.nat_columns
    exact ⟨c,fun _ _ hij => X.inner_travel _ _ (hc hij)⟩
  merge := h.merge ∅ _ (fun _ _ => trivial)
  pinch := by
    obtain ⟨o,hf,_,hp⟩ := h.pinch
    exact ⟨o,hp _,hf⟩

namespace Recover

open Filter Topology
open scoped TensorProduct

variable {X} (h : ScalarRecovers X.move X.proj)

def log : X.St →ₗ[ℂ] X.d.O :=
  X.room.raw.comp (X.proj.adjoint.toLinearMap.codRestrict _ h.mem)

theorem fixed (x r) : (X.row_ok r).omap (log h x) = log h x :=
  h.saves x r

theorem lift (y) (hy : ∀ r, (X.row_ok r).omap y = y) :
    ∃! x, log h x = y :=
  h.lift y hy

theorem injective : Function.Injective (log h) :=
  fun {x} {_} e => (lift h _ (fixed h x)).unique rfl e.symm

theorem small (x : ℕ → X.St) :
    X.d.Small (fun i => log h (x i)) ↔ Tendsto x atTop (𝓝 0) :=
  (h.small x).symm

include h

theorem norm_adjoint (x) : ‖X.proj.adjoint x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ContinuousLinearMap.adjoint_inner_left, h.inverse]

theorem dist_sq (p x) :
    dist (X.point p) (X.proj.adjoint x) ^ 2 =
      X.meter.q X.act p + ‖x‖ ^ 2 - 2 * (⟪X.v p, x⟫_ℂ).re := by
  rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), ContinuousLinearMap.adjoint_inner_right,
    X.norm_point_sq, norm_adjoint h, X.proj_point]
  change _ - 2 * (⟪X.v p, x⟫_ℂ).re + _ = _
  ring

theorem witness (x) :
    ∃ a : Symbol X.d, X.board.whole.Represents a (X.proj.adjoint x) :=
  X.raw.base.exists_symbol ⟨_,h.mem x⟩

theorem realize (x) (a : Symbol X.d)
    (ha : X.board.whole.Represents a (X.proj.adjoint x)) :
    Expr.realize (1 ⊗ₜ[ℚ] a) = log h x :=
  (X.raw.base.sends a ⟨_,h.mem x⟩ ha).symm

end Recover

omit [X.meter.HasSt X.D] in
lemma pb_point (h : X.Features) (all : ∀ x, X.strict x) (p : Phi X.R) :
    p ∈ X.board.whole.Pb := by
  let f : X.R ⟶ X.d.Pb := CommAlgCat.ofHom ((AlgHom.id k X.R).codRestrict X.d.pb
    (fun x => h.pb _ (all x)))
  refine ⟨Phi.map f p, ?_⟩
  change Phi.map X.d.inc _ = _
  rw [← Phi.map_comp]
  exact Phi.map_id p

lemma scalar_criterion_of (h : X.Features) (all : ∀ x, X.strict x) (dense : DenseRange X.v) :
    ScalarCriterion X.move X.proj :=
  X.scalar_criterion h (dense.mono (by rintro _ ⟨p,rfl⟩; exact ⟨_,X.pb_point h all p,rfl⟩))

lemma scalar_recovers [Pinching k] [Recovery] (equip : X.Equipped) (all : ∀ x, X.strict x)
    (dense : DenseRange X.v) :
    ScalarRecovers X.move X.proj :=
  Recovery.scalar (X.scalar_criterion_of equip.features all dense)
