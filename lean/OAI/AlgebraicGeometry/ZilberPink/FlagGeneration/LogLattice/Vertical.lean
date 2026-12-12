module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Meridians
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.ExponentialGauge
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Divisibility
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.SplitConnection

/-!
# Vertical period differential
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Coefficients

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

open Filter _root_.Topology PurePeriod
open scoped Matrix.Norms.Operator

variable {s : P.Strip}

def conn (V : Coeff s.total.H n) (i : Option ι) :=
  V.omega.map (s.total.dx.coord i)

variable {V : Coeff s.total.H n} {a : ℂ → s.total.H.Mark} {p : P.H.Pt}
  {c : Option ℂ}

omit [DecidableEq n] [Fintype n] in
lemma Over.num {y} (o : Over s p y a) {N : Matrix n n P.A[X]} {u : P.A[X]}
    {M : Matrix n n s.total.A} (e : N.map s.ringMap = s.ringMap u • M) :
    ∀ᶠ z in high, N.map (ev p.toRingHom (y z)) =
      ev p.toRingHom (y z) u • M.map (s.total.H.eval (a z)) := by
  filter_upwards [o.eval] with z hz
  have eq : ev p.toRingHom (y z) = (s.total.H.eval (a z)).comp s.ringMap :=
    RingHom.ext (fun _ => (ev_def ..).trans (hz _).symm)
  rw [eq]
  change (N.map s.ringMap).map (s.total.H.eval (a z)) = _
  rw [e,mat_map_smul]
  rfl

lemma Over.der (o : Over s p (chart c ∘ q) a)
    (cont : ∀ᶠ z in high, ContinuousAt a z) (sound : V.Sound)
    {d : ℂ → ℂ} (hd : ∀ z, HasDerivAt (chart c ∘ q) (d z) z) :
    ∀ᶠ z in high, HasDerivAt (fun w => (V.P (a w)).val)
      ((V.P (a z)).val * (d z • (conn V none).map (s.total.H.eval (a z)))) z := by
  classical
  let := Fintype.ofFinite ι
  filter_upwards [o.glass cont,high_nhds o] with z g k
  have y : g.tangentAt rfl 1 (s.total.dx none) = d z := by
    rw [Plain.dx_apply,g.tangentAt_D,fderiv_apply_one_eq_deriv]
    exact ((hd z).congr_of_eventuallyEq (k.mono (fun _ e => e.2))).deriv
  have x (i : ι) : g.tangentAt rfl 1 (s.total.dx (some i)) = 0 := by
    rw [Plain.dx_apply,g.tangentAt_D,fderiv_apply_one_eq_deriv]
    exact ((hasDerivAt_const z (p (P.X i))).congr_of_eventuallyEq (k.mono fun w e => by
      rw [← s.base_X, ← e.1];rfl)).deriv
  have eq : V.omega.map (g.tangentAt rfl 1) =
      d z • (conn V none).map (s.total.H.eval (a z)) := by
    rw [tang_sum,Fintype.sum_option,y]
    simp only [x, zero_smul, Finset.sum_const_zero,add_zero]
    rfl
  rw [← eq]
  have an : AnalyticAt ℂ (fun w => (V.P (a w)).val) z :=
    sound.aux_fits.analyticAt g
  erw [← sound.aux_fits.fderiv g]
  exact an.differentiableAt.hasFDerivAt.hasDerivAt

lemma dq (z : ℂ) : HasDerivAt q (tau * q z) z := by
  rw [show q = _ from funext q_eq_exp,mul_comm tau]
  simpa [tau] using ((hasDerivAt_id' z).const_mul tau).cexp
