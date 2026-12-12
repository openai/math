module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SectorEstimates
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TubeLiftMode
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.BoundaryFrames
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Deligne frames
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {I : Type} [Fintype I]
    {z : C.T → I → ℂ} {b : Finset I} {x : C.T}
variable [DecidableEq I]

namespace SectorMonodromy
variable (g : C.SectorMonodromy z b x)

local notation "σ₀" => (fun _ => false)

def e (d : s.D) := g.t.mode d (g.log σ₀ (C.p d))

lemma mode : ∀ᶠ d in C.above x, ∀ σ,
    g.e d = g.t.mode d (g.log σ (C.p d)) := by
  filter_upwards [g.exp_log,g.lift] with d hd he σ
  exact g.t.mode_period d (he σ₀).1 (he σ).1 ((hd σ₀).trans (hd σ).symm)

lemma formula : ∀ᶠ d in C.above x,
    ∃ (w : s.D → Option I → ℂ) (A : Mat s.n), HolAt w d ∧
      (∀ᶠ d' in 𝓝 d, qexp (w d') = g.q (C.p d')) ∧
      g.e =ᶠ[𝓝 d] (fun d' => A * shift g.t.N (w d')) := by
  filter_upwards [g.sncChart.away_above, (C.tendsto_above x).eventually g.hol_log,
    above_eventually g.lift, above_eventually g.mode, above_eventually g.exp_log]
      with d ha hol he mode exp
  obtain ⟨σ,hσ⟩ := exists_slitSector ha
  let w d' := g.log σ (C.p d')
  have hw : HolAt w d := (hol σ hσ).comp (C.holIsoAt _).holAt
  have high := (he.self_of_nhds σ).1
  have cont : HolAt (fun d' => g.t.f (w d')) d := (g.t.hol (w d) high).comp hw
  have p : ∀ᶠ d' in 𝓝 d, V.p (g.t.f (w d')) = V.p d' :=
    he.mono fun d' h => C.openImm.imm.injective (h σ).2.1
  refine ⟨w,s.r (V.deck (g.t.f (w d)) d),hw,exp.mono fun _ h => h σ,?_⟩
  filter_upwards [mode,V.deck_limit p.self_of_nhds cont.continuousAt tendsto_id p] with d' m eq
  exact (m σ).trans (congrArg (fun a => s.r a * shift g.t.N (w d')) eq)

lemma deck_smul (σ) : ∀ᶠ d in C.above x,
    let a := g.t.f (g.log σ (C.p d))
    V.deck a d • a = d :=
  g.lift.mono fun _ h => V.deck_smul (C.openImm.imm.injective (h σ).2.1)

lemma deck_soft (σ) :
    Soft (C.above x) s.radius (fun d => s.size (V.deck (g.t.f (g.log σ (C.p d))) d)) :=
  ((g.lift_radius σ).trans g.depth_radius).size_of_smul
    (Soft.self.congr ((g.deck_smul σ).mono fun _ h => (congrArg s.radius h).symm))

lemma boundaryFrame : C.BoundaryFrame g.e x where
  hol := by
    filter_upwards [g.formula] with d h
    obtain ⟨w,A,hw,-,e⟩ := h
    exact (regAt_const.lit_matmul
      ((holAt_of_analyticAt (analytic_shift g.t.N _)).comp hw)).congr e.symm
  unit := .of_forall fun _ => (s.runit _).mul (shift_unit ..)
  eqvt := .of_forall fun d a ha => by rw [e,e,C.p_smul ha,g.t.mode_smul ha]
  soft := (g.deck_soft σ₀).r.mul (g.t.soft_shift ((g.soft_log σ₀).trans g.depth_radius))
  soft_inv := by
    simp only [e, TubeLift.mode, Matrix.mul_inv_rev, ← shift_neg, ← s.r_inv]
    exact (g.t.soft_shift ((g.soft_log σ₀).trans g.depth_radius).neg).mul
      (g.deck_soft σ₀).size_inv.r

lemma lit : C.AdaptedBoundaryFrame (fun d => g.e d * g.u (C.p d)) x :=
  ⟨g.boundaryFrame.mul g.hol_u g.unit, by
    filter_upwards [g.lift,g.deck_smul σ₀] with d hd eq
    rw [e,TubeLift.mode,mul_assoc,push_mul,← (hd σ₀).2.2,← s.eqvt]
    exact congrArg s.F eq⟩

def residue (i : I) := tau⁻¹ • g.t.N (some i)

private lemma deriv_pencil {b' : Finset I} (hb : b ⊆ b') (i : I)
    {c : ℂ → C.T} {w : ℂ → Option I → ℂ} {v}
    (hc : HasDerivAt (fun t => z (c t)) (Pi.single i (spoke b' i (z (c 0)))) 0)
    (hw : HasDerivAt w v 0)
    (h : ∀ᶠ t in 𝓝 0, qexp (w t) = g.q (c t)) :
    pencil g.t.N v = g.residue i := by
  rw [residue, ← pencil_single]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hn : g.t.N k = 0
  · simp [hn]
  congr 1
  obtain ⟨j,hj,rfl⟩ := (g.support k).mp hn
  have eq : (fun t => Complex.exp (tau * w t (some j))) =ᶠ[𝓝 0]
      (fun t => z (c t) j / g.r) :=
    h.mono fun t ht => (congrFun ht _).trans (g.scale _ j hj)
  have d := ((hasDerivAt_pi.mp hw (some j)).const_mul tau).cexp.unique
    (((hasDerivAt_pi.mp hc j).div_const (g.r : ℂ)).congr_of_eventuallyEq eq)
  apply mul_left_cancel₀ tau_ne
  apply mul_left_cancel₀ (Complex.exp_ne_zero (tau * w 0 (some j)))
  rw [d]
  rcases eq_or_ne j i with rfl|ne
  · simpa [tau_ne,spoke,hb hj] using eq.self_of_nhds.symm
  · simp [ne]

lemma log_residue {b' : Finset I} (hb : b ⊆ b') : C.ConstantLog z b' g.e g.residue x where
  nil i := (g.t.logs.nil (some i)).smul _
  comm i j := ((g.t.logs.comm (some i) (some j)).smul_left _).smul_right _
  zero i hi := by
    have hn : g.t.N (some i) = 0 := by
      by_contra h
      obtain ⟨j,hj,e⟩ := (g.support _).mp h
      exact hi (Option.some.inj e ▸ hb hj)
    rw [residue,hn,smul_zero]
  wheel_eq := by
    filter_upwards [g.formula, g.boundaryFrame.hol,
      (C.tendsto_above x).eventually g.sncChart.iso.eventually] with d h he hz i
    obtain ⟨w,A,hw,hq,eq⟩ := h
    have iso := hz.comp (C.holIsoAt d)
    obtain ⟨c,rfl,hc,dc⟩ := curve iso (Pi.single i (spoke b' i (z (C.p d))))
    have dw := along iso hc dc hw
    have pencil := g.deriv_pencil (c := fun t => C.p (c t)) hb i dc dw
      (hc.continuousAt.eventually hq)
    have diff := (analytic_shift g.t.N ((fun t => w (c t)) 0)).differentiableAt.hasFDerivAt
    have out := (diff.comp_hasDerivAt _ dw).const_mul A
    erw [g.t.logs.shift_diff, pencil, ← mul_assoc] at out
    rw [wheel_eq,eq.self_of_nhds]
    exact (along iso hc dc he).unique
      (out.congr_of_eventuallyEq (eq.comp_tendsto hc.continuousAt))

end SectorMonodromy
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
