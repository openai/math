module

import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.BoundaryFlatness
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates
import OAI.NumberTheory.Transcendence.MumfordTate.H.FiltrationTrivialization

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Transversality of a smooth logarithmic connection
-/

open Matrix KaehlerDifferential
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport HodgeMetric Filter _root_.Topology
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n] {V : PeriodVariation B n}

open FlagInterpolation

private lemma test {F : ℂ → Tape ℂ n} {A : ℂ → Sq n ℂ} {D : Sq n ℂ} {e : n → ℤ}
    (h : OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal F 0)
    (anti : Antitone (F 0))
    (u : IsUnit (A 0))
    (ha : ∀ᶠ z in 𝓝 0, F z = push (A z) (std e))
    (der : ∀ i j, HasDerivAt (fun z => A z i j) (D i j) 0)
    {r s : n} (hrs : e r < e s - 1) : ((A 0)⁻¹ * D) r s = 0 := by
  have hd : HasDerivAt (fun z i => A z i s) (fun i => D i s) 0 :=
    hasDerivAt_pi.mpr fun _ => der _ _
  have mem : (fun i => D i s) ∈ F 0 (e s - 1) := by
    rw [← hd.deriv, ← fderiv_apply_one_eq_deriv]
    refine OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal.fderiv_mem h anti _ _ hd.differentiableAt (ha.mono ?_) 1
    intro z hz
    rw [hz]
    simpa using! Maps.to_push (M := A z) (single_std (d := e) (i := s) |>.mpr le_rfl)
  have t := Maps.to_push (M := (A 0)⁻¹) mem
  rw [ha.self_of_nhds, push_left u] at t
  exact mem_std.mp t _ hrs

lemma unit_near {X : Type} [TopologicalSpace X] {x : X} {f : X → Sq n ℂ}
    (hc : ContinuousAt f x) (hu : IsUnit (f x)) : ∀ᶠ y in 𝓝 x, IsUnit (f y) := by
  simp_rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at hu ⊢
  exact ((continuous_id.matrix_det).continuousAt.comp hc).eventually_ne hu

def smooth (x : B.U.Mark) := B.loc.pt (B.U.loc x)

variable {e : n → ℤ} {g : Sq n B.A}

private lemma low_plot (h : V.Good) (hg : V.Adapts g e) (p : Plot B.U)
    (u : IsUnit (g.map (smooth (p.pt 0)))) {D : Sq n ℂ}
    (der : HasDerivAt (fun z => g.map (smooth (p.pt z))) D 0)
    {r s} (hrs : e r < e s - 1) :
    ((g.map (smooth (p.pt 0)))⁻¹ * (V.smoothEval p * g.map (smooth (p.pt 0)) + D)) r s = 0 := by
  let P z := (V.P (p.pt z)).val
  have pu : IsUnit (P 0) := (V.P _).isUnit
  rw [← one_mul (_ + _), ← matL pu, mul_assoc (P _)⁻¹, ← mul_assoc, ← Matrix.mul_inv_rev]
  refine test (A := fun z => P z * g.map (smooth (p.pt z))) (h.griff p)
    (h.anti _).1.anti (pu.mul u) ?_ ?_ hrs
  · filter_upwards [unit_near der.continuousAt u] with z hz
    rw [Function.comp_apply,PeriodVariation.F,push_mul,← hg _ hz]
    rfl
  · intro i j
    rw [mul_add, ← mul_assoc, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply (M := P 0) (N := D),
      ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun k _ =>
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp (h.fits p) i) k).mul
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp der k) j)

lemma low_smooth (h : V.Good) (hg : V.Adapts g e) (x : B.U.Mark)
    (u : IsUnit (g.map (smooth x))) (i : ι) {r s} (hrs : e r < e s - 1) :
    ((g.map (smooth x))⁻¹ * ((V.ω (some i)).map (smooth x) * g.map (smooth x) +
      (g.map (B.partialD (some i))).map (smooth x))) r s = 0 := by
  classical
  let t : Tang x :=
    { toFun w := B.U.eval x (B.open.dx.coord (some i) w)
      map_add' := by simp
      map_smul' := by simp }
  obtain ⟨p,rfl,hit⟩ := Tang.exists_plot t
  have hits (a) : p.hit (D ℚ _ a) = B.U.eval (p.pt 0) (B.open.partialD (some i) a) := hit _
  have eqn : V.smoothEval p = (V.ω (some i)).map (smooth (p.pt 0)) := by
    rw [PeriodVariation.smoothEval,Finset.sum_eq_single (some i)]
    · rw [hits,Plain.partialD_X,ite_eq_left rfl,_root_.map_one,Option.elim_some,div_one,one_smul]
      rfl
    · intro j _ hj
      simp [hits,Plain.partialD_X,hj]
    · simp
  rw [← eqn]
  refine low_plot h hg p u (hasDerivAt_pi.mpr fun j => hasDerivAt_pi.mpr fun k => ?_) hrs
  have jp := p.der (B.loc.ψ (g j k))
  rw [hits,B.chain] at jp
  simp only [B.loc_X, Plain.partialD_X, mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at jp
  exact jp
