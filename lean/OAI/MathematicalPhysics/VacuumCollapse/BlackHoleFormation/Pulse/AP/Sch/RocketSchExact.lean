module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketSch
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State.SolveSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemEquations
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Explicit
import all Mathlib.Basic.Complex.Basic

/-!
# Exact stationary solution

We check the formulas of `Sch` against the full AP system directly.
Rather than unfolding on a particular sphere patch we keep the angular
first derivatives symbolic, using only the horizontal derivatives
of the components of a vector (`Explicit.D_dyad`, `D_dot`).
The curvature and Bianchi checks then reduce to algebra.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped CR Explicit

open scoped ContDiff ComplexConjugate SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

public section

/-! ## Stationary frame and speed -/

section

attribute [local irreducible] ell dyad

variable (a : V 3) (m : ℝ) (p : Pt)

private theorem det : (state a m p).det p.w = 1 := by apring

theorem speed (hl : lapse a p ≠ 0) :
    (state a m p).speed p.w (lapse a p) = - p.w ^ 2 * rate a m (n p.u) p.w := by
  unfold State.speed State.Y state mass rate
  simp only [div_eq_mul_inv, ← Complex.ofReal_inv, ← inv_pow]
  apring [inv_mul_cancel₀ hl]

variable (w : ℝ)

theorem rest_Z : (rest m w).Z w = quad 0 1 0 0 := by
  apring

theorem rest_Y : (rest m w).Y w 1 =
    quad 1 0 0 ((-w ^ 2 * (1 / 2 - w * m) : ℝ) : ℂ) := by
  apring

end

/-! ## Regularity and symmetry of the stationary model -/

section

variable {k : ℕ∞ω}

section Smooth
open AP.Extensions SmoothBranching.Extensions
open scoped AP.Reg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {N A : E → V 3} {u : E → Q} {p : E → Pt} {m : E → ℝ}

theorem cd_ell (hA : ContDiffAt ℝ k A x) (hN : ContDiffAt ℝ k N x) :
    ContDiffAt ℝ k (fun z => ell (A z) (N z)) x :=
  contDiffAt_const.add (hA.dotProduct hN)

theorem cd_lapse (hA : ContDiffAt ℝ k A x) (hp : ContDiffAt ℝ k p x) (hne : (p x).u ≠ 0) :
    ContDiffAt ℝ k (fun z => lapse (A z) (p z)) x :=
  cd_ell hA ((contDiffAt_n hne).comp (f := fun z => (p z).u) (g := n) x hp.snd)

theorem Pos.lapse {a : V 3} (h : Pos a) {p : Pt} (hp : p.u ≠ 0) :
    0 < Sch.lapse a p := h _ (rad_n hp)

theorem cd_mass (hA : ContDiffAt ℝ k A x) (hm : ContDiffAt ℝ k m x)
    (hu : ContDiffAt ℝ k u x) (h : Pos (A x)) (hne : u x ≠ 0) :
    ContDiffAt ℝ k (fun z => mass (A z) (m z) (u z)) x :=
  hm.div ((cd_ell hA ((contDiffAt_n hne).comp _ hu)).pow _) (pow_ne_zero _ (h _ (rad_n hne)).ne')

private theorem cd_model {w l M T : E → ℂ}
    (hw : ContDiffAt ℝ k w x) (hl : ContDiffAt ℝ k l x)
    (hM : ContDiffAt ℝ k M x) (hT : ContDiffAt ℝ k T x) (hn : l x ≠ 0) :
    ContDiffAt ℝ k (fun z => model (w z) (l z) (M z) (T z)) x := by
  simp only [model, div_eq_mul_inv]
  ap_reg
  exact hn

theorem cd_rest {w : E → ℝ}
    (hm : ContDiffAt ℝ k m x) (hw : ContDiffAt ℝ k w x) :
    ContDiffAt ℝ k (fun z => rest (m z) (w z)) x :=
  cd_model hw.ap_ofReal contDiffAt_const hm.ap_ofReal contDiffAt_const one_ne_zero

theorem cd_state (hA : ContDiffAt ℝ k A x) (hm : ContDiffAt ℝ k m x)
    (hp : ContDiffAt ℝ k p x) (h : Pos (A x)) (hne : (p x).u ≠ 0) :
    ContDiffAt ℝ k (fun z => state (A z) (m z) (p z)) x :=
  cd_model hp.fst.snd.ap_ofReal (cd_lapse hA hp hne).ap_ofReal
    (cd_mass hA hm hp.snd h hne).ap_ofReal
    ((contDiffAt_dyad hne _).comp (g := Function.uncurry dyad)
      (f := fun z => ((p z).u, A z)) x (hp.snd.prodMk hA))
    (Complex.ofReal_ne_zero.mpr (h.lapse hne).ne')

end Smooth

variable (a : V 3) (m : ℝ)

theorem lapse_isInv : IsInv (lapse a) := by
  intro p _ d hd
  exact congrArg (ell a) (n_smul hd p.u)

theorem mass_spinZero : SpinZero (mass a m) :=
  spinZero_n.comp (fun N => m / ell a N ^ 3)

section

attribute [local irreducible] rot dyad lapse mass

theorem isEquiv : IsEquiv (state a m) := by
  intro p hp d hd
  unfold state
  rw [lapse_isInv a _ hp _ hd, Pt.turn_u, Pt.turn_w, mass_spinZero a m _ _ hd hp,
    dyad_smul_left hd hp]
  apring [Explicit.unit hd]

end

theorem state_eq_rest : state 0 m = fun p => rest m p.w :=
  funext (state_zero m)

theorem isEquiv_rest : IsEquiv (fun p => rest m p.w) := state_eq_rest m ▸ isEquiv 0 m

theorem good (h : Pos a) {p : Pt} (hp : p.u ≠ 0) :
    (state a m p).Good p.w (lapse a p) :=
  ⟨h.lapse hp, (det a m p).symm ▸ zero_lt_one⟩

theorem cash (h : Pos a) : Scri.Cash (bill a m) where
  cd hu := (cd_mass contDiffAt_const contDiffAt_const contDiffAt_id h hu).prodMk contDiffAt_const
  mass := mass_spinZero a m
  third := spin_zero 1
  fourth := spin_zero 2

end

end

/-! ## Checking the exact solution -/

attribute [local irreducible] D dotProduct n dyad

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency.types false in
public theorem fullAt {a : V 3} (ha : Pos a) (m : ℝ) {p : Pt} (hp : p.u ≠ 0) :
    FullAt 1 (lapse a) (state a m) p := by
  -- Collect all residuals into one tuple for a single algebraic check.
  suffices h : (F 1 (lapse a) (state a m) p,
      fun i : Fin 4 => A 1 (state a m) p i,
      fun i : Fin 4 => B 1 (lapse a) (state a m) p i) = 0 from
    ⟨good _ _ ha hp, fun i j => congr(($h).1 i j),
      fun i hi => congr(($h).2.1 ⟨i, hi⟩), fun i hi => congr(($h).2.2 ⟨i, hi⟩)⟩
  obtain ⟨fk, dk⟩ := Explicit.D_dyad hp a
  obtain ⟨fh, dh⟩ := Explicit.D_dot hp a
  have fl : DifferentiableAt ℝ (fun z : Pt => (1 : ℂ) + ↑(a ⬝ᵥ n z.u)) p :=
    (differentiableAt_const _).fun_add fh
  have hl : (1 : ℂ) + ↑(a ⬝ᵥ n p.u) ≠ 0 := by exact_mod_cast (ha.lapse hp).ne'
  unfold F Fa Fb Fc Ft Fq Fy curl A B
  ap_D [state, model, lapse, ell, mass,
    fk, fh, dk, dh, fl.fun_inv hl, funext (D_inv fl hl)]
  apring [Explicit.casts, inv_mul_cancel₀ hl]

public theorem fullAt_rest (m : ℝ) {p : Pt} (hp : p.u ≠ 0) :
    FullAt 1 (fun _ => 1) (fun p => rest m p.w) p := by
  simpa only [lapse_zero, state_eq_rest] using fullAt pos_zero m hp

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch
