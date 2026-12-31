module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFitOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PowerBall.FifthHensel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPowerComplete

/-!
# Stability on oscillator trace balls

Specialize Hensel lifting on a family of split trace balls. Stability with an
estimate loss of 3, more than sufficient for closing cuts.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] section
namespace Fifth.FitTrace

open Ep (K)

variable {J : ℋ (Type*)}

/-- Agree on a mask of cut indices. -/
def same (P : ℋ (J → Prop)) (x y : ℋ (J → HTrace)) : Prop :=
  ∀ i : ℋ J, Ev (P i) → K.TrSimilar (x i) (y i)

/-- Respect agreement on the mask (within the trace unit ball). -/
def respects [Epoch] (s : ℋ (J → Socket)) (δ d : ℝ) (P : ℋ (J → Prop))
    (F : ℋ ((J → HTrace) → (J → HTrace))) : Prop :=
  ∀ x y : ℋ (J → HTrace), (piBall s δ d).Bd 0 x → (piBall s δ d).Bd 0 y →
    same P x y → same P (F x) (F y)

end Fifth.FitTrace
end

namespace PowerBall.Hensel

open Fifth
open Ep (K)
open Fifth.FitTrace

variable [Epoch] [Ep.SplitGood]
variable {J : ℋ (Type*)} {s : ℋ (J → Socket)} {δ d q a : ℝ}
  {p x y : ℋ (J → HTrace)}
  {R : ℋ ((J → HTrace) → (J → HTrace))}
  {N : ℋ ((J → HTrace) →ₗ[ℝ] (J → HTrace))}
  (h : (piBall s δ d).Hensel q p R N)

include h

/-- Safe inputs close enough (in raw payment) to the solution are in range. -/
theorem near_of_safe (hδ : δ ≤ 1) (hy : (piBall s δ d).Solves q p R y)
    (hx : ∀ i : ℋ J, Ep.Safe d a (x i) ∧ K.TrReal (x i))
    (he : ∀ i : ℋ J, K.TrPays (q + 2) (x i - y i)) :
    (piBall s δ d).Near q p x := by
  have hu (i : ℋ J) : FitTrace (s i) δ d (-0) (y i) := h.near_bd hy.near i
  have hxy : (piBall s δ d).Bd (-q) (x - y) := by
    intro i
    simp only [Pi.sub_apply]
    obtain ⟨hx, hr⟩ := hx i
    have hs := (hx.mono le_rfl (min_le_left _ _)).sub
      ((hu i).safe.mono le_rfl (min_le_right _ _))
    apply of_safe (hs.renew (he i)) (hr.sub (hu i).real) <;> linarith only [hδ]
  exact hxy.sub_trans hy.near.bd

/-- Stability on a mask in the raw payment scale. Converting raw → split → raw
costs three (two to enter the split ball, one to leave it). -/
theorem stable_pays (P : ℋ (J → Prop))
    (hR : respects s δ d P R) (hN : MaskCausal P N)
    (hδ : δ ≤ 1) (hx : (piBall s δ d).Near q p x) (hy : (piBall s δ d).Solves q p R y)
    (he : ∀ i : ℋ J, Ev (P i) → K.TrPays a (x i - R x i)) :
    ∀ i : ℋ J, Ev (P i) → K.TrPays (a - 3) (x i - y i) := by
  intro i hi
  have hd : FitTrace (s i) δ d (-(2 - a)) (x i - y i) := by
    refine h.stable_mask (a := 2 - a) (fun j => ball (s j) δ d)
      (fun _ _ => Iff.rfl) P ?_ hN hx hy ?_ i hi
    · intro u v hu hv huv j hj
      exact ((h.unit _ hu j).negl_sub_iff (h.unit _ hv j)).mpr
        (hR u v hu hv (fun k hk => .of_eq (huv k hk)) j hj)
    · intro j hj
      have hu := h.near_bd hx
      apply ((hu j).sub (h.unit _ hu j)).renew_pays (he j hj) <;> linarith only [hδ]
  exact hd.pays.mono (by linarith only)

/-- Masked stability modulo negligible. -/
theorem stable_same (P : ℋ (J → Prop))
    (hR : respects s δ d P R) (hN : MaskCausal P N)
    (hδ : δ ≤ 1) (hx : (piBall s δ d).Near q p x) (hy : (piBall s δ d).Solves q p R y)
    (he : same P x (R x)) :
    same P x y :=
  fun i hi => Scale.TrVanish.of_pays fun a =>
    (h.stable_pays P hR hN hδ hx hy
      (fun j hj => (he j hj).vanish.pays (a + 3)) i hi).mono (add_sub_cancel_right ..).ge

/-- Compute with a fixed ball (independent even of sockets, e.g. use default). -/
theorem solves_fit {d' : ℝ} (s' : ℋ (J → Socket)) (hd : d ≤ d') :
    (piBall s δ d).Solves q p R ((piBall s' 0 d').henselSolve q 2 p R N) := by
  refine h.solves_coarse pi_sat _ _ pi_sat ?_ ?_
  · exact fun _ _ hu i => ball_coarsen hd (hu i)
  · exact fun _ hu a i => ball_negl
      (s := s' i) (δ := 0) (d := d') (fun b => hu b i) a

end PowerBall.Hensel

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
