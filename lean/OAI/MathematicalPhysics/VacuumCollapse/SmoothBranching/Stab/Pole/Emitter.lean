module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Device
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Light
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Emitter

open Stabilization

/-!
# Jet bounds for emitter pulses

The twisted sum formula on bounded time intervals transfers jet
bounds, also through a finite number of derivatives and for any
size.
-/

set_option autoImplicit false

noncomputable section
open scoped Ultra.Grow
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open Ultra SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser
open scoped FastInstances Cx

variable {d : ℕ} {P : ℝ} {a : Hy (Emitter d)}

public lemma jet {z : Hy ℂ} {c : Hy (Cx (V d))} {w : Hy ℂ} {x : Hy (V 4)}
    {b : Budget} {A : Hy ℝ} {k : ℕ}
    (hP : 0 < P) (width : a.width ≲ 1) (short : Ev a.Short)
    (h : ∀ i (y : Hy (V 4)), JetAt b k A (a.emit i).uncurry y)
    (hz : ‖z‖ ≐ 1) (hc : ‖c‖ ≲[b] 1) (hw : ‖w‖ ≲ 1) (hx : x 0 ≲ 1) :
    JetAt b k A (a.send P z c w).uncurry x := by
  obtain ⟨r, hx⟩ := bound_one_iff.mp hx
  obtain ⟨W, hw'⟩ := bound_one_iff.mp width
  obtain ⟨s, hs⟩ := window hP (r+1) W
  refine JetAt.congr (f := fun x => ∑ n ∈ s, ∑ i, c (w * z^n) i •
    (a.emit i).uncurry (-tx (n*P) 0 + x)) ?_ ?_
  · refine JetAt.sum fun n _ => JetAt.sum fun i _ => ?_
    have hn : ‖z‖^n ≲ 1 := by
      cases n with
      | ofNat l => simpa using hz.1.pow l
      | negSucc l =>
        simp only [zpow_negSucc]
        have j : 1 ≲ ‖z‖^(l+1) := by simpa using hz.2.pow (l+1)
        ugrow [j]
    have u : ‖c‖ * ‖w * z^n‖ ≲[b] 1 := by
      simpa only [norm_mul, norm_zpow, one_mul] using hc.mul (b.of_bound (hw.mul hn))
    have v : c (w * z^n) i ≲[b] 1 :=
      (.trans (.of_abs_le (.of_forall ((norm_le_pi_norm _ i).trans
        ((c.norm_probe_le _).trans (le_abs_self _))))) u)
    simpa using ((h _ _).comp_add_left _).const_smul v
  · filter_upwards [hx, hw', short] with _ hx hw ha
    exact ha.germ hP (hx.trans_lt (lt_add_of_pos_right _ zero_lt_one))
      (fun t ht n hn => hs t ht n (hn.trans ((le_abs_self _).trans hw))) ..

public lemma charged {σ : Scale} (hP : 0 < P) (width : a.width ≲ 1) (good : Ev a.Good)
    (h : ∀ i (y : Hy (V 4)), AllJetAt σ.sub 1 (a.emit i).uncurry y) :
    Charged σ P a where
  good := good
  width := width
  jet := h
  twist := .of_forall fun _ hz => send_twist _ hP hz
  profile := good.mono fun g => g.send_profile hP
  send_jet hz _ hc _ _ hw hx k := jet hP width (good.mono Good.short)
    (fun i y => h i y k) hz hc hw hx

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Emitter
