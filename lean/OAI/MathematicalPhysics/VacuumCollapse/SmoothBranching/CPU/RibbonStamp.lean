module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCkMarker
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbonJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Stamp geometry from actual gates

For direction separation we don't even need the full kinematics: use
independence of the pair, since it can be included in a good coordinate
system even at write.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
noncomputable section
section
open scoped FilterAll Ultra.Grow
open Code Stab Ultra Param Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
local notation "yc" => Budget.level YY

namespace Stamping

def pvec (v : Bool) (x : V 4) := if v then x else -x

variable {M : Mat 4 4} {i j : Fin 4} {v w : Bool}

lemma eq_of_dir (hd : M.det ≠ 0)
    (h : dirErr (pvec v (M i)) (pvec w (M j)) = 0) : i = j ∧ v = w := by
  let s (b : Bool) (i : Fin 4) := (if b then ‖M i‖⁻¹ else -‖M i‖⁻¹)
  have e (b : Bool) (i : Fin 4) :
      Pi.single i (s b i) ᵥ* M = ‖pvec b (M i)‖⁻¹ • pvec b (M i) := by
    rw [single_vecMul]
    change _ • M i = _
    cases b <;> simp [s, pvec]
  rw [dirErr, ← e, ← e, norm_eq_zero, sub_eq_zero] at h
  have d := congrFun (vecMul_injective_of_isUnit
    ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd)) h) i
  rw [Pi.single_eq_same, Pi.single_apply] at d
  have p : 0 < ‖M i‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr
    ((linearIndependent_rows_of_det_ne_zero hd).ne_zero i))
  split at d
  · subst j
    refine ⟨rfl, ?_⟩
    cases v <;> cases w
    · rfl
    · exact ((neg_lt_self p).ne d).elim
    · exact ((neg_lt_self p).ne d.symm).elim
    · rfl
  · cases v
    · exact (neg_ne_zero.mpr p.ne' d).elim
    · exact (p.ne' d).elim

lemma cont (hd : M.det ≠ 0) :
    ContinuousAt (fun M : Mat 4 4 => dirErr (pvec v (M i)) (pvec w (M j))) M := by
  unfold dirErr
  suffices ∀ (v : Bool) i, ContinuousAt
    (fun M : Mat 4 4 => ‖pvec v (M i)‖⁻¹ • pvec v (M i)) M from
      ((this v i).sub (this w j)).norm
  intro v i
  have c : ContinuousAt (fun M : Mat 4 4 => pvec v (M i)) M := by
    have c : ContinuousAt (fun M : Mat 4 4 => M i) M := (continuous_apply i).continuousAt
    cases v
    · exact c.neg
    · exact c
  refine (c.norm.inv₀ (norm_ne_zero_iff.mpr ?_)).smul c
  have h := (linearIndependent_rows_of_det_ne_zero hd).ne_zero i
  cases v
  · exact neg_ne_zero.mpr h
  · exact h

lemma apart {M : Hy (Mat 4 4)} (hm : ‖M‖ ≲[yc] 1) (hd : M.det ≐[yc] 1)
    (h : dirErr (pvec v (M i)) (pvec w (M j)) ≺[yc] 1) :
    i = j ∧ v = w := by
  have := FiniteDimensional.proper_real (Mat 4 4)
  obtain ⟨A, hA⟩ := NearStd.of_bounded hm
  have ha : M.det - A.det ≺[yc] 1 :=
    (nearAt_real_iff (hA.std.map _)).mp (hA.map_const continuous_id.matrix_det).near
  have d : Ev (A.det ≠ 0) := by ugrow [ha, hd]
  have near := hA.map (.const _) (d.mono fun d =>
    cont (v := v) (w := w) (i := i) (j := j) d)
  have e := nearAt_unique near.std (.const 0) near.near ((nearAt_real_iff (.const 0)).mpr
    (by simpa only [sub_zero] using h))
  exact ev_const.mp (filter_all _ => eq_of_dir ¡d ¡e)

variable {h : Hy Hinge}

lemma row {h : Hinge} {i : Fin 4} {v : Bool} {f : V 4 → V 4}
    (hc : (h.arm (some i)).center = h.mark) (hd : DifferentiableAt ℝ f h.mark)
    (he : ∀ x, f x i = h.U x i) :
    ((h.arm (some i)).stamp.polar v).k = pvec v (jacmat f h.mark i) := by
  suffices hh : (h.arm (some i)).stamp.k = jacmat f h.mark i from by
    rw [Beam.polar_k, hh]
    rfl
  ext
  rw [jacmat_apply, ← pd_apply hd, show (fun x => f x i) = _ from funext he]
  unfold Face.stamp
  rw [hc]; rfl

lemma hinge (hs : Hinge.Ingress h)
    (ha : Hinge.Logic h ∨ ∃ r : Hy RedFuse, Hinge.Writes h r)
    (e : dirErr ((h.arm (some i)).stamp.polar v).k ((h.arm (some j)).stamp.polar w).k ≺[yc] 1) :
    i = j ∧ v = w := by
  obtain ⟨k, hik, hjk⟩ := (by decide : ∀ i j : Fin 4, ∃ k, i ≠ k ∧ j ≠ k) i j
  obtain ⟨f, jf, hd, he⟩ : ∃ f : Hy (V 4 → V 4), JetAt yc J 1 f h.mark ∧
      (jacmat f h.mark).det ≐[yc] 1 ∧ Ev (∀ a, a ≠ k → ∀ x, f x a = h.U x a) := by
    rcases ha with l|⟨r,u⟩
    · exact ⟨h.U, hs.U.center, l.det, .of_forall fun _ _ _ => rfl⟩
    refine ⟨fun x => Function.update (h.U x) k (r.V x), JetAt.pi ?_, u.replace k,
      .of_forall fun _ h _ => Function.update_of_ne h ..⟩
    intro a
    by_cases ha : a = k
    · simpa only [ha, Function.update_self] using u.V.center
    · simpa only [Function.update_of_ne ha] using hs.U.center.apply a
  have j₁ := jf.of_le (show Ev (1 ≤ J) from (Std.const (k := 0) 0).lt_giant (by decide))
  refine apart (j₁.jacmat (k := 0)).val hd (fun b => e (b.trans (.of_ev_eq ?_)))
  filter_upwards [hs.center_in, j₁.cd, he] with _ hc hcd he
  have d := hcd.differentiableAt (by simp)
  rw [row (hc i) d (he _ hik), row (hc j) d (he _ hjk)]

end Stamping

public theorem makeStampOK [Cal.Device] [Cal.DeviceOK] [Cal.Program] [Built] [BuiltOK]
    [Bench] [Stock] [StockOK] [Colors] [ColorsOK] [Annual] [Ribbons] [RibbonsOK] :
    StampOK where
  inner {_ g i} h :=
    ⟨0.130, .const _, filter_all _ =>
      ⟨by norm_num [Rcpu], ((¡(RibbonsOK.timing.rad_mark)) g (¡(h.mem)) i).le⟩⟩
  here {_ g i} h {_} e :=
    ((RibbonsOK.timing.mark_moment h.mem i).close (by ugrow [e.1])).cycle
  apart {_ g g' i i'} h h' e := RibbonsOK.timing.mark_inj h.mem h'.mem
    fun b => e.1 (b.trans (.of_abs_le (.of_forall (by
      intro; rw [abs_sub_comm, abs_norm]
      exact norm_le_pi_norm (Ribbons.mark g' i' - Ribbons.mark g i) 0))))
  inCenter h j := ((RibbonsOK.sharp h.alive).ingress h.mem).center_in.mono fun he => he j
  outCenter {_ g i} h := ((RibbonsOK.sharp h.alive).logic (show Ev (g ∈ circuit.emitters) from by
    filter_upwards [h.mem, h.shelf] with _ hm hl
    refine circuit.mem_emitters.mpr ⟨hm, fun hw => ?_⟩
    rw [Gate.shelf, ite_eq_left hw] at hl
    cases hl)).center_out
  direction {_ g i} h {_ _ _ _} e := by
    have s := RibbonsOK.sharp h.alive
    apply Stamping.hinge (s.ingress h.mem) _ e
    have hh : Ev (g ∈ circuit.emitters ∨ g ∈ circuit.writes) := by
      filter_upwards [h.mem] with _ m
      rw [circuit.mem_emitters, circuit.mem_writes]
      exact (em _).symm.imp (fun l => ⟨m,l⟩) (fun w => ⟨m,w⟩)
    exact (ev_or.mp hh).imp s.logic fun hg => ⟨_, s.writes hg⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.makeStampOK

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
