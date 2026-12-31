module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Light
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorDilation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Port echoes

Equivariance in both pictures, including the tests along a ray.
-/

set_option autoImplicit false
public section
noncomputable section

open SmoothBranching

open SmoothBranching.Geometry SmoothBranching.Geometry.Sheet Branching.Cyl SmoothBranching.Cyl SmoothBranching.Bichar Set Function

variable {φ : Farm} {r : ℝ} {s : Shell} {z x y : V 4} {p : V 3}

private lemma event_shift (a : ℝ) : ofI (z + tx a 0) = Real.exp (-a) • ofI z := by
  simpa using place_shift .i z a

private lemma ray_iff {g : Met} {U : Set (V 4)} :
    RayOn g U z p x ↔ Through g U (z 0) (sp z, p) (x 0) ∧
      (ray g (z 0) (sp z, p) (x 0)).1 = sp x :=
  ⟨fun h => ⟨h.through, h.pos⟩, fun h => ⟨h.1, h.2⟩⟩

private lemma ray_dilated {g : Fabric} {a : ℝ} (ha : 0 < a) (he : dilate a g = g) :
    RayOn (met g) (Sector.stage r) (a • z) p (a • x) ↔ RayOn (met g) (Sector.stage r) z p x := by
  have e : (sp (a • z), p) = blow a (sp z, p) := by rw [sp_smul]; rfl
  have ht := Sector.through_stage_dilate (cap := r) (g := g) ha
    (q := z 0) (e := (sp z, p)) (t := x 0)
  rw [he] at ht
  have hr := ray_dilate ha (met g) (z 0) (sp z, p) (x 0)
  rw [← met_dilate, he] at hr
  rw [ray_iff, ray_iff, e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← ht,
    hr, blow_fst, sp_smul, smul_right_inj ha.ne']

private lemma ray_shifted {g : Met} {a : ℝ} (he : Bichar.shift a g = g) :
    RayOn g (shell 0 Sector.R) (z + tx a 0) p (y + tx a 0) ↔
      RayOn g (shell 0 Sector.R) z p y := by
  rw [ray_iff, ray_iff, Pi.add_apply, Pi.add_apply, tx_zero, sp_add, sp_add, sp_tx, add_zero,
    add_zero, ← through_shift (U := shell 0 Sector.R) a (by simp [shell, sp_add]),
    ← ray_shift, he]

lemma time_period {P : ℝ} {α : Type*} {f : V 4 → α}
    (h : Function.Periodic f (tx P 0)) (k : ℤ) :
    Function.Periodic f (tx (k * P) 0) := by
  have he : tx (k * P) (0 : V 3) = (k : ℝ) • tx P 0 := by rw [← tx_smul, smul_zero]
  rw [he, Int.cast_smul_eq_zsmul]
  exact h.zsmul k

namespace Header

variable [SiteCore] (hs : Header φ r s) (k : ℤ)
include hs

lemma echo_i : Bichar.shift (k*s.P) s.i = s.i :=
  funext (time_period (hs.echo.back .i) k)

lemma echo_fi : Bichar.shift (k*s.P) s.fi = s.fi :=
  funext (time_period (hs.echo_f.back .i) k)

lemma echo_dirty : y + tx (k*s.P) 0 ∈ s.dirty ↔ y ∈ s.dirty :=
  iff_of_eq (time_period hs.periodic_dirty k y)

lemma echo_reach_i :
    ReachI s (z + tx (k*s.P) 0) p (y + tx (k*s.P) 0) ↔ ReachI s z p y :=
  ray_shifted (hs.echo_i k)

lemma echo_reach_x :
    ReachX r s (z + tx (k*s.P) 0) p (Real.exp (-(k*s.P)) • x) ↔ ReachX r s z p x := by
  rw [ReachX, event_shift]
  exact ray_dilated (Real.exp_pos _) (by
    simpa [Cyl.shift_mul, Shell.P] using hs.echo.dilate_shift (-k))

lemma echo_clear_i : ClearI s (z + tx (k*s.P) 0) p ↔ ClearI s z p := by
  refine forall_congr' fun m => ?_
  rw [(add_right_surjective (tx (k*s.P) 0)).forall]
  refine forall_congr' fun y => ?_
  rw [add_right_comm y _ (tx (m*s.P) 0), hs.echo_reach_i, hs.echo_reach_i]

lemma echo_clear_x : ClearX r s (z + tx (k*s.P) 0) p ↔ ClearX r s z p := by
  have he : Surjective (fun x : V 4 => Real.exp (-(k*s.P)) • x) :=
    fun y => ⟨_, smul_inv_smul₀ (Real.exp_pos _).ne' _⟩
  refine forall_congr' fun m => ?_
  rw [he.forall]
  refine forall_congr' fun x => ?_
  rw [smul_comm _ _ x, hs.echo_reach_x, hs.echo_reach_x]

omit [SiteCore] hs in
private lemma sight_iff : Sight φ s z p ↔
    rad (sp z) ≤ φ.rho ∧ p ≠ 0 ∧ 0 < φ.ok (sp z) (-dir p) ∧
      ∀ y, FakeI s z p y → y ∉ s.dirty :=
  ⟨fun h => ⟨h.tube, h.ne, h.score, fun _ => h.clean_fake⟩,
    fun ⟨ht, hn, hp, h⟩ => ⟨ht, hn, hp,
      fun _ _ _ hi => h _ (RayOn.dir_iff.mp (.of_incidence hi))⟩⟩

lemma echo_sight : Sight φ s (z + tx (k*s.P) 0) p ↔ Sight φ s z p := by
  rw [sight_iff, sight_iff, sp_add, sp_tx, add_zero,
    (add_right_surjective (tx (k*s.P) 0)).forall]
  simp_rw [FakeI, ray_shifted (hs.echo_fi k), hs.echo_dirty]

lemma echo_port : Port φ s (z + tx (k*s.P) 0) ↔ Port φ s z := by
  simp only [Port, sp_add, sp_tx, add_zero, hs.echo_sight]

variable [HeaderFace]

lemma echo_sheet : s.sheet.shift (k*s.P) = s.sheet := by
  simpa only [zsmul_eq_mul] using shift_zsmul hs.setting.periodic.sheet k

lemma echo_gap : s.sheet.gap (y + tx (k*s.P) 0) = s.sheet.gap y := by
  simpa only [hs.echo_sheet] using (congrFun (s.sheet.shift_gap (k*s.P)) y).symm

variable [BasinAPI]

lemma echo_in : Incoming s (z + tx (k*s.P) 0) p ↔ Incoming s z p := by
  rw [Incoming, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero,
    hs.periodic_src.int_mul, hs.periodic_sink.int_mul, ← label_shift,
    hs.echo_fi, hs.echo_sheet]
  rfl

lemma echo_out : Outgoing s (z + tx (k*s.P) 0) p ↔ Outgoing s z p := by
  rw [Outgoing, Outgoing, (add_right_surjective (tx (k*s.P) 0)).forall]
  refine forall_congr' fun y => ?_
  rw [← incidence_shift, hs.echo_fi, hs.echo_gap, sp_add, sp_tx, add_zero, Pi.add_apply,
    tx_zero, hs.periodic_src.int_mul, hs.periodic_sink.int_mul]

lemma echo_beam : Beam φ s (z + tx (k*s.P) 0) p ↔ Beam φ s z p :=
  ⟨fun h => ⟨(hs.echo_sight k).mp h.sight, (hs.echo_in k).mp h.incoming,
    (hs.echo_out k).mp h.outgoing⟩,
   fun h => ⟨(hs.echo_sight k).mpr h.sight, (hs.echo_in k).mpr h.incoming,
    (hs.echo_out k).mpr h.outgoing⟩⟩

end Header

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
