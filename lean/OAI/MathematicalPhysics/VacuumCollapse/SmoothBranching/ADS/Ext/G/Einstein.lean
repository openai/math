module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.WaveWBaseActionMap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Variations of the compact Einstein operator

The complexified variations `var1`, `var2`, `var3` coincide with
`WAction`'s concrete formulas. Bridge via the one-parameter
differentiation rules (in the zoom instance of the local calculus),
then the multilinearity and base-change identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Einstein

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc WAction Cal Filter
open scoped Matrix

variable [Zoom] [ZoomTheory]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → K}

section

variable {E : Type} [Field E] [Algebra K E] [Prices E] [Arcs E] [Laws K E]
  {g h k l : Tensor ι K E} {z : (ι → K) → K}

theorem joint_line (hg : HolAt g x) (hh : HolAt h x) (s : K) :
    niceJointM (fun t : K => g + t • h) s x :=
  fun i j => (niceM_zoom.mpr hg i j).toJoint.add
    (niceAt.id.toJoint.smul (niceM_zoom.mpr hh i j).toJoint)

omit [ZoomTheory] [Prices E] [Arcs E] [Laws K E] in
private theorem det_line (hd : (g x).det ≠ 0) :
    ((g + (0 : K) • h) x).det ≠ 0 := by
  rwa [zero_smul, add_zero]

omit [Fintype ι] [DecidableEq ι] in
private theorem vel_line :
    WAction.vel (fun t : K => g + t • h) 0 = h := by
  funext y
  change dotM (fun t : K => g y + t • h y) 0 = h y
  have ha := niceAtM.const (t := (0 : K)) (g y)
  have hb := niceAtM.const (t := (0 : K)) (h y)
  rw [dotM_add ha (hb.smul_base .id), dotM_smul_base .id hb, dotM_const, dot_id, dotM_const]
  simp

theorem eventually_line (hg : HolAt g x) (hd : (g x).det ≠ 0) (hh : HolAt h x) :
    ∀ᶠ t in nhdsZ (0 : K), HolAt (g + t • h) x ∧ ((g + t • h) x).det ≠ 0 := by
  rw [← hoodAt_zoom]
  exact ((joint_line hg hh 0).time.det.eventually_ne (det_line hd)).mono
    fun t ht => ⟨niceM_zoom.mp (joint_line hg hh t).space, ht⟩

structure Change (x : ι → K) (f : K → Tensor ι K E) (w : Tensor ι K E) : Prop where
  joint : niceJointM f 0 x
  step : WAction.vel f 0 x = w x

variable [Algebra ℚ E]
variable (hg : HolAt g x) (hd : (g x).det ≠ 0) (hh : HolAt h x)
    (hk : HolAt k x) (hl : HolAt l x) (hz : HolAt z x)
include hg hd hh hz

theorem change_B :
    Change x (fun t => B z (g + t • h)) (dB z g h) := by
  have ha := joint_line hg hh 0
  refine ⟨niceJoint_T .ein (nice_zoom.mpr hz) (.const 0) ha (det_line hd), ?_⟩
  rw [WAction.vel, dotM_B z ha (det_line hd), vel_line, zero_smul, add_zero]

include hk

theorem change_dB :
    Change x (fun t => dB z (g + t • h) k) (d2B z g h k) := by
  have ha := joint_line hg hh 0
  have hb := (niceM_zoom.mpr hk).toJoint (t := 0)
  refine ⟨niceJoint_dT .ein (nice_zoom.mpr hz) (.const 0) ha (det_line hd) hb, ?_⟩
  rw [WAction.vel, dotM_dB z ha (det_line hd) hb, vel_line, vel_const, zero_smul, add_zero]
  rw [(dB_slot z g x).zero, add_zero]

include hl

theorem change_d2B :
    Change x (fun t => d2B z (g + t • h) k l) (d3B z g h k l) := by
  have ha := joint_line hg hh 0
  have hb := (niceM_zoom.mpr hk).toJoint (t := 0)
  have hc := (niceM_zoom.mpr hl).toJoint (t := 0)
  refine ⟨niceJoint_d2T .ein (nice_zoom.mpr hz) (.const 0) ha (det_line hd) hb hc, ?_⟩
  rw [WAction.vel, dotM_d2B z ha (det_line hd) hb hc, vel_line, vel_const, vel_const, zero_smul, add_zero,
    (d2B_slot1 z g x l).zero, (d2B_slot2 z g x k).zero, add_zero, add_zero]

end

/-! ## Real variations -/

section

variable {g h k l : Tensor ι K K} {z : (ι → K) → K}

private theorem on_line {f : Tensor ι K K → Matrix ι ι K}
    {p : K → Tensor ι K K} {w : Tensor ι K K}
    (c : Change x p w) (e : ∀ᶠ t in nhdsZ (0 : K), f (g + t • h) = p t x) :
    difZ f g h = w x := by
  rw [← difZ_line, ← c.step, WAction.vel, dotM_zoom c.joint.time]
  exact difZ_congr e _

theorem difZ_eq_dB (hg : HolAt g x) (hd : (g x).det ≠ 0) (hh : HolAt h x) (hz : HolAt z x) :
    difZ (fun g => B z g x) g h = dB z g h x := by
  exact on_line (change_B hg hd hh hz) (.of_forall fun _ => rfl)

theorem difZ2_eq_d2B (hg : HolAt g x) (hd : (g x).det ≠ 0)
    (hh : HolAt h x) (hk : HolAt k x) (hz : HolAt z x) :
    difZ (fun a => difZ (fun g => B z g x) a k) g h = d2B z g h k x := by
  exact on_line (change_dB hg hd hh hk hz)
    ((eventually_line hg hd hh).mono fun _ e => difZ_eq_dB e.1 e.2 hk hz)

theorem difZ3_eq_d3B (hg : HolAt g x) (hd : (g x).det ≠ 0)
    (hh : HolAt h x) (hk : HolAt k x) (hl : HolAt l x) (hz : HolAt z x) :
    difZ (fun b => difZ (fun a => difZ (fun g => B z g x) a l) b k) g h = d3B z g h k l x := by
  exact on_line (change_d2B hg hd hh hk hl hz)
    ((eventually_line hg hd hh).mono fun _ e => difZ2_eq_d2B e.1 e.2 hk hl hz)

end

/-! ## Complexification by slots -/

open Tint (wash re im)

variable {g : Tensor ι K K} {h k l : Tensor ι K KC}

section

omit [ZoomTheory] [DecidableEq ι]

theorem hol_re (hh : HolAt h x) : HolAt (re h) x :=
  hh.linear ((LinearMap.fst ..).comp (Tint.axes K (Matrix ι ι KC)).toLinearMap)

theorem hol_im (hh : HolAt h x) : HolAt (im h) x :=
  hh.linear ((LinearMap.snd ..).comp (Tint.axes K (Matrix ι ι KC)).toLinearMap)

theorem hol_wash (hg : HolAt g x) : HolAt (wash g) x :=
  hg.linear ((Tint.axes K (Matrix ι ι KC)).symm.toLinearMap.comp (LinearMap.inl ..))

end

section

variable {W R : Type} [AddCommGroup W] [Module KC W]

theorem slot_expand {p : Tensor ι K KC → W} (hp : Slot x p) (hh : HolAt h x) :
    p h = p (wash (re h)) + KC.I • p (wash (im h)) := by
  have hr := niceM_zoom.mpr (hol_wash (hol_re hh))
  have hi := niceM_zoom.mpr (hol_wash (hol_im hh))
  have hi' : niceM (KC.I • wash (im h)) x := hi.smul (nice_const _)
  have e : wash (re h) + KC.I • wash (im h) = h := by
    apply Tint.ext <;> simp [Tint.re_cmul, Tint.im_cmul]
  rw [← hp.smul _ hi, ← hp.add hr hi', e]

variable [AddCommGroup R] [Module K R] [Tint W R] [Hue R W]
  [Tint.Plus W R] [Tint.Turns W R]

theorem tint_slot {f : Tensor ι K K → R}
    {p : Tensor ι K KC → W} (hp : Slot x p) (hh : HolAt h x)
    (e : ∀ a, HolAt a x → wash (f a) = p (wash a)) :
    tint f h = p h := by
  rw [slot_expand hp hh, ← e _ (hol_re hh), ← e _ (hol_im hh)]
  apply Tint.ext <;> simp [tint, Tint.re_cmul, Tint.im_cmul]

theorem tint2_slot {f : Tensor ι K K → Tensor ι K K → R}
    {p : Tensor ι K KC → Tensor ι K KC → W}
    (hp : ∀ b, Slot x (fun a => p a b)) (hq : ∀ a, Slot x (p a))
    (hh : HolAt h x) (hk : HolAt k x)
    (e : ∀ a b, HolAt a x → HolAt b x → wash (f a b) = p (wash a) (wash b)) :
    tint2 f h k = p h k := by
  have e' a (ha : HolAt a x) : tint (f a) k = p (wash a) k :=
    tint_slot (hq _) hk (fun b => e _ b ha)
  rw [slot_expand (hp k) hh, ← e' _ (hol_re hh), ← e' _ (hol_im hh)]
  apply Tint.ext <;> simp [tint2, tint, Tint.re_cmul, Tint.im_cmul] <;> abel

theorem tint3_slot {f : Tensor ι K K → Tensor ι K K → Tensor ι K K → R}
    {p : Tensor ι K KC → Tensor ι K KC → Tensor ι K KC → W}
    (hp : ∀ b c, Slot x (fun a => p a b c)) (hq : ∀ a c, Slot x (fun b => p a b c))
    (hr : ∀ a b, Slot x (p a b))
    (hh : HolAt h x) (hk : HolAt k x) (hl : HolAt l x)
    (e : ∀ a b c, HolAt a x → HolAt b x → HolAt c x →
      wash (f a b c) = p (wash a) (wash b) (wash c)) :
    tint3 f h k l = p h k l := by
  have e' a (ha : HolAt a x) : tint2 (f a) k l = p (wash a) k l :=
    tint2_slot (hq _) (hr _) hk hl (fun b c => e _ b c ha)
  rw [slot_expand (hp k l) hh, ← e' _ (hol_re hh), ← e' _ (hol_im hh)]
  apply Tint.ext <;> simp [tint3, tint2, Tint.re_cmul, Tint.im_cmul] <;> abel

end

section

omit [ZoomTheory] [DecidableEq ι] [Fintype ι]

theorem wash_scalar (t : K) : wash t = KC.ofK t := by
  change KC.mk t 0 = _
  ext <;> simp

theorem wash_mat (a : Matrix ι ι K) :
    wash a = a.map (algebraMap K KC) :=
  Matrix.ext fun _ _ => wash_scalar _

theorem wash_tensor (g : Tensor ι K K) :
    wash g = fun x => (g x).map (algebraMap K KC) :=
  funext fun _ => wash_mat _

theorem wash_phys (z : (ι → K) → K) (g : Tensor ι K K) :
    wash (phys z g) = phys z (wash g) := by
  rw [wash_tensor, wash_tensor]
  funext x
  ext i j : 1
  exact (map_mul (algebraMap K KC) ((z x ^ 2)⁻¹) (g x i j)).trans (Algebra.smul_def _ _).symm

end

/-! ## Variation formulas -/

variable {z : (ι → K) → K}

theorem wash_B (hg : HolAt g x) (hz : HolAt z x) :
    wash (B z g x) = B z (wash g) x := by
  simp only [wash_mat, wash_tensor]
  simpa only [Pi.zero_apply, map_zero] using!
    ((EE.Spot.scalarMap_algebraMap K KC).T_map .ein 0 (nice_zoom.mpr hz) (niceM_zoom.mpr hg)).symm

theorem wash_dB {a : Tensor ι K K}
    (hg : HolAt g x) (ha : HolAt a x) (hz : HolAt z x) :
    wash (dB z g a x) = dB z (wash g) (wash a) x := by
  simp only [wash_mat, wash_tensor]
  simpa only [Pi.zero_apply, map_zero] using!
    ((EE.Spot.scalarMap_algebraMap K KC).dT_map .ein 0 (nice_zoom.mpr hz) (niceM_zoom.mpr hg)
      (niceM_zoom.mpr ha)).symm

theorem wash_d2B {a b : Tensor ι K K}
    (hg : HolAt g x) (ha : HolAt a x) (hb : HolAt b x) (hz : HolAt z x) :
    wash (d2B z g a b x) = d2B z (wash g) (wash a) (wash b) x := by
  simp only [wash_mat, wash_tensor]
  simpa only [Pi.zero_apply, map_zero] using!
    ((EE.Spot.scalarMap_algebraMap K KC).d2T_map .ein 0 (nice_zoom.mpr hz) (niceM_zoom.mpr hg)
      (niceM_zoom.mpr ha) (niceM_zoom.mpr hb)).symm

theorem wash_d3B {a b c : Tensor ι K K}
    (hg : HolAt g x)
    (ha : HolAt a x) (hb : HolAt b x) (hc : HolAt c x) (hz : HolAt z x) :
    wash (d3B z g a b c x) = d3B z (wash g) (wash a) (wash b) (wash c) x := by
  simp only [wash_mat, wash_tensor]
  simpa only [Pi.zero_apply, map_zero] using!
    ((EE.Spot.scalarMap_algebraMap K KC).d3T_map .ein 0 (nice_zoom.mpr hz) (niceM_zoom.mpr hg)
      (niceM_zoom.mpr ha) (niceM_zoom.mpr hb) (niceM_zoom.mpr hc)).symm

theorem var1_eq_dB (hg : HolAt g x) (hd : (g x).det ≠ 0)
    (hh : HolAt h x) (hz : HolAt z x) :
    var1 (fun g => B z g x) g h = dB z (wash g) h x := by
  unfold var1
  apply tint_slot (dB_slot z (wash g) x) hh
  intro a ha
  rw [difZ_eq_dB hg hd ha hz]
  exact wash_dB hg ha hz

theorem var2_eq_d2B (hg : HolAt g x) (hd : (g x).det ≠ 0)
    (hh : HolAt h x) (hk : HolAt k x) (hz : HolAt z x) :
    var2 (fun g => B z g x) g h k = d2B z (wash g) h k x := by
  unfold var2
  apply tint2_slot (p := fun a b => d2B z (wash g) a b x)
    (d2B_slot1 z _ x) (d2B_slot2 z _ x) hh hk
  intro a b ha hb
  rw [difZ2_eq_d2B hg hd ha hb hz]
  exact wash_d2B hg ha hb hz

theorem var3_eq_d3B (hg : HolAt g x) (hd : (g x).det ≠ 0)
    (hh : HolAt h x) (hk : HolAt k x) (hl : HolAt l x) (hz : HolAt z x) :
    var3 (fun g => B z g x) g h k l = d3B z (wash g) h k l x := by
  unfold var3
  apply tint3_slot (p := fun a b c => d3B z (wash g) a b c x)
    (d3B_slot1 z _ x) (d3B_slot2 z _ x) (d3B_slot3 z _ x) hh hk hl
  intro a b c ha hb hc
  rw [difZ3_eq_d3B hg hd ha hb hc hz]
  exact wash_d3B hg ha hb hc hz

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Einstein
