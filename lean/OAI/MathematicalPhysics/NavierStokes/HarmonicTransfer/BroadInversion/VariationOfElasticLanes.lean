module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.PressureEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayoutElasticDrive
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.PadTier
import OAI.Analysis.AsymptoticField.RadialBesov.RadialGain
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingularBasic


open OAI.Analysis.AsymptoticField.NearlyInternalMeasure OAI.Analysis.AsymptoticField.RadialBesov
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.BroadInversion.Pressure

open Analysis.AsymptoticField Packet Set ElasticDrive ElasticDrive.Pad Filter
open Ride (Short)
open scoped Topology FastPack

variable [Scale]

/-- Background properties in the slow regime. -/
structure Rest (r : Run) (y : Qpkt) : Prop where
  pace (k : ℕ) : Pace k r
  height (k : ℕ) : Tier k y 1
  unit : IsUnit (2 * y)
  recip (k : ℕ) : Tier k (Ring.inverse (2 * y)) 1
  axial : Tier 0 (dz y) (‖sig‖ * tierSize)
  speed (k : ℕ) : Tier k (r.along y) (‖sig‖ * tierSize)
  short_v : Short r.v
  short_z : Short (dz y)
  short_speed : Short (r.along y)

/-- Nominal and tangent of curves solving the pad equations. -/
structure Kick where
  y : Qpkt
  r : Run
  dy : Qpkt
  dr : Run
  sy : 𝓡 → Qpkt
  sr : 𝓡 → Run
  rest : Rest r y
  ry : Rear dy
  ru : Rear dr.u
  rv : Rear dr.v
  rm : Rear dr.m
  hy : Var sy y dy
  hr : Var sr r dr
  motion : ∀ᶠ t in 𝓝 0, (sr t).Motion (sy t)

variable {f g : Qpkt}

theorem farOpen : IsOpen {z : 𝓡 | ‖emissionTimescale‖ < ‖z‖} :=
  isOpen_lt continuous_const continuous_norm

theorem short_z (hf : Short f) : Short (dz f) :=
  (hf.dz (farOpen.preimage Frame.z.continuous)).trans (.of_eq (map_zero _))

theorem short_along (hf : Short f) (r : Run) : Short (r.along f) :=
  let h : r.Match _ r := ⟨.refl _ _, .refl _ _, .refl _ _⟩
  (h.along farOpen hf).trans (.of_eq (by simp [Run.along]))

namespace Rest

variable {r : Run} {y : Qpkt} (h : Rest r y)
include h

theorem acc (k) : Tier k (r.along (r.along y)) (‖sig‖ * (‖sig‖ * tierSize)) :=
  (h.pace k).spend (h.speed _)

theorem rr : Tier 0 (r.rr y) (‖sig‖ * (‖sig‖ * tierSize)) :=
  (h.pace 0).rr (h.speed _) (h.acc _) (h.recip _) (by tfast)

theorem short_rr : Short (r.rr y) := by
  have s := h.short_speed
  have b := (((short_along s r).mul_right (Ring.inverse (2 * y))).sub
    ((s.mul_right (Ring.inverse (2 * y))).pow 2)).sub (h.short_v.pow 2)
  exact b.trans (.of_eq (by simp))

end Rest

theorem kill (hf : Tier 0 f 0) (hg : Rear g) : f * g = 0 := by
  refine Pack.ext fun i => ?_
  ext x hx
  change _ = 0
  exact norm_le_zero_iff.mp ((hg.nominal_le hf i hx).trans (zero_mul _).le)

abbrev time : Qpkt →L[𝓒] Qpkt := P⁻¹ • dt

namespace Kick

variable (p : Kick)

/-- Material derivative, linearized and dropping two quiet terms. -/
def sweep (f df : Qpkt) := time df + (dz f * p.dr.u + p.r.u * dz df)

abbrev speed := p.r.along p.y
abbrev acc := p.r.along p.speed
abbrev recip := Ring.inverse (2 * p.y)

def dSpeed := p.sweep p.y p.dy
def dAcc := p.sweep p.speed p.dSpeed
def dRecip := -(p.recip * (p.recip * (2 * p.dy)))

def dRR :=
  (p.recip * p.dAcc + p.acc * p.dRecip) -
    2 * (p.speed * p.recip) * (p.recip * p.dSpeed + p.speed * p.dRecip)

def dLoad := p.r.rr p.y * p.dr.m + p.r.m * p.dRR

theorem mul {a b : 𝓡 → Qpkt} {df dg}
    (h : Var a f df) (k : Var b g dg) :
    Var (fun t => a t * b t) (f * g) (g * df + f * dg) :=
  (h.mul k).cong (by rw [mul_comm df])

theorem rear_speed : Rear p.dSpeed :=
  (p.ry.dt.smul _).add ((p.ru.times p.rest.axial.macro.widen).add
    (p.ry.dz.times (p.rest.pace 0).u.macro.widen))

theorem var_u : Var (fun t => (p.sr t).u) p.r.u p.dr.u := p.hr.fst
theorem var_v : Var (fun t => (p.sr t).v) p.r.v p.dr.v := p.hr.snd.fst
theorem var_m : Var (fun t => (p.sr t).m) p.r.m p.dr.m := p.hr.snd.snd

theorem var_sweep {a : 𝓡 → Qpkt} {df} (h : Var a f df)
    (hf : Macro .narrow f) (hd : Rear df) :
    Var (fun t => (p.sr t).along (a t)) (p.r.along f) (p.sweep f df) := by
  refine (((h.cmap time).add (mul p.var_u (h.cmap dz))).add
    (mul p.var_v (h.cmap da))).cong ?_
  rw [kill (da_free hf) p.rv, kill (p.rest.pace 0).v hd.da, add_zero, add_zero]
  rfl

theorem var_rr : Var (fun t => (p.sr t).rr (p.sy t)) (p.r.rr p.y) p.dRR := by
  have i : Var _ p.recip p.dRecip := (p.hy.const_mul 2).inv p.rest.unit
  have s : Var _ p.speed p.dSpeed := p.var_sweep p.hy (p.rest.height 0).macro p.ry
  have a : Var _ p.acc p.dAcc := p.var_sweep s (p.rest.speed 0).macro p.rear_speed
  refine (((mul a i).sub (mul s i).sq).sub p.var_v.sq).cong ?_
  rw [mul_assoc 2 p.r.v, kill (p.rest.pace 0).v p.rv, mul_zero, sub_zero]
  rfl

theorem var_load : Var (fun t => (p.sr t).m * (p.sr t).rr (p.sy t))
    (p.r.m * p.r.rr p.y) p.dLoad :=
  mul p.var_m p.var_rr

theorem axial : dz (p.r.u * p.dr.u) =
    -(dz p.y * p.dRR + p.r.rr p.y * dz p.dy) - time p.dr.u := by
  rw [eq_sub_iff_add_eq, add_comm, dz, pd_mul]
  exact (p.var_sweep p.var_u (p.rest.pace 0).u.macro p.ru).eq
    (mul p.var_rr (p.hy.cmap dz)).neg (p.motion.mono fun _ h => h.axial)

theorem two : Tier 0 (2 * p.y) 1 := by
  rw [two_mul]
  exact (p.rest.height 0).add_same (p.rest.height 0)

theorem angular (hr : Rear p.dRR) : p.r.u * dz (2 * p.y * p.dr.v) =
    -(p.r.rr p.y * da p.dy) - time (2 * p.y * p.dr.v) := by
  have hv := (p.rest.pace 0).v
  have q := (p.two.mul hv).mono (mul_zero _).le
  have a := (mul (p.hy.const_mul 2) p.var_v).cong
    (by rw [kill hv (show Rear (2 * p.dy) by rw [two_mul]; exact p.ry.add p.ry), zero_add])
  have e := (p.var_sweep a q.macro (p.rv.times p.two.macro.widen)).eq
    (mul p.var_rr (p.hy.cmap da)).neg (p.motion.mono fun _ h => h.angular)
  rw [sweep, kill q.dz p.ru, kill (da_free (p.rest.height 0).macro) hr, zero_add, zero_add] at e
  rw [eq_sub_iff_add_eq, add_comm]
  exact e

theorem continuity : dz (p.r.u * p.dr.m) =
    -(dz (p.r.m * p.dr.u) + da (p.r.m * p.dr.v) + time p.dr.m) := by
  have e := (((p.var_m.cmap time).add ((mul p.var_m p.var_u).cmap dz)).add
    ((mul p.var_m p.var_v).cmap da)).vanishes (p.motion.mono fun _ h => h.cont)
  rw [kill (p.rest.pace 0).v p.rm, zero_add, map_add] at e
  rw [eq_neg_iff_add_eq_zero, ← add_assoc, ← add_assoc, add_comm _ (time _),
    ← add_assoc]
  exact e

end Kick

/-! ## Pointwise cost near the origin -/

def nearRegion : Set BasePt := {x ∈ slab.dom | ‖x.2‖ ≤ ‖emissionTimescale‖}

theorem nearThick : JetThick nearRegion baseCap := by
  intro x hx v hv s hs
  have h : ‖s • v‖ ≤ 1 := by
    rw [norm_smul]
    exact ProductBound.le_one hs.le (norm_nonneg _) hv
  refine ⟨⟨Time.shift hx.1.1 ?_, trivial⟩, ?_⟩
  · rw [Prod.fst_add, add_sub_cancel_left]
    exact ((norm_fst_le _).trans h).trans (by tfast)
  · exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le hx.2 (((norm_snd_le _).trans h).trans (by tfast)))

namespace View

variable (v : View qSlab) {a b C M : ℝ}

structure Near (M : ℝ) (f : Qpkt) (a : ℝ) : Prop where
  rear : Rear f
  nonneg : 0 ≤ M
  bound : ∀ x ∈ nearRegion, ‖v.read f x‖ ≤ a * M

namespace Near

variable {v}

theorem mono (h : v.Near M f a) (hab : a ≤ b) : v.Near M f b :=
  ⟨h.rear, h.nonneg, fun _ hx => (h.bound _ hx).trans (by gcongr; exact h.nonneg)⟩

theorem add (h : v.Near M f a) (k : v.Near M g a) : v.Near M (f + g) a :=
  ⟨h.rear.add k.rear, h.nonneg, fun _ hx =>
    (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h.bound _ hx) (k.bound _ hx))⟩

theorem neg (h : v.Near M f a) : v.Near M (-f) a :=
  ⟨h.rear.neg, h.nonneg, fun _ hx => (norm_neg _).le.trans (h.bound _ hx)⟩

theorem sub (h : v.Near M f a) (k : v.Near M g a) : v.Near M (f - g) a :=
  sub_eq_add_neg f g ▸ h.add k.neg

theorem step (h : v.Near M f a) (i : Axis) : v.Near M (step i f) a := by
  refine ⟨h.rear.pd _, h.nonneg, fun x hx => ?_⟩
  have s := v.sheet h.rear
  obtain ⟨_, j⟩ := s.jet
  have k := s.reg.interp slab.isOpen (fun _ h => h.1) nearThick.step
    (fun _ h => j _ h.1) h.bound x hx
  rw [read, v.diff f i hx.1]
  exact (k.cd (axis_unit i)).bound [] (by simp)

theorem da (h : v.Near M f a) : v.Near M (da f) a := by
  refine ⟨h.rear.da, h.nonneg, fun x hx => ?_⟩
  rw [read, Packet.da_apply]
  exact (norm_smul _ _).le.trans ((mul_le_of_le_one_left
    (norm_nonneg _) (Label.norm_im_le _)).trans (h.bound x hx))

theorem time (h : v.Near M f a) : v.Near M (time f) (‖P⁻¹‖ * a) := by
  refine ⟨h.rear.dt.smul _, h.nonneg, fun x hx => ?_⟩
  rw [mul_assoc]
  exact (norm_smul _ _).le.trans
    (mul_le_mul_of_nonneg_left ((h.step .t).bound x hx) (norm_nonneg _))

theorem times (h : v.Near M f a) (hg : Tier 0 g b) : v.Near M (g * f) (b * a) := by
  refine ⟨h.rear.times hg.macro.widen, h.nonneg, fun x hx => ?_⟩
  rw [mul_assoc]
  exact (h.rear.nominal_le hg _ (v.mem hx.1)).trans
    (mul_le_mul_of_nonneg_left (h.bound x hx) hg.nonneg)

theorem cancel (h : v.Near M (g * f) a) (h' : ∃ c, c * g = 1 ∧ Tier 0 c 1) :
    v.Near M f a := by
  obtain ⟨_, e, hc⟩ := h'
  have := h.times hc
  rwa [← mul_assoc, e, one_mul, one_mul] at this

/-- A cheap coefficient supported near converts this local price to global. -/
theorem short (h : v.Near M f a) (hg : Tier 0 g b) (s : Short g)
    (price : ‖emissionTimescale‖ * (b * a) ≤ 1) : v.Paid (g * f) M := by
  have k := h.times hg
  refine (Paid.coarse (M := b * a * M) k.rear ?_).mono
    (by rw [← mul_assoc]; exact mul_le_of_le_one_left h.nonneg price)
  intro x hx
  rcases le_or_gt ‖x.2‖ ‖emissionTimescale‖ with hz | hz
  · exact k.bound x ⟨hx, hz⟩
  rw [← v.coord] at hz
  rw [read, h.rear.nominal hg.macro _ (v.mem hx),
    show g 0 (v.place x) = 0 from s _ _ (v.mem hx) hz, zero_mul, norm_zero]
  exact (norm_nonneg _).trans (k.bound (x.1, 0)
    ⟨⟨hx.1, trivial⟩, (norm_zero).le.trans (norm_nonneg _)⟩)

/-- Axial integration from z=0. -/
theorem integrate (h : v.Near M (dz f) a) (r : Rear f) :
    v.Near M f (‖emissionTimescale‖ * a) := by
  refine ⟨r, h.nonneg, ?_⟩
  rintro ⟨t, z⟩ hx
  have reg : RegularOn (v.read f) slab.dom := (v.sheet r).reg
  have seg (s) : (t, s) ∈ slab.dom := ⟨hx.1.1, trivial⟩
  have n : NearlyInternalOn (fun s => v.read f (t, s)) (uIcc 0 z) :=
    reg.ni.comp ((NearlyInternalOn.const _).prod .id) (fun _ _ => seg _)
  have k := n.norm_sub_le' (f' := fun s => v.read (Pressure.step .z f) (t, s))
    (fun s _ => by
      rw [read, v.diff f .z (seg _)]
      have d := (reg.regAt (slab.isOpen.mem_nhds (seg s))).diff
      exact (hasDerivAt_dirDerivWithin_right d).hasDerivWithinAt)
    (fun _ hs => h.bound _ ⟨seg _, (dc_norm_step hs).trans hx.2⟩)
  have start : v.read f (t, 0) = 0 :=
    r.agree _ _ (v.mem ⟨hx.1.1, trivial⟩) (fun hw =>
      (ne_of_gt hw.2) (v.coord (t, 0)))
  rw [start, sub_zero, sub_zero] at k
  rw [mul_assoc]
  exact k.trans (mul_le_mul_of_nonneg_right hx.2
    ((norm_nonneg _).trans (h.bound _ hx)))

theorem bootstrap (hC : 0 ≤ C) (r : Rear f) (ha : 0 < a) (hb : b < a)
    (improve : ∀ M, C ≤ M → v.Near M f a → v.Near M f b) :
    v.Near C f a := by
  refine ⟨r, hC, fun x hx => ?_⟩
  let S := (fun y => ‖v.read f y‖) '' nearRegion
  have bound y (hy : y ∈ nearRegion) : ‖v.read f y‖ ≤ sSup S := by
    refine le_csSup ⟨‖f v.label‖, ?_⟩ ⟨y, hy, rfl⟩
    rintro _ ⟨_, _, rfl⟩
    exact TrigonometricField.norm_apply_le ..
  refine (bound x hx).trans (le_of_not_gt fun h => ?_)
  let M := sSup S / a
  have hM : C < M := (lt_div_iff₀' ha).mpr h
  have e : a * M = sSup S := mul_div_cancel₀ _ ha.ne'
  have pos := hC.trans_lt hM
  have k := improve M hM.le ⟨r, pos.le, e.symm ▸ bound⟩
  have lt : b * M < sSup S := (mul_lt_mul_of_pos_right hb pos).trans_eq e
  refine lt.not_ge (csSup_le ⟨_, x, hx, rfl⟩ ?_)
  rintro _ ⟨_, hy, rfl⟩
  exact k.bound _ hy

end Near

variable {v}
theorem Charge.near {n : ℕ} (h : v.Charge M f n) :
    v.Near M f (‖sig‖ ^ (2 - n))⁻¹ :=
  ⟨h.bill.rear, h.nonneg, fun _ hx => (h.bill.energy.value hx.1).trans
    (div_eq_inv_mul ..).le⟩

theorem Charge.twice {n} (h : v.Charge M f n) : v.Charge M (2 * f) n := by
  rw [two_mul]
  exact h.add h

end View

/-! ## Estimates -/

namespace Kick

variable (p : Kick) {v : View qSlab} {C : ℝ}

theorem still (h : ∀ k, Tier k f 1) : Still f false 0 :=
  fun k => (h k).mono (by simp [cost, amp])

abbrev up := Real.exp (-0.52)
abbrev vp := Real.exp 0.49
abbrev mp := Real.exp 1.50

section Charge

variable (hu : v.Near C p.dr.u up)
include hu

theorem sweep_price {df} {n} (h : v.Charge C df n)
    (hz : Tier 0 (dz f) (‖sig‖ * tierSize)) (s : Short (dz f)) :
    v.Charge C (p.sweep f df) (n + 1) := by
  apply View.Charge.add
  · exact ((h.step .t).smul _).mono (mul_le_of_le_one_left h.nonneg (by tfast))
  refine View.Charge.add (.of_paid (hu.short hz s (by tfast))) ?_
  simpa only [zero_add] using!
    (h.step .z).times (still (fun k => (p.rest.pace k).u))

theorem rr_price (h : v.Charge C p.dy 0) : v.Charge C p.dRR 2 := by
  have s : Still p.speed false 1 := fun k => (p.rest.speed k).mono (by simp [cost, amp]; tfast)
  have a : Still p.acc false 2 := fun k => (p.rest.acc k).mono (by simp [cost, amp]; tfast)
  have i := still p.rest.recip
  have ds : v.Charge C p.dSpeed 1 := p.sweep_price hu h p.rest.axial p.rest.short_z
  have da : v.Charge C p.dAcc 2 :=
    p.sweep_price hu ds (p.rest.speed 0).dz (short_z p.rest.short_speed)
  have di : v.Charge C p.dRecip 0 := ((h.twice.times i).times i).neg
  rw [dRR, mul_assoc 2, sub_eq_add_neg]
  exact ((da.times i).add (di.times a)).add
    ((((ds.times i).add (di.times s)).times (s.mul i)).twice.neg)

end Charge

variable (h : v.Charge C p.dy 0)
include h

theorem u_near : v.Near C p.dr.u up := by
  have g := p.rest.pace 0
  refine View.Near.bootstrap (b := ‖emissionTimescale‖ * Real.exp (-1.53))
    h.nonneg p.ru (by tfast) (by tfast) (fun M hM hu => ?_)
  have eqn : v.Near M (dz (p.r.u * p.dr.u)) (Real.exp (-1.53)) := by
    have h' := h.mono hM
    rw [p.axial]
    exact ((((p.rr_price hu h').near.times p.rest.axial).mono (by tfast)).add
      (((h'.step .z).near.times p.rest.rr).mono (by tfast))).neg.sub
        (hu.time.mono (by tfast))
  exact (eqn.integrate (p.ru.times g.u.macro.widen)).cancel g.inverse

theorem v_near : v.Near C p.dr.v vp := by
  have hr := p.rr_price (p.u_near h) h
  refine View.Near.bootstrap (b := ‖emissionTimescale‖ * Real.exp (-0.52))
    h.nonneg p.rv (by tfast) (by tfast) (fun M hM hv' => ?_)
  have s := hv'.times p.two
  have eqn : v.Near M (p.r.u * dz (2 * p.y * p.dr.v)) (Real.exp (-0.52)) := by
    rw [p.angular hr.bill.rear]
    exact (((h.mono hM).da.near.times p.rest.rr).mono (by tfast)).neg.sub
      (s.time.mono (by tfast))
  exact ((eqn.cancel (p.rest.pace 0).inverse).integrate s.rear).cancel
    ⟨_, Ring.inverse_mul_cancel _ p.rest.unit, p.rest.recip 0⟩

theorem m_near : v.Near C p.dr.m mp := by
  have g := p.rest.pace 0
  refine View.Near.bootstrap (b := ‖emissionTimescale‖ * vp) h.nonneg p.rm
    (by tfast) (by tfast) (fun M hM hm => ?_)
  have eqn : v.Near M (dz (p.r.u * p.dr.m)) vp := by
    have h' := h.mono hM
    have z := ((p.u_near h').times g.m).step .z
    have a := ((p.v_near h').times g.m).da
    rw [p.continuity]
    exact (((z.mono (by tfast)).add (a.mono (one_mul _).le)).add
      (hm.time.mono (by tfast))).neg
  exact (eqn.integrate (p.rm.times g.u.macro.widen)).cancel g.inverse

/-- The two-derivative input on the area pays the load in energy. -/
theorem pay : v.Paid p.dLoad C :=
  ((p.m_near h).short p.rest.rr p.rest.short_rr (by tfast)).add
    (((p.rr_price (p.u_near h) h).paid.times (p.rest.pace 0).m).mono (one_mul _).le)

end Kick

variable [Base] [Challenge] [KPop] [DPop] [BaseLaw]

theorem background {n : Ypk} {r : Run} (h : DirectRun false .narrow n r)
    (hn : n ∈ domain .narrow) (ht : ∀ k, Tier k n tierSize)
    (s : Short (dep n)) : Rest r (surf n) where
  pace k := h.pace hn (ht k)
  height k := surf_tier (ht k)
  unit := surf_unit hn
  recip k := isurf_tier hn (ht k)
  axial := by rw [surf_dz]; exact (dep_tier (ht _)).spend
  speed k := by rw [surf_along]; exact (h.pace hn (ht k)).spend (dep_tier (ht _))
  short_v i x hx hx' := h.noSpin rfl i x hx ((show ‖B‖ ≤ ‖emissionTimescale‖ by tfast).trans_lt hx')
  short_z := by rw [surf_dz]; exact short_z s
  short_speed := by rw [surf_along]; exact short_along s _

end HarmonicTransfer.BroadInversion.Pressure

namespace HarmonicTransfer.BroadInversion

open Analysis.AsymptoticField Packet Set ElasticDrive ElasticDrive.Pad Pressure Filter
open scoped FastPack Topology Pointwise

variable [Scale]

/-! ## From load to pressure -/

section
variable {i : Label} {C : ℝ} {f : Qpkt}

theorem average {y} (hy : y ∈ yBand.dom)
    (h : ∀ q (hq : q ∈ qBand.dom), (atLevel i hy hq).Paid f C) :
    Energy (fun x => intQ f i (x, y)) C := by
  have h' := h _ qBand.lo_mem
  refine ⟨((h'.rear.vert vert_intQ).fieldOn i).eval hy, fun {R} hr => ?_⟩
  let J : CIvl := ⟨_, _, qBand.lo_le⟩
  have sub : J.vol.base ⊆ qBand.dom :=
    qBand.ordConnected.out qBand.lo_mem qBand.hi_mem
  have mass : √‖J.vol.mass‖ ≤ 1 := by
    rw [J.mass_vol, CIvl.len, Real.sqrt_le_one, sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max ..).trans
    rw [norm_neg]
    exact max_le qBand.norm_hi qBand.norm_lo
  have n : NearlyInternalOn (fun p : BasePt × 𝓡 => f i ((p.1, y), p.2)) (R.vol.base ×ˢ J.vol.base) :=
    (f i).reg.ni.comp ((NearlyInternalOn.id.fst.prod (.const y)).prod NearlyInternalOn.id.snd)
      fun _ a => ⟨⟨hr.sub a.1, hy⟩, sub a.2⟩
  refine (R.vol.l2_congr ?_).trans_le ((R.vol.l2_intC J.vol n).trans ?_)
  · intro x hx
    exact (intQ_apply f i (x := (x, y)) ⟨hr.sub hx, hy⟩).trans (J.intC_eq (n.holdLeft hx)).symm
  refine (mul_le_of_le_one_left (CMeasure.l2_nonneg ..) mass).trans ?_
  rw [R.vol.l2_swap J.vol n]
  exact (J.vol.l2_prod_le R.vol n.swapPair h'.nonneg
    (fun _ hq => (h _ (sub hq)).energy.bound hr)).trans
      (mul_le_of_le_one_left h'.nonneg mass)

theorem singular {g : Ypk} (r : Rear g)
    (h : ∀ y ∈ yBand.dom, Energy (fun x => g i (x, y)) C) :
    Plus (singY g i) C := by
  refine ⟨(r.vert vert_singY).fieldOn i, fun {R} hr {I} hi => ?_⟩
  have b : BMinus R.vol I (faceDif g i) C := by
    refine .singular (CRect.compact R) hi.unit ((faceDif g i).reg.ni.mono (hr.product hi)) 1
      (fun y hy => ?_)
    have e := (h y (hi.sub hy)).sub (h 1 yBand.hi_mem)
    rw [norm_sub_rev, ← norm_algebraMap' 𝓒 (1 - y),
      ← R.vol.l2_const_mul]
    refine (R.vol.l2_congr ?_).trans_le (e.bound hr)
    intro x hx
    beta_reduce
    rw [← Algebra.smul_def]
    exact faceDif_mul g i (hr.sub hx) (hi.sub hy)
  refine (b.primitive hi.unit hi.zero).congr ?_
  intro x hx
  exact priY_apply (faceDif g) i (hr.sub hx.1) (hi.sub hx.2)

theorem press_bound [PadPop] [PadPopBounds]
    (h : ∀ y (hy : y ∈ yBand.dom) q (hq : q ∈ qBand.dom), (atLevel i hy hq).Paid f C) :
    Plus (press f i) (premium * C) := by
  have t : Tier 0 Pad.wt 1 :=
    .mk₀ zero_le_one wt_profile.macro (.of_norm wt_norm)
  have r := (h _ yBand.lo_mem _ qBand.lo_mem).rear
  have p : Plus (collect f i) C :=
    singular ((r.times wt_profile.macro).vert vert_intQ)
      (fun _ hy => average hy (fun _ hq => ((h _ hy _ hq).times t).mono (one_mul _).le))
  have d : Plus (red (collect f) i) C := by
    rw [(r.vert vert_collect).red_at]
    split
    · exact (p.cd z_mem_bandCap).congr fun _ hx => ((collect f i).pd_apply _ hx).symm
    exact p
  rw [press_eq]
  refine ((d.const_mul (-shadeCoeff : 𝓡)).congr (fun _ _ => (Algebra.smul_def ..).symm)).mono
    (mul_le_mul_of_nonneg_right ?_ p.nonneg)
  rw [norm_algebraMap', norm_neg]
  tfast

end

/-! ## Full solver on an ample line -/

theorem charge {i : Label} {y q} (hy : y ∈ yBand.dom) (hq : q ∈ qBand.dom)
    {f : Ypk} {C : ℝ} (rf : Rear f)
    (h : GradeE (Label.m i) (fun x => uppY .core f i (x, y)) C) :
    (atLevel i hy hq).Charge C (dep f) 0 := by
  rw [dep, Z, map_neg]
  let g := liftQ (uppY .core f)
  let v := atLevel i hy hq
  have r : Rear g := (rf.vert (vert_uppY _)).vert vert_liftQ
  have k : GradeE (Label.m i) (v.read g) C := by
    refine fun vs hv => (h vs hv).congr fun x hx => ?_
    exact cds_congr_nhds (Eventually.mono (slab.isOpen.mem_nhds hx)
      (fun _ a => (liftQ_apply _ _ (v.mem a)).symm)) _
  exact ((View.Charge.of_gradeE (v := v) k r).weaken (Nat.zero_le _)).neg

theorem rear_tangent {p : 𝓡 → Qpkt} {f df} (h : Var p f df)
    (hm : ∀ᶠ t in 𝓝 0, Rear (p t - f)) : Rear df :=
  Asymptotic.tangent_mem Rear.closed (fun _ r c => r.smul c) h.deriv (by rw [h.zero]; exact hm)

section

variable [Challenge] [Reference] [ElasticDrive.Base] [Solver] [SolverLaw] [Paired] [PairedLaw]

abbrev ran (n : Duo Ypk) (w) := solveFull n w

theorem change {n m : Duo Ypk} (hn : n ∈ ample) (hm : m ∈ ample) {w}
    (e : Agree (Column front) (n w) (m w)) :
    Rear ((ran n w).u - (ran m w).u) ∧
    Rear ((ran n w).v - (ran m w).v) ∧
    Rear ((ran n w).m - (ran m w).m) := by
  have hn' := PairedLaw.full hn
  have hm' := PairedLaw.full hm
  have d : Direct true w.width := by intro h; contradiction
  have a := hn'.front w
  have b := SolverLaw.front d d (hn.1.1 w) (hm.1.1 w) e
  have c := hm'.front w
  have s := hn'.good w
  have t := hm'.good w
  have make {f g : Qpkt} (hf : Macro w.width f) (hg : Macro w.width g)
      (ha : Agree (Column front) f g) : Rear (f - g) :=
    .of_macro (hf.sub hg) ((ha.sub (.refl _ _)).trans (.of_eq (sub_self _)))
  exact ⟨make s.macro_u t.macro_u ((a.u.trans b.u).trans c.u.symm),
    make s.v.macro t.v.macro ((a.v.trans b.v).trans c.v.symm),
    make s.macro_m t.macro_m ((a.m.trans b.m).trans c.m.symm)⟩

variable [PadPop] [PadPopBounds]

abbrev elasticPressure (n : Duo Ypk) (w) := press ((ran n w).load (n w))

theorem respond {i : Label} {C : ℝ} {n z : Duo Ypk} {w}
    (hz : ∀ᶠ t : 𝓡 in 𝓝 0, n + t • z ∈ ample)
    (h : Rest (ran n w) (surf (n w)))
    (r : Rear (z w))
    (hg : ∀ y ∈ yBand.dom,
      GradeE (Label.m i) (fun x => uppY .core (z w) i (x, y)) C) :
    Plus (deriv (fun t : 𝓡 => elasticPressure (n + t • z) w) 0 i) (premium * C) := by
  let a (t : 𝓡) := n + t • z
  have ha : ∀ᶠ t in 𝓝 0, a t ∈ ample := hz
  have hn : n ∈ ample := by simpa only [a, zero_smul, add_zero] using ha.self_of_nhds
  have hA t : Agree (Column front) (a t w) (n w) :=
    ((Agree.refl _ _).add (r.smul t).agree).trans (.of_eq (add_zero _))
  have hr : Var (fun t => ran (a t) w) (ran n w) _ :=
    (Var.at_zero (PairedLaw.rig.comp (rigLine n z _) (fun _ h => h))
      ha (by simp)).apply w
  have hy : Var (fun t => surf (a t w)) (surf (n w)) (dep (z w)) :=
    (((Var.line (n w) (z w)).cmap _).neg.const_add _).cmap _
  let p : Kick := {
    y := surf (n w)
    r := ran n w
    dy := dep (z w)
    dr := _
    sy := _
    sr := _
    rest := h
    hy := hy
    hr := hr
    ry := (r.vert (vert_uppY _)).neg.vert vert_liftQ
    ru := rear_tangent hr.fst (ha.mono fun _ ht => (change ht hn (hA _)).1)
    rv := rear_tangent hr.snd.fst (ha.mono fun _ ht => (change ht hn (hA _)).2.1)
    rm := rear_tangent hr.snd.snd (ha.mono fun _ ht => (change ht hn (hA _)).2.2)
    motion := ha.mono fun _ ht => (PairedLaw.full ht).motion w }
  have e : deriv (fun t : 𝓡 => elasticPressure (n + t • z) w) 0 = press p.dLoad :=
    (p.var_load.cmap pressL).deriv.deriv
  rw [e]
  exact press_bound (fun _ hy _ hq => p.pay (charge hy hq r (hg _ hy)))

end

omit [Scale] in
public theorem buildBend :
    WStep (BaseLaw ReferenceLaw SlowLaw ActiveCore PadPopBounds
      Pad.SolverLaw Pad.PairedLaw Pad.FullFormula) (: BendTT) := by
  filter_upwards
  intros
  constructor
  intro z hz w i C hn
  let n := spinRow seedRows
  have line : ∀ᶠ t : 𝓡 in 𝓝 0, n + t • spinRow z ∈ ample := by
    filter_upwards [BroadInversion.near hz] with t ht
    exact FullFormula.ample_of (nearbyRows.sub_elasticDomain (momentLine_maps z ht))
  have mem : n ∈ ample := by simpa using line.self_of_nhds
  have full := PairedLaw.full mem
  have narrow : n w ∈ domain .narrow := mem.1.1 .dry
  have dry : ran n w = solve false (n w) := by
    rcases w.dry_or_wet with e | e
    · rw [e]; exact full.dry
    · rw [e]; exact (full.pure rfl).symm.trans full.dry
  change Plus (deriv (fun t => ElasticOp.elastic (momentLine z t) w) 0 i) _
  simp only [FullFormula.elastic]
  refine respond (n := n) (z := spinRow z) line ?_ ?_ hn
  · rw [dry]
    refine background (SolverLaw.direct (fun _ => rfl) narrow) narrow
      (fun k => (SlowLaw.slow ReferenceLaw.core ReferenceLaw.feed k).mass .spin) ?_
    have s := (ActiveCore.regular ReferenceLaw.core ReferenceLaw.feed .spin).dY_short
    have e : origin.dY .spin = Pad.Z (n w) := by
      rw [State.dY, ReferenceLaw.feed]
      exact zero_sub _
    rw [e] at s
    exact (agree_vert vert_liftQ s).trans (.of_eq (map_zero _))
  · have hw := Extension.memV.mp hz
    exact .of_macro ((hw w).1 .spin).n.macro ((hw w).2 .spin).n

end HarmonicTransfer.BroadInversion

end

end OAI.MathematicalPhysics.NavierStokes
