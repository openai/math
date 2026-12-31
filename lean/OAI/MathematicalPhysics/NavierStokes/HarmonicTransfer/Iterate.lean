module

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ScreeningInAxialCoordinate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ride.DirectSolution
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Derivative
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LaneBasic


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Ride
open Analysis.AsymptoticField Packet Compact ElasticDrive
open scoped FastPack

variable [Scale]

namespace Kit

variable (x : Kit Qpkt) (r : Run Qpkt)

/-- Inverse area multiplier. -/
def iY := Ring.inverse (2 * x.Y)

/-- Advection relative to free velocity in the direct case. -/
def adv (_x : Kit Qpkt) (r : Run Qpkt) (f : Qpkt) := r.du * Qz f + r.dv * Qa f

def forceZ := x.fz - x.rr r * dz x.dY
def forceA := x.iY * (x.fa - x.rr r * da x.dY - x.D r (2 * x.Y) * r.dv)

def driveZ := x.forceZ r - x.adv r r.du - crossDamp * r.dv
def driveA := x.forceA r - x.adv r r.dv

def driveM := -(Tz (x.m r * r.du) + Ta (x.m r * r.dv))

/-- Forcing after masking. -/
def fire (μ : Bool) (x : Kit Qpkt) (r : Run Qpkt) : Run Qpkt :=
  (blind μ * x.driveZ r, blind μ * x.driveA r, blind μ * x.driveM r)

/-- Simultaneous retarded update in velocity and mass. -/
def turn (μ : Bool) (x : Kit Qpkt) (r : Run Qpkt) : Run Qpkt :=
  let f := x.fire μ r
  (dret f.du, ret f.dv, ret f.dm)

/-! ## Equations -/

theorem adv_expand (f : Qpkt) :
    x.adv r f = r.du * dz f + r.dv * da f + x.w r * dq f := by
  simp only [adv, Qa, Qz, crossDamp, w, Grid.dz_Qpkt, Grid.da_Qpkt, Grid.dq_Qpkt]
  ring

theorem w_expand : x.w r = damp * r.du + crossDamp * r.dv := by
  simp only [w, Grid.damp_Qpkt, crossDamp]
  ring

theorem D_expand (f : Qpkt) :
    x.D r f = dt f + x.u r * dz f + x.v r * da f + x.w r * dq f := rfl

theorem D_add (f g : Qpkt) : x.D r (f + g) = x.D r f + x.D r g :=
  Lane.D_add ((x.u r, x.v r), x.w r, x.m r) _ _

theorem q_rule (f g : Qpkt) : dq (f * g) = dq f * g + f * dq g :=
  pd_mul ((0, 1) : Compact.Coord) f g

theorem D_mul (f g : Qpkt) : x.D r (f * g) = x.D r f * g + f * x.D r g :=
  Lane.D_mul ((x.u r, x.v r), x.w r, x.m r) _ _

theorem cross_alt : (crossDamp : Qpkt) = damp * speed * pitch :=
  (mul_assoc ..).symm

theorem Qz_eq (f : Qpkt) : Qz f = Tz f - Tz 1 * f := by
  have h : dz (1 : Qpkt) = 0 := pd_one _
  simp only [Qz, Tz_apply, h, zero_add, mul_one, q_rule, Grid.dz_Qpkt,
    Grid.damp_Qpkt, Grid.dq_Qpkt]
  abel

theorem Qa_eq (f : Qpkt) : Qa f = Ta f - Ta 1 * f := by
  simp only [Qa, Ta_apply, da_one, zero_add, mul_one, q_rule _ f, Grid.da_Qpkt,
    Grid.dq_Qpkt, cross_alt]
  abel

end Kit

namespace Free

open Kit
variable {x : Kit Qpkt} (h : Free x) (r : Run Qpkt)
include h

theorem D_eq (f : Qpkt) : x.D r f = travel f + x.adv r f := by
  simp only [D_expand, h.u_eq, Grid.speed_Qpkt, add_mul, h.v_eq, travel_apply, adv_expand]
  abel

theorem Dv :
    x.D r (x.v r) = x.forceA r + (travel r.dv - x.driveA r) := by
  rw [h.v_eq, h.D_eq, driveA]
  abel

theorem angular_drive (hi : 2 * x.Y * x.iY = 1) :
    (x.residual r).dv = 2 * x.Y * (travel r.dv - x.driveA r) := by
  rw [h.angular, h.Z_eq, Grid.da_Qpkt, s, D_mul, h.Dv, h.v_eq, mul_add,
    forceA, ← mul_assoc (2 * x.Y) x.iY,
    hi, one_mul]
  abel

theorem Du_eq : x.D r (x.u r) = x.w r + x.D r r.du := by
  rw [h.u_eq, Grid.speed_Qpkt, D_add, D_expand, dt_speed, dz_speed, da_speed, dq_speed]
  simp only [mul_zero, zero_add, mul_one]

theorem Du :
    x.D r (x.u r) = x.forceZ r + (travel r.du + damp * r.du - x.driveZ r) := by
  rw [h.Du_eq, w_expand, h.D_eq, driveZ]
  abel

theorem axial_drive :
    (x.residual r).du = travel r.du + damp * r.du - x.driveZ r := by
  rw [h.axial, h.Z_eq, Grid.dz_Qpkt, h.Du, forceZ]
  abel

theorem continuity :
    (x.residual r).dm = travel r.dm - x.driveM r := by
  have hu : x.m r * x.u r = x.m₀ * x.u₀ + speed * r.dm + x.m r * r.du := by
    rw [m, h.u_eq, h.u₀_eq, Grid.speed_Qpkt]; ring
  have hw : x.m r * x.w r =
      damp * (x.m r * r.du) + damp * speed * pitch * (x.m r * r.dv) := by
    rw [w_expand, cross_alt]; ring
  have ht : dt (x.m r) = dt x.m₀ + dt r.dm := map_add ..
  have hz : dz (speed * r.dm) = speed * dz r.dm := by
    simpa only [dz_speed, zero_mul, zero_add] using pd_mul Frame.ez speed r.dm
  change x.cont r - x.cont₀ - x.fm = _
  simp only [cont, cont₀, Grid.dt_Qpkt, Grid.dz_Qpkt, Grid.da_Qpkt, Grid.dq_Qpkt, driveM,
    hu, hw, ht, h.mass, h.still, mul_zero, map_zero, h.v_eq, travel_apply, Tz_apply, Ta_apply,
    map_add, hz]
  abel

theorem divergence_eq : x.divergence r = Tz r.du + Ta r.dv := by
  simp only [divergence, h.u_eq, h.v_eq, w_expand, cross_alt, Tz_apply, Ta_apply,
    Grid.dz_Qpkt, Grid.da_Qpkt, Grid.dq_Qpkt, map_add]
  rw [Grid.speed_Qpkt, dz_speed]
  abel

end Free

theorem Kit.w_left (x : Kit Qpkt) (r : Run Qpkt) :
    Agree (Column (Set.Iio Bw)) (x.w r) 0 :=
  (no_damp_left.mul_right _).trans (.of_eq (zero_mul _))

/-- The continuity residual in the undamped region. -/
theorem Free.mass_left {x : Kit Qpkt} (h : Free x) (r : Run Qpkt) :
    Agree (Column (Set.Iio Bw)) (x.residual r).dm
      (travel r.dm + (dz (x.m r * r.du) + da (x.m r * r.dv))) := by
  rw [h.continuity, Kit.driveM, sub_neg_eq_add]
  exact (Agree.refl _ _).add ((tz_left _).add (ta_left _))

/-! ## Prices for trial estimates -/

/-- Particle-weighted bound on one patch. -/
abbrev Pays (z q : 𝓡) (f : Qpkt) := WOver f pWeight (QPatch z q)

abbrev Up := ZLeft ‖B‖
abbrev Ahead := ZLeft (‖B‖ / ‖K‖)
abbrev V : ℝ := ‖K‖ * ‖A‖ * ‖D‖^210
abbrev Veil : ℝ := Real.exp (-1)
abbrev Vup (z : 𝓡) := Real.exp (-4.84) * zGain z
abbrev CoreMass := ‖eps‖ * ‖D‖^220

/-- At axial patch center z we use a single set of rates: one of four
possibilities according to location and width; by cases, all the
required price inequalities follow from relations between scales. -/
structure Rates where
  /-- Axial velocity allowance. -/
  v : ℝ
  /-- Adjustment factor for high labels, on approach to core. -/
  tilt : ℝ
  /-- Reserve, extra smallness in velocities and geometry upstream. -/
  reserve : ℝ
  /-- Cost multiplier on corrected derivatives. -/
  sweep : Cost

abbrev Rates.gain (c : Rates) := c.sweep.lo

open Classical in
def rates (w : Width) (z : 𝓡) : Rates :=
  if Up z then ⟨Vup z, 1, Real.exp (-4), zCost⟩
  else if Ahead z then ⟨V, Veil, 1, zCost⟩
  else if w = .narrow ∧ ZRight ‖Bw‖ z then ⟨V, 1, 1, .const (zGain z)⟩
  else ⟨V, 1, 1, zCost⟩

scoped macro "rates_le" : tactic =>
  `(tactic| (unfold rates; split_ifs <;> cost_le))

def Rates.fee (c : Rates) (a : ℝ) := Cost.kr (c.tilt * a) a
def Rates.fine (c : Rates) (a : ℝ) := Cost.kr (c.tilt * a / ‖K‖) a
def Rates.ax (c : Rates) := c.fee c.v
def Rates.ang (c : Rates) := c.fine (c.v / ‖D‖)

open Classical in
/-- Density change allowance, in units of local majorant. -/
def mPrice (z : 𝓡) : Cost :=
  if Up z then .const (Real.exp (-2))
  else if ZRight ‖D‖ z then .kr (Real.exp (-0.005)) CoreMass
  else .const CoreMass

/-- Trial box. We allow less room for angular velocity (to
buffer its contribution to axial damping). -/
@[mk_iff]
structure Trial (w : Width) (M : 𝓡 → ℝ) (r : Run Qpkt) : Prop where
  sym : r.All (CompactSym w)
  silent : r.All Silent
  u (z q) : Pays z q r.du (rates w z).ax
  a (z q) : Pays z q r.dv (rates w z).ang
  m (z q) : Pays z q r.dm (M q • mPrice z)

/-- Parameters for estimating a single update. -/
structure Pilot (μ w M x r) : Prop where
  direct : Direct μ w
  ready : Ready μ w M x
  trial : Trial w M r

/-! ## Basic reductions -/

variable {w : Width} {M : 𝓡 → ℝ} {r : Run Qpkt} {f : Qpkt} {z q : 𝓡}

theorem ang_nonneg : 0 ≤ (rates w z).ang := by
  rates_le

theorem ang_le_ax : (rates w z).ang ≤ (rates w z).ax := by
  rates_le

theorem mPrice_nonneg (z) : 0 ≤ mPrice z := by
  unfold mPrice; split_ifs <;> cost_le

theorem rates_up (w) (h : Up z) :
    rates w z = ⟨Vup z, 1, Real.exp (-4), zCost⟩ :=
  ite_eq_left h

theorem pays_Z {c} (h : ∀ q, Pays z q f c) : WOver f pWeight (ZPatch z) c :=
  fun y hy hz => h _ _ hy ⟨hz, .refl y.2⟩

theorem pays_everywhere {c} (h : ∀ z q, Pays z q f c) : WOver f pWeight Set.univ c :=
  fun _ hy _ => h _ _ _ hy (mem_qPatch_self _)

theorem VelBounds.of_ax (h : ∀ z q, Pays z q f (rates w z).ax) : VelBounds f where
  bound z := (pays_Z (h z)).mono (by rates_le)
  up z hz := (pays_Z (h z)).mono (by rw [rates_up w hz]; cost_le)
  pre z hz := (pays_Z (h z)).mono (by unfold rates; rw [ite_eq_left hz]; split <;> cost_le)

theorem Trial.du (t : Trial w M r) : VelBounds r.du := .of_ax t.u
theorem Trial.dv (t : Trial w M r) : VelBounds r.dv :=
  .of_ax fun z q => (t.a z q).mono ang_le_ax

/-! ## Retarded budgets

A price on patches is indexed by their axial center.
Motion and density prices can only decrease on passing
to an earlier patch.
-/

def Earlier (p : 𝓡 → Cost) : Prop :=
  ∀ ⦃a b z⦄, ZNear .narrow b z → a ≤ z → p a ≤ p b

theorem earlier_m : Earlier mPrice := by
  intro a b z hz ha
  unfold mPrice
  by_cases h : Up b
  · have h' : Up a := (h.near (by tfast) hz).of_le ha
    rw [ite_eq_left h, ite_eq_left h']
  rw [ite_eq_right h]
  by_cases k : ZRight ‖D‖ a
  · rw [ite_eq_left k, ite_eq_left ((k.of_le ha).near (by tfast) hz.symm)]
    split <;> cost_le
  rw [ite_eq_right k]
  split_ifs <;> cost_le

theorem earlier_ax (w) : Earlier (fun z => (rates w z).ax) := by
  intro a b z hz ha
  beta_reduce
  by_cases h : Up b
  · have h' := h.near (by tfast) hz
    rw [rates_up _ h, rates_up _ (h'.of_le ha)]
    have : Vup a ≤ Vup b := mul_le_mul_of_nonneg_left
      ((h'.zGain_le ha).trans hz.zGain.le) (Real.exp_pos _).le
    exact ⟨this, this, mul_le_mul_of_nonneg_left this zero_le_one⟩
  unfold rates
  rw [ite_eq_right h]
  by_cases k : Ahead b
  · have k' : Ahead a := (k.near (by tfast) hz).of_le ha
    rw [ite_eq_left k, ite_eq_left k']
    split <;> cost_le
  rw [ite_eq_right k]
  split_ifs <;> cost_le

theorem earlier_ang (w) : Earlier (fun z => (rates w z).ang) := by
  intro a b z hz ha
  obtain ⟨hv, _, ht⟩ := earlier_ax w hz ha
  have h := div_le_div_of_nonneg_right hv (norm_nonneg D)
  refine ⟨h, h, div_le_div_of_nonneg_right ?_ (norm_nonneg K)⟩
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ht (norm_nonneg D)

variable {p : 𝓡 → Cost}

theorem Earlier.smul (hp : Earlier p) {k : ℝ} (hk : 0 ≤ k) :
    Earlier (fun z => k • p z) :=
  fun _ _ _ hz ha => Cost.le_of_eval_le fun i => by
    rw [Cost.eval_smul, Cost.eval_smul]
    exact mul_le_mul_of_nonneg_left (Cost.monotone_eval (hp hz ha) i) hk

abbrev discount (z : 𝓡) := ‖D‖⁻¹ / zSpan z

theorem gain_patch {w f u} [Weight u] (hf : CompactSym w f) {z q c}
    (ht : WOver (travel f) u (QPatch z q) c)
    {i x} (hx : x ∈ qSlab.dom) (hx' : x ∈ QPatch z q) (hd : w.zMax < ‖w.κ i * x.2 - Label.ω i‖) :
    ‖w.κ i * x.2 - Label.ω i‖ * ‖f i x‖ ≤ (u x).eval i * c.eval i := by
  apply hf.gain_weight hx hd
  intro a ha hz he _
  have hn : ZNear .narrow (Frame.z x) (Frame.z a) :=
    .of_small (hz.le.trans (by cases w <;> tfast))
  exact ht a ha ⟨hx'.1.trans hn, show QNear q a.2 from he.symm ▸ hx'.2⟩ i

theorem rescale {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] {b : Tile X} {g : Packet b} {u R c}
    (h : WOver g u R (‖D‖⁻¹ • c)) : WOver (D • g) u R c :=
  (h.smul D).mono (Cost.le_of_eval_le fun _ => by
    rw [Cost.eval_smul, Cost.eval_smul, ← mul_assoc,
      mul_inv_cancel₀ (show ‖D‖ ≠ 0 by tfast), one_mul])

theorem retarded_patch {c} (hf : CompactSym w f) (hs : Silent f)
    (h : ∀ ⦃b a⦄, ZNear .narrow z b → a ≤ b → ∃ d, Pays a q f d ∧ zSpan a • d ≤ c) :
    Pays z q (ret f) c ∧ Pays z q (dret f) c := by
  have point {x i} (hx : x ∈ QPatch z q)
      (y) (hy : y ∈ qSlab.dom) (hle : Frame.z y ≤ Frame.z x)
      (he : y.2 = x.2) (_ : y.1.2 = x.1.2) :
      min ‖emissionTimescale‖ ‖Frame.z y‖ * ‖f i y‖ ≤ (pWeight y).eval i * c.eval i := by
    obtain ⟨_, pay, le⟩ := h hx.1 hle
    have hh := pay y hy ⟨mem_zPatch_self y, show QNear q y.2 from he.symm ▸ hx.2⟩ i
    have lt : min ‖emissionTimescale‖ ‖Frame.z y‖ ≤ zSpan (Frame.z y) :=
      min_le_min le_rfl (le_max_right _ _)
    refine (mul_le_mul lt hh (norm_nonneg _) (zSpan_pos _).le).trans ?_
    rw [mul_left_comm, ← Cost.eval_smul]
    exact mul_le_mul_of_nonneg_left (Cost.monotone_eval le i) ((pWeight y).nonneg_eval _)
  exact ⟨fun _ hx hz _ => hf.ret_weight hs hx (point hz),
    fun _ hx hz _ => hf.dret_weight hs hx (point hz)⟩

/-- Buy the retarded response with room to spare. -/
theorem Earlier.retarded (hp : Earlier p) (hf : CompactSym w f)
    (hs : Silent f) (h : ∀ z, Pays z q f (discount z • p z)) (z) :
    Pays z q (D • ret f) (p z) ∧ Pays z q (D • dret f) (p z) := by
  obtain ⟨h₁, h₂⟩ := retarded_patch (z := z) (q := q) (c := ‖D‖⁻¹ • p z) hf hs (by
    intro b a near le
    refine ⟨_, h a, Cost.le_of_eval_le fun i => ?_⟩
    rw [Cost.eval_smul, Cost.eval_smul, Cost.eval_smul, ← mul_assoc, discount,
      mul_div_cancel₀ _ (zSpan_pos a).ne']
    exact mul_le_mul_of_nonneg_left (Cost.monotone_eval (hp near le) i) (by tfast))
  exact ⟨rescale h₁, rescale h₂⟩

end HarmonicTransfer.Ride

namespace HarmonicTransfer.Packet.WOver
open Analysis.AsymptoticField
open scoped FastPack

variable [Scale] {f : Qpkt} {R : Compact.Coord → Wt} {z : 𝓡} {c : Cost}

theorem onQ (q) (h : WOver f R (ZPatch z) c) : WOver f R (QPatch z q) c :=
  h.restrict (qPatch_subset z q)

theorem univQ (z q) (h : WOver f R Set.univ c) : WOver f R (QPatch z q) c :=
  h.restrict (Set.subset_univ _)

theorem changeWeight (R) [Compact.Weight R] {S} (h : WOver f pWeight S c) : WOver f R S c := by
  rcases Compact.Weight.cases (u := R) with rfl | rfl
  · exact h
  · exact one_iff.mpr h.plain

end HarmonicTransfer.Packet.WOver

namespace HarmonicTransfer.Ride
open Analysis.AsymptoticField Packet Compact ElasticDrive
open scoped FastPack

variable [Scale] {w : Width} {μ : Bool} {M : 𝓡 → ℝ} {x : Kit Qpkt}
  {r : Run Qpkt} {z q : 𝓡}

/-! ## The area multiplier -/

abbrev Rates.area (c : Rates) := c.fine (‖A‖ * ‖D‖^500 * c.reserve)

namespace Ready

variable (h : Ready μ w M x)
include h

theorem y (z q) : Pays z q x.dY (rates w z).area := by
  unfold rates
  split_ifs with up ahead
  · exact ((h.area.up z up).onQ q).mono (by cost_le)
  · exact ((h.area.out z ahead.1).onQ q).mono (by cost_le)
  all_goals exact ((h.area.bound z).onQ q).mono (by cost_le)

theorem twoY (z q) : Pays z q (2 * x.Y) ((rates w z).fine 1) := by
  rw [Kit.Y, mul_add, ← sub_add_cancel (2 * x.Y₀) 1, two_mul x.dY]
  have hy := h.y z q
  exact (((h.old.Y.univQ z q).add WOver.one).add (hy.add_same hy)).mono
    (by rates_le)

theorem iY (z q) : Pays z q x.iY ((rates w z).fine 1) :=
  inverse_induction h.near (h.twoY z q) (isClosed_wOver _ _ _)
    (WOver.one.mono (by rates_le))
    (fun _ _ h => h.sub_same)
    (fun _ _ h g => (h.mul g).mono (by rates_le))

end Ready

namespace Pilot

variable (p : Pilot μ w M x r)
include p

theorem free : Free x := p.ready.old.toFree

theorem spin (z q) : Pays z q (x.s r) (rates w z).ang := by
  rw [Kit.s, p.free.v_eq]
  exact ((p.ready.twoY z q).mul (p.trial.a z q)).mono (by rates_le)

theorem peak : ‖kp (x.s r)‖ ≤ Real.exp (-0.429) :=
  (pays_everywhere fun z q =>
    ((p.spin z q).kp_only).mono (by rates_le)).norm_const

end Pilot
end HarmonicTransfer.Ride

end

end OAI.MathematicalPhysics.NavierStokes
