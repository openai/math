module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayoutElasticDrive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.TangentBorePressure
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.MomentEstimatesForBankStep
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Iterate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Packets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingularBasic


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.ElasticDrive.Tick

open Analysis.AsymptoticField Ride Packet Compact
open scoped FastPack

variable [Scale] [Base] [GratingSpectrum]

def iu (s : Tick) : Qpkt := invSpeed * Ring.inverse (s.u * invSpeed)

/-- Twice the area Y. -/
def area (s : Tick) := 2 * (Base.Yref s.b + s.drive.dY)

/-- Slow trial geometry, pressure. -/
structure Mild (s : Tick) : Prop extends s.OK where
  full : s.μ = false
  narrow : s.w = .narrow
  area (n) : Tier n s.area 1
  offset (n) : Tier n s.drive.dY 1
  pressure (n) : Tier n s.drive.p ‖sig‖

lemma area_pull (s : Tick) : liftQ s.area = 2 * s.kit.Y := by
  rw [area, two_mul, two_mul, map_add, map_add]
  rfl

lemma Z_pull (s : Tick) : liftQ s.drive.dY = s.kit.Z := (zero_add _).symm

lemma mater_lift (s : Tick) (f : Ypk) :
    s.mater (liftQ f) = liftQ (dt f) + s.u * liftQ (dz f) + s.v * liftQ (da f) := by
  simp only [mater_eq, vert_liftQ.dt, vert_liftQ.dz, vert_liftQ.da]
  exact add_eq_left.mpr (mul_eq_zero_of_right _ (dq_liftQ _))

variable {s : Tick}

namespace Mild

variable (hs : s.Mild)
section
include hs

lemma u_sub : ‖s.u - speed‖ < 1 := by
  rw [s.u_eq, add_sub_cancel_left]
  exact hs.good.du.norm.trans_lt (by tfast)

lemma m_norm : ‖s.m‖ ≤ 1 := by
  refine Packet.norm_le fun i x hx => ?_
  have h := (hs.good.m (Frame.z x) x.2).plain x hx ⟨ZNear.refl .., QNear.refl _⟩ i
  rw [Cost.eval_const] at h
  exact h.trans (majorant_le_one ..)

lemma u_nearer : ‖s.u * invSpeed - 1‖ < 1 := nearer hs.u_sub

lemma u_iu : s.u * s.iu = 1 := by
  rw [iu, ← mul_assoc]
  exact Ring.mul_inverse_cancel _ (near_unit hs.u_nearer)

lemma iu_bound : ‖s.iu‖ ≤ 1 :=
  (norm_mul_le_of_le inv_bound (norm_inverse_le hs.u_nearer)).trans (one_mul _).le

end

variable {p : Qpkt} {n : ℕ} {k : ℝ}

/-! ### Slow material derivatives -/

abbrev material (hs : s.Mild) : Gauge qSlab where
  regular := CompactSym s.w
  d := s.mater
  add := CompactSym.add
  neg := CompactSym.neg
  mul := CompactSym.mul
  inverse := CompactSym.inverse
  step := hs.compact_mater
  map_add := Kit.D_add _ _
  leibniz := Kit.D_mul _ _

/-- A test packet has slow *material* derivatives on wake through tier n. -/
abbrev Test (hs : s.Mild) (n : ℕ) (p : Qpkt) (k : ℝ) := Tier n p k hs.material

/-- Those tests we need to bootstrap at each order. -/
structure Tests (hs : s.Mild) (n : ℕ) : Prop where
  lift {f : Ypk} {k} : Tier n f k → hs.Test n (liftQ f) k
  u : hs.Test n s.u 1
  spin : hs.Test n (s.kit.s s.run) 1

lemma zero : hs.Tests 0 := by
  refine ⟨fun h => .mk_zero h.nonneg ?_ (h.vert vert_liftQ).bound,
    .mk_zero zero_le_one hs.compact_u (.of_norm (um_pass hs.u_sub.le norm_speed.le)),
    .mk_zero zero_le_one hs.good.spin_sym (.of_norm (hs.good.s.norm.trans (by tfast)))⟩
  exact Macro.compactLift (hs.narrow.symm ▸ h.macro)

/-- Even *without* spending an order, D costs one: compact estimates
for the free travel derivative, and the slip bound (Ride). -/
lemma cheap (hp : hs.Test n p k) : hs.Test n (s.mater p) k := by
  refine hp.via₁ (fun _ => rfl) fun {p k} h =>
    .mk_zero h.nonneg (hs.material.step h.regular) fun x hx hw => ?_
  let z := Frame.z x
  have b : WOver p 1 (QPatch z x.2) (.const k) :=
    WOver.one_iff.mpr (h.bound.restrict fun _ hy => wakeT_near hy.1 hw)
  have cp : CompactSym s.w p := h.regular
  have small {r : ℝ} (hr : r ≤ 1) : Cost.const (r * k) ≤ Cost.const k :=
    Cost.const_le_const (mul_le_of_le_one_left h.nonneg hr)
  have d := (hs.good.slip (.inl hs.narrow) cp h.nonneg b).mono
    (small ((div_le_one (lt_max_of_lt_left (by tfast))).mpr
      (le_max_of_le_left (by tfast))))
  have t := ((b.bill cp).travel_right hw).mono (small (Fare.right_unit ..))
  have m := d.add_same t
  rw [sub_add_cancel] at m
  exact m.plain x hx ⟨ZNear.refl .., QNear.refl _⟩

namespace Tests

variable {hs} (h : hs.Tests n)
include h

lemma inverse : hs.Test n (Ring.inverse (2 * s.kit.Y)) 1 := by
  apply Tier.inverse _ hs.good.ready.near
  rw [← area_pull]
  exact h.lift (hs.area _)

lemma v : hs.Test n s.v 1 := by
  have hv := h.inverse.times h.spin
  rwa [Kit.s, ← mul_assoc, Ring.inverse_mul_cancel _ (near_unit hs.good.ready.near), one_mul] at hv

lemma angle {f : Ypk} (hf : Macro .narrow f) (hk : 0 ≤ k) :
    hs.Test n (liftQ (da f)) k :=
  h.lift ((da_free hf).mono hk)

lemma next_lift {f : Ypk} (hf : Tier (n+1) f k) : hs.Test (n+1) (liftQ f) k := by
  apply (h.lift hf.prev).bottom.promote
  change hs.Test _ (s.mater _) _
  rw [mater_lift]
  exact ((h.lift hf.prev.dt).add_same (h.u.times (h.lift hf.spend))).add_same
    (h.v.times (h.angle hf.macro hf.spend.nonneg))

lemma iu : hs.Test n s.iu 1 := by
  refine h.u.reciprocal hs.u_iu ?_ hs.iu_bound
  have hi : CompactSym s.w invSpeed := .single .inv
  exact hi.mul ((hs.compact_u.mul hi).inverse hs.u_nearer)

lemma radial : hs.Test n s.rr 1 := by
  have z : hs.Test n s.kit.Z 1 := Z_pull s ▸ h.lift (hs.offset n)
  have i := h.inverse
  have a := i.times (hs.cheap z)
  rw [rr_eq, sq, sq]
  exact ((i.times (hs.cheap (hs.cheap z))).sub_same (a.times a)).sub_same (h.v.times h.v)

lemma step : hs.Tests (n+1) := by
  have g : hs.Test n (liftQ (dz s.drive.dY)) ‖sig‖ :=
    h.lift ((hs.offset (n+1)).spend.mono (mul_one _).le)
  have p := hs.pressure n
  have a0 := norm_nonneg sig
  have r := h.radial
  refine ⟨h.next_lift, h.u.bottom.promote ?_, h.spin.bottom.promote ?_⟩
  · have e : s.mater s.u + s.rr * dz s.kit.Z = -gz (liftQ s.drive.p) :=
      hs.good.horizontal hs.full
    change hs.Test _ (s.mater _) _
    rw [mul_one, eq_sub_of_add_eq e, ← Z_pull, ← vert_liftQ.dz, ← vert_liftQ.gz]
    exact (h.lift p.gz).neg.sub_same (r.times g)
  · have e : s.mater (s.kit.s s.run) + s.rr * da s.kit.Z = -da (liftQ s.drive.p) :=
      hs.good.azimuthal hs.full
    change hs.Test _ (s.mater _) _
    rw [mul_one, eq_sub_of_add_eq e, ← Z_pull, ← vert_liftQ.da, ← vert_liftQ.da]
    exact (h.angle p.macro a0).neg.sub_same (r.times (h.angle (hs.offset n).macro a0))

end Tests

lemma tests (n) : hs.Tests n :=
  Nat.rec hs.zero (fun _ h => h.step) n

/-! ### Testing conservation -/

lemma measure (hp : hs.Test n p k) : Tier 0 (s.meas p) k := by
  have hb := (Over.of_norm hs.m_norm).mul hp.bound
  rw [Cost.const_product, one_mul] at hb
  refine .mk₀ hp.nonneg (hs.narrow ▸ hs.macro_meas hp.regular) (fun y hy hw i =>
    vert_intQ.point _ hy fun x hx _ hz => ?_)
  exact hb x hx (show Frame.z x ∈ wakeT from hz ▸ hw) i

variable [GrateGood]

lemma transfer (hp : hs.Test n p k) : Tier n (s.meas p) k := by
  induction n generalizing p k with
  | zero => exact hs.measure hp
  | succ n ih =>
    -- To price an extra z derivative, apply conservation with the test
    -- divided by axial speed. The t derivative costs σ, and so does D.
    apply (hs.measure hp).promote
    let q := s.iu * p
    have h := hs.tests (n+1)
    have hq := h.iu.times hp
    have hz := hs.conserved q
    rw [show s.u * q = p by rw [← mul_assoc, hs.u_iu, one_mul],
      hs.full, active_false] at hz
    have e : dz (s.meas p) + dt (s.meas q) + da (s.meas (s.v * q)) = s.meas (s.mater q) := by
      rw [add_comm (dz _)]
      exact Pack.ext fun i => TrigonometricField.ext fun x hx => hz i x hx trivial
    change Tier _ (dz _) _
    rw [eq_sub_of_add_eq (eq_sub_of_add_eq e)]
    have m := (hs.measure (h.v.times hq)).macro
    have v := (ih hq.prev).dt
    exact ((ih hq.spend).sub_same ((da_free m).mono v.nonneg)).sub_same v

include hs in
/-- Axial regularity at rate σ, at this point just with unit amplitude. -/
theorem moments (n) :
    Tier n (intQ s.m) 1 ∧
    Tier n (intQ (s.m * s.u)) 1 ∧
    Tier n s.raw 1 := by
  have h := hs.tests n
  refine ⟨?_, hs.transfer h.u, (hs.transfer h.radial).neg⟩
  have a := hs.transfer (h.lift Tier.one)
  rwa [liftQ_one, meas, mul_one] at a

end Mild
end HarmonicTransfer.ElasticDrive.Tick

/-! ## Invariance of slow data -/

namespace HarmonicTransfer
open Analysis.AsymptoticField Ride Packet Filter Topology
open scoped FastPack

variable [Scale]

/-! ### Changing the amplitude -/

/-- With regularity to all orders, we may price just the values.
Interpolate along rightward half-lines (no need to trim wakes). -/
lemma tighten {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
    {a : Tile X} [Panel a] {f : Packet a} {k l : ℝ} (h : ∀ n, Tier n f k) (hl : 0 ≤ l)
    (h0 : Over f (Column wakeT) (.const l)) (n) : Tier n f l := by
  refine ⟨hl, (h 0).macro, fun m _ x hx hw i => ?_⟩
  rw [pd_iter_apply, Cost.eval_const, mul_comm]
  refine TrigonometricField.promote_segment (B := k) (by tfast) (norm_inv sig) ?_ m
  intro t ht _
  let y := x + (t * sig⁻¹) • Frame.ez
  have hy : y ∈ a.dom := by
    simpa [y, Frame.setZ] using Panel.setZ_dom (s := t * sig⁻¹ + Frame.z x) hx
  have wy : y ∈ Column wakeT := by
    apply ZRight.of_le hw
    simp only [y, map_add, map_smul, Frame.z_ez, smul_eq_mul, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg ht (inv_nonneg.mpr (cpowN_pos _).le))
  refine ⟨hy, fun j => ?_, (h0 y hy wy i).trans_eq (Cost.eval_const _ _)⟩
  rw [← pd_iter_apply, mul_comm k]
  exact ((h j).over j le_rfl y hy wy i).trans_eq (Cost.eval_const _ _)

/-! ### Invariant -/

namespace ElasticDrive

omit [Scale] in
lemma k0 : 0 ≤ tierSize := (Real.exp_pos _).le

omit [Scale] in
lemma k1 : tierSize ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)

/-- The stronger row bounds we propagate during iteration. -/
structure Measured (r : Mom) : Prop where
  n (m) : Tier m r.n tierSize
  j (m) : Tier m r.j tierSize
  g (m) : Tier m r.g (‖sig‖ * tierSize)

lemma nil : Measured 0 :=
  ⟨fun _ => Tier.zero.mono k0, fun _ => Tier.zero.mono k0,
    fun _ => Tier.zero.mono (mul_nonneg (norm_nonneg _) k0)⟩

lemma lim {f : ℕ → Mom} {r} (hf : Tendsto f atTop (𝓝 r)) (h : ∀ i, Measured (f i)) :
    Measured r :=
  ⟨fun _ => Tier.limit hf.fst_nhds (Eventually.of_forall fun i => (h i).n _),
    fun _ => Tier.limit hf.snd_nhds.fst_nhds (Eventually.of_forall fun i => (h i).j _),
    fun _ => Tier.limit hf.snd_nhds.snd_nhds (Eventually.of_forall fun i => (h i).g _)⟩

/-- Across all tiers, extract the small amplitude of row fields from
their box bounds (using vanishing of nonzero labels in the wake). -/
lemma nj {f : Ypk} (h : ∀ n, Tier n f 1)
    {C} (hp : WOver f tWeight Set.univ C) (hc : C.lo ≤ tierSize) n :
    Tier n f tierSize := by
  refine tighten h k0 (fun x hx hw i => ?_) n
  rw [Cost.eval_const]
  obtain rfl | hi := eq_or_ne i 0
  · refine (hp.plain x hx trivial 0).trans ?_
    rw [Cost.eval_zero_label]
    exact hc
  · rw [(h 0).macro.wake_zero hi hx hw, norm_zero]
    exact k0

lemma from_base {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
    {a : Tile X} [Panel a] {f : Packet a} {M : ℝ} (hf : Packet.Base f) (h : ‖f‖ ≤ M) (n) :
    Tier n f M := by
  have low {f : Packet a} {M : ℝ} (hf : Packet.Base f) (h : ‖f‖ ≤ M) : Tier 0 f M :=
    .mk₀ ((norm_nonneg _).trans h) (hf.macro _) (.of_norm h)
  induction n generalizing f M with
  | zero => exact low hf h
  | succ n ih =>
    exact (low hf h).promote (ih hf.dz
      (hf.dz_bound.trans (mul_le_mul (by tfast) h (norm_nonneg _) (norm_nonneg _))))

section bank
variable [Base] [Challenge] [KPop] [DPop] [BaseLaw]

lemma free_mass (b n) : Tier n (Base.m b) (Real.exp (-0.2)) :=
  from_base (BaseLaw.m_base b).toBase ((BaseLaw.m_norm b).trans (by tfast)) n

variable [GratingSpectrum]

open Compact in
lemma update [GrateGood]
    {s : Tick} (h : s.Mild) :
    Measured s.out := by
  have m n := (free_mass s.b n).mono (show Real.exp (-0.2) ≤ 1 by tfast)
  constructor
  · refine nj (fun n => ?_) h.n_bound (by tfast)
    change Tier _ (intQ (_ - _)) _
    rw [map_sub]
    exact (h.moments n).1.sub_same ((m n).vert vert_intQ)
  · refine nj (fun n => ?_) h.j_bound (by tfast)
    change Tier _ (intQ (_ - _)) _
    rw [map_sub]
    have u := (Tier.mk₀ zero_le_one macro_speed (.of_norm norm_speed.le)).flat dz_speed n
    exact (h.moments n).2.1.sub_same
      ((((m n).mul u).mono (one_mul _).le).vert vert_intQ)
  · intro n
    -- Interpolate on the raw report *before* pressure reduction.
    have a : Tier (n + 1) s.raw tierSize :=
      nj (fun m => (h.moments m).2.2) h.over_raw (by tfast) _
    rw [s.out_g]
    exact a.spend.reduce a.macro

end bank

/-! ### Around the loop -/

namespace State

variable [Elastic]

structure Straight (s : State) : Prop extends s.Trial false .narrow where
  unforced : s.feed = 0
  measured (b) : Measured (s.rows b)

namespace Straight
variable {s : State} (h : s.Straight)
include h

lemma dY (b n) : Tier n (s.dY b) tierSize := by
  rw [dY.eq_def, h.unforced]
  apply (Tier.zero.mono k0).sub_same
  cases b
  · exact ((((h.measured _).n _).vert (vert_intY _)).vert vert_liftY).add_same
      (((h.measured _).n _).vert (vert_uppY _))
  · exact ((h.measured _).n _).vert (vert_uppY _)

lemma pop (n) : Tier n s.N tierSize :=
  (((h.measured _).n _).vert (vert_intY _)).add_same
    (((h.measured _).n _).vert (vert_intY _))

lemma diY (n) : Tier n s.diY tierSize := by
  rw [State.diY, h.unforced]
  exact (Tier.zero.mono k0).sub_same (h.pop n)

lemma iY (n) : Tier n s.iY 1 :=
  ((Tier.one.smul _).mono (by rw [col_half_norm, one_mul])).add_same
    ((h.diY n).mono k1)

lemma iF (n) : Tier n s.iF tierSize := by
  have j : Tier n s.flux tierSize :=
    (((h.measured _).j _).vert (vert_intY _)).add_same
      (((h.measured _).j _).vert (vert_intY _))
  have v := j.sub_same (((h.pop n).smul U).mono (by tfast))
  have m := (h.pop n).macro
  have f := m.dt.add (m.dz.smul U)
  rw [State.iF, h.unforced]
  exact ((Tier.zero.mono k0).add_same v.mean.gz).sub_same
    ((f.pane.muted ((pane_apply ..).trans (ite_eq_left (map_zero _)))).mono k0)

variable [Vacuum]
variable [ExteriorPotential.API] [ExteriorPotential.WSharpAPI]
  [ElasticLaw] [BoreLaw] [ElasticTiers]

lemma p (b n) : Tier n (s.p b) (‖sig‖ * tierSize) := by
  have ht := h.toTrial.bore
  have d : Tier n s.dip (‖sig‖ * tierSize) := by
    rw [dip, h.unforced]
    simpa only [show (0 : Feed).ip = 0 from rfl, add_zero] using
      BroadInversion.Pressure.pressure_nominal ht.edge.valid h.iY h.iF n
  -- The discrepancy is purely K, absent in wake.
  have bo : Tier n s.bore (‖sig‖ * tierSize) := by
    have m := ht.edge.mismatch.good.macro
    have e : s.mismatch 0 = 0 := by rw [← ht.edge.kp]; classical simp [kp_apply]
    have a := ((m.muted e).mono d.nonneg).add_same d
    rwa [mismatch, sub_add_cancel] at a
  have pad : Tier n s.elastic (‖sig‖ * tierSize) := by
    rw [h.elastic_eq]
    exact ElasticTiers.response (h.rows _) ((h.measured _).n _)
  rw [p.eq_def, h.unforced]
  apply ((Tier.zero.mono d.nonneg).add_same (bo.vert vert_liftY)).add_same
  cases b
  · exact ((h.measured _).g _).vert vert_priY
  · exact (((((h.measured _).g _).vert (vert_intY _)).vert vert_liftY).add_same
      (((h.measured _).g _).vert vert_priY)).add_same pad

end Straight

variable [Base] [Challenge] [KPop] [DPop] [BaseLaw] {s : State}

lemma Straight.area (h : s.Straight) (b n) : Tier n (2 * s.Y b - 1) ‖hM‖ := by
  rw [Y, mul_add, add_sub_right_comm]
  exact (from_base ((Base.two.mul (BaseLaw.Yref_base b)).sub .one)
    (BaseLaw.Yref_close b) n).add_same ((Tier.two.mul (h.dY b n)).mono (by tfast))

variable [Vacuum]
variable [ExteriorPotential.API] [ExteriorPotential.WSharpAPI]
  [ElasticLaw] [BoreLaw] [ElasticTiers] [GratingSpectrum] [Solver] [ActiveLaw]
  [GrateGood]

lemma Straight.step (h : s.Straight) (b) : Measured (s.output false b) := by
  have t := h.toTrial
  refine update (s := s.tick false .narrow b) ?_
  exact {
    toOK := t.tick b
    full := rfl
    narrow := rfl
    area n := by
      have a := ((h.area b n).mono (show ‖hM‖ ≤ 1 by tfast)).add_same .one
      rw [sub_add_cancel] at a
      exact a
    offset n := (h.dY b n).mono k1
    pressure n := (h.p b n).mono (by tfast)
  }

variable [DirectMap] [ActiveCore]

lemma slow (hs : s.Core false .narrow) (hf : s.feed = 0) (n) : s.Slow n := by
  have h : s.Straight := ⟨hs.trial, hf,
    ActiveCore.invariant hs hf Measured nil lim fun t h0 m => Straight.step ⟨t, h0, m⟩⟩
  have total (b) : s.totalMass b = (s.rows b).n + intQ (Base.m b) := by
    rw [← ActiveCore.output hs]
    change intQ _ = intQ (_ - _) + _
    rw [map_sub, sub_add_cancel]
  have hm (b) : (s.totalMass b).YRate :=
    ((ActiveCore.regular hs hf b).kit_rate.m₀.add (ActiveCore.regular hs hf b).run_rate.dm).intQ
  refine ⟨h.diY n, h.iF n, fun b => (h.measured b).n _, fun b => h.dY b _, fun b => h.p b _,
    fun b => h.area b _, fun b => ?_, fun b => ?_, hm⟩
  · rw [total]
    exact (((h.measured b).n _).mono (by tfast)).add_same ((free_mass b _).vert vert_intQ)
  · rw [eq_sub_of_add_eq (total b).symm]
    exact (hm b).sub (BaseLaw.m_YRate b).intQ

end State

end ElasticDrive
end HarmonicTransfer

namespace HarmonicTransfer.ElasticDrive

open Analysis.AsymptoticField

public theorem buildSlow :
    WStep (ElasticTiers ElasticLaw BoreLaw BaseLaw
      ExteriorPotential.API ExteriorPotential.WSharpAPI ActiveLaw
      ActiveCore GrateGood)
      (: SlowLaw) := by
  filter_upwards with p
  intros
  exact ⟨State.slow⟩

end HarmonicTransfer.ElasticDrive

end

end OAI.MathematicalPhysics.NavierStokes
