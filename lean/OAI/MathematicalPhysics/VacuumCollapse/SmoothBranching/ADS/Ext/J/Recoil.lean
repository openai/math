module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerCard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Estimate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Recovery in the junction

Proof of the recovery estimates in `RecoveryKit`. ADS `jbelt`.

* Light-direction prices. Here we use closeness to plane, in a
  small belt that will suffice for the hard part.
* Costing departures from the pilot on any recovery zone
  (for both early and full recovery).
* Identities for propagation and carrying.
* Hard-part cancellation and geometry for recovery.
* Hard recovery (`hard`), soft recovery (`soft`), provider (`kit`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recoil

set_option autoImplicit false

noncomputable section

section
open scoped XPay

open ZoomCalc Filter
open EE.Spot
open T.Glide (Adapted)
open Raw (PriceOn)
open scoped Matrix

section

variable [Zoom]

/-! ## Near backgrounds -/

section

variable {w b : ℝ} {Ω : Set K4}

theorem price_inv {x : KM} (hp : Price (-w) x) (hd : ExactPrice 0 x.det) :
    Price (-(3*w)) x⁻¹ :=
  (hp.matrix_invZ hd.low).mono (by rw [Fintype.card_fin]; norm_num)

open Logic (PairPay)

theorem inv_pair (hw : 0 ≤ w) {x y : KM} (h : PairPay b (-w) x y)
    (dx : ExactPrice 0 x.det) (dy : ExactPrice 0 y.det) :
    PairPay b (-(7*w)) x⁻¹ y⁻¹ := by
  have i := price_inv h.left dx
  have j := price_inv h.right dy
  have le : -(7*w) ≤ -(3*w) := by linarith only [hw]
  refine ⟨i.mono le, j.mono le, ?_⟩
  have e : x⁻¹ - y⁻¹ = x⁻¹ * ((y - x) * y⁻¹) := by
    rw [sub_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr dy.ne_zero),
      mul_sub, mul_one, ← mul_assoc, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr dx.ne_zero), one_mul]
  rw [e]
  exact (i.mul (h.diff.sub_symm.mul j)).mono (by linarith only)

theorem make_near [ArcTheory] [RawTheory]
    (hw : 0 < w) (hb : 1000 * w ≤ b)
    (thick : ∀ u ∈ Ω, disc w u ⊆ Ω)
    {g : MF} (a : Adapted w Ω g) (pa : ∀ u ∈ Ω, Raw.Patch w g u)
    (det : ∀ u ∈ Ω, ExactPrice 0 (g u).det)
    {h : MF} (t : Adapted w Ω h)
    (sym : ∀ u ∈ Ω, (h u).IsSymm)
    (close : PriceOn Ω b (h - g)) :
    Near Ω g h w b ∧ PriceOn Ω (-(9*w)) (christ h) := by
  have patch (u) (hu : u ∈ Ω) : Raw.Patch w h u := by
    rw [← add_sub_cancel g h]
    exact RawTheory.patch_add (pa u hu) ((t.sub a).hol u hu)
      (fun x hx => (sym x (thick u hu hx)).sub ((pa u hu).symm x hx))
      (close.subset (thick u hu)) (by linarith only [hw, hb])
  have ph : PriceOn Ω (-w) h := fun u hu => (patch u hu).price u (mem_disc_self ..)
  have pg : PriceOn Ω (-w) g := fun u hu => (pa u hu).price u (mem_disc_self ..)
  have pair (u) (hu : u ∈ Ω) : PairPay b (-w) (h u) (g u) :=
    ⟨ph u hu, pg u hu, (close u hu).mono (by linarith only [hw])⟩
  have hd (u) (hu : u ∈ Ω) : ExactPrice 0 (h u).det := by
    rw [← add_sub_cancel (g u).det (h u).det]
    exact (det u hu).add ⟨_, by linarith only [hw, hb], ((pair u hu).det hw.le).diff⟩
  have ga (u) (hu : u ∈ Ω) (i j k) :
      PairPay b (-(9*w)) (christ h u i j k) (christ g u i j k) := by
    have dp (l) : PairPay b (-w - w) (dm h u l) (dm g u l) := by
      refine ⟨dm_price t thick ph u hu l, dm_price a thick pg u hu l, ?_⟩
      have dd := dm_price (F := h - g) (t.sub a) thick close u hu
      rw [dm_sub (nice_at t hu) (nice_at a hu)] at dd
      exact (dd l).mono (by linarith only [hw])
    have qp := inv_pair hw.le (pair u hu) (hd u hu) (det u hu)
    rw [show -(9*w) = 0 + (-(7*w) + (-w - w)) by ring]
    refine (PairPay.refl Logic.price_half).mul (PairPay.sum fun l _ => ?_)
    exact (qp.entry i l).mul ((((dp j).entry k l).add ((dp k).entry j l)).sub ((dp l).entry j k))
  have e : PriceOn Ω (-(9*w)) (christ h) :=
    fun u hu i j k => (ga u hu i j k).left
  have d : PriceOn Ω (b - 1000*w) (christ h - christ g) :=
    fun u hu i j k => (ga u hu i j k).diff.mono (by linarith only [hw])
  refine ⟨⟨patch, ?_, ph.mono (by linarith only [hw]), ?_, hd,
    e.mono (by linarith only [hw]), d, ?_⟩, e⟩
  · exact fun u hu => ⟨nice_at t hu, (disc_mem_nhdsZ w).mono (patch u hu).symm,
      (hd u hu).ne_zero⟩
  · exact fun u hu => (price_inv (ph u hu) (hd u hu)).mono (by linarith only [hw])
  · intro T q pt u hu j
    simp only [Pi.sub_apply, Raw.div, divDen, EE.divDen, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib, ← sub_mul]
    exact Price.sum fun i _ => Price.sum fun k _ => (d u hu j i k).mul (pt u hu i k)

end

/-! ## A stationary marker -/

section

variable {P : Rest} {w : ℝ}

local notation "ι" => algebraMap K KC

theorem det_map (u) : (P.gc u).det = ι (P.g u).det := (RingHom.map_det ..).symm

theorem det_gc (h : P.Valid) (u) : ExactPrice 0 (P.gc u).det := by
  rw [det_map]
  exact (h.det u).ofK

theorem sym_gc (h : P.Valid) : SymF P.gc :=
  fun _ => (h.sym _).map ι

theorem price_gc (u) (h : Price w (P.g u)) : Price w (P.gc u) :=
  fun i j => (h i j).ofK

theorem wide_gc [RawTheory] (h : UniformZ w P.g) : UniformZ w P.gc :=
  h.linear ((Algebra.linearMap K KC).mapMatrix)

theorem patch_gc (h : P.Valid) (hw : 0 ≤ w) (k : UniformZ w P.gc) (u)
    (hp : PriceOn (disc w u) (-w) P.gc) : Raw.Patch w P.gc u where
  nonneg := hw
  hol := k.hol u
  price := hp
  symm x _ := sym_gc h x
  pos := by rw [det_map, KC.neg_re, KC.algebraMap_apply, KC.ofK_re]; exact neg_pos.mpr (h.neg u)
  low := by
    rw [det_map, KC.neg_re, KC.algebraMap_apply, KC.ofK_re]
    exact (h.det u).low.neg.mono hw

theorem sleeve_uniform {A B : Type} [Arcs A] [Reps A B] {g : K4 → A}
    {r v} (h : Sleeve r v g) (hr : r ≤ w) (hv : v ≤ w) :
    UniformZ w g := by
  refine ⟨h.lifts, ?_⟩
  intro u
  rw [show g = fun x => onSlice g (x 2, x 3) from funext fun x => (h.still.section_eq x).symm]
  apply (h.hol (u 2) (u 3)).comp (f := fun x : K4 => (x 2, x 3))
  · exact fun _ hf _ => (hf 2).pair (hf 3)
  · exact fun x hx => ⟨(High.apply hx 2).mono hr, (High.apply hx 3).mono hv⟩

end

variable [Request] [Design] [Forecast]

def Light (s : Stage) (P : Rest) : Prop :=
  ∀ {u}, Price (-radius s) (u 2) →
    let Γ := Raw.gamma P.gc u
    Price (s.fy (-0.001)) Γ ∧
      ∀ i j, Price (s.fy 0.40) (Γ i 1 j) ∧ Price (s.fy 0.40) (Γ i j 1)

/-- Facts on a pilot in Penrose units. -/
structure Key (s : Stage) (P : Rest) : Prop where
  valid : P.Valid
  gaussian : P.Gaussian
  wide : UniformZ (s.fy 10) P.gc
  patch : ∀ u, Raw.Patch (s.fy 10) P.gc u
  light : Light s P

variable {s : Stage}

theorem Key.near [ArcTheory] [RawTheory] {P : Rest} (k : Key s P)
    {Ω : Set K4} {w b : ℝ} (hw : s.fy 10 ≤ w) (hb : 1000 * w ≤ b)
    (thick : ∀ u ∈ Ω, disc w u ⊆ Ω)
    {h : MF} (reg : Adapted w Ω h) (sym : ∀ u ∈ Ω, (h u).IsSymm)
    (close : PriceOn Ω b (h - P.gc)) :
    Near Ω P.gc h w b :=
  (make_near (lt_of_lt_of_le (mul_pos s.weight_pos (by norm_num)) hw)
    hb thick (Chamber.Ticket.unif (k.wide.mono hw)) (fun u _ => (k.patch u).mono hw)
    (fun u _ => det_gc k.valid u) reg sym close).1

/-! ## Making the light price

The only fine geometry needed for recovery.
-/

theorem key [PlaneTheory] [Cal.ZoomTheory] [ArcTheory] [RawTheory]
    [ProfileTheory]
    {G : Rest} (hs : s.Valid) (hg : s.Timber G) :
    Key s (G.pen s.α) := by
  let v := s.fy s.b'
  let y := s.fy ((1 - s.β) / 2)
  let R := radius s
  let z := s.fy 10
  let w := 6*R
  have y0 : 0 ≤ y := by unfold y; xpay s.weight_pos []
  have α : ExactPrice y s.α := .mon y
  have rw0 : 0 < R := mul_pos s.weight_pos (by norm_num)
  have w0 : 0 < w := mul_pos (by norm_num) rw0
  have vgw : v ≤ w := by unfold v w R radius; xpay s.weight_pos []
  have wz : w ≤ z := by unfold w R radius z; xpay s.weight_pos []
  have pl : s.toPlane.Valid v := by
    have e : s.fy s.geom ≤ v := by unfold v; xpay s.weight_pos []
    have pass {f} (h : Plane.Reg f (s.fy s.geom)) : Plane.Reg f v :=
      { h with hol := fun x => (h.hol x).mono (disc_anti e) }
    have g := hs.frame.plane
    exact { g with
      nonneg := g.nonneg.trans e
      A_reg := pass g.A_reg, B_reg := pass g.B_reg, C_reg := pass g.C_reg
      ρ_reg := pass g.ρ_reg, ξ_reg := pass g.ξ_reg }
  let P := s.toPlane.rest
  let Q := G.pen s.α
  have Qc : Q.Coat (v-y) v := pl.fieldTape.coat_pen hg α
  have q := Qc.toValid
  have qw : UniformZ w Q.gc :=
    wide_gc (sleeve_uniform Qc.sleeve ((sub_le_self _ y0).trans vgw) vgw)
  refine ⟨q, ?_, qw.mono wz, ?_, ?_⟩
  · intro x j
    change dilWeight s.α 2 * _ / _ * G.g (dil s.α x) 2 j = _
    rw [hg.gaussian _ _]
    split
    · subst j
      change s.α * s.α / _ * 1 = _
      rw [← sq, div_self (pow_ne_zero _ α.ne_zero), mul_one]
    · rw [mul_zero]
  · have val : Price (-z) Q.g :=
      (pl.fieldTape.global_pen hg y0 α).mono (by unfold z y; xpay s.weight_pos [])
    exact fun _ => patch_gc q (w0.le.trans wz) (qw.mono wz) _
      (fun x _ => price_gc x (val x))
  -- Light comparison with the plane.
  have p : P.Valid := pl.geometry.valid
  have pw : UniformZ w P.gc := wide_gc (pl.geometry.metric_uniform.mono vgw)
  let Ω : Set K4 := {x | Price (-R) (x 2)}
  have thick : ∀ u ∈ Ω, disc w u ⊆ Ω := by
    intro u hu x hx
    have g := (High.apply hx 2).price.mono ((neg_nonpos.mpr rw0.le).trans w0.le)
    change Price _ (x 2)
    rw [← add_sub_cancel (u 2) (x 2)]
    exact Price.add hu g
  have range : R + 6*v < y := by unfold R radius v y; xpay s.weight_pos []
  have tape {x} (hx : x ∈ Ω) :
      Rest.Tape R (y-R-6*v) P Q (G.pen (-s.α)) x :=
    pl.fieldTape.tape_pen hg α le_rfl rw0.le range hx
  let b := s.fy 0.481
  have b₁ : 1000*w ≤ b := by unfold w R radius b; xpay s.weight_pos []
  have b₂ : b ≤ -6*R + (y-R-6*v) := by unfold b R radius y v; xpay s.weight_pos []
  have close : PriceOn Ω b (Q.gc - P.gc) := fun _ hx => (tape hx).gc.gap.mono b₂
  have val {x} (hx : x ∈ Ω) : Price (-w) (P.gc x) := by
    unfold w; rw [← neg_mul]; exact (tape hx).gc.center
  obtain ⟨n, cost⟩ := make_near w0 b₁ thick (Chamber.Ticket.unif pw)
    (fun _ hx => patch_gc p w0.le pw _ fun _ hu => val (thick _ hx hu))
    (fun _ _ => det_gc p _) (Chamber.Ticket.unif qw) (fun _ _ => sym_gc q _) close
  intro u hu
  have bd : s.fy 0.40 ≤ b - 1000*w := by unfold b w R radius; xpay s.weight_pos []
  have pay (i j k) (h0 : s.toPlane.gamma u i j k = 0) :
      Price (s.fy 0.40) (christ Q.gc u i j k) := by
    have d : Price (s.fy 0.40) (christ Q.gc u i j k - christ P.gc u i j k) :=
      (n.christ_diff u hu).mono bd i j k
    have h : Cal.niceM s.toPlane.metric u := Cal.niceM_zoom.mpr (p.reg.holAt u)
    have e : christ P.gc u i j k = _ := (scalarMap_algebraMap K KC).christ_map h i j k
    rwa [e, pl.geometry.christ, h0, map_zero, sub_zero] at d
  exact ⟨(cost u hu).mono (by unfold w R radius; xpay s.weight_pos []),
    fun i j => ⟨pay _ _ _ (s.gamma_one_left u i j), pay _ _ _ (s.gamma_one_right u i j)⟩⟩

/-! ## Translation identity -/

omit [Request] [Design] [Forecast] in
theorem flux [EE.Theory] [Cal.ZoomTheory] {g T : MF} {u : K4} (hg : IsMetricAt g u)
    (hT : Cal.niceM T u) (sym : ∀ᶠ x in Cal.hood u, (T x).IsSymm) (j : Fin 4) :
    (∑ i, dm (fun x => T x * g x) u i i j) =
      EE.pair (T u) (dm g u j) / 2 + ∑ k, Raw.div g T u k * g u k j := by
  let X : K4 → Fin 4 → KC := fun _ => Pi.single j 1
  have v : Cal.niceV X u := fun _ => Cal.nice_const _
  have e : lieCov X g u = dm g u j := by
    ext a b : 1
    simp [lieCov, EE.lieCov, X, dv_const, Pi.single_apply]
  rw [← e, hg.pair_lieCov ⟨hT, sym⟩ v]
  simp only [Matrix.mulVec_mulVec]
  simp only [X, Matrix.mulVec_single_one]
  rw [mul_div_cancel_left₀ _ two_ne_zero]
  exact (sub_add_cancel _ _).symm

/-! ## Carrying operators -/

omit [Request] [Design] [Forecast] in
theorem volume {G : Rest} (hg : G.Valid) : Raw.vol G.gc = G.mu := by
  funext u
  rw [Raw.vol, det_map, KC.algebraMap_apply, ← KC.ofK_neg,
    KC.sqrt_ofK (neg_pos.mpr (hg.neg u))]
  change _ = KC.ofK (K.sqrt |(G.g u).det|)
  rw [abs_of_neg (hg.neg u)]

omit [Request] [Design] [Forecast] in
theorem sqrt_scale {d : K} (hd : 0 < d) (z : KC) :
    KC.sqrt ((d^2 : K) * z) = d * KC.sqrt z := by
  have re : (KC.sqrt ((d^2 : K) * z)).re = d * z.sqrt.re := by
    simp only [KC.sqrt_re, KC.abs_mul, KC.abs_ofK, abs_of_nonneg (sq_nonneg d),
      KC.mul_re, KC.ofK_re, KC.ofK_im, zero_mul, sub_zero, ← mul_add, mul_div_assoc,
      K.sqrt_mul (sq_nonneg d), K.sqrt_sq hd.le]
  ext
  · simp only [re, KC.mul_re, KC.ofK_re, KC.ofK_im, zero_mul, sub_zero]
  · rw [KC.sqrt_im, re]
    simp only [KC.mul_im, KC.ofK_re, KC.ofK_im, zero_mul, add_zero, KC.sqrt_im]
    rw [sq, mul_left_comm (2 : K), mul_assoc, mul_div_mul_left _ _ hd.ne', mul_div_assoc]

variable {c : Chamber} {G : Rest}
local notation "ι" => algebraMap K KC
local notation "f" => c.pen s
local notation "Jc" => EE.Spot.jac KC f
local notation "ν" => ι (c.norm s)
local notation "pull'" => EE.Spot.pull f

theorem lower_map (u) : (c.lower s u).map ι = (Jc u)⁻¹ :=
  (inv_map_field ι (c.boost s u)).symm

theorem pulling (g : MF) : c.pullG s g = fun u => ν • pull' g u := by
  funext u
  rw [IsScalarTower.algebraMap_smul]
  rfl

theorem carrying (T : MF) (u) :
    c.carry s T u =
      (ι (c.tick s u)) • ((Jc u)⁻¹ * T (f u) * ((Jc u)⁻¹)ᵀ) := by
  rw [IsScalarTower.algebraMap_smul, ← lower_map]
  rfl

variable [RoomTheory] (k : c.Proper s G)
include k

theorem chart {u} (hu : u ∈ s.U) : IsChartAt f u :=
  ⟨k.kit.pen_nice hu, k.kit.boost_det hu⟩

theorem norm_ne : ν ≠ 0 := (map_ne_zero _).mpr k.kit.norm_pos.ne'

theorem vol_scale (g : MF) (u) :
    Raw.vol (fun v => ν • g v) u = ν^2 * Raw.vol g u := by
  have d : 0 < c.norm s ^ 2 := pow_pos k.kit.norm_pos _
  rw [Raw.vol, Raw.vol, Matrix.det_smul, Fintype.card_fin, ← mul_neg]
  simpa only [← pow_mul, KC.ofK_pow, KC.algebraMap_apply] using sqrt_scale d (-(g u).det)

theorem vol_unscaled (g : MF) {u} (hu : u ∈ s.U) :
    Raw.vol (pull' g) u = ι (c.tick s u) * Raw.vol g (f u) := by
  have d := k.kit.tick_pos hu
  have e : (Jc u).det ^ 2 = KC.ofK (c.tick s u ^ 2) := by
    rw [det_jac, Room.tick, sq_abs, KC.ofK_pow]
    rfl
  rw [Raw.vol, Raw.vol, pull_det, ← mul_neg, e]
  exact sqrt_scale d _

variable [Cal.ZoomTheory] [EE.Theory]

theorem lin {u} (hu : u ∈ s.U)
    {g h : MF} (hg : IsMetricAt g (f u)) (hh : Cal.niceM h (f u))
    (sym : ∀ᶠ x in Cal.hood (f u), (h x).IsSymm)
    (Λ : KC) :
    Raw.L ((c.norm s : KC)⁻¹ * Λ) (c.pullG s g) (c.pullG s h) u =
      c.carry s (Raw.L Λ g h) u := by
  have v := chart k hu
  rw [Raw.L, pulling, pulling, carrying]
  refine (linDensity_smul_metric (norm_ne k) (hg.pull v).nice Λ _
    (nice_pull v.nice hh) (vol_scale k (pull' g) _)).trans ?_
  exact eq_of_push (v.det_jac_ne KC).isUnit
    (v.linDensity_push hg ⟨hh, sym⟩ Λ (Raw.vol g) _ (vol_unscaled k g hu))

theorem divergence {u} (hu : u ∈ s.U)
    {g T : MF} (hg : IsMetricAt g (f u)) (hT : Cal.niceM T (f u)) :
    Raw.div (c.pullG s g) (c.carry s T) u =
      (c.tick s u) • ((c.lower s u).map ι *ᵥ Raw.div g T (f u)) := by
  have v := chart k hu
  have d := v.nice.jac.det
  obtain ⟨a, e⟩ : ∃ a : KC, ∀ᶠ x in Cal.hood u, ι (c.tick s x) = a * (Jc x).det := by
    change ∃ a : KC, ∀ᶠ x in Cal.hood u, ι |(Cal.Jac f x).det| = _
    rcases lt_or_gt_of_ne v.det_ne with n | p
    · refine ⟨-1, (d.neg.eventually_pos (neg_pos.mpr n)).mono fun x hx => ?_⟩
      rw [abs_of_neg (neg_pos.mp hx), map_neg, det_jac, neg_one_mul]
    · refine ⟨1, (d.eventually_pos p).mono fun x hx => ?_⟩
      rw [abs_of_pos hx, det_jac, one_mul]
  have eq : (fun x => a • pullDen f T x) =ᶠ[Cal.hood u] c.carry s T := by
    filter_upwards [e] with x hx
    rw [carrying, pullDen, smul_smul, hx]
  have n := nice_pullDen v hT
  have h := divDen_linear (g := pull' g)
  rw [Raw.div, pulling, divDen_smul_metric (norm_ne k) (hg.pull v).nice,
    ← h.congr (n.smul (Cal.nice_const a)) eq, h.smul a n, v.divDen_pull hg hT,
    smul_smul, ← Cal.hood_self e, IsScalarTower.algebraMap_smul, lower_map]
  rfl

end

section

variable [Zoom] [ArcTheory] [ElemTheory]

/-! ## The cancellation condition

We encode a hard spectral gap by `Null`: zero axial average at
a slightly enlarged scale with a normalized weight. This form of
the gap costs a small fixed axial integration length in prices,
and is implied by high axial frequency rather directly (Fourier).
-/

omit [ArcTheory] [ElemTheory] in
theorem support (x : K) (h : weight x ≠ 0) : x ∈ unitZ.set := by
  rw [unitZ_set_k]
  constructor
  · by_contra! l
    have e : K.smoothTransition =ᶠ[nhdsZ x] fun _ => 0 := by
      filter_upwards [disc_mem_nhdsZ 0] with y hy
      exact le_antisymm ((K.smoothTransition.monotone
        (show y ≤ y - x by linarith only [l])).trans
        (K.smoothTransition.zero_of_small hy).le)
        (K.smoothTransition.nonneg _)
    exact h ((difZ_congr e _).trans (difZ_const ..))
  · by_contra! r
    have e : K.smoothTransition =ᶠ[nhdsZ x] fun _ => 1 := by
      filter_upwards [disc_mem_nhdsZ 0] with y hy
      refine le_antisymm (K.smoothTransition.le_one _)
        ((K.smoothTransition.one_of_small (a := 1+(y-x)) ?_).symm.le.trans
          (K.smoothTransition.monotone (by linarith only [r])))
      simpa using (show High 0 (y-x) from hy).neg
    exact h ((difZ_congr e _).trans (difZ_const ..))

theorem cost : Price 0 weight := by
  simpa only [add_zero, sub_zero] using! UniformZ.smoothTransition.price_difZ
    (p := 0) (fun x => Price.smoothTransition x) Price.one

variable [TransferTheory] [FilterTheory]

theorem regular : UniformZ 0 weight :=
  UniformZ.smoothTransition.difZ_dir _

variable [IntegrationTheory]

theorem normalized : integralZ unitZ weight = 1 := by
  change integralZ (boxZ 0 1) weight = 1
  rw [integralZ_eq_sub (UniformZ.smoothTransition.lifts.mono (Set.subset_univ _))
    (regular.lifts.mono (Set.subset_univ _))
    (fun x _ => (UniformZ.smoothTransition.holAt x).hasDifZ 1),
    K.smoothTransition.one_of_one_le le_rfl, K.smoothTransition.zero_of_nonpos le_rfl, sub_zero]

theorem mix [GenericTheory] {w : ℝ} {α R : Type} [Reps α R]
    (μ : MeasureZ α) [μ.Finite]
    {f : α → K → KM} (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ))
    (hf : ∀ i ∈ μ.set, Null w (f i)) :
    Null w (fun a => ∫ᶻ i, f i a ∂μ) := by
  have e : LiftsOn (Function.uncurry (fun t i => weight t • f i (mon (-w) * t)))
      (unitZ.set ×ˢ μ.set) :=
    (regular.lifts.comp (.fst .id) (Set.mapsTo_univ ..)).smul
      (hl.comp (.pair (.snd .id) ((LiftsOn.const _).mul (.fst .id)))
        (fun _ h => ⟨h.2, trivial⟩))
  unfold Null
  simp_rw [← integralZ_smul]
  rw [integralZ_swap_finite e]
  exact (integralZ_congr' hf).trans (integralZ_zero _)

theorem wave [FourierTheory] {w : ℝ} (hw : 0 < w) {q : K} (hq : Low 0 q) (A : KM) :
    Null w (fun a => KC.phase (q * a) • A) := by
  let f := fun t => weight t • A
  have hf : UniformZ 0 f := regular.ksmul (.const _)
  have b : BoundSupportZ f := by
    refine ⟨0, fun t ht => ?_⟩
    have h := support t (fun e => ht (by simp [f, e]))
    rw [unitZ_set_k] at h
    exact Price.one.of_le h.1 h.2
  have z : fourierZ f (-(q * mon (-w))) = 0 := by
    by_contra h
    exact (hq.mul (ExactPrice.mon _).low).neg
      (((hol_iff_fourierZ hf.lifts b).mp hf.hol _ h).high (by linarith only [hw]))
  rw [fourierZ_apply, smul_eq_zero] at z
  have t := z.resolve_left (fourierScale_pos K).ne'
  simp only [pairZ_k, neg_mul, neg_neg, mul_assoc, f, smul_comm (KC.phase _) (weight _)] at t
  rw [volumeZ_eq_boxZ (a := 0) (b := 1)] at t
  · exact t
  · exact regular.lifts.smul
      (((LiftsOn.const _).mul ((LiftsOn.const _).mul .id)).phase.smul (LiftsOn.const _))
  · exact fun _ => zero_le_one
  · exact fun x hx => support x (fun e => hx (by rw [e, zero_smul]))

theorem Null.recover [GenericTheory] {w p : ℝ} {f : K → KM} (h : Null w f)
    (lift : Lifts f) {i j} (diff : ∀ t, Price (-w) t → Price p (f t i j - f 0 i j)) :
    Price p (f 0 i j) := by
  have e : (∫ᶻ t, weight t • (f (mon (-w)*t) - f 0) ∂unitZ) = -(f 0) := by
    unfold Null at h
    simp_rw [smul_sub, integralZ_sub, h, integralZ_smul_const, normalized, one_smul, zero_sub]
  rw [← neg_neg (f 0), ← e, Matrix.neg_apply]
  rw [← zero_add p]
  apply Price.neg
  let val : KM →ₗ[K] KC := ⟨⟨fun T => T i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change Price _ (val (∫ᶻ t, weight t • (f (mon (-w)*t) - f 0) ∂unitZ))
  rw [map_integralZ]
  refine price_integralZ_finite (by rw [unitZ_mass]; exact Price.one) ?_ ?_
  · exact ((regular.lifts.mono (Set.subset_univ _)).smul
      ((lift.comp ((LiftsOn.const _).mul .id) (Set.mapsTo_univ ..)).sub (.const _))).entry i j
  · intro t ht
    rw [unitZ_set_k] at ht
    have d := (Price.mon (-w)).mul (Price.one.of_le ht.1 ht.2)
    rw [add_zero] at d
    rw [← zero_add p]
    exact (cost t).smul (diff _ d)

end

/-! ## Geometry: pricing by propagation

* `mv`: integrate between two points.
* `restore`: price a quantity with axial cancellation by pricing
  its axial differences.
* `axial_integrate`: price that quantity from its axial derivative.
* `roll`: price a quantity from its edge data and normal derivative.
* `column`: price a directional derivative from a divergence
  and complementary entries in the same column.
-/

section

variable [Zoom]

def move (u : K4) (i : Fin 4) (t : K) : K4 := u + t • Pi.single i 1

theorem move_lift (u : K4) (i : Fin 4) : Lifts (move u i) :=
  .add (.const _) (.smul .id (.const _))

theorem move_d (u : K4) (i : Fin 4) (a : K) :
    HasDifZ (move u i) a 1 (Pi.single i 1) := by
  simpa only [zero_add, smul_zero, add_zero, one_smul] using!
    (HasDifZ.const u).add ((HasDifZ.id (x := a) (v := 1)).smul (.const (Pi.single i 1)))

theorem mv' [IntegrationTheory] {f f' : K → KC} {p q : ℝ} {a b : K}
    (h : LiftsOn f (Set.uIcc a b))
    (d : ∀ x ∈ Set.uIcc a b, HasDifZ f x 1 (f' x) ∧ Price p (f' x))
    (t : Price q (b - a)) :
    Price (p+q) (f b - f a) := by
  wlog hab : a ≤ b
  · rw [Set.uIcc_comm] at h d
    exact (this h d t.sub_symm (le_of_not_ge hab)).sub_symm
  rcases hab.eq_or_lt with rfl | lt
  · rw [sub_self]
    exact Price.zero
  rw [Set.uIcc_of_le hab] at h d
  refine Cart.price_iff.mpr fun i => ?_
  let L : KC →ₗ[K] K := (LinearMap.proj i).comp Cart.coord.toLinearMap
  change Price _ (L _)
  rw [map_sub]
  obtain ⟨x, hx, e⟩ := mean_valueZ lt (h.linear L) (f' := fun x => L (f' x))
    (fun x hx => (d x (Set.Ioo_subset_Icc_self hx)).1.linear L)
  rw [e]
  exact (Cart.price_iff.mp (d _ (Set.Ioo_subset_Icc_self hx)).2 i).mul t

theorem mv [ArcTheory] [IntegrationTheory]
    {w : ℝ} {Ω : Set K4} {T : MF} (h : Adapted w Ω T)
    {p q : ℝ} {k i j}
    (d : ∀ v ∈ Ω, Price p (dm T v k i j)) {u : K4} {a : K}
    (span : Set.MapsTo (move u k) (Set.uIcc 0 a) Ω) (t : Price q a) :
    Price (p+q) (T (move u k a) i j - T u i j) := by
  have r := h.entry i j
  have e : move u k 0 = u := by simp [move]
  rw [show T u = T (move u k 0) from congrArg _ e.symm]
  exact mv' (f' := fun x => dm T (move u k x) k i j)
    (r.lifts.comp ((move_lift u k).mono (Set.subset_univ _)) span)
    (fun x hx => ⟨(move_d u k x).comp (r.atZ (span hx)), d _ (span hx)⟩) (by rwa [sub_zero])

theorem up_move (u : K4) (t : K) : up u t = move u 1 t := by
  simp only [up, move]
  congr 1
  funext i
  fin_cases i <;> simp [shift4]

theorem up_zero (u : K4) : up u 0 = u := by simp [up_move, move]

theorem up_comm (u : K4) (t a : K) : up (up u t) a = up (up u a) t :=
  add_right_comm ..

theorem up_two (u : K4) (a : K) : up u a 2 = u 2 := by simp [up_move, move]

def raise (T : MF) (a : K) (u : K4) : KM := T (up u a)

theorem dm_raise (T : MF) (a : K) (u : K4) :
    dm (raise T a) u = dm T (up u a) := by
  ext i j k : 2
  refine difZ_congr_line (v := Pi.single i 1) (w := Pi.single i 1)
    (Eventually.of_forall fun t => ?_)
  rw [raise, up, up, add_right_comm]

theorem ad_raise {T : MF} {w : ℝ} {Ω : Set K4} (h : Adapted w Ω T) {a}
    (ha : Set.MapsTo (fun u => up u a) Ω Ω) :
    Adapted w Ω (raise T a) :=
  ⟨h.lifts.comp (.add .id (.const _)) ha,
    fun u hu => (h.hol _ (ha hu)).comp (.add .id (.const _))
      (fun _ hx => by simpa only [mem_disc, up, add_sub_add_right_eq_sub] using hx)⟩

variable [Request] [Design] [Forecast] {s : Stage} {Ω : Set K4}

theorem restore [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    [TransferTheory] [FilterTheory]
    {T : MF} (wide : Adapted (width s) Ω T) (zone : Span s Ω)
    {p : ℝ} {u} (hu : u ∈ Ω)
    (h : Null (width s) (fun a => T (up u a)))
    {i j} (diff : ∀ t, Price (-width s) t → Price p (T (up u t) i j - T u i j)) :
    Price p (T u i j) := by
  rw [← up_zero u]
  refine h.recover (wide.lifts.comp ?_ (fun t _ => zone.axial _ hu _)) ?_
  · rw [show up u = move u 1 from funext (up_move u)]
    exact move_lift ..
  · simpa only [up_zero] using diff

theorem axial_integrate [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    [TransferTheory] [FilterTheory] {T : MF}
    (wide : Adapted (width s) Ω T) (zone : Span s Ω)
    (h : ∀ u ∈ Ω, Null (width s) (fun a => T (up u a)))
    {i j} {p : ℝ} (d : ∀ v ∈ Ω, Price p (dm T v 1 i j)) (u) (hu : u ∈ Ω) :
    Price (p - width s) (T u i j) := by
  refine restore wide zone hu (h _ hu) (fun t ht => ?_)
  rw [up_move]
  exact mv wide d (fun x _ => by rw [← up_move]; exact zone.axial _ hu _) ht

omit [Request] [Design] [Forecast] in
theorem move_update (u : K4) (i) (x) : move u i x = Function.update u i (u i + x) := by
  ext j
  by_cases e : j = i <;> simp [move, e]

theorem roll [ArcTheory] [IntegrationTheory] {w p : ℝ} {T : MF} {e : K}
    (wide : Adapted w Ω T) (zone : Span s Ω) (r : Reaches Ω e) {i j}
    (d : ∀ v ∈ Ω, Price p (dm T v 2 i j))
    (h : ∀ v ∈ Ω, v 2 = e → Price (p + s.fy (-2)) (T v i j))
    (u) (hu : u ∈ Ω) :
    Price (p + s.fy (-2)) (T u i j) := by
  have m : Set.MapsTo (move u 2) (Set.uIcc 0 (e-u 2)) Ω := by
    intro t ht
    rw [move_update]
    apply r _ hu
    rw [Set.mem_uIcc] at ht ⊢
    rcases ht with h₁ | h₁
    · right; constructor <;> linarith only [h₁.1, h₁.2]
    · left; constructor <;> linarith only [h₁.1, h₁.2]
  have b := m Set.right_mem_uIcc
  have f : move u 2 (e-u 2) 2 = e := by simp [move_update]
  have c := zone.short _ b
  rw [f] at c
  have a := (h _ b f).sub (mv wide d m (c.sub (zone.short _ hu)))
  rwa [sub_sub_cancel] at a

omit [Request] [Design] [Forecast] in
theorem column [ArcTheory] {T : MF} {w p : ℝ}
    (wide : Adapted w Ω T) (thick : ∀ u ∈ Ω, disc w u ⊆ Ω)
    {k j} (cross : ∀ i ≠ k, ∀ u ∈ Ω, Price p (T u i j))
    (trace : ∀ u ∈ Ω, Price (p-w) (∑ i, dm T u i i j))
    (u) (hu : u ∈ Ω) :
    Price (p-w) (dm T u k k j) := by
  have h : Price (p-w) (∑ i ∈ Finset.univ.erase k, dm T u i i j) :=
    Price.sum fun i hi => partial_price i (wide.entry i j) thick
      (cross i (Finset.mem_erase.mp hi).1) u hu
  have d := (trace u hu).sub h
  rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_sub_cancel_right] at d

def Off (Ω : Set K4) (p : ℝ) (k : Fin 4) (T : MF) :=
  ∀ u ∈ Ω, ∀ i ≠ k, ∀ j ≠ k, Price p (T u i j)

omit [Request] [Design] [Forecast] in
theorem off {p k T} (h : PriceOn Ω p (keepOff k T)) :
    Off Ω p k T := by
  intro u hu i hi j hj
  simpa [keepOff, hi, hj] using h u hu i j

theorem width_pos : 0 < width s :=
  mul_pos s.weight_pos (by norm_num)

/-! ## Hard recovery

Here we first recover all axial differences B, which inherit the
good divergence of T but also the belt support, cancellation and
better width of H. If we know B through price b, light smallness of
the appropriate connection terms then pays for column traces of B
through a better price (`column_trace`). By the hard tests and a
two-stage axial integration, this improves B itself; the losses
here must be small. This closes a bootstrap. It recovers H via
its cancellation condition again.
-/

omit [Request] [Design] [Forecast] in
theorem div_raise {P : Rest} (h : P.Valid) (T : MF) (a : K) (u : K4) :
    Raw.div P.gc (raise T a) u = Raw.div P.gc T (up u a) := by
  have e : raise P.gc a = P.gc :=
    funext fun x => congrArg (fun M => M.map (algebraMap K KC)) (h.still x 0 a 0 IntK.zero)
  nth_rewrite 1 [← e]
  rw [Raw.div, divDen, christ, dm_raise, dm_raise]; rfl

/-- For the hard axial difference the divergence through price `p`
and hard test give column traces through price `q-width`. -/
theorem column_trace {P : Rest} (h : Light s P) {B : MF}
    (belt : ∀ u ∈ Ω, B u ≠ 0 → Price (-radius s) (u 2))
    {b p q} (div : PriceOn Ω p (Raw.div P.gc B)) (side : Off Ω p 1 B)
    (base : PriceOn Ω b B) (le : q ≤ p) (gain : q ≤ b + 8 * width s)
    (j u) (hu : u ∈ Ω) :
    Price (q - width s) (∑ i, dm B u i i j) := by
  have term (i k) : Price (q - width s) (Raw.gamma P.gc u j i k * B u i k) := by
    by_cases e : B u = 0
    · rw [e, Matrix.zero_apply, mul_zero]; exact Price.zero
    obtain ⟨floor, boost⟩ := h (belt u hu e)
    have g : q - width s ≤ s.fy 0.40 + b := by
      unfold width Params.fy at gain ⊢
      linarith only [gain, s.weight_pos]
    rcases eq_or_ne i 1 with rfl | ni
    · exact ((boost j k).1.mul (base u hu 1 k)).mono g
    rcases eq_or_ne k 1 with rfl | nk
    · exact ((boost j i).2.mul (base u hu i 1)).mono g
    rw [sub_eq_add_neg, add_comm]
    unfold Params.fy at floor
    rw [mul_neg] at floor
    exact (floor j i k).mul ((side u hu i ni k nk).mono le)
  have d := ((div u hu j).mono ((sub_le_self q width_pos.le).trans le)).sub
    (Price.sum (s := Finset.univ) fun i _ =>
      Price.sum (s := Finset.univ) fun k _ => term i k)
  rwa [Raw.div, divDen, EE.divDen, Raw.gamma, add_sub_cancel_right] at d

section

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [TransferTheory] [FilterTheory]

theorem hard_boot {P : Rest} (h : Light s P) (zone : Span s Ω) {p : ℝ} {B : MF}
    (wide : Adapted (width s) Ω B)
    (belt : ∀ u ∈ Ω, B u ≠ 0 → Price (-radius s) (u 2))
    (sym : ∀ u ∈ Ω, (B u).IsSymm)
    (null : ∀ u ∈ Ω, Null (width s) (fun a => B (up u a)))
    (moderate : ∃ b, PriceOn Ω b B)
    (side : Off Ω p 1 B)
    (div : PriceOn Ω p (Raw.div P.gc B)) :
    PriceOn Ω (p - 4 * width s) B := by
  have hw := width_pos (s := s)
  apply Raw.bootstrap _ hw moderate
  intro b base
  let q := min p (b + 8 * width s)
  let r := q - width s - width s
  have qp : q ≤ p := min_le_left ..
  have rq : r ≤ q := by unfold r; linarith only [hw]
  have trace := column_trace h belt div side base qp (min_le_right ..)
  -- First recover through `r` on column `j ≠ 1`.
  have cross (i j) (hj : j ≠ 1) (u) (hu : u ∈ Ω) :
      Price r (B u i j) := by
    rcases eq_or_ne i 1 with rfl | hi
    · exact axial_integrate wide zone null
        (column wide zone.thick
          (fun i hi u hu => (side u hu i hi j hj).mono qp)
          (trace j)) u hu
    · exact (side u hu i hi j hj).mono (rq.trans qp)
  -- Now recover all columns.
  intro u hu i j
  have row (l) (hl : l ≠ 1) (v) (hv : v ∈ Ω) : Price r (B v l j) := by
    rw [(sym v hv).apply]
    exact cross _ _ hl v hv
  refine Price.mono (p := r - width s - width s) ?_ ?_
  · rcases eq_or_ne i 1 with rfl | hi
    · exact axial_integrate wide zone null
        (column wide zone.thick row (fun v hv =>
          (trace j v hv).mono (sub_le_sub_right rq _))) u hu
    · exact (row i hi u hu).mono (by linarith only [hw])
  · unfold r q
    simp only [← min_sub_sub_right]
    exact min_le_min (by linarith only) (by linarith only [hw])

theorem hard {P : Rest} (key : Key s P) (zone : Span s Ω)
    {p w : ℝ} {T H : MF}
    (reg : Adapted w Ω T) (sym : ∀ u ∈ Ω, (T u).IsSymm)
    (moderate : ∃ b, PriceOn Ω b T)
    (split : Split s Ω T H) (side : Off Ω p 1 H)
    (div : PriceOn Ω p (Raw.div P.gc T)) :
    PriceOn Ω (p - 4 * width s) H := by
  intro u hu i j
  refine restore split.adapted zone hu (split.null u hu) (fun a _ => ?_)
  let B := T - raise T a
  have m : Set.MapsTo (fun v => up v a) Ω Ω := fun _ hv => zone.axial _ hv a
  have e (v) (hv : v ∈ Ω) : B v = H v - H (up v a) :=
    sub_eq_sub_iff_sub_eq_sub.mpr (split.stable v hv a).symm
  suffices PriceOn Ω (p - 4 * width s) B by
    have d := this u hu
    rw [e u hu] at d
    exact (d i j).sub_symm
  apply hard_boot key.light zone
  · exact (split.adapted.sub (ad_raise split.adapted m)).congr
      (fun v hv x hx => (e x (zone.thick v hv hx)).symm)
  · intro v hv nz
    by_cases z : H v = 0
    · have n : H (up v a) ≠ 0 := fun q => nz (by rw [e v hv, z, q, sub_zero])
      simpa only [up_two] using split.belt _ (m hv) n
    · exact split.belt _ hv z
  · exact fun v hv => (sym v hv).sub (sym _ (m hv))
  · intro v hv
    have eq (t) : B (up v t) = H (up v t) - H (up (up v a) t) := by
      rw [e _ (zone.axial _ hv _), up_comm v t a]
    unfold Null
    simp only [eq, smul_sub, integralZ_sub]
    exact (congrArg₂ (· - ·) (split.null v hv) (split.null _ (m hv))).trans (sub_zero _)
  · obtain ⟨b, h⟩ := moderate
    exact ⟨b, fun v hv => (h v hv).sub (h _ (m hv))⟩
  · intro v hv i hi j hj
    rw [e v hv]
    exact (side v hv i hi j hj).sub (side _ (m hv) i hi j hj)
  · intro v hv
    unfold B
    rw [div_sub (nice_at reg hv) (nice_at (ad_raise reg m) hv), div_raise key.valid]
    exact (div v hv).sub (div _ (m hv))

end

/-! ## Soft recovery

At this point we can leave behind any fine light geometry and the
splitting; all we need is the soft test on the full T. Gaussian
geometry makes the flux equation for the mixed-index form S of T
again apply in two stages (mixed slots first, then normal-normal),
this time integrating from the edge instead of using cancellation.
The losses may be much larger but we need no longer iterate.
-/

namespace Key

variable {P : Rest} (k : Key s P)
include k

theorem row (u j) : P.gc u 2 j = if j = 2 then 1 else 0 := by
  change algebraMap K KC (P.g u 2 j) = _
  rw [k.gaussian u j]; split <;> simp

theorem col (u i) : P.gc u i 2 = if i = 2 then 1 else 0 := by
  rw [(sym_gc k.valid u).apply, k.row]

theorem mul_inv (u) : P.gc u * (P.gc u)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_gc k.valid u).ne_zero)

theorem inv_off (u) {j} (hj : j ≠ 2) : (P.gc u)⁻¹ 2 j = 0 := by
  have e := congrArg (fun M => M 2 j) (k.mul_inv u)
  simpa [Matrix.mul_apply, k.row, Matrix.one_apply, Ne.symm hj] using e

theorem lower_two (T : MF) (u) (i) : (T * P.gc) u i 2 = T u i 2 := by
  simp [Matrix.mul_apply, k.col]

theorem drow (u j i l) (h : i = 2 ∨ l = 2) : dm P.gc u j i l = 0 := by
  change Cal.D j (fun x => P.gc x i l) u = 0
  rcases h with rfl | rfl
  · simp only [k.row]; exact difZ_const ..
  · simp only [k.col]; exact difZ_const ..

theorem metric (u) : IsMetricAt P.gc u :=
  ⟨Cal.niceM_zoom.mpr (k.wide.holAt u),
    .of_forall (sym_gc k.valid), (det_gc k.valid u).ne_zero⟩

end Key

theorem soft [RawTheory] [Cal.ZoomTheory] [EE.Theory] [ArcTheory] [IntegrationTheory]
    {P : Rest} (k : Key s P) (zone : Span s Ω) {e} (reach : Reaches Ω e)
    {w p : ℝ} (hw : s.fy 10 ≤ w) {T : MF}
    (reg : Adapted w Ω T) (sym : ∀ u ∈ Ω, (T u).IsSymm)
    (side : Off Ω (p-w) 2 T)
    (edge : ∀ u ∈ Ω, u 2 = e → ∀ j, Price p (T u 2 j))
    (div : PriceOn Ω p (Raw.div P.gc T)) :
    PriceOn Ω (p - 10000 * w) T := by
  have lw : width s ≤ w := (show width s ≤ s.fy 10 by
    unfold width; xpay s.weight_pos []).trans hw
  have w0 := lt_of_lt_of_le width_pos lw
  have h₂ : -w ≤ s.fy (-2) := (neg_le_neg hw).trans (by xpay s.weight_pos [])
  have thick : ∀ u ∈ Ω, disc w u ⊆ Ω :=
    fun u hu => (disc_anti lw).trans (zone.thick u hu)
  let S := T * P.gc
  have gr : Adapted w Ω P.gc := Chamber.Ticket.unif (k.wide.mono hw)
  have g (u) : Price (-w) (P.gc u) :=
    ((k.patch u).price _ (mem_disc_self ..)).mono (neg_le_neg hw)
  have dg := dm_price gr thick (fun u _ => g u)
  have wide : Adapted w Ω S := reg.mul gr
  -- Traces from the translation identity. The normal row/column
  -- of the metric is constant.
  have trace (j u) (hu : u ∈ Ω) :
      Price (p - 3*w) (∑ i, dm S u i i j) := by
    have f : (∑ i, dm S u i i j) = _ := flux (k.metric u) (nice_at reg hu)
      ((disc_mem_nhdsZ w).mono fun v hv => sym v (thick u hu hv)) j
    rw [f]
    apply Price.add
    · rw [div_eq_mul_inv, show p - 3*w = (p - w) + (-w - w) + 0 by ring]
      apply Price.mul
      · refine Price.sum fun i _ => Price.sum fun l _ => ?_
        by_cases h : i = 2 ∨ l = 2
        · rw [k.drow u j i l h, mul_zero]
          exact Price.zero
        · exact (side u hu i (not_or.mp h).1 l (not_or.mp h).2).mul (dg u hu j i l)
      · simpa only [EE.half, map_inv₀, map_ofNat] using Logic.price_half
    · exact Price.sum fun i _ =>
        ((div u hu i).mul (g u i j)).mono (by linarith only [w0])
  have rear (j u) (hu : u ∈ Ω) (endpt : u 2 = e) :
      Price (p - w) (S u 2 j) := by
    rw [show S u = _ from Pi.mul_apply T P.gc u, Matrix.mul_apply, sub_eq_add_neg]
    exact Price.sum fun i _ => (edge u hu endpt i).mul (g u i j)
  have recover {j q} (le : q ≤ p - 2*w)
      (cross : ∀ i ≠ 2, ∀ u ∈ Ω, Price q (S u i j)) (u) (hu : u ∈ Ω) :
      Price (q - 2*w) (S u 2 j) := by
    have h : s.fy (-2) ≤ 0 := by xpay s.weight_pos []
    have d := column wide thick cross (fun v hv => (trace j v hv).mono (by linarith only [le]))
    exact (roll wide zone reach d
      (fun v hv he => (rear j v hv he).mono (by linarith only [le, h, w0]))
      u hu).mono (by linarith only [h₂])
  -- Mixed entries, then the normal-normal entry.
  have mixed_s (j) (hj : j ≠ 2) (u) (hu : u ∈ Ω) :
      Price (p - 2*w - 2*w) (S u 2 j) := by
    refine recover le_rfl ?_ u hu
    intro i hi v hv
    rw [show S v = _ from Pi.mul_apply T P.gc v, Matrix.mul_apply,
      show p - 2*w = (p-w) + (-w) by ring]
    refine Price.sum fun l _ => ?_
    rcases eq_or_ne l 2 with rfl | hl
    · rw [k.row, ite_eq_right hj, mul_zero]; exact Price.zero
    · exact (side v hv i hi l hl).mul (g v l j)
  have mixed (j) (hj : j ≠ 2) (u) (hu : u ∈ Ω) :
      Price (p - 7*w) (T u 2 j) := by
    have t : T u = S u * (P.gc u)⁻¹ := by
      rw [show S u = _ from Pi.mul_apply T P.gc u, mul_assoc, k.mul_inv, mul_one]
    rw [t, Matrix.mul_apply, show p - 7*w = (p - 2*w - 2*w) + (-(3*w)) by ring]
    refine Price.sum fun l _ => ?_
    rcases eq_or_ne l 2 with rfl | hl
    · rw [k.inv_off u hj, mul_zero]; exact Price.zero
    · exact (mixed_s l hl u hu).mul (price_inv (g u) (det_gc k.valid u) l j)
  have cross (i) (hi : i ≠ 2) (u) (hu : u ∈ Ω) :
      Price (p - 7*w) (S u i 2) := by
    unfold S
    rw [k.lower_two, (sym u hu).apply]
    exact mixed i hi u hu
  intro u hu i j
  rcases eq_or_ne j 2 with rfl | hj
  · rw [← k.lower_two T u]
    rcases eq_or_ne i 2 with rfl | hi
    · exact (recover (by linarith only [w0]) cross u hu).mono (by linarith only [w0])
    · exact (cross i hi u hu).mono (by linarith only [w0])
  · rcases eq_or_ne i 2 with rfl | hi
    · exact (mixed j hj u hu).mono (by linarith only [w0])
    · exact (side u hu i hi j hj).mono (by linarith only [w0])

end

/-! ## Provider -/

public theorem kit [RoomTheory] [Cal.ZoomTheory] [EE.Theory]
    [PlaneTheory] [RawTheory]
    [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory]
    [GenericTheory] [FilterTheory] [TransferTheory]
    [ProfileTheory] :
    RecoveryKit where
  flux := fun hg => flux hg
  null_phase := fun hw => wave hw
  null_integral := fun μ => mix μ
  volume := fun hg => volume hg
  uniform := fun hs hg => ⟨(key hs hg).wide, (key hs hg).patch⟩
  near := fun hs hg => (key hs hg).near
  light := fun hs hg => (key hs hg).light
  inside := fun k => Basin.cradle_inside k
  carry_div := fun k => divergence k
  carry_lin := fun k => lin k
  recover := by
    intro _ _ _ _ s G hs hg Ω z e reaches w hw T H reg sym moderate split p side test edge div
    have k := key hs hg
    have a := hard k z reg sym moderate split (off test) div
    refine soft k z reaches hw reg sym ?_ edge div
    intro u hu i hi j hj
    have e : Price p (T u i j - H u i j) := off side u hu i hi j hj
    have le : 4 * width s ≤ w := (show 4 * width s ≤ s.fy 10 by
      unfold width; xpay s.weight_pos []).trans hw
    rw [← sub_add_cancel (T u i j) (H u i j)]
    exact ((e.mono (sub_le_self _ (mul_nonneg (by norm_num) width_pos.le))).add
      (a u hu i j)).mono (sub_le_sub_left le _)

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Recoil.kit
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recoil
