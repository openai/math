module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.IrisTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.GRatesStaff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OReadBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.LocateProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring

/-!
# Dawn: geometric certification of the microscope

Level, nominal metric, boosted frame and actual meridian axes in a
pocket, plus rendering of the aperture data. Finishes the construction
in `Theory`. This uses the regularity of the marked annulus
(`T.Glide.Ann.Regular`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
noncomputable section

open Mic Geo T.Glide ZoomCalc Ultra
open scoped Matrix ZoomCalc.Fast

variable [Request] [Design] [Forecast]

namespace Mic.IDawn
open scoped XPay

variable [Zoom] (i : Issue)

/-! ## Cost arithmetic -/

abbrev diam := i.y.nextDialPrices.W

theorem pitch_eq : pitch i = Depth.pitch i.y.x := rfl

theorem diam_eq : diam i = Depth.W i.y.x := rfl

/-- Prices include pitch and diameter. -/
local macro "pay " i:ident : tactic =>
  `(tactic| xpay ($i:ident).y.pos [pitch_eq $i, diam_eq $i])

section

theorem pitch_price : ExactPrice (pitch i) i.d.pi := ExactPrice.mon _

theorem diam_pos : 0 < i.d.Hdiam := by
  have e : (0 : ℝ) < c 42 := by xpay []
  have p : 0 < c 42 := by exact_mod_cast e
  exact mul_pos (div_pos (by exact_mod_cast p) zero_lt_two) (mon_pos _)

theorem diam_price : ExactPrice (diam i) i.d.Hdiam := by
  have e : (0 : ℝ) < c 42 := by xpay []
  have p : ExactPrice 0 ((c 42 : K)/2) := by
    simpa only [map_div₀, map_natCast, map_ofNat] using ExactPrice.real
      (div_pos e zero_lt_two).ne'
  simpa only [zero_add] using! p.mul (ExactPrice.mon (diam i))

variable {i} {x y : K4}

theorem close_high (hx : close i 500 x) :
    High (1000*i.cost) (i.ann.level x) := by
  have p : Price 0 (500 + K.real 1) := (Price.ofNat 500).add (Price.real 1)
  exact ((p.mul (diam_price i).price).of_abs_le
    ((hx 1 one_pos).trans (le_abs_self _))).high (by pay i)

variable (h : i.ann.Regular i.cost)
include h

/-! ## Height and nominal metric -/

theorem tube (hx : close i 500 x) : x ∈ i.ann.tube :=
  Cove.tube h ((close_high hx).mono (by pay i))

theorem hol (hx : close i 500 x) : Hol (height i) (disc (radial i) x) := by
  change Hol (fun y => i.ann.level y / i.d.Hdiam) _
  simp only [div_eq_mul_inv]
  exact ((Hol.const _).mul (((h.pitch_reg.hol x (tube h hx)).mono
    (disc_anti (by pay i))).sub (.const _))).mul (.const _)

theorem drift (hy : y ∈ disc (radial i) x) :
    High 0 (height i y - height i x) := by
  rw [height, height, ← sub_div]
  exact ((Spring.level_high h (mem_disc.mp hy)).div (diam_price i).low).mono (by pay i)

theorem az (a b) (x : K4) :
    height i ((Rotate.Iso.az a b).pos x) = height i x := by
  change i.ann.level _ / i.d.Hdiam = i.ann.level _ / i.d.Hdiam
  rw [Rotate.Iso.pos_az_eq, Ann.level, h.pitch_time, h.pitch_rot]
  rfl

theorem nominal [ArcTheory] (hx : close i 500 x) :
    HolAt (Lyre.nominal i.ann) x ∧
    ∀ j, Price (-0.001 * depth i) (difZ (Lyre.nominal i.ann) x (Pi.single j 1)) := by
  have b := tube h hx
  have g : Hol (Lyre.nominal i.ann) (disc i.cost x) := by
    intro γ a e r s
    exact (h.cart_reg.hol x b a e r s).ofK
  refine ⟨⟨_, g⟩, fun j => ?_⟩
  have p : Price 0 (Pi.single j 1 : K4) := by
    intro k
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  exact (g.price_difZ_disc (fun z hz => (h.cart_reg.val x b z hz).cmat)
    mem_disc_self p).mono (by pay i)

/-! ## Pocket axes -/

theorem factor : Price 0 (gram i) := by
  have p := (Spring.unit h).val.mul (pitch_price i).price
  rw [gram, sq]
  exact (p.mul p).mono (by pay i)

theorem unpocket_band {q} (hq : q ∈ i.ann.band) :
    i.ann.unpocket q ∈ i.ann.pocketBand := by
  have lift (u) (g : i.ann.pocket u ∈ i.ann.band) : u ∈ i.ann.pocketBand := g
  apply lift
  rwa [h.pocket_unpocket]

theorem pocket (hx : close i 500 x) :
    ∃ u ∈ i.ann.pocketBand, i.ann.pocketChart u = x := by
  obtain ⟨q, hq, e⟩ := h.onto (tube h hx)
  exact ⟨_, unpocket_band h hq, (congrArg i.ann.chart (h.pocket_unpocket q)).trans e⟩

theorem axes_eq (u) :
    axes i u = i.ann.pocketUnit • mer i.ann u false * wheel i.d.pi := by
  rw [mer, ← Matrix.smul_mul, smul_inv_smul₀ (Spring.low_unit h).ne_zero]
  rfl

variable [StaffTheory] {u : K4}

theorem axes_pocket (hu : u ∈ i.ann.pocketBand) (e : i.ann.pocketChart u = x) :
    axesAt i x = axes i u := by
  let P := fun v => v ∈ i.ann.pocketBand ∧ i.ann.pocketChart v = x
  obtain ⟨hv, ev⟩ := Classical.epsilon_spec (p := P) ⟨u, hu, e⟩
  rw [axesAt, axes_eq h, axes_eq h]
  rw [((StaffTheory.line h).staff hv false).deck hu (ev.trans e.symm)]

theorem fit_pocket (hu : u ∈ i.ann.pocketBand) (e : i.ann.pocketChart u = x) :
    Fit (axesAt i x) (i.ann.gCart x) (gram i) (pitch i) := by
  rw [axes_pocket h hu e, axes_eq h]
  subst x
  have band : i.ann.pocket u ∈ i.ann.band := hu
  have hx := h.toCharted.into band
  have staff := (StaffTheory.line h).staff hu false
  exact Fit.of_meridian (by pay i) (by pay i) (pitch_price i)
    (Spring.unit h).val (Spring.low_unit h) staff.price staff.g_inv
    ((h.cart_reg.val _ hx _ mem_disc_self).mono (by pay i))
    (h.cart_det hx).ne

theorem fit (hx : close i 500 x) :
    Fit (axesAt i x) (i.ann.gCart x) (gram i) (pitch i) := by
  obtain ⟨u, hu, e⟩ := pocket h hx
  exact fit_pocket h hu e

theorem hol_axes (hu : u ∈ i.ann.pocketBand) :
    Hol (axes i) (disc (1000*i.cost) u ∩ i.ann.pocketBand) :=
  (((Hol.const _).smul ((StaffTheory.line h).hol hu false)).mul (.const _)).congr
    (fun v _ => (axes_eq h v).symm)

theorem axes_az (a b) (hx : close i 500 x) :
    axesAt i ((Rotate.Iso.az a b).pos x) = (Rotate.Iso.az a b).m * axesAt i x := by
  obtain ⟨u, hu, rfl⟩ := pocket h hx
  obtain ⟨t, z, e⟩ := Spring.exists_wheel h a b
  rw [e, axes_pocket h ((Peer.of_slide t z).mem hu) (Spring.slide_chart h hu t z),
    axes_pocket h hu rfl, axes_eq h, axes_eq h, ((StaffTheory.line h).staff hu false).slide,
    Spring.wheel_m, ← mul_assoc, Matrix.mul_smul]

variable [ArcTheory]

theorem scene (hx : close i 500 x) : Slit.Scene (radial i) (axesAt i) x := by
  obtain ⟨u, hu, e⟩ := pocket h hx
  have high : High i.cost (u 2) := by
    rw [← Cove.level h hu, e]
    exact (close_high hx).mono (by pay i)
  let point (y : K4) := Spring.patch i.ann (u, y-x)
  have loc y (hy : y ∈ disc (radial i) x) :
      point y ∈ disc (1000*i.cost) u ∩ i.ann.pocketBand ∧
      i.ann.pocketChart (point y) = y := by
    obtain ⟨hv, g, ne⟩ := Spring.patch_lifts h high (mem_disc.mp hy) (by pay i)
    rw [e, add_sub_cancel] at g
    exact ⟨⟨mem_disc.mpr (ne.mono (by pay i)), hv⟩, g⟩
  have f := fit h hx
  refine ⟨by pay i, ?_, fun y hy =>
    (fit_pocket h (loc y hy).1.2 (loc y hy).2).price.mono (by pay i),
    f.det, f.price_inv.mono (by pay i)⟩
  have p : Hol point (disc (radial i) x) := by
    apply ((Spring.patch_rate h).hol (u, 0) ⟨hu, rfl⟩).comp
      ((Hol.const u).pair (Hol.id.sub (.const x)))
    intro y hy
    apply mem_disc.mpr
    simp only [Prod.mk_sub_mk, sub_self, sub_zero]
    exact High.zero.pair ((mem_disc.mp hy).mono (by pay i))
  exact ((hol_axes h hu).comp p fun y hy => (loc y hy).1).congr
    (fun y hy => (axes_pocket h (loc y hy).1.2 (loc y hy).2).symm)

theorem dawn : Dawn i where
  gain_pos := by pay i
  gain_le := by pay i
  toll_le := by pay i
  aperture_le := by pay i
  pitch_small := by pay i
  scale_small := by pay i
  radial_small := by pay i
  width_small := by pay i
  factor := factor h
  diam_pos := diam_pos i
  pocket := pocket h
  axes_pocket _ := axes_pocket h
  fit := fit h
  nominal := nominal h
  scene := scene h
  axes_az := axes_az h
  hol := hol h
  drift _ := drift h
  az := az h

end

/-! ## Rendering -/

def sample (b : Ann ℝ) (x : Vec ℝ) : Vec ℝ := b.unpocket (b.anyRaw x)

def screen (p : Porch) (h : Hall ℝ) (y : Almanac ℝ) : Backdrop where
  height x := h.ann.level x / y.nextDial.Hdiam
  axes x :=
    let s := y.nextDial.pi
    let u := sample h.ann x
    Porch.pocketJac h.ann s u * frame (p.metric h.ann s u) false * wheel s
  gram := (h.ann.pocketUnit * y.nextDial.pi)^2
  r := y.X ^ (-(c 65.5 : ℝ))
  s := y.X ^ (-((y.page.ratio : ℝ) / y.page.v 241.25))

omit [Request] [Design] [Forecast] in
theorem reads_wheel {x : K} {r : Hy ℝ} (h : Reads x r) :
    Reads (wheel x) (wheel r) := by
  intro j k
  simp only [wheel, Matrix.diagonal_apply]
  split
  · fin_cases j
    · exact Reads.one
    · exact h.pow 2
    · exact h
    · exact h
  · exact Reads.zero

variable {i} (h : i.Credible)
include h

theorem read_dial : Dial.Renders i.d i.y₀.nextDial := i.y.reads_nextDial h.page h.x

theorem read_unit : Reads i.ann.pocketUnit i.h₀.ann.pocketUnit :=
  h.link.len.div h.link.a h.regular.a.pos.ne'

theorem read_sample [Locate] {x : K4} (hx : close i 500 x)
    {xr : Hy (Vec ℝ)} (hr : Reads x xr) :
    ∃ u ∈ i.ann.pocketBand, i.ann.pocketChart u = x ∧ Reads u (sample i.h₀.ann xr) := by
  obtain ⟨q, hq, e, r⟩ := h.link.toLink.reads_anyRaw h.regular.toRegular
    (tube h.regular hx) hr
  refine ⟨_, unpocket_band h.regular hq,
    (congrArg i.ann.chart (h.regular.pocket_unpocket q)).trans e, ?_⟩
  have ne := h.regular.pocketUnit_pos.ne'
  intro j
  fin_cases j
  · exact ((r 0).div h.link.red h.regular.red_pos.ne').div (read_unit h) ne
  · exact ((r 1).mul (Reads.ofNat 3)).div (read_unit h) ne
  · exact h.link.a.mul ((r 2).sub h.link.pdag)
  · exact (r 3).mul h.link.a

theorem read_power (p : Menu → ℝ) :
    Reads (mon (i.y.x * p i.menu)) (i.y₀.X ^ (-p i.y₀.page)) := by
  refine (Reads.mon _).congr ?_
  filter_upwards [h.x, h.page] with j hx hp
  rw [hx, hp, stepR_eq, stepR_eq, ← Real.rpow_mul Zoom.pos.le, neg_mul_neg]

variable [StaffTheory] [MeridianTheory] [Locate]

theorem clear [PocketTheory] [TransferTheory] [FilterTheory]
    {p : Porch} (hp : p.Valid) : Clear i (screen p i.h₀ i.y₀) := by
  have s := (read_dial h).pi
  have fee : 1e6*i.cost ≤ pitch i := by
    norm_num; pay i
  have porch := hp.renders h.regular h.link s (pitch_price i) (by pay i) fee
  have hj := Porch.jac h.regular h.link s (pitch_price i) (by pay i) fee
  constructor
  · have rd : Reads i.d.Hdiam i.y₀.nextDial.Hdiam :=
      ((Reads.natCast _).div (Reads.ofNat 2) two_ne_zero).mul (read_dial h).W
    intro x _ xr hr
    exact (h.link.a.mul ((h.link.pitch (Set.mem_univ _) hr).sub h.link.pdag)).div
      rd (diam_pos i).ne'
  · intro x hx xr hr
    obtain ⟨u, hu, e, ur⟩ := read_sample h hx hr
    rw [axes_pocket h.regular hu e]
    have high : High (100*i.cost) (u 2) := by
      rw [← Cove.level h.regular hu, e]
      exact (close_high hx).mono (by pay i)
    exact ((hj high ur).matMul (MeridianTheory.reads_frame
      (porch.metric high ur) (Cove.close h.regular hu) false)).matMul (reads_wheel s)
  · exact ((read_unit h).mul s).pow 2
  · exact read_power h (fun _ => c 65.5)
  · rw [aperture, Slip.f, mul_div_assoc]
    exact read_power h (fun m => (m.ratio : ℝ) / m.v 241.25)

end Mic.IDawn

public theorem iris [ArcTheory] [ElemTheory] [StaffTheory] [MeridianTheory]
    [Locate] [PocketTheory] [TransferTheory] [FilterTheory] : Iris := by
  obtain ⟨p, hp⟩ := Locate.porch
  apply iris_of_dawn (Mic.IDawn.screen p)
  intro _ i h
  exact ⟨Mic.IDawn.dawn h.regular, Mic.IDawn.clear h hp⟩

@[expose] public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.iris

/-! ## Rendering a device -/

namespace Mic

open Lyre Head Avg

variable [E.Size] [Flute]

/-- Real device renderer for transition packets. The scale is
for rendering a Fourier synthesis. -/
def GdeviceR (m : Menu) (h : Hall ℝ) (y : Almanac ℝ) (s : ℝ) : DeviceR (Fin (dim m)) :=
  let r := hazeR h y
  let b := Flute.punch m h.ann y h.mz
  Lucid.Scope.deviceR s (fun k z => r.factor z * period b k) r.χ 0

theorem Glocal.runs [Camera] [Pen.Press] [Heads] [ReadTheory] [Iris]
    [Zoom] {i : Issue} (hc : i.Credible) {b : Skin i.menu} (hb : b.b = i.roll)
    {w : ℝ} {s : Hy ℝ} (hs : RenderCost.Scale s w)
    (price : ∀ k, b.plan.Has k → Price (-w) k)
    (Ω : Port) :
    ((Glocal b).device i i.haze).Runs ((Glocal b).guard i Ω) Ω (GdeviceR i.menu i.h₀ i.y₀ s) := by
  have r := Iris.printed hc
  have h : b.b.Copy i.concert.punch := by rw [hb]; exact hc.receipt.copy
  refine ReadTheory.runs_device hs (fun k hk ki => price k ⟨ki, hk⟩) ?_
    (fun _ _ _ e => r.χ (Set.mem_univ _) e) (fun _ _ _ _ _ _ => Reads.zero)
  intro k n hk z _ zr e
  exact (r.factor (Set.mem_univ _) e).mul
    (reads_period (t := Clock.freqR n) h (fun j => ⟨n j, hk.reads j, .of_forall rfl⟩)).ofK

end Mic
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
