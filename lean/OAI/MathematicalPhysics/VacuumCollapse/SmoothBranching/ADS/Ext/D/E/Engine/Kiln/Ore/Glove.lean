module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Rosin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Day geometry of physical coordinates

For F D5, D7–8, D10.

* Slot positions in the physical cover chart and the Cartesian window.
  They differ in the lens by a fixed translation. This gives a Pose on
  small discs in physical coordinates.
* Coordinates, background metric pullback and price bounds.
* Phases of payers decoded at these positions.

`Pose.Day` includes agenda validity hypotheses. You may keep fixed a
pulse **modulo** integers for scans; changing it by an integer doesn't
affect the activity or enrollment, nor dyes.

`Pose.Posts` is enrollment through the working chart. `Day.printed` and
`Pose.clear` give the hypotheses used by `Rosin` to recover all the
field equations. `Pose.return_printed` is the version for a primary
and return pair, with a cash offset on the return. `Posts.sharp`
is a phase-momentum check used when passing from the slot tests
to the full equations via Bianchi.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora T.Glide
open scoped Matrix Classical

variable [Request] [Design] [Forecast] [E.Size] [Zoom]
variable {b : Book}

variable {o : Office b}

/-- Width of a slot motion. -/
abbrev wash (b : Book) := b.i 50

omit [Size] in
theorem wash_pos (b : Book) : 0 < wash b := by eprice [b.yr.pos]

theorem moderate {s : Show o.toJar} (hs : s.Sound) : s.widths.Moderate b s.x :=
  let hx : s.x ∈ Set.Icc b.blank (0.2*b.d) :=
    ⟨hs.x.1, hs.x.2.trans (by eprice [b.yr.pos])⟩
  ⟨⟨le_trans (by eprice [b.yr.pos]) hx.1, hx.2⟩,
    ⟨le_trans (by eprice [b.yr.pos]) hs.time.1, hs.time.2.trans (by eprice [b.yr.pos])⟩, hx⟩

theorem tracks_wash {s : Show o.toJar} (hs : s.Sound) :
    max s.widths.x (b.clock + s.x) ≤ wash b :=
  max_le (hs.x.2.trans (by eprice [b.yr.pos]))
    ((add_le_add le_rfl hs.x.2).trans (by eprice [b.yr.pos]))

abbrev plate (o : Office b) (c : o.a.Cell) : Pane.Plate :=
  ⟨b.ann, o.a.lamp, o.a.lensAt c, b.d, b.w⟩

/-- Receipts on the ledger through this book, independent of a show. -/
structure Ground [FrameTheory] (o : Office b) where
  sprite : Sprite b o.g
  tests : List Touch.Test
  assay : Assay
  atlas : o.a.Credential sprite assay tests
  geo : o.Geometry
  valid : o.oracle.Valid
  venue (v) {X} (h : b.Lit X) :
    o.oracle.venue ![0,0,v] X = Pane.cm (b.ann.gCart X)
  vac (v) {X} (h : b.Lit X) :
    Raw.E o.oracle.Λ (o.oracle.venue ![0,0,v]) X = 0
  lam : o.oracle.Λ = KC.ofK b.lam

namespace Ground
variable [FrameTheory] (g : Ground o)
include g

theorem ink (c) : (plate o c).Ink where
  regular := g.atlas.ready.regular
  lamp := g.atlas.clear
  lit := g.atlas.lit c
  lifts := g.atlas.view.port.comp (.pair (.const c) .id) (fun _ h => ⟨Set.mem_univ _, h⟩)

theorem law [Pane.Factory] (c) : (plate o c).Law :=
  Pane.Factory.plate (g.ink _)

end Ground

namespace Pose

variable (a : Pose o)

abbrev r (q : K4) := (o.a.lensAt a.c).back (a.p q)
abbrev tag (q : K4) : SeatPoint := (a.sky,a.pulse,a.X q)

theorem fly (p) : b.fly a.sky p = p := by
  simp [Book.fly, sky, slide]
  ext i; fin_cases i <;> rfl

/-- Slot conditions at a point; independent of which domain is used. -/
structure Visit (q : K4) : Prop where
  patch : q ∈ Glass.patch
  shutter : b.Shutter (a.p q)
  pulse : High 0 (a.ξ q - o.a.pulse a.c a.n.job)

/-- A physical region over which to do equations and probes. -/
structure Matinee : Prop where
  place {q} : q ∈ a.S → a.Visit q
  wide {q} : q ∈ a.S → disc (wash b) q ⊆ a.S

variable {a}
theorem Visit.lit {q} (hp : a.Visit q) : b.Lit (a.X q) :=
  ⟨_, hp.shutter, rfl⟩

omit [Request] [Design] [Forecast] [Size] in
theorem dial_eq {x y : K} (h : IntK (x - y)) : dial x = dial y := by
  have h₁ : y.floor + (x-y) ≤ x.floor :=
    ((IntK.floor _).add h).le_floor_iff.mpr (by linarith [K.floor_le y])
  have h₂ : x.floor - (x-y) ≤ y.floor :=
    ((IntK.floor _).sub h).le_floor_iff.mpr (by linarith [K.floor_le x])
  unfold dial; linarith

theorem beat_eq {q} {θ} (h : IntK (θ - (a.d q).2.1)) :
    o.beat (a.sky, θ, a.X q) = o.beat (a.d q) :=
  dial_eq (by simpa only [d, Jar.field, Jar.ring, add_sub_add_right_eq_sub] using h)

omit [Request] [Design] [Forecast] [Size] in
theorem slide_patch {q} (h : q ∈ Glass.patch) (t z) : slide t z q ∈ Glass.patch :=
  ⟨by simpa [slide] using h.1, by simpa [slide] using h.2⟩

variable [FrameTheory] (g : Ground o)
include g

theorem link {q} (hq : q ∈ Glass.patch) :
    o.a.Link a.c a.n.job (a.ξ q) (a.p q) (a.tv 0) q :=
  g.atlas.meter.write _ _ _ hq

theorem port {q} (hq : q ∈ Glass.patch) :
    (o.a.lensAt a.c).port (a.r q) = a.p q :=
  (g.atlas.lit a.c).right (by
    rw [g.atlas.y_eq]
    exact (link (a:=a) g hq).pocket)

/-- A fixed lens translation on this chart. -/
theorem translate (a : Pose o) :
    ∃ t z, ∀ q ∈ Glass.patch, a.r q = slide t z q := by
  obtain ⟨t,z,h⟩ := g.geo.atlas.translate a.c (a.tv 0) 0
  exact ⟨t,z, fun q hq => (congrArg _ (h q).symm).trans ((g.atlas.lit _).left (slide_patch hq ..))⟩

theorem r_patch {q} (hq : q ∈ Glass.patch) : a.r q ∈ Glass.patch := by
  obtain ⟨_,_,h⟩ := a.translate g
  rw [h q hq]; exact slide_patch hq ..

theorem screen {q} (hq : q ∈ Glass.patch) :
    o.a.screen a.c (a.r q) = a.X q :=
  congrArg b.ann.pocketChart (port g hq)

namespace Visit

variable {q} (h : a.Visit q)
include h

theorem beat : o.beat (a.d q) = a.ξ q := by
  rw [d, Jar.field, Jar.ring, Jar.beat]
  dsimp only
  rw [sub_add_cancel]
  exact g.geo.atlas.dial h.pulse

theorem stalls : a.r q ∈ o.a.Stalls a.c :=
  ⟨r_patch g h.patch, by rw [port g h.patch]; exact h.shutter⟩

theorem point : o.Point a.c (a.d q) (a.r q) :=
  ⟨h.stalls g, screen g h.patch⟩

theorem booth : o.booth a.c (a.d q) (a.r q) = a.p q :=
  (a.fly _).trans (port g h.patch)

theorem yaw : IntK ((a.d q).2.1 - a.pulse) := by
  have H := g.geo.seating.yaw a.sky h.shutter
  rw [a.fly] at H
  suffices e : (a.d q).2.1 - a.pulse =
      -(o.yaw a.sky (a.X q) - o.a.lamp.χ (a.p q)) from e.symm ▸ H.neg
  dsimp only [d, Jar.field, Jar.ring, X, Pose.pulse, ξ, Atlas.mark, Atlas.reference,
    Lamp.χ, p, Atlas.send]
  rw [g.atlas.clear.slide_eq]
  ring

end Visit

omit [Request] [Design] [Forecast] [Size] [FrameTheory] g in
theorem patch_disc {q} (hq : q ∈ Glass.patch) : disc 0 q ⊆ Glass.patch := by
  intro q' h'
  have p := (mem_disc.mp h').price
  rw [← sub_add_cancel q' q]
  exact ⟨(p 2).add hq.1, (p 3).add hq.2⟩

theorem r_hol : Hol a.r Glass.patch := by
  obtain ⟨_,_,h⟩ := a.translate g
  exact (Hol.id.add (.const _)).congr (fun q hq => (h q hq).symm)

theorem r_move {q} (hq : q ∈ Glass.patch) {w} (hw : 0 ≤ w) :
    Set.MapsTo a.r (disc w q) (disc w (a.r q)) := by
  intro q' hq'
  obtain ⟨_,_,h⟩ := a.translate g
  rw [h q' (patch_disc hq (disc_anti hw hq')), h q hq, mem_disc, slide, slide,
    add_sub_add_right_eq_sub]
  exact hq'

namespace Visit

variable {q} (h : a.Visit q)
include h

theorem move {q'} (h' : q' ∈ disc (wash b) q) : a.Visit q' := by
  have h0 := disc_anti (wash_pos b).le h'
  have p := patch_disc h.patch h0
  have m := g.geo.layout.neighbors (h.stalls g) (r_move g h.patch le_rfl h0)
  refine ⟨p, port g p ▸ m.1.2, ?_⟩
  rw [← sub_add_sub_cancel (a.ξ q') (a.ξ q) _]
  exact (g.geo.layout.mark h.patch p le_rfl (by eprice [b.yr.pos])
    (disc_anti (by eprice [b.yr.pos]) h')).add h.pulse

theorem patron (z) : o.patron a.c (a.d z) (a.r q) = (a.sky, (a.d z).2.1, a.X q) :=
  congrArg (fun X => (a.sky, (a.d z).2.1, X)) (screen g h.patch)

theorem booth_tuple (θ) : o.booth a.c (a.sky, θ, a.X q) (a.r q) = a.p q :=
  (a.fly _).trans (port g h.patch)

theorem yaw_diff {z} (hz : a.Visit z) : IntK ((a.d z).2.1 - (a.d q).2.1) := by
  rw [← sub_sub_sub_cancel_right _ _ a.pulse]
  exact (hz.yaw g).sub (h.yaw g)

/-- Day pose on the cover chart. The raw clock is only constant modulo
an integer; this leaves beat and the track unchanged. -/
theorem motion {s : Show o.toJar} (hs : s.Sound) {z} (hz : Arc z)
    (hz' : Set.MapsTo z delta (disc (wash b) q)) :
    s.ZoomPose s.day (a.d ∘ z) := by
  have v {t} (ht : t ∈ delta) := h.move g (hz' ht)
  have h0 := v zero_mem_delta
  have w : High 0 (o.beat (a.d (z 0)) - o.a.pulse a.c a.n.job) := by
    rw [h0.beat g]; exact h0.pulse
  have tr := g.geo.weather.small (moderate hs) w (a.r ∘ z)
    (r_hol g hz (fun _ ht => (v ht).patch)) zero_mem_delta (h0.point g)
    (fun _ ht => disc_anti (tracks_wash hs)
      (r_move g h0.patch (wash_pos b).le (by rw [disc_eq (hz' zero_mem_delta)]; exact hz' ht)))
  have be {t} (ht : t ∈ delta) :
      o.beat (o.patron a.c (a.d (z 0)) ((a.r ∘ z) t)) = o.beat ((a.d ∘ z) t) := by
    dsimp only [Function.comp_apply]
    rw [(v ht).patron g, beat_eq ((v ht).yaw_diff g h0)]
  apply g.geo.weather.zoom (w := s.widths) (q := a.r ∘ z)
  -- Via the same constant sky: stage defeq so we never compare the
  -- patrons (repays kernel in private replay).
  have pr : G.Wx.Probe b.ann s.day (fun _ => a.sky)
      ((o.a.lensAt a.c).port ∘ (a.r ∘ z)) := tr.probe
  exact ⟨fun ht => (v ht).point g, tr.arc, pr, tr.beat.congr (fun _ ht => be ht),
    fun t ht => by
      change o.beat ((a.d ∘ z) t) ∈ _
      rw [← be zero_mem_delta, ← be ht]
      exact tr.width ht⟩

theorem also {s : Show o.toJar} (hs : s.Sound) (ad : s.Admission)
    {q'} (h' : q' ∈ disc (wash b) q) : s.Also (a.d q) (a.d q') := by
  obtain ⟨u, hu, p⟩ := mem_disc.mp h'
  let t := mon (u - wash b)
  let v := t⁻¹ • (q' - q)
  let z (r : K) := q + r • v
  have pt := ExactPrice.mon (u - wash b)
  have pv : Price (wash b) v :=
    (pt.inv.price.smul p).mono (by linarith)
  have e : (a.d ∘ z) 0 = a.d q := by simp [z]
  have e' : (a.d ∘ z) t = a.d q' := by
    simp [z, v, smul_smul, mul_inv_cancel₀ (show t ≠ 0 from pt.ne_zero)]
  rw [← e, ← e']
  refine ad.sturdy.pose (h.motion g hs ((Arc.const q).add (.smul .id (.const v))) ?_)
    zero_mem_delta (pt.price.high (sub_pos.mpr hu)) (e.symm ▸ h.lit)
  intro r hr
  apply add_mem_disc
  simpa using (show High 0 r from hr).smul_price pv

end Visit

/-! ## Background pullback -/

abbrev lens (a : Pose o) := plate o a.c

theorem chart {q} (hq : q ∈ Glass.patch) : a.X q = a.lens.chart (a.r q) :=
  (screen g hq).symm

omit g [FrameTheory] in
theorem jac (a : Pose o) (q) : a.J q = a.lens.jac (a.r q) := rfl

theorem M_eq {q} (hq : q ∈ Glass.patch) : a.lens.M (a.r q) = a.lens.M q := by
  obtain ⟨_,_,h⟩ := a.translate g
  rw [h q hq]
  exact (g.atlas.lit a.c).slide_metric hq ..

theorem r_dif [ArcTheory] {q} (hq : q ∈ Glass.patch) (v) : difZ a.r q v = v := by
  obtain ⟨t,z,h⟩ := a.translate g
  have near : a.r =ᶠ[nhdsZ q] (fun q => q + ![t,z,0,0]) :=
    ⟨0, fun _ h' => h _ (patch_disc hq h')⟩
  rw [difZ_congr near, HolAt.id.difZ_add (.const _)]
  simp

section
variable [Pane.Factory]

theorem X_hol {q} (hq : q ∈ Glass.patch) : Hol a.X (disc 0 q) := by
  have f := (g.law a.c).chart.hol _ (r_patch (a := a) g hq)
  exact (f.comp ((r_hol g).mono (patch_disc hq)) (r_move g hq le_rfl)).congr
    fun _ h => (chart g (patch_disc hq h)).symm

theorem X_dif [ArcTheory] {q} (hq : q ∈ Glass.patch) (v) :
    difZ a.X q v = a.J q *ᵥ v := by
  have r0 : HolAt a.r q := ⟨0, (r_hol g).mono (patch_disc hq)⟩
  have c0 : HolAt a.lens.chart (a.r q) :=
    ⟨0, (g.law a.c).chart.hol _ (r_patch g hq)⟩
  have near : a.X =ᶠ[nhdsZ q] (fun x => a.lens.chart (a.r x)) :=
    ⟨0, fun _ h => chart g (patch_disc hq h)⟩
  rw [difZ_congr near, c0.difZ_comp r0, r_dif g hq]
  exact (jac_mulVec c0 v).symm

theorem X_lip {w q q'} (hq : q ∈ Glass.patch) (h' : q' ∈ disc 0 q)
    (p : Price w (q' - q)) :
    Price (w + 0.9*b.d) (a.X q' - a.X q) := by
  have p' := patch_disc hq h'
  rw [chart g p', chart g hq]
  apply (g.law a.c).lip (r_patch g hq) (r_move g hq le_rfl h')
  obtain ⟨_,_,h⟩ := a.translate g
  rw [h q hq, h q' p', slide, slide, add_sub_add_right_eq_sub]
  exact p

omit g [FrameTheory] [Pane.Factory] in
theorem ofKJac (a : Pose o) (q) :
    a.frame.jac q = (a.J q).map (algebraMap K KC) := rfl

theorem Visit.background {q} (h : a.Visit q) :
    a.space.g q = a.frame.metric a.frame.g q := by
  have m : a.lens.M q = (a.frame.u ^ 2)⁻¹ •
      ((a.J q)ᵀ * b.ann.gCart (a.X q) * a.J q) := by
    rw [← M_eq g h.patch, chart g h.patch]
    exact (g.law a.c).metric (r_patch g h.patch)
  let k := algebraMap K KC
  have smul (r) (x : KMat 4 4) : (r • x).map k = k r • x.map k := by
    ext i j : 1
    exact map_mul k r (x i j)
  have bg : a.frame.g (a.frame.φ q) = (b.ann.gCart (a.X q)).map k :=
    g.venue _ h.lit
  change (a.lens.M q).map k = _
  rw [m, smul, Matrix.map_mul, Matrix.map_mul, map_inv₀, map_pow,
    Forge.Frame.metric, bg]
  rfl

theorem Matinee.fits [ArcTheory] (h : a.Matinee) : a.frame.Fits a.space where
  wide := ⟨_, fun _ hq => h.wide hq⟩
  unit := (g.law a.c).unit_pos.ne'
  hol _ hq := ⟨_, X_hol g (h.place hq).patch⟩
  dif _ hq := X_dif g (h.place hq).patch
  det _ hq := (g.law a.c).det (r_patch g (h.place hq).patch)
  gauge _ _ := ⟨⟨_, (g.valid.patch _ _).hol⟩, ⟨_, (g.valid.patch _ _).symm⟩⟩
  negative x _ := by
    simpa [Pose.frame] using (g.valid.patch a.sky (a.X x)).pos
  vacuum _ hq := g.vac _ (h.place hq).lit
  bg := fun _ hq => (h.place hq).background g
  lam := by simp [Pose.frame, space, g.lam]

theorem abs_jac {q} (hq : q ∈ Glass.patch) :
    |(a.J q).det| = a.lens.sign * (a.J q).det := by
  have z := r_patch (a := a) g hq
  let l := a.lens
  let d := (a.J q).det
  let c := K.sqrt (-(l.M (a.r q)).det)
  let k := K.sqrt (-(l.a.gCart (l.chart (a.r q))).det)
  let t := (l.unit ^ 4)⁻¹
  have vs : t*d*k = l.sign*c := (g.law a.c).vol z
  have k0 : k ≠ 0 := by
    have ne : t*d*k ≠ 0 := ((g.law a.c).price_vol z).ne_zero
    exact right_ne_zero_of_mul ne
  have tt : 0 < t := inv_pos.mpr (pow_pos (g.law a.c).unit_pos _)
  have kk : 0 < k := lt_of_le_of_ne (K.sqrt_nonneg _) (Ne.symm k0)
  apply mul_left_cancel₀ tt.ne'
  apply mul_right_cancel₀ kk.ne'
  have e : l.sign = 1 ∨ l.sign = -1 := by unfold Pane.Plate.sign; split <;> simp
  calc
    t * |d| * k = |t*d*k| := by simp [abs_mul, abs_of_pos tt, abs_of_pos kk]
    _ = |l.sign*c| := congrArg _ vs
    _ = l.sign * (l.sign*c) := by
      have cc : 0 ≤ c := K.sqrt_nonneg _
      rcases e with e | e <;> simp [e, abs_of_nonneg cc]
    _ = t * (l.sign * d) * k := by rw [← vs]; ring

theorem hol_jac {q} (hq : q ∈ Glass.patch) :
    Hol a.J (disc (wash b) q) ∧
    Hol (fun u => (a.J u)⁻¹) (disc (wash b) q) ∧
    Hol (fun u => |(a.J u).det|) (disc (wash b) q) := by
  have m := disc_anti (x := q) (wash_pos b).le
  have patch := m.trans (patch_disc hq)
  have h := (r_hol (a := a) g).mono patch
  have move := (r_move (a := a) g hq le_rfl).mono_left m
  have r := r_patch (a := a) g hq
  have j : Hol a.J (disc (wash b) q) := ((g.law a.c).jac.hol _ r).comp h move
  exact ⟨j, ((g.law a.c).inv_jac.hol _ r).comp h move,
    ((Hol.const _).mul j.detZ).congr (fun _ hu => (abs_jac g (patch hu)).symm)⟩

theorem negative {q} (hq : q ∈ Glass.patch) : ((a.space.g q).det).re < 0 := by
  have e : (a.space.g q).det = KC.ofK (a.lens.M q).det :=
    ((algebraMap K KC).map_det _).symm
  rw [e]
  simpa using (g.law a.c).det_M hq

theorem metric {q} (hq : q ∈ Glass.patch) : EE.IsMetric (a.space.g q) := by
  have s : (a.lens.M q).IsSymm := (g.law a.c).symm hq
  refine ⟨s.map _, isUnit_iff_ne_zero.mpr ?_⟩
  intro e
  simpa [e] using negative (a := a) g hq

end

section
omit [Request] [Design] [Forecast] [FrameTheory] [Size] g

abbrev plane : KMat 4 4 := Glass.plane

theorem plane_price : Price 0 plane := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact Price.zero | exact Price.one | exact Price.one.neg

theorem plane_det : plane.det = -1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  change (_ : K)*0*_ + _*0*_ + _*0*_ + (-1 : K)^3 * (-1)*_ = _
  simp only [mul_zero, zero_mul, zero_add]
  rw [Matrix.det_fin_three]
  change (-1 : K)^3 * (-1) * (0*0*0-0*1*0-1*0*0+1*1*(-1)+0*0*0-0*0*(-1)) = -1
  norm_num

theorem det_near [ArcTheory] {M} {p} (hp : 0 < p) (h : Price p (M-plane)) :
    Price p (M.det + 1) := by
  have f : FairZ 0 plane (fun y => y) := FairZ.id le_rfl (by simpa using plane_price)
  have j : FairZ 0 plane (fun y => y.det) := by simpa using f.det
  simpa [plane_det] using j.price_sub (h.high hp) h

end

theorem flat {q} (hq : q ∈ Glass.patch) : Price (0.79*b.d) (a.lens.M q - plane) :=
  (g.atlas.lit a.c).flat hq

theorem M_price {q} (hq : q ∈ Glass.patch) : Price 0 (a.lens.M q) := by
  rw [← sub_add_cancel (a.lens.M q) plane]
  exact ((flat g hq).mono (by eprice [b.yr.pos])).add plane_price

theorem clear [ArcTheory] [Pane.Factory] {s} (h : a.Matinee) (hs : s.Sound) :
    a.Clear s (wash b) where
  valid := g.valid
  fits := h.fits g
  yaw hq := (h.place hq).yaw g
  pos := wash_pos b
  wide _ := h.wide
  motion _ hq := (h.place hq).motion g hs
  hol _ hq _ hz hz' i j :=
    ((g.atlas.lit a.c).hol_metric hz
      (fun _ ht => (h.place (h.wide hq (hz' ht))).patch) i j).ofK
  price _ hq i j := (M_price (a := a) g (h.place hq).patch i j).ofK
  metric _ hq := metric g (h.place hq).patch
  det q hq := by
    have e : (a.space.g q).det = KC.ofK (a.lens.M q).det :=
      ((algebraMap K KC).map_det _).symm
    rw [e, ← KC.ofK_one, ← KC.ofK_add]
    exact (det_near (by eprice [b.yr.pos]) (flat g (h.place hq).patch)).ofK.mono
      (by eprice [b.yr.pos])
  jac _ hq := hol_jac g (h.place hq).patch

  lam := by
    have u : Price (1.9*b.d) a.frame.u := (g.law a.c).unit
    exact (((u.pow 2).mul g.atlas.ready.lam).mono
      (by linarith [wash_pos b, g.atlas.clear.small, g.atlas.clear.nonneg])).ofK
  depth := by
    refine ⟨-(100*b.d), fun q hq => ?_⟩
    have r := r_patch (a := a) g (h.place hq).patch
    have j : Price 0 (a.J q) :=
      (show Price (0.9*b.d) _ from (g.law a.c).price_jac _ r).mono (by eprice [b.yr.pos])
    have le : -(100*b.d) ≤ 0 := by eprice [b.yr.pos]
    exact ⟨j.mono le, (g.law _).price_inv_jac _ r, j.detZ.abs.mono (by simpa using le)⟩

end Pose

/-! ## Fees -/

section
variable (a : Atlas b)
omit [Size]

theorem graver_add (c r x y q) :
    a.graver c r (x+y) q = a.graver c r x q + a.graver c r y q := by
  simp only [Atlas.graver, Atlas.weight, add_dotProduct, mul_add, add_smul]
  rw [← add_add_add_comm, ← smul_add]
  have z : (![] : Fin 0 → K) + ![] = ![] := funext fun i => Fin.elim0 i
  simp only [Matrix.cons_add_cons, add_zero, z]

theorem graver_zero (c r q) : a.graver c r 0 q = 0 := by
  have e := graver_add a c r 0 0 q
  rw [add_zero] at e
  exact (add_left_cancel (e.symm.trans (add_zero _).symm))

theorem bell_put (c r x q) :
    a.bell c (r.put x) q = a.graver c r (r.cap x) q := by
  rw [Atlas.bell, Fintype.sum_eq_single r]
  · rw [Ray.put_apply, ite_eq_left rfl]
  · intro i ne; rw [Ray.put_apply, ite_eq_right ne, graver_zero]

theorem theme_put (c r x ξ p) :
    a.theme c (r.put x) ξ p = a.note c r (r.cap x) ξ p := by
  rw [Atlas.theme, Fintype.sum_eq_single r]
  · rw [Ray.put_apply, ite_eq_left rfl]
  · intro i ne; rw [Ray.put_apply, ite_eq_right ne, Atlas.note, zero_dotProduct]

theorem toll_put (c r x) :
    a.toll c (r.put x) = a.coin c r (r.cap x) := by
  rw [Atlas.toll, Fintype.sum_eq_single r]
  · rw [Ray.put_apply, ite_eq_left rfl]
  · intro i ne; rw [Ray.put_apply, ite_eq_right ne, Atlas.coin, zero_dotProduct]

end

namespace Pose

variable (a : Pose o) {s : Show o.toJar}

/-- Fee-row of an entire slate. -/
def bill : Slate b.page K →+ Row b.page :=
  AddMonoidHom.mk' (fun y =>
    ((wire (o.a.lane a.c a.n.job) y, Slate.copy y),
      fun q => o.a.theme a.c y (a.ξ q) (a.p q),
      a.S.indicator (o.a.bell a.c y),
      o.a.toll a.c y)) (fun x y => by
    refine Prod.ext (Prod.ext (map_add _ _ _) (map_add _ _ _)) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext q
      simp [Atlas.theme, Atlas.note, add_dotProduct, Finset.sum_add_distrib]
    · have u : o.a.bell a.c (x+y) = (fun q => o.a.bell a.c x q + o.a.bell a.c y q) := by
        funext q
        simp [Atlas.bell, graver_add, Finset.sum_add_distrib]
      exact (congrArg a.S.indicator u).trans (Set.indicator_add ..)
    · simp [Atlas.toll, Atlas.coin, add_dotProduct, Finset.sum_add_distrib])

theorem bill_put {r : Ray b.page} {x} (j : r.node.job = a.n.job) (v : r.Visible x) :
    a.bill (r.put x) = a.ray r x := by
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change wire (o.a.lane a.c a.n.job) _ = wire (o.a.lane a.c r.node.job) _
    rw [j]
    rfl
  · funext q
    exact (theme_put ..).trans (by rw [v.eq]; rfl)
  · change a.S.indicator (o.a.bell _ _) = a.S.indicator _
    exact congrArg _ (funext fun q => (bell_put ..).trans (by rw [v.eq]))
  · exact (toll_put ..).trans (by rw [v.eq]; rfl)

theorem bill_hz (y) {q} (hq : q ∈ a.S) :
    (a.bill y).hz q = o.a.bell a.c y q := Set.indicator_of_mem hq _

theorem bill_key (y) :
    (a.bill y).key = (wire (o.a.lane a.c a.n.job) y, Slate.copy y) := rfl

/-- Enrolled slate for the pose. -/
def Posts (s : Show o.toJar) (y : Slate b.page K) :=
  ∀ ⦃q⦄, q ∈ a.S → s.Entry (a.d q) a.c a.n.job (a.bill y).key.1 y

/-- Slightly stronger fee hypothesis than Admission.Curtain: using
patron variables at smaller width, this applies even with delayed echo. -/
def Silk (o : Office b) (s : Show o.toJar) :=
  ∀ ⦃d c j e y q⦄, s.Entry d c j e y → o.Point c d q → Hol
    (fun q' =>
      let d' := o.patron c d q'
      s.dye d' (e,Slate.copy y) * KC.phase (o.a.theme c y (o.beat d') (o.booth c d' q')))
    (disc (wash b) q)

/-- Matinée for a sound show. -/
structure Day (s : Show o.toJar) : Prop extends a.Matinee where
  sound : s.Sound
  admit : s.Admission
  silk : Silk o s
  active {q} : q ∈ a.S → s.Active (a.d q) a.c a.n.job

namespace Posts

variable {a} {y z : Slate b.page K} (h : a.Posts s y)
include h

omit h in
theorem zero (day : a.Day s) : a.Posts s 0 := by
  intro q hq
  rw [map_zero]
  exact .zero (day.active hq)

theorem add (j : a.Posts s z) : a.Posts s (y+z) := by
  intro q hq
  rw [map_add]
  exact (h hq).add (j hq)

theorem neg : a.Posts s (-y) := by
  intro q hq
  rw [map_neg]
  exact (h hq).neg

omit h in
theorem sum {σ : Type} (day : a.Day s) {yy : σ → Slate b.page K} (I : Finset σ)
    (hy : ∀ i ∈ I, a.Posts s (yy i)) :
    a.Posts s (∑ i ∈ I, yy i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (zero day) hy

theorem owned {q} (hq : q ∈ a.S) : y.Owned a.n.job :=
  fun _ hy => ((h hq).witness.hit hy).job

end Posts

variable [FrameTheory] (g : Ground o)
include g
omit [Request] [Design] [Forecast] [Size] [FrameTheory] g in
theorem split {A B : Type} [Arcs A] [Arcs B] {f : A → B → K} (hf : Hol (Function.uncurry f) Set.univ)
    (x) : Hol (f x) Set.univ :=
  hf.comp ((Hol.const x).pair .id) (fun _ _ => Set.mem_univ _)

theorem hit_bill [ArcTheory] (works : o.a.works a.c a.n.job) {y : Slate b.page K}
    (hy : y.Owned a.n.job) {q} (hq : q ∈ Glass.patch) :
    HolAt (a.bill y).phi q ∧
    ∀ v, difZ (a.bill y).phi q v = o.a.bell a.c y q ⬝ᵥ v := by
  have t := split (g.atlas.hol a.c) y
  have ht : HolAt (o.a.tel a.c y) q := ⟨0, t.mono (Set.subset_univ _)⟩
  have eq : (a.bill y).phi =ᶠ[nhdsZ q]
      (fun z => o.a.tel a.c y z + a.tv 0 * o.a.timer a.c y) :=
    ⟨0, fun _ hz => by
      have l := link (a := a) g (patch_disc hq hz)
      exact (((g.atlas.receipt works).ticket hy).listen ..).trans (by rw [l.unroll, l.time])⟩
  refine ⟨(ht.add (.const _)).congr eq.symm, fun v => ?_⟩
  rw [difZ_congr eq, ht.difZ_add (.const _), g.atlas.gradient,
    difZ_const, add_zero]

theorem Posts.bent [ArcTheory] {a : Pose o} (day : a.Day s) {y} (h : a.Posts s y) :
    a.Bent (a.bill y) where
  hol _ hq := (a.hit_bill g (h hq).slot.works (h.owned hq) (day.place hq).patch).1
  grad _ hq := by
    rw [bill_hz _ _ hq]
    exact (a.hit_bill g (h hq).slot.works (h.owned hq) (day.place hq).patch).2

theorem bill_stamp {a : Pose o} (m : a.Matinee) (y) {q} (hq : q ∈ a.S) :
    Hol (a.bill y).hz (disc (wash b) q) :=
  ((g.atlas.hol_bell _).comp ((Hol.const y).pair .id)
      (fun _ _ => Set.mem_univ _)).congr (fun _ hz => (a.bill_hz y (m.wide hq hz)).symm)

theorem slot_wage (hs : s.Sound) {d c j} (act : s.Active d c j) (e) :
    s.wage d e = s.program.wage c j e (o.beat d) (o.here c d) := by
  have ex : ∃ t : o.a.Cell × Job b.page, s.Active d t.1 t.2 := ⟨(c,j),act⟩
  obtain ⟨ec,ej⟩ := g.geo.seating.unique hs hs ex.choose_spec act
  rw [Show.wage, dite_eq_left ex, ec, ej]

variable {a}

theorem dye_eq (hs : s.Sound) {q} (act : s.Active (a.d q) a.c a.n.job)
    {θ} (h : IntK (θ - (a.d q).2.1)) (l) :
    s.dye (a.sky,θ,a.X q) l = s.dye (a.d q) l := by
  have act' : s.Active (a.sky,θ,a.X q) a.c a.n.job :=
    ⟨act.lit, by rw [beat_eq h]; exact act.slot⟩
  unfold Show.dye Show.dyeE
  rw [slot_wage g hs act, slot_wage g hs act', beat_eq h]
  rfl

theorem Posts.washed (day : a.Day s) {y} (h : a.Posts s y) :
    a.Washed s (wash b) (a.bill y) where
  unit _ hq := (day.admit.payable.curtain (h hq)).unit
  ratio q hq := by
    have v := day.place hq
    have f := day.silk (h hq) (v.point g)
    refine (f.comp ((r_hol g).mono (fun _ hz => (day.place (day.wide hq hz)).patch))
      (r_move g v.patch (wash_pos b).le)).congr ?_
    intro z hz
    have vz := day.place (day.wide hq hz)
    have e := vz.yaw_diff g v
    dsimp only
    rw [vz.patron g, dye_eq g day.sound (day.active (day.wide hq hz)) e, beat_eq e,
      vz.booth_tuple g, vz.beat g]
    rfl

theorem Day.printed [ArcTheory] {σ : Type} {y : σ → Slate b.page K}
    (day : a.Day s) (hy : ∀ i, a.Posts s (y i)) :
    a.Printed s (wash b) (fun i => a.bill (y i)) where
  wash I _ := by
    rw [← map_sum]
    exact (Posts.sum day I (fun i _ => hy i)).washed g day
  chord i := (hy i).bent g day
  stamp _ _ := bill_stamp g day.toMatinee _

/-! ## Cash offset -/

variable (a)

/-- The frequency of a cash digit. -/
def jingle (z : K) :=
  o.a.lamp.τ^13 * (o.a.lensAt a.c).tc.frequency b.ann (z * b.mz)

def cash (z : K) : Row b.page :=
  (0, fun q => o.a.bar a.c a.n.job (z*b.mz) (a.ξ q) (a.p q),
    a.S.indicator fun _ => Pi.single 0 (a.jingle z), z*b.mz)

theorem cash_phi (z) {q} (hq : q ∈ Glass.patch) :
    (a.cash z).phi q = a.jingle z * q 0 :=
  congrArg (fun x : K4 => a.jingle z * x 0) (link g hq).unroll

omit [FrameTheory] g in
theorem cash_hz (z) {q} (hq : q ∈ a.S) :
    (a.cash z).hz q = Pi.single 0 (a.jingle z) :=
  Set.indicator_of_mem hq (fun _ => (Pi.single 0 (a.jingle z) : K4))

theorem cash_hol (z) {q} (hq : q ∈ Glass.patch) :
    Hol (a.cash z).phi (disc 0 q) :=
  ((Hol.const _).mul (Hol.id.apply 0)).congr fun _ h =>
    (a.cash_phi g _ (patch_disc hq h)).symm

theorem cash_dif [ArcTheory] (z) {q} (hq : q ∈ Glass.patch) (v) :
    difZ (a.cash z).phi q v = Pi.single 0 (a.jingle z) ⬝ᵥ v := by
  have e : (a.cash z).phi =ᶠ[nhdsZ q] (fun x => a.jingle z * x 0) :=
    ⟨0, fun _ hz => a.cash_phi g _ (patch_disc hq hz)⟩
  have h : HolAt (fun x => x) q := .id
  rw [difZ_congr e, (HolAt.const _).difZ_mul (h.apply 0),
    h.difZ_apply 0]
  simp

theorem cash_bent [ArcTheory] (m : a.Matinee) (z) :
    a.Bent (a.cash z) where
  hol _ hq := ⟨_, a.cash_hol g z (m.place hq).patch⟩
  grad _ hq _ := by rw [a.cash_dif g z (m.place hq).patch, a.cash_hz z hq]

omit [FrameTheory] g in
theorem cash_stamp (m : a.Matinee) (z) {q} (hq : q ∈ a.S) :
    Hol (a.cash z).hz (disc (wash b) q) :=
  (Hol.const _).congr fun _ h => (a.cash_hz z (m.wide hq h)).symm

theorem jingle_price {z} (hz : Price (-b.d) (z*b.cashUnit)) :
    Price 0 (a.jingle z) := by
  have t : Price (13*b.d/5) (o.a.ax a.c) := (g.atlas.tariff.ax _).price
  have e : a.jingle z = (z*b.cashUnit) * o.a.ax a.c := by
    unfold jingle Touch.Chart.frequency Book.cashUnit Atlas.ax Glass.C
    ring
  rw [e]
  exact (hz.mul t).mono (by linarith [g.atlas.tariff.d])

theorem cash_add_washed [ElemTheory] (m : a.Matinee) {z} (hz : Price 0 (a.jingle z))
    {t} (h : a.Washed s (wash b) t) :
    a.Washed s (wash b) (a.cash z + t) := by
  have eq : (a.cash z + t).key = t.key := zero_add _
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rw [eq]; exact h.unit q hq
  have p := (m.place hq).patch
  have pc : Hol (fun x => KC.phase ((a.cash z).phi x)) (disc 0 q) := by
    refine (hol_phase ((a.cash z).phi q)).comp (a.cash_hol g _ p) (fun x hx => ?_)
    rw [a.cash_phi g z (patch_disc p hx), a.cash_phi g z p, mem_disc, ← mul_sub]
    simpa using hz.mul_high ((mem_disc.mp hx).apply 0)
  refine ((h.ratio q hq).mul (pc.mono (disc_anti (wash_pos b).le))).congr ?_
  intro x _
  dsimp only
  rw [eq, mul_assoc, ← KC.phase_add, add_comm (t.phi x)]
  rfl

theorem cash_washed [ElemTheory] (day : a.Day s) {z} (hz : Price 0 (a.jingle z)) :
    a.Washed s (wash b) (a.cash z) := by
  have e := a.cash_add_washed g day.toMatinee hz ((Posts.zero day).washed g day)
  rwa [map_zero, add_zero] at e

theorem return_printed [ArcTheory] [ElemTheory] (day : a.Day s)
    {z} (hz : Price 0 (a.jingle z)) {y} (h : a.Posts s y) :
    a.Printed s (wash b) (fun i : Bool => if i then a.cash z - a.bill y else a.bill y) where
  wash I ne := by
    have all : ∀ I : Finset Bool, I = ∅ ∨ I = {true} ∨ I = {false} ∨ I = {true,false} := by
      decide
    rcases all I with rfl | rfl | rfl | rfl
    · simp at ne
    · simpa [sub_eq_add_neg] using a.cash_add_washed g day.toMatinee hz (h.neg.washed g day)
    · simpa using h.washed g day
    · simpa using a.cash_washed g day hz
  chord
    | false => h.bent g day
    | true => by
      have c := Bent.add (a.cash_bent g day.toMatinee z) (h.neg.bent g day)
      rwa [map_neg, ← sub_eq_add_neg] at c
  stamp i _ hq := by
    cases i
    · exact bill_stamp g day.toMatinee _ hq
    · exact (a.cash_stamp day.toMatinee z hq).sub (bill_stamp g day.toMatinee _ hq)

/-- If a bill cancels on the wire, its whole charge (also the coin and
momentum) agrees with the cash offset. -/
theorem bill_cash [ArcTheory] (m : a.Matinee) (works : o.a.works a.c a.n.job)
    {y : Slate b.page K} (hy : y.Owned a.n.job) (key : (a.bill y).key = 0) :
    a.bill y = a.cash (Slate.cash y) := by
  have rect : Place.rect y = 0 := congrArg (fun t => t.1.1) key
  have copy : Slate.copy y = 0 := congrArg Prod.snd key
  let z := Slate.cash y
  have ep : (a.bill y).phi = (a.cash z).phi := by
    funext q
    change o.a.theme a.c y _ _ = _
    have tz : o.a.theme a.c 0 (a.ξ q) (a.p q) = 0 := by simp [Atlas.theme, Atlas.note]
    rw [(g.atlas.change works hy).copy_free copy, rect, tz, zero_add,
      mul_comm b.mz]
    rfl
  have be {q} (hq : q ∈ Glass.patch) :
      o.a.bell a.c y q = Pi.single 0 (a.jingle z) := by
    ext i
    have e := (a.hit_bill g works hy hq).2 (Pi.single i 1)
    rw [ep, cash_dif _ g z hq] at e
    simpa using e.symm
  refine Prod.ext key (Prod.ext ep (Prod.ext ?_ ?_))
  · change a.S.indicator _ = a.S.indicator _
    exact Set.indicator_congr (fun _ hq => be (m.place hq).patch)

  · change o.a.toll a.c y = z*b.mz
    apply mul_right_cancel₀ (div_ne_zero g.atlas.tariff.unit_low.ne_zero (show (3 : K) ≠ 0 from by norm_num))
    apply mul_right_cancel₀ (g.atlas.tariff.C a.c).ne_zero
    apply mul_right_cancel₀ (pow_ne_zero 13 g.atlas.clear.pos.ne')
    change (o.a.lensAt _).tc.frequency _ _ * _ = _
    rw [g.atlas.toll _ _ 0, be (by constructor <;> exact Price.zero),
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      mul_zero, add_zero, jingle, mul_comm]
    rfl

end Pose

/-! ## Through enrollment: momentum and recovery -/

namespace Pose

variable {a : Pose o} {s : Show o.toJar}

/-- Momentum of the paid row, in the hard base unit. -/
abbrev beat (o : Office b) (t : Row b.page) (q : K4) := o.a.base⁻¹ • t.hz q

/-- Through any nonzero enrollment. In particular in the secular case
we can test with the actual phase momentum and don't need its label
representative to be the same enrollment. In the virtual case we
compare to the canonical representative (the first slate). -/
structure Sharp (a : Pose o) (t : Row b.page) (q : K4) : Prop where
  price : Price (-b.i 21) (beat o t q)
  long : ¬t.key.1.Pole → Low (b.i 21) (beat o t q 0)
  virtual : Price (0.1*b.d)
    (beat o t q - o.a.base⁻¹ • o.a.bell a.c t.key.1.1 q)

theorem Posts.back (day : a.Day s) {y} (h : a.Posts s y) {q} (hq : q ∈ a.S) :
    (Fund.fixed _ (-b.i 3)).Backs y :=
  fun r i => ⟨((h hq).witness.budget r i).int, (day.admit.grammar.price (h hq)).1 r i⟩

theorem Posts.cluster (day : a.Day s) {y} (h : a.Posts s y)
    (ne : (a.bill y).key.1 ≠ 0) {q} (hq : q ∈ a.S) :
    Atlas.Cluster y a.n.job Set.univ :=
  day.admit.grammar.cluster (h hq) (fun e => ne (by rw [e, map_zero]; rfl)) _
    (fun _ _ => Set.mem_univ _)

omit [Size] in
theorem price_slate {y : Slate b.page K} (py : (Fund.fixed _ (-b.i 3)).Backs y) :
    Price (-b.i 4) y :=
  fun r i => (py r i).2.mono (by eprice [b.yr.pos])

theorem bill_ne {y} (ne : (a.bill y).key.1 ≠ 0) :
    (a.bill y).key.1.1 ≠ 0 := by
  intro e
  refine ne (Prod.ext e ?_)
  change o.a.lane a.c a.n.job • (a.bill y).key.1.1 = 0
  rw [e, smul_zero]

theorem Posts.sharp [FrameTheory] [Wire] (g : Ground o)
    (day : a.Day s) {y} (h : a.Posts s y) (ne : (a.bill y).key.1 ≠ 0)
    {q} (hq : q ∈ a.S) : a.Sharp (a.bill y) q := by
  have owns := h.owned hq
  have py := h.back day hq
  have p := (day.place hq).patch
  have w := (h hq).slot.works
  let z := (a.bill y).key.1.1
  have yz := Wire.law.funded_rect py
  have yy := (g.atlas.receipt w).clear owns (price_slate py)
  have zz : o.a.ClearTone a.c z :=
    (g.atlas.receipt w).clear (Wire.law.owned_rect owns) (price_slate yz)
  have d : Price (0.1*b.d) (beat o (a.bill y) q - o.a.blade a.c z) := by
    rw [beat, a.bill_hz _ hq, ← sub_add_sub_cancel _ (o.a.blade a.c y) _]
    exact (yy.bell p).add ((g.atlas.remnant w owns (price_slate py)).mono
      (by eprice [b.yr.pos]))

  have t := (g.atlas.blades w).sharp y (a.bill y).key.1
    (h.cluster day ne hq) (h hq).witness.visible py rfl (bill_ne ne)
  constructor
  · simpa using (d.mono (by eprice [b.yr.pos])).add zz.blade
  · intro pole
    have u : Low (b.i 21) (o.a.blade a.c z 0) := t.long pole
    simpa using u.add ((d 0).high (by eprice [b.yr.pos]))
  · simpa using d.sub (zz.bell p)

end Pose

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore
