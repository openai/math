module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Copper.Backend.KSlotTower
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Aperture coefficients as dormant waves

Continuing the proof of `CopperTheory` (bchirp). Here is how the
stock of geometry factors shows up as retarded coefficients (so
also dormant waves). Includes in particular

* the fringe (and also the glow, for the seed);
* the pose menu (for gilding and physical
  differentiation), as multipliers through the aperture;
* reading a thermal coefficient at a lower ticket;
* the test for transmission through earlier charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Copper.Backend

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- We work in one context throughout.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open DSL ZoomCalc ChirpPair Context

variable [Zoom] [Context]

/-! ## Horizontal width criterion

The post grammar *in a fixed grade* has a good local width near
the wing. It is important that this covers also fields of higher
degree, not just geometry coefficients.

Besides use for the pigment admission, this observation means we
needn't do detailed horizontal width accounting here, e.g., when
dissecting a test for an earlier chart (which could have a critical
denominator).
-/

theorem flare_near {n} {x y : K} (hx : flare n x = 1) (hy : Near 0 x y) :
    flare n y ≠ 0 := by
  have h := mem_disc.mp (((flare_uniform n).hol _).mapsTo_disc
    (fun _ _ => flare_price ..) hy)
  rw [hx] at h
  simpa only [add_sub_cancel] using (ExactPrice.one.add h).ne_zero

theorem hol_supported {X : Type}
    [AddCommGroup X] [Prices X] [PriceGroup X] [Arcs X]
    {d} {f : X → KC} (h : ∀ x, f x ≠ 0 → Hol f (disc d x)) (x) :
    Hol f (disc d x) := by
  by_cases e : ∃ y ∈ disc d x, f y ≠ 0
  · obtain ⟨y,hy,hne⟩ := e
    rw [← disc_eq hy]
    exact h y hne
  · push Not at e
    exact (Hol.const 0).congr fun y hy => (e y hy).symm

namespace Port
variable (p : Port)

def embark (b : β) (x : Horizontal) : Clk × Spec × K4 :=
  (x.1, Chart.embark (p.pal.chart b) x.2)

theorem b_le : o.gear.b ≤ fee 299 := by penfee [badged.b]

theorem embark_hol (b x) : Hol (p.embark b) (disc (fee 299) x) :=
  (UniformZ.id.fst.pair (easyId.snd.pre ((p.vision.chart b).embark.mono' b_le))).hol x

theorem embark_maps {b} {x : Horizontal} (h : Visible ((p.wing (b,x.2.1)).chart.light x.2.2)) :
    Set.MapsTo (p.embark b) (disc (fee 299) x) (disc (fee 0) (p.embark b x)) :=
  fun _ hy => ((near hy).fst.mono (by penfee [])).pair
    (near ((p.vision.chart b).maps_embark badged.b h
      ((near hy).snd.mono (by penfee [badged.b]))))

theorem horizontal {d Y z} (hd : d ∈ B.D) (ha : p.Admit d Y z) (b) (x : Horizontal)
    (h : (p.wing (b,x.2.1)).Lit x.2.2) :
    Hol (fun y => Y.showAt b (z,y)) (disc (fee 299) x) := by
  have hv := visible_iff.mpr h
  have pad := (p.wing_rich (b,x.2.1)).chart.pad_at hv.pos
  unfold Wing.Lit at h
  obtain ⟨n, hn⟩ := hv
  obtain ⟨f,hf,read⟩ := ha (n+1)
  have ho := input.opened hd hf b x.1 x.2.1 _ (.inr ⟨p.e,pad.symm ▸ h⟩)
  refine (ho.comp (p.embark_hol b x) (p.embark_maps (b := b) (x := x) ⟨n,hn⟩)).congr fun y hy => ?_
  have dxy := (near hy).snd
  have m := (p.varies b).motion h (dxy.mono b_le) (mem_disc.mp dxy).price
  exact (read b y.1 y.2.1 y.2.2 (flare_near (flare_next hn)
    (m.light.high (by penfee [badged.b])))).symm

theorem ret_supported {d} {Y : Panel} (hd : d ∈ B.D)
    (ha : ∀ z, p.Admit d Y z) (hl : Hull.Good Y.showAt)
    (hs : ∀ c θ z a, Y c θ z a ≠ 0 → (p.wing c).Lit a)
    (hv : ∀ c θ z a, Y c θ z a ≠ 0 → Hol (fun y => Y c θ y a) (disc p.u z)) :
    p.Ret d Y := by
  refine p.ret_intro ha hl fun b z x => hol_prod (fun z' _ => ?_) (fun y _ => ?_)
  · exact hol_supported (fun y h =>
      p.horizontal hd (ha z') b y (hs (b,y.2.1) _ _ _ h)) x
  · exact hol_supported (fun z' h => hv (b,y.2.1) y.1 z' y.2.2 h) z

/-! ## Some stock for the wing

Offset-independent, usable on the whole chart.
-/

abbrev RackBase := Spec × Coord K

theorem base_launch : Easy (fun x : RackBase => (x.1, x.2.1)) :=
  easyId.fst.pair easyId.snd.fst

theorem ret_p (i j) : p.Ret 0 (fun c _ _ a => (p.wing c).p a.1 i j) :=
  p.ret_flat b_le ((p.stocked.p i j).mono p.air) fun b =>
    base_launch.pre ((p.wing_qual b).p.entry i j).ofK

theorem ret_q (i j) : p.Ret 0 (fun c _ _ a => (p.wing c).q a.1 i j) :=
  p.ret_flat b_le ((p.stocked.q i j).mono p.air) fun b =>
    base_launch.pre ((p.wing_qual b).q.entry i j).ofK

theorem slice_dif {X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
    {f : Spec → X → K} {w} (h : UniformZ w (Function.uncurry f)) (u) :
    UniformZ w (fun x : Spec × X => difZ (f x.1) x.2 u) := by
  refine Eq.mp (congrArg (UniformZ w) (funext fun x => ?_)) (h.difZ_dir (0,u))
  exact difZ_congr_line (Filter.Eventually.of_forall fun t => by
    change f (x.1 + t • 0) _ = _
    rw [smul_zero, add_zero]
    rfl)

theorem ret_theta (u) :
    p.Ret 0 (fun c _ _ a => (difZ (p.wing c).theta a.1 u : K)) :=
  p.ret_flat b_le ((p.stocked.theta u).mono p.air) fun b =>
    base_launch.pre (slice_dif (f := fun v => (p.wing (b,v)).theta)
      (p.wing_qual b).theta u).ofK

theorem ret_fine (u) :
    p.Ret 0 (fun c _ _ a => (difZ (p.wing c).fine a.1 u : K)) :=
  p.ret_flat b_le ((p.stocked.fine u).mono p.air) fun b =>
    base_launch.pre (slice_dif (f := fun v => (p.wing (b,v)).fine)
      (p.wing_qual b).fine u).ofK

theorem ret_dif {f : Case → Coord K → K}
    (ha : p.pal.Allows p.A (fun b x => f (b,x.1) x.2))
    (hu : ∀ b, UniformZ o.gear.b (fun x : RackBase => f (b,x.1) x.2))
    (u) : p.Ret 0 (fun c _ _ a => (difZ (f c) a u : K)) := by
  have ha' : p.pal.Allows p.A (fun b x => (difZ (f (b,x.1)) x.2 u : K)) := by
    refine Eq.mp (congrArg _ (funext fun b => funext fun x => ?_)) (p.access.diff ha u)
    exact (((hu b).fix_fst x.1).holAt x.2).difZ_linear (Algebra.linearMap K KC) u
  exact p.ret_flat b_le ha' fun b =>
    (slice_dif (f := fun v => f (b,v)) (hu b) u).ofK

theorem ret_slope_dif (u) :
    p.Ret 0 (fun c _ _ a => (difZ (p.wing c).warp.slope a u : K)) := by
  obtain ⟨_,_,h⟩ := p.installed
  exact p.ret_dif (f := fun c => (p.wing c).warp.slope) h.slope.val
    (fun b => (p.wing_qual b).warp.slope) u

theorem ret_hinge :
    p.Ret 0 (fun c _ _ a => (p.wing c).hinge a) :=
  p.ret_flat b_le (p.stocked.hinge.mono p.air) fun b => (p.wing_qual b).hinge.ofK

theorem ret_tick :
    p.Ret 0 (fun c _ _ a => (p.wing c).tick a.1 a.2) := by
  simp_rw [show ∀ c, _ from fun c => (p.wing_rich c).tick_eq]
  exact p.ret_dif (f := fun c => (p.wing c).hinge) (p.stocked.hinge.mono p.air)
    (fun b => (p.wing_qual b).hinge) _

theorem ret_stretch :
    p.Ret 0 (fun c _ _ a => (p.wing c).warp.stretch ((p.wing c).warp.bend a)) := by
  obtain ⟨_,_,h⟩ := p.installed
  have hg : o.gear.b + o.gear.b ≤ fee 299 := by penfee [badged.b]
  refine p.ret_flat hg h.stretch fun b => ?_
  have w := p.vision.warp b
  exact (w.stretch.comp (w.bend.mono' (le_add_of_nonneg_right sound.fee))
    (w.maps_bend sound.fee)).ofK

/-! ## Aperture and gate

The fringe (canvas taper) and glow are retarded. The gate, a
slightly larger cutoff, is also available; this is useful for
multipliers because it is identically one through the aperture.
-/

open SlotAperture

/-- Admission on the wing chart as a grade zero (clockless) field. -/
abbrev Stock (f : Coat β ρ) : Prop := p.pal.Allows p.A f

theorem Stock.const (c : KC) : p.Stock (fun _ _ => c) :=
  fun _ => ⟨_, p.basis.toCoeffs.const c, fun _ _ _ _ => rfl⟩

theorem Stock.mul {p : Port} {f g} (hf : p.Stock f) (hg : p.Stock g) :
    p.Stock (fun b x => f b x * g b x) := by
  intro n
  obtain ⟨F,hF,e⟩ := hf n
  obtain ⟨G,hG,e'⟩ := hg n
  refine ⟨_,p.basis.mul hF hG,fun b v a h => ?_⟩
  exact congrArg₂ (· * ·) (e b v a h) (e' b v a h)

abbrev Supply (f : β → RackBase → K) := p.Stock fun b x => f b x

theorem Supply.mul {p : Port} {f g} (hf : p.Supply f) (hg : p.Supply g) :
    p.Supply (fun b x => f b x * g b x) := by
  simp only [Supply, KC.ofK_mul]
  exact Stock.mul hf hg

theorem canvas_ramp {u v : K} (h : Low 0 (v - u)) :
    p.Supply (fun b x => ramp u v ((p.wing (b,x.1)).canvas x.2)) :=
  p.access.shape le_rfl (p.stocked.canvas.mono fun _ f => f.mono p.air)
    (uniform_ramp h).ofK

abbrev stave (c) := (r.snap c).stave

theorem shine_ramp {u v : K} (h : Low 0 (v - u)) (g : K → K) (z) :
    p.Supply (fun b x => ramp u v ((p.wing (b,x.1)).shine x.2.1) *
      g ((stave (b,x.1)).offset z)) := by
  apply Supply.mul
  · exact p.access.shape le_rfl (p.stocked.shine.mono fun _ f => f.mono p.air)
      (uniform_ramp h).ofK
  · have e (c) : (stave c).tiled = o.gear.tiled := (rich c).tiled
    have e' (c) : (stave c).port = o.gear.port := (rich c).port
    simp only [Stave.offset, e, e']
    exact Stock.const p _

theorem ret_fringe : p.Ret 0 (fun c _ _ a => (p.wing c).fringe a) :=
  p.ret_flat b_le (p.canvas_ramp (u := 0.2) (v := 0.3) (by norm_num; zprice []))
    fun b => ((qual b).fringe_joint p.e).ofK

theorem ret_glow :
    p.Ret 0 (fun c _ z a => (stave c).glow p.e z a.1) := by
  refine p.ret_intro (fun z => Palette.Admits.inert
    (p.shine_ramp (u := 0.8) (v := 0.9) (by norm_num; zprice []) (cap 0.10 0.15) z)
    (fun _ => id)) ?_ ?_
  · exact fun b => ((LiftsOn.id.fst.pair
      (LiftsOn.id.snd.snd.post base_launch.lifts)).post ((qual b).glow_joint p.e).lifts).ofK
  · intro b z x
    refine ((((qual b).glow_joint p.e).hol z (x.2.1,x.2.2.1)).comp
      (Hol.id.fst.pair (Hol.id.snd.snd.fst.pair Hol.id.snd.snd.snd.fst)) ?_).linear
      (Algebra.linearMap K KC)
    exact fun _ h => ⟨disc_anti p.offset_le h.1, base_launch.maps ((near h.2).mono b_le).snd⟩

def gate (c : Case) (z : K) (a : Coord K) : K := (stave c).gate p.e z a

theorem stock_gate (z) : p.Supply (fun b x => p.gate (b,x.1) z x.2) :=
  (p.shine_ramp (u := 0.6) (v := 0.7) (by norm_num; zprice []) (cap 0.25 0.30) z).mul
    (p.canvas_ramp (u := 0.10) (v := 0.18) (by norm_num; zprice []))

/-! ## Criterion for using a multiplier on the aperture

Crop at the gate to build a retarded profile (so in particular
we're set up to later differentiate it).
-/

abbrev Bar (A : Type) := Case → K → Coord K → A

def roll {A} (F : Bar A) (b : β) (x : K × RackBase) : A := F (b,x.2.1) x.1 x.2.2

structure Zone (c : Case) (z : K) (a : Coord K) : Prop where
  belt : z ∈ o.gear.belt
  lit : (p.wing c).Lit a

theorem zone {c z a} (h : p.gate c z a ≠ 0) : p.Zone c z a := by
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
  have hx := Wing.canvas_of_lining h₂
  refine ⟨(rich c).belt h₁, ?_⟩
  unfold Wing.Lit
  rw [(p.wing_rich c).aperture.light (lt_trans (by norm_num) hx)]
  exact Stave.bright_one

/-- Liftable via extension from the posed zone (e.g. clipping
a matrix inverse). -/
def Extends {A R} [Reps A R] (F : Bar A) : Prop :=
  ∀ b, ∃ f : K × RackBase → A, Lifts f ∧
    ∀ v z a, p.Zone (b,v) z a → f (z,v,a) = F (b,v) z a

def Crop (F : Bar KC) : Prop :=
  p.Ret 0 (fun c _ z a => (p.gate c z a : KC) * F c z a)

def Crops (F : Bar K) : Prop := p.Crop (fun c z a => F c z a)

theorem hol_gate (c z a) : Hol (fun y => (p.gate c y a : KC)) (disc p.u z) :=
  ((((rich c).gate p.e).hol z a).comp (Hol.id.pair (.const a))
    (fun _ h => ⟨disc_anti p.offset_le h, here⟩)).linear (Algebra.linearMap K KC)

theorem crop {F : Bar KC} (hl : p.Extends F)
    (hs : ∀ z ∈ o.gear.belt, p.Stock (fun b x => F (b,x.1) z x.2))
    (hv : ∀ c z a, p.Zone c z a → F c z a ≠ 0 → Hol (fun y => F c y a) (disc p.u z)) :
    p.Crop F := by
  refine p.ret_supported zeroD ?_ ?_ ?_ ?_
  · intro z
    have h : p.Stock (fun b x => ↑(p.gate (b,x.1) z x.2) * F (b,x.1) z x.2) := by
      by_cases hz : z ∈ o.gear.belt
      · exact Stock.mul (p.stock_gate z) (hs z hz)
      have e (c a) : p.gate c z a = 0 := not_ne_iff.mp fun h => hz (p.zone h).belt
      simp only [e, KC.ofK_zero, zero_mul]
      exact Stock.const p _
    exact Palette.Admits.inert h fun _ => id
  · intro b
    obtain ⟨g,hg,e⟩ := hl b
    have hc : Lifts (fun x => KC.ofK (roll p.gate b x) * roll F b x) := by
      refine (((qual b).gate_joint p.e).lifts.ofK.mul hg).congr ?_
      rintro ⟨z,v,a⟩ -
      show (p.gate (b,v) z a : KC) * _ = (p.gate (b,v) z a : KC) * F (b,v) z a
      by_cases h : p.gate (b,v) z a = 0
      · rw [h, KC.ofK_zero, zero_mul, zero_mul]
      · rw [e v z a (p.zone h)]
    exact (LiftsOn.id.fst.pair LiftsOn.id.snd.snd).post hc
  · intro c _ z a h
    exact (p.zone ((KC.ofK_eq_zero _).not.mp (left_ne_zero_of_mul h))).lit
  · intro c _ z a h
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
    exact (p.hol_gate c z a).mul (hv c z a (p.zone ((KC.ofK_eq_zero _).not.mp h₁)) h₂)

def face : Set Point := {x | p.Face x}

theorem Crop.fires {p : Port} {F} (h : p.Crop F) :
    p.Fires 0 0 p.face (fun x => F x.c x.z x.a) := by
  refine (Ret.fires h).congr fun x hx => ?_
  have e : p.gate x.c x.z x.a = 1 := Stave.Face.gate_one hx
  rw [e, KC.ofK_one, one_mul]

theorem Crops.glows {p : Port} {F} (h : p.Crops F) :
    p.Glows p.face (fun x => F x.c x.z x.a) :=
  Crop.fires h

variable {p}

/-! ## Inverting matrices in the zone -/

theorem clip_lifts {δ} (h : 0 < δ) : Lifts (clipInv (A := K) δ) :=
  LiftsOn.id.div ((LiftsOn.id.pow _).max (.const _)) fun _ _ =>
    (lt_of_lt_of_le (pow_pos h _) (le_max_right ..)).ne'

theorem clip_mat_lifts {n : Type} [Fintype n] [DecidableEq n] {δ : K} (h : 0 < δ) :
    Lifts (clipMat (n := n) δ) :=
  have hd : Lifts (Matrix.det (n := n) (R := K)) := ⟨_, fun _ _ _ e => e.det⟩
  have ha : Lifts (Matrix.adjugate (n := n) (α := K)) := ⟨_, fun _ _ _ e => e.adjugate⟩
  (hd.post (clip_lifts h)).smul ha

namespace Extends
variable {A B R S : Type} [Reps A R] [Reps B S] {F : Bar A}

theorem of_lifts (h : ∀ b, Lifts (roll F b)) : p.Extends F :=
  fun b => ⟨_, h b, fun _ _ _ _ => rfl⟩

theorem post (h : p.Extends F) {g : A → B} (hg : Lifts g) :
    p.Extends (fun c z a => g (F c z a)) := by
  intro b
  obtain ⟨f,hf,e⟩ := h b
  exact ⟨_,hf.post hg,fun v z a hx => congrArg g (e v z a hx)⟩

theorem pair (h : p.Extends F) {G : Bar B} (k : p.Extends G) :
    p.Extends (fun c z a => (F c z a, G c z a)) := by
  intro b
  obtain ⟨f,hf,e⟩ := h b
  obtain ⟨g,hg,e'⟩ := k b
  exact ⟨_,hf.pair hg,fun v z a hx => Prod.ext (e v z a hx) (e' v z a hx)⟩

theorem congr (h : p.Extends F) {G : Bar A} (e : ∀ c z a, p.Zone c z a → F c z a = G c z a) :
    p.Extends G := by
  intro b
  obtain ⟨f,hf,h'⟩ := h b
  exact ⟨f,hf,fun v z a hx => (h' v z a hx).trans (e _ _ _ hx)⟩

theorem inv {f : Bar K} (h : p.Extends f)
    {d} (hl : ∀ c z a, p.Zone c z a → Low d (f c z a)) :
    p.Extends (fun c z a => (f c z a)⁻¹) := by
  refine (h.post (clip_lifts (mon_pos (d+1)))).congr fun c z a hx => clipInv_of_le ?_
  rw [abs_of_pos (mon_pos _)]
  exact ((hl c z a hx).mon_lt_abs (lt_add_one d)).le

theorem matInv {n : Type} [Fintype n] [DecidableEq n] {f : Bar (Matrix n n K)}
    (h : p.Extends f) {d} (hl : ∀ c z a, p.Zone c z a → Low d (f c z a).det) :
    p.Extends (fun c z a => (f c z a)⁻¹) := by
  refine (h.post (clip_mat_lifts (mon_pos (d+1)))).congr fun c z a hx => clipMat_of_le ?_
  rw [abs_of_pos (mon_pos _)]
  exact ((hl c z a hx).mon_lt_abs (lt_add_one d)).le

end Extends

/-- Zone extension for a strip field. -/
theorem extends_strip {A R} [Arcs A] [Reps A R] {F : Bar A}
    (h : ∀ b, Wing.Strip o.gear (roll F b)) : p.Extends F :=
  Extends.of_lifts fun b => (h b).lifts

end Port

/-! ## Offset periods

Admit-band data are given at offsets in the portal. We'll use
periodicity to allow also other translates; while we're here
also keep track of the untiled case.
-/

def Seam (z y : K) : Prop :=
  IntK (z-y) ∨ o.gear.tiled = false

abbrev staveWing (c : Case) (e : Bool) := (r.snap c).wing e

namespace Seam
variable {z y : K} (h : Seam z y)
include h

theorem eq {A} {f : K → A} (hp : PeriodicZ f) (hu : o.gear.tiled = false → f z = f y) :
    f z = f y := by
  rcases h with h | h
  · simpa only [add_sub_cancel] using hp y (z-y) (cartInt_k.mpr h)
  · exact hu h

theorem shift (b : K) : Seam (z+b) (y+b) := by
  rwa [Seam, add_sub_add_right_eq_sub]

variable (c : Case) (e : Bool)

theorem w : (staveWing c e).w z = (staveWing c e).w y :=
  let s := (rich c).pen e
  h.eq s.periods.w fun ht => ((s.plain ht).w _).trans ((s.plain ht).w _).symm

theorem pol : (staveWing c e).pol z = (staveWing c e).pol y :=
  let s := (rich c).pen e
  h.eq s.periods.pol fun ht => ((s.plain ht).pol _).trans ((s.plain ht).pol _).symm

theorem u : (staveWing c e).u z = (staveWing c e).u y :=
  let s := (rich c).pen e
  h.eq s.periods.u fun ht => ((s.plain ht).u _).trans ((s.plain ht).u _).symm

theorem skew : (staveWing c e).skew z = (staveWing c e).skew y :=
  let s := (rich c).pen e
  h.eq s.periods.skew fun ht => (congrFun (s.plain ht).skew z).trans
    (congrFun (s.plain ht).skew y).symm

variable (a : Coord K)

theorem hit : (staveWing c e).hit z a = (staveWing c e).hit y a := by
  unfold Wing.hit Wing.enter
  rw [h.skew c e]

theorem jac : (staveWing c e).jac z a = (staveWing c e).jac y a := by
  refine Matrix.ext fun i j => congrFun (difZ_congr_line ?_) i
  exact Filter.Eventually.of_forall fun _ => (h.shift _).hit c e _

theorem opt : (staveWing c e).opt z a = (staveWing c e).opt y a := by
  refine funext fun _ => difZ_congr_line ?_
  exact Filter.Eventually.of_forall fun _ => congrFun ((h.shift _).u c e) _

theorem frame : (staveWing c e).frame 0 z a = (staveWing c e).frame 0 y a := by
  unfold Wing.frame Wing.adapt
  rw [h.jac c e a, h.opt c e a]

theorem screen (g) : (staveWing c e).screen g 0 z a = (staveWing c e).screen g 0 y a := by
  unfold Wing.screen Wing.metric
  rw [h.frame c e a, h.hit c e a]

theorem area (g) : (staveWing c e).area g 0 z a = (staveWing c e).area g 0 y a :=
  congrArg Wing.quarter (h.screen c e a g)

end Seam

namespace Port
open Wing
variable {p : Port}

/-! ## The posed menu -/

theorem portal_copy {z} (h : z ∈ o.gear.belt) :
    ∃ y ∈ o.gear.portal, Seam z y := by
  have hz := (Stave.ShadeTheory.belt_mem valid h).2.2
  unfold Stave.Gear.band at hz
  unfold Stave.Gear.portal
  split_ifs at hz ⊢
  · obtain ⟨k,hk,hz⟩ := hz
    rw [neg_one_mul, one_mul] at hz
    exact ⟨_,hz,.inl (by rwa [sub_sub_cancel])⟩
  · exact ⟨z,trivial,.inl (by rw [sub_self]; exact .zero)⟩

theorem near_belt {z y} (h : z ∈ o.gear.belt) (hy : Near o.gear.offset z y) :
    y ∈ o.gear.band (-1) 1 := by
  unfold Stave.Gear.belt Stave.Gear.band at h
  unfold Stave.Gear.band
  split_ifs at h ⊢
  · obtain ⟨k,hk,hl,hr⟩ := h
    have e := ((show Price 0 (10 : K) by zprice []).mul_high (mem_disc.mp hy))
    rw [zero_add] at e
    have g := e.abs_lt valid.port_low
    rw [abs_of_pos valid.port_pos] at g
    exact ⟨k,hk,by constructor <;> linarith only [hl,hr,abs_lt.mp g]⟩
  · trivial

abbrev nom (c) := (r.snap c).nom

namespace Zone
variable {c : Case} {z : K} {a : Coord K} (x : p.Zone c z a)
include x

theorem near_pose {y} (hy : Near o.gear.offset z y) :
    (p.wing c).Posed o.gear (nom c) y a :=
  (p.wing_rich c).posed (near_belt x.belt hy) x.lit

theorem pose : (p.wing c).Posed o.gear (nom c) z a :=
  x.near_pose here

theorem poseHol :
    PoseHol (fun _ => p.wing c) (fun _ => nom c) Prod.fst Prod.snd
      (disc o.gear.offset z ×ˢ disc (100 * o.gear.b) a) :=
  (p.wing_rich c).posed_hol (Stave.ShadeTheory.belt_mem valid x.belt).2.1 x.lit

end Zone

/-- The regularity we'll use for cropping posed data. -/
structure Vertical {A R} [Arcs A] [Reps A R] (p : Port) (F : Bar A) : Prop where
  extends_ : p.Extends F
  periodic {z y} : Seam z y → ∀ c a, F c z a = F c y a
  hol {c z a} : p.Zone c z a → Hol (fun y => F c y a) (disc o.gear.offset z)

namespace Vertical

theorem crops {F : Bar K} (h : p.Vertical F)
    (hs : ∀ z ∈ o.gear.portal, p.pal.Allows o.air (fun b x => F (b,x.1) z x.2)) :
    p.Crops F := by
  refine p.crop (h.extends_.post LiftsOn.id.ofK) ?_ ?_
  · intro z hz
    obtain ⟨y,hy,e⟩ := portal_copy hz
    simp only [h.periodic e]
    exact (hs y hy).mono p.air
  · intro c z a x _
    exact ((h.hol x).mono (disc_anti p.offset_le)).linear (Algebra.linearMap K KC)

theorem entry {m n : Type} {F : Bar (Matrix m n K)}
    (h : p.Vertical F) (i j) : p.Vertical (fun c z a => F c z a i j) where
  extends_ := h.extends_.post (LiftsOn.id.entry i j)
  periodic e c a := by rw [h.periodic e]
  hol x := ((h.hol x).apply i).apply j

theorem coord {m : Type} {F : Bar (m → K)}
    (h : p.Vertical F) (i) : p.Vertical (fun c z a => F c z a i) where
  extends_ := h.extends_.post (LiftsOn.id.apply i)
  periodic e c a := by rw [h.periodic e]
  hol x := (h.hol x).apply i

theorem matInv {n : Type} [Fintype n] [DecidableEq n] {F : Bar (Matrix n n K)}
    (h : p.Vertical F)
    {d} (hl : ∀ c z a, p.Zone c z a → Low d (F c z a).det)
    (hv : ∀ c z a, p.Zone c z a → Hol (fun y => (F c y a)⁻¹) (disc o.gear.offset z)) :
    p.Vertical (fun c z a => (F c z a)⁻¹) where
  extends_ := h.extends_.matInv hl
  periodic e c a := by rw [h.periodic e]
  hol := hv _ _ _

theorem inv {F : Bar K} (h : p.Vertical F)
    {d} (hl : ∀ c z a, p.Zone c z a → Low d (F c z a))
    (hv : ∀ c z a, p.Zone c z a → Hol (fun y => (F c y a)⁻¹) (disc o.gear.offset z)) :
    p.Vertical (fun c z a => (F c z a)⁻¹) where
  extends_ := h.extends_.inv hl
  periodic e c a := by rw [h.periodic e]
  hol := hv _ _ _

theorem inv_near {F : Bar K} (h : p.Vertical F)
    {d} (hl : ∀ c z a, p.Zone c z a → Low d (F c z a))
    (hv : ∀ c z a, p.Zone c z a → ∀ y, Near o.gear.offset z y →
      High d (F c y a - F c z a)) :
    p.Vertical (fun c z a => (F c z a)⁻¹) := by
  refine h.inv hl fun c z a x => ?_
  obtain ⟨s,hs⟩ := exists_exact (hl c z a x).ne_zero
  refine (h.hol x).inv (p := s) fun y hy => ?_
  have le := le_of_not_gt (fun e => hl c z a x (hs.price.high e))
  simpa only [add_sub_cancel] using hs.add ((hv c z a x y hy).mono le)

end Vertical

theorem vertical_strip {A R} [Arcs A] [Reps A R] {F : Bar A}
    (h : ∀ b, Strip o.gear (roll F b))
    (he : ∀ {z y}, Seam z y → ∀ c a, F c z a = F c y a) :
    p.Vertical F where
  extends_ := extends_strip h
  periodic := he
  hol {c z a} _ := ((h c.1).hol z (c.2,a)).comp (Hol.id.pair (.const _))
    (fun _ h => ⟨h, here⟩)

theorem hol_section {A} [Arcs A] {f : K × Coord K → A} {z a}
    (h : Hol f (disc o.gear.offset z ×ˢ disc (100 * o.gear.b) a)) :
    Hol (fun y => f (y,a)) (disc o.gear.offset z) :=
  h.comp (Hol.id.pair (.const a)) (fun _ h => ⟨h, here⟩)

variable (p)

theorem vertical_w : p.Vertical (fun c z a => (p.wing c).w z a) :=
  vertical_strip (fun b => (p.wing_qual b).w) (fun h c a => congrFun (h.w c p.e) a)

theorem vertical_pol : p.Vertical (fun c z a => (p.wing c).pol z a) :=
  vertical_strip (fun b => (p.wing_qual b).pol) (fun h c a => congrFun (h.pol c p.e) a)

theorem vertical_jac : p.Vertical (fun c z a => (p.wing c).jac z a) :=
  vertical_strip (fun b => (p.varies b).jac) (fun h c a => h.jac c p.e a)

theorem vertical_opt : p.Vertical (fun c z a => (p.wing c).opt z a) :=
  vertical_strip (fun b => (p.varies b).opt) (fun h c a => h.opt c p.e a)

theorem vertical_jac_inv :
    p.Vertical (fun c z a => ((p.wing c).jac z a)⁻¹) :=
  p.vertical_jac.matInv (fun _ _ _ x => x.pose.jac_low)
    fun _ _ _ x => hol_section x.poseHol.jac_inv

theorem vertical_opt_inv :
    p.Vertical (fun c z a => ((p.wing c).opt z a 0)⁻¹) := by
  refine (p.vertical_opt.coord 0).inv_near (fun _ _ _ x => x.pose.opt_low)
    fun c z a x y hy => ?_
  have h := (x.near_pose hy).opt_small.sub x.pose.opt_small
  rw [sub_sub_sub_cancel_right] at h
  exact (h.apply 0).high (by penfee [badged.pitch,badged.b])

theorem extends_adapt_inv :
    p.Extends (fun c z a => ((p.wing c).adapt z a)⁻¹) :=
  have e : p.Extends (fun c z a => (p.wing c).adapt z a) :=
    extends_strip fun b => (p.varies b).adapt
  e.matInv (d := o.gear.b) fun _ _ _ x => x.pose.det_adapt.symm ▸ x.pose.opt_low

theorem vertical_frame :
    p.Vertical (fun c z a => (p.wing c).frame 0 z a) where
  extends_ := by
    simp only [Wing.frame, clipMat_zero_floor]
    exact (p.vertical_jac.extends_.pair p.extends_adapt_inv).post
      (LiftsOn.id.fst.matMul LiftsOn.id.snd)
  periodic h c a := h.frame c p.e a
  hol x := hol_section x.poseHol.frame

theorem vertical_frame_inv :
    p.Vertical (fun c z a => ((p.wing c).frame 0 z a)⁻¹) :=
  p.vertical_frame.matInv (fun _ _ _ x => x.pose.frame_low)
    fun _ _ _ x => hol_section x.poseHol.frame_inv

theorem extends_nom_hit :
    p.Extends (fun c z a => nom c ((p.wing c).hit z a)) :=
  Extends.of_lifts fun b =>
    (LiftsOn.id.snd.fst.pair (p.varies b).hit.lifts).post (qual b).nominal.lifts

def screen (c z a) := (p.wing c).screen (nom c) 0 z a

theorem vertical_screen : p.Vertical p.screen where
  extends_ := by
    let m (x : M4 × M4) := x.1.transpose * x.2 * x.1
    refine (p.vertical_frame.extends_.pair p.extends_nom_hit).post
      (g := fun x => (m x).submatrix ys ys) ?_
    have h : Lifts (fun x : M4 × M4 => x.1.transpose) :=
      .matrix fun i j => LiftsOn.id.fst.entry j i
    have hm : Lifts m := (h.matMul LiftsOn.id.snd).matMul LiftsOn.id.fst
    exact .matrix fun i j => hm.entry (ys i) (ys j)
  periodic h c a := h.screen c p.e a _
  hol x := hol_section x.poseHol.screen

theorem vertical_screen_inv :
    p.Vertical (fun c z a => (p.screen c z a)⁻¹) :=
  p.vertical_screen.matInv (fun _ _ _ x => x.pose.det_screen_low)
    fun _ _ _ x => hol_section x.poseHol.screen_inv

theorem vertical_area : p.Vertical (fun c z a => quarter (p.screen c z a)) where
  extends_ :=
    have hd : Lifts (fun x : M2 => x.det) := ⟨_, fun _ _ _ e => e.det⟩
    p.vertical_screen.extends_.post hd.sqrt.sqrt
  periodic h c a := h.area c p.e a _
  hol x := hol_section x.poseHol.area

theorem vertical_area_inv :
    p.Vertical (fun c z a => (quarter (p.screen c z a))⁻¹) :=
  p.vertical_area.inv (fun _ _ _ x => x.pose.area_low)
    fun _ _ _ x => hol_section x.poseHol.area_inv

def quad (t : Fin 2 → K) (c z a) := t ⬝ᵥ (p.screen c z a)⁻¹.mulVec t

theorem vertical_quad (t) : p.Vertical (p.quad t) where
  extends_ :=
    p.vertical_screen_inv.extends_.post (ZMove.liftDot (.const _) (LiftsOn.id.mulVec (.const _)))
  periodic h c a := by unfold quad; rw [p.vertical_screen.periodic h]
  hol x := Hol.sum (s := Finset.univ) fun i _ => (Hol.const (t i)).mul
    (Hol.sum (s := Finset.univ) fun j _ =>
      ((p.vertical_screen_inv.entry i j).hol x).mul (.const (t j)))

theorem vertical_quad_inv (t) : p.Vertical (fun c z a => (p.quad t c z a)⁻¹) := by
  have h := p.vertical_quad t
  by_cases ht : t = 0
  · simpa only [ht, quad, zero_dotProduct, inv_zero] using
      (show p.Vertical (fun c z a => t ⬝ᵥ (p.screen c z a)⁻¹.mulVec t) from h)
  obtain ⟨s, hs⟩ := exists_exact ht
  obtain ⟨i,hi⟩ := not_forall.mp (high_pi_iff.not.mp hs.low)
  refine h.inv_near (fun _ _ _ x => x.pose.quad_low i hi) fun c z a x y hy => ?_
  have h' := (x.near_pose hy).inv_small.sub x.pose.inv_small
  rw [sub_sub_sub_cancel_right] at h'
  have hv := h'.mulVec hs.price
  unfold quad
  rw [← dotProduct_sub, ← Matrix.sub_mulVec]
  refine (Price.sum fun i _ => (hs.price.apply i).mul (hv.apply i)).high ?_
  penfee [badged.pitch,badged.b,valid.η_le]

theorem vertical_mesh_inv : p.Vertical (fun c _ a => ((p.wing c).mesh a.1)⁻¹) where
  extends_ :=
    have h : p.Extends (fun c _ a => (p.wing c).mesh a.1) :=
      .of_lifts fun b => (LiftsOn.id.snd.post base_launch.lifts).post (p.varies b).mesh.lifts
    h.matInv fun c _ _ x => ((p.wing_rich c).mesh x.lit).det_low
  periodic _ _ _ := rfl
  hol _ := .const _

theorem mesh_inv_crops (i j) :
    p.Crops (fun c _ a => ((p.wing c).mesh a.1)⁻¹ i j) :=
  (p.vertical_mesh_inv.entry i j).crops fun _ _ => p.stocked.mesh_inv i j

/-! ### Use the pose menu -/

theorem w_crops (i j) :
    p.Crops (fun c z a => (p.wing c).w z a i j) :=
  (p.vertical_w.entry i j).crops fun _ h => (p.stocked.pose h).w i j

theorem pol_crops (i j) :
    p.Crops (fun c z a => (p.wing c).pol z a i j) :=
  (p.vertical_pol.entry i j).crops fun _ h => (p.stocked.pose h).pol i j

theorem jac_crops (i j) :
    p.Crops (fun c z a => (p.wing c).jac z a i j) :=
  (p.vertical_jac.entry i j).crops fun _ h => (p.stocked.pose h).jac i j

theorem jac_inv_crops (i j) :
    p.Crops (fun c z a => ((p.wing c).jac z a)⁻¹ i j) :=
  (p.vertical_jac_inv.entry i j).crops fun _ h => (p.stocked.pose h).jac_inv i j

theorem opt_crops (i) :
    p.Crops (fun c z a => (p.wing c).opt z a i) :=
  (p.vertical_opt.coord i).crops fun _ h => (p.stocked.pose h).opt i

theorem opt_inv_crops :
    p.Crops (fun c z a => ((p.wing c).opt z a 0)⁻¹) :=
  p.vertical_opt_inv.crops fun _ h => (p.stocked.pose h).opt_inv

theorem frame_crops (i j) :
    p.Crops (fun c z a => (p.wing c).frame 0 z a i j) :=
  (p.vertical_frame.entry i j).crops fun _ h => (p.stocked.pose h).frame i j

theorem frame_inv_crops (i j) :
    p.Crops (fun c z a => ((p.wing c).frame 0 z a)⁻¹ i j) :=
  (p.vertical_frame_inv.entry i j).crops fun _ h => (p.stocked.pose h).frame_inv i j

theorem screen_crops (i j) :
    p.Crops (fun c z a => p.screen c z a i j) :=
  (p.vertical_screen.entry i j).crops fun _ h => (p.stocked.pose h).screen i j

theorem screen_inv_crops (i j) :
    p.Crops (fun c z a => (p.screen c z a)⁻¹ i j) :=
  (p.vertical_screen_inv.entry i j).crops fun _ h => (p.stocked.pose h).screen_inv i j

theorem area_crops :
    p.Crops (fun c z a => quarter (p.screen c z a)) :=
  p.vertical_area.crops fun _ h => (p.stocked.pose h).area

theorem area_inv_crops :
    p.Crops (fun c z a => (quarter (p.screen c z a))⁻¹) :=
  p.vertical_area_inv.crops fun _ h => (p.stocked.pose h).area_inv

theorem quad_inv_crops (t) :
    p.Crops (fun c z a => (p.quad t c z a)⁻¹) :=
  (p.vertical_quad_inv t).crops fun _ h => (p.stocked.pose h).quad t

/-! ## Taking stock from thermal fields

We have room in offset width here because moving to an active
ticket happened at least once (or more generally, when the thermal
field is available at any lower ticket).
-/

abbrev Sheets := Sheet β t.key ρ

theorem ticket_pos : 0 < p.q := by
  refine lt_of_le_not_ge (fun _ => Nat.zero_le _) fun h => ?_
  have h0 : (p.q (r.seat.wing p.e)).val ≤ 0 := h _
  have := p.active.here
  omega

def tilt (y : Sheets) : Panel :=
  fun c θ z a => flare 1 ((p.wing c).chart.light a) *
    y c.1 (scene.place r.seat p.e c.1 θ c.2 z a)

theorem tilt_expand (y) :
    (p.tilt y).expand = mark r p.e * backdrop r p.e y :=
  rfl

theorem ret_tilt {q d y} (hq : q < p.q) (hd : d ∈ B.D)
    (hy : scene.thermal r.seat (o.offset q) (J q d) y) :
    p.Ret d (p.tilt y) := by
  have h : p.pal.Ret (fee 300) p.u (J q d) (p.unpack (p.tilt y)) :=
    (input.tilt q hd).descend (by unfold u; linarith only [sound.offset_strict hq])
      (by penfee [badged.b]) hy p.e o.band 1
  exact ⟨h.good, h.hol, fun z => (h.admits z).mono fun _ => post.theory.mono hq.le hd⟩

theorem fires_backdrop {q d y} (hq : q < p.q) (hd : d ∈ B.D)
    (hy : scene.thermal r.seat (o.offset q) (J q d) y) :
    p.Fires d 0 p.face (fun x => x.see (backdrop r p.e y)) := by
  refine (p.ret_tilt hq hd hy).fires.congr fun x hx => ?_
  unfold tilt
  rw [(show p.Face x from hx).flare, one_mul]
  rfl

theorem glows_air {g : β → Spec × K4 → K} (hg : o.air (fun b z => g b z)) :
    p.Glows p.face (fun x => g x.1 (x.c.2,x.snap.hit p.e x.sp)) :=
  have hy := input.holds zeroD (sound.air hg)
  p.fires_backdrop p.ticket_pos zeroD <| Hull.mem (.inl hy)
    (((post.theory.sound 0).stable zeroD).good hy)

/-! ## Speed probes

This is where *relative* width in the strip offset is significant.
A speed cutoff may need to detect very small speeds. We will use a
simple consequence of reciprocal holomorphy (cf. the Gauss norm).
-/

theorem ratio_arc {f : K → K} (h : Arc f) (g : Arc (fun t => (f t)⁻¹))
    {p} (hp : Price p (f 0)) (he : f 0 ≠ 0) {t} (ht : High 0 t) :
    Price p (f t) := by
  obtain ⟨r,hr,ht⟩ := ht
  let F (b : Bool) (u) := if b then f u else (f u)⁻¹
  have hf (b) : Arc (F b) := by cases b; exact g; exact h
  obtain ⟨u,_,hm⟩ := arc_exists_test hf hr
  have hu : Low (-p) (f u)⁻¹ := by
    rintro ⟨q,hq,h⟩
    exact hp.inv he ⟨q,hq,hm false q h 0 .zero⟩
  have e := hu.inv
  rw [neg_neg,inv_inv] at e
  exact hm true p e t ht

theorem ratio_disc {f : K → K} {x y r} (h : Hol f (disc r x))
    (g : Hol (fun y => (f y)⁻¹) (disc r x))
    {p} (hp : Price p (f x)) (he : f x ≠ 0) (hy : Near r x y) :
    Price p (f y) := by
  have ht : High 0 ((y - x) / mon r) := by
    rw [div_eq_mul_inv]
    simpa only [add_neg_cancel] using (mem_disc.mp hy).mul_price (ExactPrice.mon r).low.inv
  have hh := ratio_arc (h.line (.mon _)) (g.line (.mon _))
    (p := p) (by rwa [zero_smul,add_zero]) (by rwa [zero_smul,add_zero]) ht
  rwa [smul_eq_mul,div_mul_cancel₀ _ (mon_pos r).ne',add_sub_cancel] at hh

theorem hol_speed_cut {s : K → K} {z} {u v w : ℝ} (hu : v ≤ u) (hw : w + v ≤ u)
    (hs : Hol s (disc v z)) (hi : Hol (fun y => (s y)⁻¹) (disc v z)) (hne : s z ≠ 0)
    {χ : K → KC} (hχ : UniformZ w χ)
    (m : K) (hp : Price 0 (s z / m)) :
    Hol (fun y => χ (s y / m)) (disc u z) := by
  let f y := s y / m
  by_cases hm : m = 0
  · simp only [hm, div_zero]
    exact .const _
  have h : Hol f (disc v z) := by
    simp only [f, div_eq_mul_inv]
    exact hs.mul (.const _)
  have hi' : Hol (fun y => (f y)⁻¹) (disc v z) := by
    simp only [f, inv_div]
    simp only [div_eq_mul_inv]
    exact (Hol.const _).mul hi
  refine (hχ.hol (f z)).comp (h.mono (disc_anti hu)) fun y hy => ?_
  exact (h.high_sub_disc (fun _ => ratio_disc h hi' hp (div_ne_zero hne hm))
    (disc_anti hu hy) here (mem_disc.mp hy)).mono (by rwa [zero_add, le_sub_iff_add_le])

theorem Zone.near_hit {p : Port} {c z a} (x : p.Zone c z a)
    {y} (hy : Near o.gear.offset z y) :
    Near (fee 2) ((p.wing c).hit z a) ((p.wing c).hit y a) := by
  have h := (x.near_pose hy).hit_small.sub x.pose.hit_small
  rw [sub_sub_sub_cancel_right] at h
  exact h.high (by penfee [badged.pitch,badged.b])

theorem Zone.hol_hit {p : Port} {c z a} (_x : p.Zone c z a) :
    Hol (fun y => (p.wing c).hit y a) (disc o.gear.offset z) :=
  ((p.wing_rich c).smooth.hit.hol z a).comp (f := fun y => (y,a))
    (Hol.id.pair (.const a)) (fun _ h => ⟨h, here⟩)

variable {p} {P : Palette β ρ}

def pad (p : Port) (P : Palette β ρ) (c z a) :=
  (P.chart c.1 c.2).pad ((p.wing c).hit z a)

def speed (p : Port) (P : Palette β ρ) (c z a) :=
  (p.wing c).speed (P.velocity c.1 c.2) (nom c) z a

namespace Zone

variable {c : Case} {z : K} {a : Coord K} (x : p.Zone c z a) (hp : r.Admires o P)
include x hp

theorem speed_hol (hv : Visible (p.pad P c z a)) :
    Hol (fun y => p.speed P c y a) (disc o.gear.offset z) := by
  obtain ⟨w,η,cost,hw,he,_,h⟩ := hp.quality
  let v := ChartTheory.vision h
  let M y := nom c ((p.wing c).hit y a)
  let V y := P.velocity c.1 c.2 ((p.wing c).hit y a)
  have hm : Hol M (disc o.gear.offset z) :=
    ((p.wing_rich c).metric_reg.hol ((p.wing c).hit z a)).comp x.hol_hit
      (fun _ hy => (x.near_hit hy).mono (by penfee [badged.b]))
  have hu : Hol V (disc o.gear.offset z) :=
    (v.velocity_hol (b := c.1) (v := c.2) (x := (p.wing c).hit z a) hv).comp
      (f := fun y => (c.2,(p.wing c).hit y a)) ((Hol.const c.2).pair x.hol_hit)
      (fun _ hy => here.pair ((x.near_hit hy).mono (by penfee [hw,he])))
  exact (Hol.sum (s := Finset.univ) fun i _ =>
    ((p.vertical_jac.entry i 3).hol x).mul (Hol.sum (s := Finset.univ) fun j _ =>
      ((hm.apply i).apply j).mul (hu.apply j))).neg

theorem flare_hol (n) :
    Hol (fun y => flare n (p.pad P c y a)) (disc o.gear.offset z) := by
  obtain ⟨w,η,cost,hw,_,_,h⟩ := hp.quality
  let v := ChartTheory.vision h
  let ch := (v.chart c.1).rich c.2
  have hc : Hol (fun y => p.pad P c y a) (disc o.gear.offset z) :=
    (ch.pad_reg.hol ((p.wing c).hit z a)).comp x.hol_hit
      (fun _ hy => (x.near_hit hy).mono (by penfee [hw]))
  refine ((flare_uniform n).hol _).comp hc (hc.mapsTo_disc fun y _ => ?_)
  exact Price.one.of_le (ch.pad _).1 (ch.pad _).2

end Zone

theorem pad_lifts (hp : r.Admires o P) (b) : Lifts (roll (p.pad P) b) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := hp.quality
  exact (LiftsOn.id.snd.fst.pair (p.varies b).hit.lifts).post (h.chart b).pad.lifts

theorem speed_lifts (hp : r.Admires o P) (b) : Lifts (roll (p.speed P) b) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := hp.quality
  let f (x : K × RackBase) := (x.2.1, (p.wing (b,x.2.1)).hit x.1 x.2.2)
  have hf : Lifts f := LiftsOn.id.snd.fst.pair (p.varies b).hit.lifts
  have hv := hf.post ((ChartTheory.vision h).velocity_lifts b)
  have hm := hf.post (qual b).nominal.lifts
  exact (ZMove.liftDot (.pi fun i => (p.varies b).jac.lifts.entry i 3) (hm.mulVec hv)).neg

theorem fires_test {χ : K → KC} (hp : r.Admires o P) (hu : UniformZ P.band χ)
    (hs : ∀ z, χ z ≠ 0 → |z| ≤ 2) (n m) :
    p.Fires 0 0 p.face (fun x => x.see (test r p.e P n χ m)) := by
  obtain ⟨H,hH,ha⟩ := hp.against
  let hw := ha.wing p.e
  suffices p.Crop (fun c z a => flare n (p.pad P c z a) * χ (p.speed P c z a / m))
    from this.fires
  refine p.crop (.of_lifts fun b => ?_) (fun z hz => ?_) ?_
  · have e : Lifts (fun x => roll (p.speed P) b x / m) := by
      simp only [div_eq_mul_inv]
      exact (speed_lifts hp b).mul (.const _)
    exact ((pad_lifts (p := p) hp b).post (flare_uniform n).lifts).mul (e.post hu.lifts)
  · exact (hw.probe n m hz (hu.mono' hH)
      (fun y hy => not_ne_iff.mp fun h => hy.not_ge (hs y h))).mono p.air
  · intro c z a x h
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
    have hv : Visible (p.pad P c z a) := ⟨n,h₁⟩
    have hb := visible_iff.mp hv
    refine ((x.flare_hol hp n).mono (disc_anti p.offset_le)).mul
      (hol_speed_cut p.offset_le (by linarith only [hp.band, com.base,p.base_le])
        (x.speed_hol hp hv) (hw.relative x.belt x.lit hb)
        (hw.low x.belt x.lit hb).ne_zero hu m ?_)
    exact (by zprice [] : Price 0 (2 : K)).of_abs_le ((hs _ h₂).trans (le_abs_self _))

end Port

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Copper.Backend
