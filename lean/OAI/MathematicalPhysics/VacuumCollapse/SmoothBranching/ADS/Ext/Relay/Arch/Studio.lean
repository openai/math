module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.CoreExact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Uplift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Arch: rendering

Formulas for the rendering (real reconstruction) of arch geometry. They work
even for quite arbitrary raw representatives of the input metric, so for
derivatives (e.g. in tilt) and integrals (in lag) we use Zoom renderers.
This file also handles liftability on the same principles. It is largely
independent of the estimates for the particular inputs; here we only specify
the qualitative conditions that make rendering possible.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Studio

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Geod ZoomCalc AxK Set
open ZoomCalc.Cart (size)
open scoped Matrix
open Ultra DSL

open scoped ZoomCalc.ZRead

section RealSide

variable (g : Forge ℝ) (s : ℝ)

/-- Reconstructed core given a dial. -/
def core (d : Dial ℝ) : Turn ℝ :=
  d.turnWith (pitchWith Real.sqrt 0.08)

def seed : Turn ℝ → Phase ℝ := g.seedWith Real.sqrt

def ray (p : Turn ℝ) (t : ℝ) : Phase ℝ :=
  Geod.Raw.sail s g.g (seed g p) t

def Y (p : Turn ℝ) (t : ℝ) : ℝ :=
  let z := ray g s p t
  z.1 3 / Ax.srad z.1

def R (p : Turn ℝ) (t : ℝ) : ℝ :=
  (Ax.srad (ray g s p t).1 - 3) / g.S

def point (x : ShotPt ℝ) : Spot ℝ :=
  (Y g s x.1 x.2, R g s x.1 x.2)

def vector (x : ShotPt ℝ) : Spot ℝ :=
  (Render.difZ s (Y g s x.1) x.2 1, Render.difZ s (R g s x.1) x.2 1)

def heading (x : ShotPt ℝ) : Spot ℝ :=
  (Geod.vel g.g (ray g s x.1 x.2) 0 / Real.sqrt 27)⁻¹ • vector g s x

def acc (F : ℝ → ℝ) : ℝ :=
  Render.iterZ s 2 F 0 (fun _ => 1)

def tilt (c : Turn ℝ) : ℝ :=
  acc s (R g s c) / acc s (Y g s c)

variable [Request] [Design] [Block]
  (c : Turn ℝ) (a : ℝ) (i : Copy)

def top (x : ℝ) : Phase ℝ :=
  seed g (g.bendWith c a i x)

def cost (x : ℝ) : ℝ :=
  let z := top g c a i x
  (z.2 ⬝ᵥ spin z.1) / z.2 0

def delay (x : ℝ) : ℝ :=
  let z := top g c a i x
  (z.2 ⬝ᵥ Render.difZ s (fun y => (top g c a i y).1) x 1) / z.2 0

def lag (x : ℝ) : ℝ :=
  Render.intervalIntegral 0 x (delay g s c a i)

def arc (l : Launch ℝ) (t : ℝ) : Phase ℝ :=
  let z := ray g s (g.bendWith c a i (l 2)) t
  let clock := l 0 - lag g s c a i (l 2)
  (Ax.shiftT clock (Ax.rot (l 1) z.1), Ax.rot (l 1) z.2)

def pendant : Pendant ℝ where
  cost := cost g c a i
  q l := (arc g s c a i l i.hinge).1
  gain x := (top g c a i x).2 0
  lead l := Geod.vel g.g (arc g s c a i l i.hinge)

end RealSide

abbrev Etcher := Spot ℝ → Spot ℝ → (ShotPt ℝ → Spot ℝ) → Dial ℝ × (ℝ → ℝ)

/-- Real renderer. Uses an etcher (renderer for the meridian problem),
then the rendered tilt of the label direction. -/
def product [Request] [Design] [Block] (q : Etcher) (g : Forge ℝ) (s : ℝ) : Product ℝ :=
  let a := q g.up g.down (point g s)
  let c := core a.1
  ⟨a.1, a.2, pendant g s c (tilt g s c)⟩

variable [Zoom]

/-! ## Reading rules -/

open OfScientific in
@[local zread]
theorem reads_dec (m : ℕ) (b : Bool) (d : ℕ) :
    Reads (ofScientific m b d : K) (ofScientific m b d) := by
  have h := Reads.real ((ofScientific m b d : NNRat) : ℝ)
  rw [map_nnratCast] at h
  simpa only [NNRat.cast_ofScientific] using h

section
variable {a b c d : K} {w x y z : Hy ℝ}

@[local zread]
theorem reads_vec (ha : Reads a w) (hb : Reads b x) (hc : Reads c y) (hd : Reads d z) :
    Reads (vec4 a b c d) (vec4 w x y z) := by
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

variable {p : Vec4 K} {q : Hy (Vec4 ℝ)}

theorem reads_shift (ha : Reads a w) (hp : Reads p q) :
    Reads (shiftT a p) (Ax.shiftT w q) :=
  ((hp.apply 0).add ha).ktx hp.ksp

theorem reads_rot (ha : Reads a w) (hp : Reads p q) :
    Reads (rot a p) (Ax.rot w q) := by
  unfold rot Ax.rot
  zread [ha, hp]

theorem reads_srad (hp : Reads p q) :
    Reads (srad p) (Ax.srad q) :=
  (ZRead.Builtin.dot hp.ksp hp.ksp).sqrt

theorem reads_vel {f : Forge K} {g : Hy (Forge ℝ)} {u : Phase K} {v : Hy (Phase ℝ)}
    (r : f.Read g) (h : Reads u v) (ne : (f.g u.1).det ≠ 0) :
    Reads (Geod.vel f.g u) (Geod.vel g.g v) :=
  (((r.metric trivial h.fst).inv_mat ne).mulVec h.snd).neg

theorem reads_hinge (i : Copy) : Reads (i.hinge : K) i.hinge := by
  cases i <;> simp only [Copy.hinge] <;> zread

end

attribute [local zread] reads_vec

theorem shrink {a b : ℝ} {s : Hy ℝ} (hs : Fine b s) (le : a ≤ b) : Fine a s :=
  let ⟨_, _, r, e, pos, h⟩ := hs
  ⟨_, _, r, e, pos, le.trans h⟩

theorem exists_read {f : Forge K} (h : Lifts f.g) : ∃ g : Hy (Forge ℝ), f.Read g :=
  let ⟨g, h⟩ := h
  ⟨⟨⟨rep f.S, g⟩, rep f.d, rep f.m, rep f.up, rep f.down⟩,
   .rep _, h, .rep _, .rep _, .rep _, .rep _⟩

variable {f : Forge K} {g : Hy (Forge ℝ)}

/-! ## Seed -/

theorem reads_seed (r : f.Read g) {p} {x : Hy (Turn ℝ)}
    (reg : West.Regular f.toAlloy p) (h : Reads p x) :
    Reads (f.seed p) (seed g x) := by
  have pos : Reads (f.pointWith K.sqrt p) (g.pointWith Real.sqrt x) := by
    unfold Alloy.pointWith radialWith pitchWith
    zread [r.S, h]
  have m := r.metric trivial pos
  have poise : Reads (f.poiseWith K.sqrt p) (g.poiseWith Real.sqrt x) := by
    unfold Alloy.poiseWith radialWith pitchWith
    zread [r.S, h]
  have west : Reads (Alloy.west (A := K)) Alloy.west := by
    unfold Alloy.west
    zread
  have aim : Reads (f.aimWith K.sqrt p) (g.aimWith Real.sqrt x) := by
    simp only [Alloy.aimWith, Alloy.amountWith, Geod.bil]
    zread [poise, west, m]
    exact reg.quad_ok.ne'
  exact pos.pair (m.mulVec aim).neg

theorem lifts_seed (h : Lifts f.g) :
    LiftsOn f.seed {p | West.Regular f.toAlloy p} :=
  let ⟨g, r⟩ := exists_read h
  ⟨seed g, fun _ reg _ hx => reads_seed r reg hx⟩

/-! ## Ray and meridian -/

/-- Rendering availability at a shot datum. -/
structure Pad (f : Forge K) (w : ℝ) (x : ShotPt K) : Prop where
  regular : West.Regular f.toAlloy x.1
  frame : Round.Frame f.S f.g (f.ray x.1 x.2)
  safe : ∃ a ≤ w, Safe a (Round.scale 1) f.g (f.seed x.1) x.2

/-- Rendering availability through a disc, together with hol regularity;
lets us render output meridian velocities by differentiation. -/
structure Wide (f : Forge K) (w : ℝ) (x : ShotPt K) : Prop where
  pads {y} : y ∈ disc w x → Pad f w y
  hol : Hol f.pointAt (disc w x)

variable {w : ℝ} {s : Hy ℝ}

section
variable {x : ShotPt K}

theorem Wide.pad (h : Wide f w x) : Pad f w x :=
  h.pads (by rw [mem_disc, sub_self]; exact .zero)

theorem slide : MapsTo (fun t => (x.1, t)) (disc w x.2) (disc w x) :=
  fun _ ht => mem_disc.mpr
    (High.pair (show High w (x.1 - x.1) by rw [sub_self]; exact .zero) ht)

theorem Wide.hol_spot (h : Wide f w x) : Hol (f.spot x.1) (disc w x.2) :=
  h.hol.comp (f := fun t => (x.1, t)) ((Hol.const x.1).pair .id) (slide (x := x))

variable [TravelAPI] {y : Hy (ShotPt ℝ)}

theorem Pad.ray (h : Pad f w x) (r : f.Read g) (hs : Fine w s) (hx : Reads x y) :
    Reads (f.ray x.1 x.2) (Studio.ray g s y.1 y.2) :=
  let ⟨_, le, safe⟩ := h.safe
  TravelAPI.reads safe (fun _ _ _ _ => r.metric trivial) (shrink hs le)
    (reads_seed r h.regular hx.fst) hx.snd

theorem Pad.point (h : Pad f w x) (r : f.Read g) (hs : Fine w s) (hx : Reads x y) :
    Reads (f.pointAt x) (Studio.point g s y) :=
  let z := (h.ray r hs hx).fst
  let rad := reads_srad z
  have ne : srad (f.ray x.1 x.2).1 ≠ 0 := by
    intro h0
    have b := h.frame.band
    rw [h0] at b
    norm_num at b
  ((z.apply 3).div rad ne).pair ((rad.sub (.ofNat _)).div r.S h.regular.S.ne')

variable {c : Hy (Turn ℝ)}

theorem Wide.modelY (h : Wide f w x) (r : f.Read g) (hs : Fine w s) (hc : Reads x.1 c) :
    ModelsOn (f.Y x.1) (Y g s c) (disc w x.2) :=
  fun _ ht _ hy => ((h.pads (slide ht)).point r hs (hc.pair hy)).fst

theorem Wide.modelR (h : Wide f w x) (r : f.Read g) (hs : Fine w s) (hc : Reads x.1 c) :
    ModelsOn (f.R x.1) (R g s c) (disc w x.2) :=
  fun _ ht _ hy => ((h.pads (slide ht)).point r hs (hc.pair hy)).snd

variable [TransferTheory] [FilterTheory]

theorem Wide.vector (h : Wide f w x) (r : f.Read g) (hs : Fine w s) (hx : Reads x y) :
    Reads (f.vectorAt x) (Studio.vector g s y) :=
  let ⟨_, _, rs, e, pos, le⟩ := hs
  ((h.modelY r hs hx.fst).render_difZ h.hol_spot.fst rs e pos le hx.snd .one).pair
    ((h.modelR r hs hx.fst).render_difZ h.hol_spot.snd rs e pos le hx.snd .one)

theorem Wide.heading (h : Wide f w x) (r : f.Read g) (hs : Fine w s) (hx : Reads x y) :
    Reads (f.headingAt x) (Studio.heading g s y) :=
  let vel := reads_vel r (h.pad.ray r hs hx) h.pad.frame.regular
  have pos : 0 < Round.pace f.g (f.ray x.1 x.2) := lt_of_lt_of_le (by norm_num) h.pad.frame.pace.1
  (((vel.apply 0).div (.sqrt (.ofNat _)) (K.sqrt_pos.mpr (by norm_num)).ne').inv pos.ne').smul
    (h.vector r hs hx)

omit [TravelAPI] in
theorem reads_acc {F : K → K} {G : Hy (ℝ → ℝ)}
    (h : ModelsOn F G (disc w 0)) (hol : Hol F (disc w 0)) (hs : Fine w s) :
    Reads (Round.sec F 0) (acc s G) := by
  obtain ⟨_, _, rs, e, pos, le⟩ := hs
  have v : Reads (fun _ : Fin 2 => (1 : K)) (fun _ => (1 : ℝ)) := fun _ => .one
  have a := h.render_iterZ hol rs e pos le .zero v
  simp only [iterZ_succ, iterZ_zero] at a
  exact a

theorem Wide.tilt (h : Wide f w (f.core, 0)) (ne : difZ (f.Y' f.core) 0 1 ≠ 0)
    (r : f.Read g) (hs : Fine w s) (hc : Reads f.core c) :
    Reads f.tilt (Studio.tilt g s c) :=
  (reads_acc (h.modelR r hs hc) h.hol_spot.snd hs).div
    (reads_acc (h.modelY r hs hc) h.hol_spot.fst hs) ne

theorem lifts_meridian (hg : Lifts f.g) {U : Set (ShotPt K)}
    (h : ∀ x ∈ U, Wide f w x) :
    LiftsOn f.pointAt U ∧ LiftsOn f.vectorAt U ∧ LiftsOn f.headingAt U :=
  let ⟨g, r⟩ := exists_read hg
  let ⟨s, hs⟩ := exists_fine w
  ⟨⟨point g s, fun _ hx _ hy => (h _ hx).pad.point r hs hy⟩,
   ⟨vector g s, fun _ hx _ hy => (h _ hx).vector r hs hy⟩,
   heading g s, fun _ hx _ hy => (h _ hx).heading r hs hy⟩

end

/-! ## Arch labels -/

theorem reads_core {d : Hy (Dial ℝ)} (h : Reads f.dial d) :
    Reads f.core (core d) := by
  unfold Forge.core Dial.turn core Dial.turnWith crown pitch pitchWith
  zread [h]

/-- Reading parameters for the arch labels. -/
structure Params (f : Forge K) (g : Hy (Forge ℝ)) (c : Hy (Turn ℝ)) (a : Hy ℝ) :
    Prop extends f.Read g where
  core : Reads f.core c
  tilt : Reads f.tilt a

theorem exists_params (h : Lifts f.g) : ∃ g c a, Params f g c a :=
  let ⟨_, r⟩ := exists_read h
  ⟨_, _, _, r, .rep _, .rep _⟩

variable {c : Hy (Turn ℝ)} {a : Hy ℝ}

theorem Params.step (r : Params f g c a) (i : Copy) :
    Reads (f.stepWith f.tilt i) (g.stepWith a i) := by
  cases i <;>
    simp only [Forge.stepWith, Forge.lineWith, Forge.μ] <;>
    zread [r.m, r.tilt]

variable [Request] [Design] [Block]

theorem Params.bend (r : Params f g c a) (i : Copy) {x} {y : Hy ℝ} (h : Reads x y) :
    Reads (f.bend i x) (g.bendWith c a i y) := by
  simp only [Forge.bend, Forge.bendWith, Forge.lineWith, Forge.μ, Forge.δ]
  zread [r.m, r.d, r.tilt, r.core, r.step i, h]

variable {i : Copy}

theorem Params.top (r : Params f g c a) {x} {y : Hy ℝ}
    (reg : West.Regular f.toAlloy (f.bend i x)) (h : Reads x y) :
    Reads (f.top i x) (Studio.top g c a i y) :=
  reads_seed r.toRead reg (r.bend i h)

/-- Rendering availability for cost and delay. -/
structure Plate (f : Forge K) (w : ℝ) (i : Copy) (x : K) : Prop where
  regulars {y} : y ∈ disc w x → West.Regular f.toAlloy (f.bend i y)
  hol : Hol (f.top i) (disc w x)
  gain : (f.top i x).2 0 ≠ 0

variable {x : K} {y : Hy ℝ}

theorem Plate.regular (p : Plate f w i x) :
    West.Regular f.toAlloy (f.bend i x) :=
  p.regulars (by rw [mem_disc, sub_self]; exact .zero)

theorem Params.cost (r : Params f g c a) (p : Plate f w i x) (hx : Reads x y) :
    Reads (f.cost i x) (Studio.cost g c a i y) := by
  simp only [Forge.cost, Studio.cost, spin]
  zread [r.top p.regular hx]
  exact p.gain

variable [TransferTheory] [FilterTheory]

theorem Params.delay (r : Params f g c a) (hs : Fine w s)
    (p : Plate f w i x) (hx : Reads x y) :
    Reads (f.delay i x) (Studio.delay g s c a i y) := by
  have hm : ModelsOn (fun z => (f.top i z).1)
      (fun z => (Studio.top g c a i z).1) (disc w x) :=
    fun _ hz _ hv => (r.top (p.regulars hz) hv).fst
  obtain ⟨_, _, rs, e, pos, le⟩ := hs
  have deriv := hm.render_difZ p.hol.fst rs e pos le hx .one
  have b := r.top p.regular hx
  exact (ZRead.Builtin.dot b.snd deriv).div (b.snd.apply 0) p.gain

theorem lifts_delay (h : Lifts f.g) (w : ℝ) (i : Copy) :
    LiftsOn (f.delay i) {x | Plate f w i x} :=
  let ⟨_, _, _, r⟩ := exists_params h
  let ⟨_, hs⟩ := exists_fine w
  ⟨_, fun _ hp _ hx => r.delay hs hp hx⟩

variable [RenderIntegrationTheory]

theorem Params.lag (r : Params f g c a) (hs : Fine w s)
    (p : ∀ z ∈ uIcc 0 x, Plate f w i z) (hx : Reads x y) :
    Reads (f.lag i x) (Studio.lag g s c a i y) := by
  unfold Forge.lag Studio.lag
  apply render_boxZ_k .zero hx
  rw [boxZ_set_k]
  exact fun _ hz _ hy => r.delay hs (p _ hz) hy

theorem lifts_lag (h : Lifts f.g) (w : ℝ) (i : Copy) :
    LiftsOn (f.lag i) {x | ∀ z ∈ uIcc 0 x, Plate f w i z} :=
  let ⟨_, _, _, r⟩ := exists_params h
  let ⟨_, hs⟩ := exists_fine w
  ⟨_, fun _ hp _ hx => r.lag hs hp hx⟩

variable [TravelAPI] {l : Launch K} {b : Hy (Launch ℝ)} {t : K} {u : Hy ℝ}

theorem Params.arc (r : Params f g c a) (hs : Fine w s)
    (p : ∀ z ∈ uIcc 0 (l 2), Plate f w i z)
    (pad : Pad f w (f.bend i (l 2), t))
    (hl : Reads l b) (ht : Reads t u) :
    Reads (f.arc i l t) (Studio.arc g s c a i b u) :=
  let z := pad.ray r.toRead hs ((r.bend i (hl.apply 2)).pair ht)
  let clk := (hl.apply 0).sub (r.lag hs p (hl.apply 2))
  (reads_shift clk (reads_rot (hl.apply 1) z.fst)).pair
    (reads_rot (hl.apply 1) z.snd)

/-- Rendering availability for goods. -/
structure Counter (f : Forge K) (w : ℝ) (i : Copy) (l : Launch K) : Prop where
  plates : ∀ z ∈ uIcc 0 (l 2), Plate f w i z
  pad : Pad f w (f.bend i (l 2), i.hinge)
  regular : (f.g (f.arc i l i.hinge).1).det ≠ 0

theorem Params.goods (r : Params f g c a) (hs : Fine w s)
    (h : Counter f w i l) (hl : Reads l b) :
    Reads (Forge.goods (f.pendant i) l) (Forge.goods (pendant g s c a i) b) :=
  let p := h.plates _ right_mem_uIcc
  let z := r.arc hs h.plates h.pad hl (reads_hinge i)
  let gain := (r.top p.regular (hl.apply 2)).snd.apply 0
  (r.cost p (hl.apply 2)).pair (z.fst.pair (gain.pair (reads_vel r.toRead z h.regular)))

theorem lifts_goods (h : Lifts f.g) (w : ℝ) (i : Copy) :
    LiftsOn (Forge.goods (f.pendant i)) {l | Counter f w i l} :=
  let ⟨_, _, _, r⟩ := exists_params h
  let ⟨_, hs⟩ := exists_fine w
  ⟨_, fun _ hl _ hx => r.goods hs hl hx⟩

/-! ## Assembly -/

/-- Conditions to render from the etcher. -/
structure Equipped (f : Forge K) (w : ℝ) : Prop where
  pad {x : ShotPt K} : x ∈ f.window → Pad f w x
  core : Wide f w (f.core, 0)
  acc : difZ (f.Y' f.core) 0 1 ≠ 0
  counter {i : Copy} {l : Launch K} : |l 2| ≤ f.breadth → Counter f w i l

theorem Equipped.made {dw : ℝ} {q : Etcher}
    (h : Equipped f w) (est : f.Estimate dw)
    (hq : Etches q) (r : f.Read g) (hs : Fine w s) :
    f.Made (product q g s) := by
  have hm : ModelsOn f.pointAt (point g s) f.window :=
    fun _ hx _ hy => (h.pad hx).point r hs hy
  obtain ⟨dial, hook⟩ := hq est r.up r.down hm
  refine ⟨dial, hook, ?_⟩
  intro i l hl b hb
  have c := reads_core dial
  exact Params.goods ⟨r, c, h.core.tilt h.acc r hs c⟩ hs (h.counter hl) hb

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Studio
