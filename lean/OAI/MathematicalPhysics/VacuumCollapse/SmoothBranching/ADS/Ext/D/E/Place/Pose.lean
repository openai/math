module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Fairy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Album
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Knot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac

/-!
# Constructing a transition wave pose

A transition packet is built at the G widths. On a bright patch it
also speaks phases at the finer E width; there we must match the G
tones *exactly*. We construct a coherent pose and a broad extension,
using the annular geometry, period rule and frequency bounds supplied
with the transition packet. This is the pose input to the E atlas.

The hue packets consist of many short-chord sectors (built into
the spindles of the G roll; the G chords are longer than the E
patches). Think of the desired exact phase not just as a value mod
turns. Choose one precise lift/label, the one that actually lands
on the given **pocket** point (mod the turn in its angle Y, but
no change in its T,Z). In a sector, the formula behind the phase
is the inverse chord (`coord`) followed by an affine functional
of the label and screen matrix (`voice`). We can keep speaking
that same formula throughout an active E window; changing T,Z
amounts to a shift linear in the change (`affine`, `parts_slide`).
Compare `Knot` for other types of motion tests.

* `Patch` and `Flash`: sector on short scale; additionally,
  with positive light. Given *any* branch there, adjust by
  sliding to achieve the T,Z normalization. Only one center/turn
  is possible by spacing and angle bounds (`Flash.unique`).
  Hence averaging aligned branches (`focus`) returns the sector
  choice exactly, while ensuring joint liftability.
* `glow`: exact activation reading = light × shine × canvas
  at **any** positive-light lift. Through a bright E window
  this will simply be shine and light will be full, with the
  same sector and angle turn still operative (`Floor.window`).
* Keep the sector formula as the broad-scale extension as
  well (without requiring branches or illumination there).
  Price via `Patch.price_parts` and `voice_price`. Though a
  phase may be huge, this works on differences: use the
  rate of the inverse chord. All combined in `Stage.tone`.
* Obtain the inputs from the G roll certificate and picture
  albums (`of_concert`).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Sprite

open ZoomCalc T.Glide DSL D.Geo DSL.Geo G.Head
open scoped Matrix

section
variable [Request] [Design] [Forecast] [Zoom]

/-! ## Speaking on a sector

For fixed sector (pivot coordinate `y`), the phase is affine in two
variables: launchpoint and screen matrix. This is the convenient
place to record its fee.
-/

abbrev Parts := Launch K × Sym K

section
variable {m : Menu} (r : Roll m K) (h : G.Hue m) (y : K)

def penL (a : G.Pool m) (i : Fin 24) (k t : K) : Parts →ₗ[K] K where
  toFun s := r.pen h a i k t (y,s)
  map_add' := by
    intro s u
    simp only [Roll.pen, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Matrix.add_mulVec, dotProduct_add]
    ring
  map_smul' := by
    intro z s
    simp only [Roll.pen, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.smul_mulVec,
      dotProduct_smul, RingHom.id_apply, smul_eq_mul]
    ring

def maskL : Parts →ₗ[K] K where
  toFun s := r.penMask h y s.1
  map_add' s u := by simp only [Roll.penMask, Prod.fst_add, Pi.add_apply]; ring
  map_smul' z s := by
    simp only [Roll.penMask, Prod.smul_fst, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

def musicL (d : Row m K) : Parts →ₗ[K] K where
  toFun s := ∑ a, ∑ i ∈ vertexSet a,
    penL r h y a i ((d.hard.knot a).full i) ((d.hard.tick a).full i) s
  map_add' := by simp only [map_add, Finset.sum_add_distrib, implies_true]
  map_smul' := by simp only [map_smul, RingHom.id_apply, Finset.smul_sum, implies_true]

variable (d : Row m K)

def voice (a : G.Pool m) (s : Parts) : K :=
  musicL r h y d s + (2 * K.pi) * d.mask * (maskL r h y s - r.pool a)

def voiceL : Parts →ₗ[K] K :=
  musicL r h y d + ((2 * K.pi) * d.mask) • maskL r h y

theorem voice_sub (a : G.Pool m) (s u : Parts) :
    voice r h y d a s - voice r h y d a u = voiceL r h y d (s - u) := by
  simp only [voice, voiceL, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_sub]
  ring

theorem voice_hol {S : Set K4} {g : K4 → Parts} (hg : Hol g S) (a : G.Pool m) :
    Hol (fun p => voice r h y d a (g p)) S :=
  (hg.linear (musicL ..)).add ((Hol.const _).mul ((hg.linear (maskL ..)).sub (.const _)))

theorem voice_turn {s u : Parts} (hs : r.Seam h (y,s) (y,u))
    (hd : ∀ i, IntK (d.write i)) (a) :
    Turn (voice r h y d a s - voice r h y d a u) := by
  rw [voice, voice, add_sub_add_comm, ← mul_sub, sub_sub_sub_cancel_right]
  rw [Turn, add_div]
  apply IntK.add
  · exact hs.line _ (fun p i => hd (.knot p i)) (fun p i => hd (.tick p i))
  · have dne : 2 * K.pi ≠ 0 := mul_ne_zero two_ne_zero K.pi_pos.ne'
    rw [mul_assoc, mul_div_cancel_left₀ _ dne]
    exact (hd .mask).mul hs.mask

abbrev fee (m : Menu) (f : ℝ) := f * db m * c 12.3

open scoped G.BandPrice

variable {r} {f : ℝ} [Pen.Press]
variable (reg : r.Register f) (ink : r.Ink f) (marks : r.Marks f)

include reg ink in
theorem weight_price (a : G.Pool m) (i) (k t) (hk : Price 0 k) (ht : Price 0 t) :
    Price 0 (r.weight h a i k t) := by
  have hp : Price 0 (r.plot h t) := by
    apply (ht.div (reg.tau.2.mul (reg.mesh_price h).2)).mono
    linarith only [reg.grid_pos h]
  have w := (ink.repair h a i k t hk hp).mono (show 0 ≤ _ by eprice [reg.pos])
  have z : Price 0 (k * r.ref a i) := by simpa using hk.mul (ink.ref a i).1
  simpa using w.add z

include reg ink marks in
theorem pen_price (a : G.Pool m) (i) (k t) (hk : Price 0 k) (ht : Price 0 t)
    {s : Parts} (hs : Price 0 s) :
    Price (-fee m f) (penL r h y a i k t s) := by
  have v := ink.vel a i
  let H := f * G.Spice.hard m
  let D := f * G.Spice.dilation m
  have hD : 0 < D := by unfold D; eprice [reg.pos]
  have hHD : H + 2 * D ≤ fee m f := by unfold H D; eprice [reg.pos]
  have h1 : Price (-H) (r.hard h) := by
    rw [Roll.hard, reg.n, reg.tier]
    simpa using (Price.mon (-H)).mul (reg.tau.1.pow (level h))
  have h2 : Low D r.alpha := by rw [reg.alpha]; exact (ExactPrice.mon _).2
  have h3 := hs.snd.mulVec v
  have h4 : Price (0 + (0+0)) (r.vel a i ⬝ᵥ (s.2 *ᵥ r.vel a i)) :=
    Price.sum fun j _ => (v.apply j).mul (h3.apply j)
  have h5 := ((v.apply 0).mul (hs.fst.apply 1)).add ((v.apply 1).mul (hs.fst.apply 2))
  apply Price.add
  · refine ((h1.mul (weight_price h reg ink a i k t hk ht)).mul (Price.add (Price.add
      ((hs.fst.apply 0).div (h2.pow 2)) ((h5.div h2).mono ?_)) (h4.mono ?_))).mono ?_
    all_goals push_cast; linarith only [hD, hHD]
  · have u := (hk.smul (marks.dot h a i 0 y)).add (ht.smul (marks.dot h a i 1 y))
    apply (((u.apply 0).mul (hs.fst.apply 0)).add ((u.apply 1).mul (hs.fst.apply 1))).mono
    eprice [reg.pos]

omit [Pen.Press] in
include reg marks in
theorem mask_price {s : Parts} (hs : Price 0 s) : Price (-fee m f) (maskL r h y s) := by
  have hp : Price 0 r.pitch := by
    rw [reg.pitch]
    exact (Price.mon _).mono (by eprice [reg.pos])
  have h0 := hs.fst.apply 0
  have h1 := hs.fst.apply 1
  have a := marks.fix h y
  apply Price.add
  · have hs : Price (-(f * h.mask)) (r.soft h) := by rw [reg.soft]; exact .mon _
    exact (hs.mul (h0.add (by simpa using hp.mul h1))).mono (by eprice [reg.pos])
  · exact (((a.apply 0).mul h0).add ((a.apply 1).mul h1)).mono (by eprice [reg.pos])

include reg ink marks in
theorem voice_price (hd : ∀ i, Price 0 (d.write i)) {s : Parts} (hs : Price 0 s) :
    Price (-fee m f) (voiceL r h y d s) := by
  have ext {l : Label K} (hl : ∀ j, Price 0 (l j)) (i) : Price 0 (l.full i) := by
    refine Fin.lastCases ?_ ?_ i
    · rw [Label.full_last]; exact .zero
    · intro j; rw [Label.full_castSucc]; exact hl _
  rw [voiceL, LinearMap.add_apply, LinearMap.smul_apply]
  apply Price.add
  · exact Price.sum fun a _ => Price.sum fun i _ =>
      pen_price h y reg ink marks a i _ _
        (ext (l := d.hard.knot a) (fun j => hd (.knot a j)) i)
        (ext (l := d.hard.tick a) (fun j => hd (.tick a j)) i) hs
  · have hm : Price 0 d.mask := hd .mask
    have hp : Price 0 K.pi := Price.real _
    simpa only [zero_add] using
      (((Price.ofNat 2).mul hp).mul hm).smul (mask_price h y reg marks hs)

end

end

variable [Zoom]

open Geo.Knot

/-! ## Sector coordinates

We first construct the pose on each coil. At a pocket point, try
an inverse branch of its image supplied by the spindle. Its time
and longitude need not be what we wanted: reset those exactly by
sliding the launchpoint. We show that at positive light all such
choices give the same answer. So the weighted formula (also defined
away from the light, and available for lifting) achieves the exact
choice.

`Patch` fixes a sector and an angle lift; `coord` is the corresponding
pose; `Flash` additionally insists on strictly positive light there.
-/

def align {R : Type} [Field R] (s : Spindle R) (p : Vec R) (a : Coord R) : Coord R :=
  (a.1 + s.delta (s.center a.1) (p 0 - s.play a 0) (p 1 - s.play a 1), a.2)

def focus {R : Type} [Field R] (s : Spindle R) (p x : Vec R) : Coord R :=
  ∑ j, s.wing.chart.share j x • align s p (s.wing.chart.back j x)

def point (Y : K) (p : K4) := p + ![0,0,0,Y]

def coord (c : Coil) (y Y : K) (p : K4) : Coord K :=
  (c.chord y).back (point Y p)

structure Patch (c : Coil) (y Y : K) (p : K4) : Prop extends Sector c y where
  rev : c.rev = false
  turn : Turn (Y / c.b.a)
  short : c.short y (point Y p)

structure Flash (c : Coil) (y Y : K) (p : K4) : Prop extends Patch c y Y p where
  light : 0 < c.wing.chart.light (coord c y Y p)

section
variable {c : Coil} {y Y : K} {p : K4}

theorem shift_delta (h : Sector c y) (t z : K) :
    (c.chord y).shift t z = c.spindle.delta y t z := by
  have s : c.pure y (pivot y) := by
    change Price _ (y - y)
    rw [sub_self]
    exact .zero
  have l := h.tuned.labels h.center s
  simp only [Spindle.delta, l.azim, l.tilt]
  rfl

namespace Patch
variable (h : Patch c y Y p)
include h

theorem region : point Y p ∈ c.region y := h.valid.region h.short

theorem site : Site c y (coord c y Y p) := h.back h.short

theorem point_eq : c.spindle.play (coord c y Y p) = point Y p :=
  h.play h.short

theorem depth : c.depth (coord c y Y p) = p 2 := by
  rw [Coil.depth, h.point_eq]
  exact add_zero _

theorem angle : c.Y (coord c y Y p) = p 3 + Y := by
  rw [Coil.Y, h.point_eq]
  rfl

theorem band : p ∈ c.b.pocketBand :=
  Cove.band h.valid.regular ((h.depth ▸ (show Price _ (c.depth _) from h.site.short.1)).high
    (h.valid.cost_lt_broad.trans h.valid.broad_lt_two))

theorem pos : c.wing.chart.pos (coord c y Y p) = c.b.pocketChart p := by
  rw [h.site.place.pos, Coil.cart, Coil.pocket, Coil.place, h.rev, h.point_eq]
  change c.b.pocketChart (point Y p) = _
  rw [point, Spring.shift_chart h.valid.regular h.band _ _ h.turn]
  simp [wheel]

theorem slide_coord (t z : K) :
    coord c y Y (slide t z p) = (c.chord y).slide t z (coord c y Y p) := by
  have e : point Y (slide t z p) = slide t z (point Y p) := add_right_comm ..
  rw [coord, e, h.safe.back_slide h.region]
  rfl

theorem slide_patch (t z : K) : Patch c y Y (slide t z p) := by
  refine ⟨h.toSector, h.rev, h.turn, ?_⟩
  have e : point Y (slide t z p) = slide t z (point Y p) := add_right_comm ..
  rw [e]
  change Price _ (point Y p 2 + 0) ∧ Price _ (point Y p 3 + 0 - y)
  rw [add_zero, add_zero]
  exact h.short

end Patch

variable {a b : Coord K}

private theorem crest_eq (sa : Site c y a) (sb : Site c y b) (t z)
    (e : b = (c.chord y).slide t z a) : c.crest b.1 = c.crest a.1 := by
  have l := sa.tuned.labels sa.center sa.wavy.1
  have r := sb.tuned.labels sb.center sb.wavy.1
  have c₂ : b.1 2 = a.1 2 := by rw [e]; exact add_zero _
  rw [Coil.crest, Coil.crest, r.crest, l.crest, Chord.crest, Chord.crest, c₂]

private theorem light_eq (sa : Site c y a) (sb : Site c y b) (t z)
    (e : b = (c.chord y).slide t z a) (ex : c.depth b = c.depth a) :
    c.wing.chart.light b = c.wing.chart.light a := by
  rw [sb.tuned.lit.light sb.wave, sa.tuned.lit.light sa.wave, crest_eq sa sb t z e, ex]

theorem Flash.move (h : Flash c y Y p) (t z) : Flash c y Y (slide t z p) := by
  let g := h.slide_patch t z
  refine ⟨g, ?_⟩
  rw [light_eq h.site g.site t z (h.slide_coord t z)
    (by rw [g.depth, h.depth]; exact add_zero _)]
  exact h.light

/-- Aligning a branch at positive light: correct its label to reach the
precise T,Z. -/
theorem align_flash (k : c.Tuned) (kr : c.rev = false)
    (hp : p ∈ c.b.pocketBand)
    (ha : 0 < c.wing.chart.light a) (ep : c.wing.chart.pos a = c.b.pocketChart p) :
    ∃ y Y, Flash c y Y p ∧ align c.spindle p a = coord c y Y p ∧
      c.depth a = p 2 ∧ c.crest (coord c y Y p).1 = c.crest a.1 := by
  let y := c.spindle.center a.1
  have sa : Site c y a := Site.at_center k (k.lit.wavy ha)
  let u := c.spindle.play a
  have hp' : Peer c.b u p := by
    have e := (peer k (Knot.held c) sa.wave hp ep).symm
    simpa [Coil.pocket, Coil.place, kr] using e
  let Y := u 3 - p 3
  let t := p 0 - u 0
  let z := p 1 - u 1
  have ex : point Y p 2 = u 2 := (add_zero _).trans hp'.depth.symm
  have ey : point Y p 3 = u 3 := add_sub_cancel _ _
  have g : Patch c y Y p :=
    ⟨sa.toSector, kr, hp'.turn, ⟨by rw [ex]; exact sa.short.1, by rw [ey]; exact sa.short.2⟩⟩
  have ef : point Y p = slide t z u := by
    funext i
    fin_cases i
    · exact (add_zero _).trans (add_sub_cancel _ _).symm
    · exact (add_zero _).trans (add_sub_cancel _ _).symm
    · exact ex.trans (add_zero _).symm
    · exact ey.trans (add_zero _).symm
  have eb : coord c y Y p = (c.chord y).slide t z a := by
    rw [coord, ef, g.safe.back_slide (g.valid.region sa.short), sa.read]
  refine ⟨y, Y, ⟨g, ?_⟩, ?_, hp'.depth, crest_eq sa g.site t z eb⟩
  · rw [light_eq sa g.site t z eb (g.depth.trans hp'.depth.symm)]
    exact ha
  · rw [eb, Chord.slide, shift_delta g.toSector]
    rfl

theorem Flash.angle_le [Jump] (g : Flash c y Y p) :
    |p 3 + Y - y| ≤ 3 * c.ℓ := by
  have h := ((Jump.coil g.tuned).glint g.light).angle
  rwa [g.angle, g.site.center_eq] at h

variable [Jump] [Scanner]

/-- At one pocket point, positive light determines both the sector
and the angle turn. -/
theorem Flash.unique {y' Y' : K} (g : Flash c y Y p) (h : Flash c y' Y' p) :
    y = y' ∧ Y = Y' := by
  have a : c.b.a ≠ 0 := g.valid.regular.a.pos.ne'
  have t : Turn ((Y' - Y) / c.b.a) := by
    rw [sub_div, Turn, sub_div]
    exact IntK.sub h.turn g.turn
  have r := g.tuned.thread.ribbon
  have b : |y + c.b.a * ((Y' - Y) / c.b.a) - y'| < c.ribbon.step := by
    rw [mul_div_cancel₀ _ a, abs_lt]
    constructor <;>
      linarith only [abs_le.mp g.angle_le, abs_le.mp h.angle_le, r.spacing, g.valid.ℓ_pos]
  obtain ⟨e, z⟩ := Scanner.separate g.valid r g.center h.center t b
  exact ⟨e, (sub_eq_zero.mp ((div_eq_zero_iff.mp z).resolve_right a)).symm⟩

omit [Jump] [Scanner] in
theorem Flash.pad_eq (g : Flash c y Y p) :
    c.wing.chart.pad (c.b.pocketChart p) = c.wing.chart.light (coord c y Y p) := by
  rw [← g.pos]
  exact g.tuned.chart_legal.pad_at g.light

theorem Flash.focus_eq (g : Flash c y Y p) :
    focus c.spindle p (c.b.pocketChart p) = coord c y Y p := by
  have L := g.tuned.chart_legal
  have pos : 0 < c.wing.chart.pad (c.b.pocketChart p) := g.pad_eq.symm ▸ g.light
  calc
    _ = ∑ j, c.wing.chart.share j (c.b.pocketChart p) • coord c y Y p := by
      unfold focus
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases (L.share j (c.b.pocketChart p)).1.eq_or_lt with h|h
      · rw [← h, zero_smul, zero_smul]
      · have ha := (L.light_back pos h).symm ▸ pos
        obtain ⟨y', Y', g', e, _⟩ := align_flash g.tuned g.rev g.band ha (L.pos_back pos h)
        obtain ⟨rfl,rfl⟩ := g.unique g'
        rw [e]
    _ = _ := by rw [← Finset.sum_smul, L.sum_share pos, one_smul]

omit [Jump] [Scanner] in
theorem flash_of_pad (k : c.Tuned) (kr : c.rev = false) (hp : p ∈ c.b.pocketBand)
    (pos : 0 < c.wing.chart.pad (c.b.pocketChart p)) :
    ∃ y Y, Flash c y Y p := by
  have L := k.chart_legal
  obtain ⟨j,h⟩ : ∃ j, 0 < c.wing.chart.share j (c.b.pocketChart p) := by
    by_contra! n
    exact not_le_of_gt zero_lt_one
      (by rw [← L.sum_share pos]; exact Finset.sum_nonpos fun j _ => n j)
  obtain ⟨y,Y,g,_⟩ := align_flash k kr hp ((L.light_back pos h).symm ▸ pos) (L.pos_back pos h)
  exact ⟨y,Y,g⟩

theorem same_markers (k : c.Tuned) (kr : c.rev = false) (s : c.wing.chart.Same a b) :
    c.wing.shine a.1 = c.wing.shine b.1 ∧ c.wing.canvas a = c.wing.canvas b := by
  have wa := k.lit.wavy s.left
  have wb := k.lit.wavy s.right
  have hp := k.band wa
  have ea := (k.place_at wa).pos
  obtain ⟨y,Y,g,_,x,z⟩ := align_flash k kr hp s.left ea
  obtain ⟨y',Y',g',_,x',z'⟩ := align_flash k kr hp s.right (s.pos.symm.trans ea)
  obtain ⟨rfl,rfl⟩ := g.unique g'
  rw [k.lit.beam wa.isPure, k.lit.beam wb.isPure, k.lit.canvas wa, k.lit.canvas wb,
    ← z, ← z', x, x']
  exact ⟨rfl,rfl⟩

end

def glow {R : Type} [Field R] (w : Wing R) (x : Vec R) :=
  w.chart.pad x * ∑ j, w.chart.share j x * w.shine (w.chart.back j x).1 *
    w.canvas (w.chart.back j x)

theorem glow_pad {c : Coil} {x} (k : c.Tuned) (h : 0 < glow c.wing x) :
    0 < c.wing.chart.pad x :=
  (k.chart_legal.pad x).1.lt_of_ne fun e => by
    rw [glow, ← e, zero_mul] at h
    exact lt_irrefl _ h

theorem glow_eq [Jump] [Scanner] {c : Coil} (k : c.Tuned) (kr : c.rev = false) {x a}
    (ep : c.wing.chart.pos a = x) (ha : 0 < c.wing.chart.light a) :
    glow c.wing x = c.wing.chart.light a * c.wing.shine a.1 * c.wing.canvas a := by
  have L := k.chart_legal
  have pad : c.wing.chart.pad x = _ := ep ▸ L.pad_at ha
  have pos : 0 < c.wing.chart.pad x := pad.symm ▸ ha
  rw [glow, pad, mul_assoc]
  apply congrArg
  calc
    _ = ∑ j, c.wing.chart.share j x * (c.wing.shine a.1 * c.wing.canvas a) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases (L.share j x).1.eq_or_lt with h|h
      · rw [← h, zero_mul, zero_mul, zero_mul]
      · obtain ⟨es, ec⟩ := same_markers k kr
          ⟨ha, (L.light_back pos h).symm ▸ pos, ep.trans (L.pos_back pos h).symm⟩
        rw [es, ec, mul_assoc]
    _ = _ := by rw [← Finset.sum_mul, L.sum_share pos, one_mul]

/-! ## Passing to an E window

The E windows sit high enough above the lower G taper.
Here, a sector with positive shine is in fact fully lit.
The only precision estimate needed for stability of this
pattern is that of the *normalized* launch height (`Stroke.crest`).
-/

structure Floor (c : Coil) (d : ℝ) : Prop where
  tuned : c.Tuned
  rev : c.rev = false
  scale : c.scale = 1
  taper : c.taper.hi = -0.1 * c.diam
  gap : c.fee < d
  broad : c.broad ≤ 0.1 * d

section
variable {c : Coil} {y Y : K} {p : K4}

theorem Patch.full [Jump] [Scanner] (g : Patch c y Y p)
    (floor : c.taper.hi ≤ p 2)
    (shine : 0 < c.wing.shine (coord c y Y p).1) :
    c.wing.chart.light (coord c y Y p) = 1 ∧
    glow c.wing (c.b.pocketChart p) = c.wing.shine (coord c y Y p).1 := by
  have canvas := (Jump.coil g.tuned).full shine g.site.wave (g.depth.symm ▸ floor)
  have light := g.tuned.canvas_implies_lit (canvas.symm ▸ zero_lt_one)
  exact ⟨light, by
    rw [glow_eq g.tuned g.rev g.pos (light.symm ▸ zero_lt_one), light, canvas, one_mul, mul_one]⟩

theorem window_center (d : ℝ) (z : K) : Glass.center z ∈ Glass.window d z := by
  refine ⟨Price.zero, ?_⟩
  change Price d (z - z)
  rw [sub_self]
  exact .zero

namespace Floor
variable {d : ℝ} (f : Floor c d) {z : K} (hp : p ∈ Glass.window d z)

include f hp

theorem depth : High (2 * c.fee) (p 2) :=
  hp.1.high (by gcongr; exact f.gap)

theorem band : p ∈ c.b.pocketBand := by
  have h := f.tuned.pattern
  exact Cove.band h.regular ((f.depth hp).mono (h.cost_lt_broad.trans h.broad_lt_two).le)

theorem above : c.taper.hi ≤ p 2 := by
  have h := f.tuned.pattern
  have low : Low (2*c.fee) (0.1 * c.diam) := by zprice [h.diam]
  have e := (f.depth hp).abs_lt low
  rw [abs_of_pos (mul_pos (by norm_num) h.diam_pos)] at e
  rw [f.taper, neg_mul]
  exact (abs_lt.mp e).1.le

theorem patch [ArcTheory] [ElemTheory]
    (g : Patch c y Y p) {q} (hq : q ∈ Glass.window d z) :
    Patch c y Y q ∧ High 0 (c.wing.shine (coord c y Y q).1 - c.wing.shine (coord c y Y p).1) := by
  have ex : High (2 * c.fee + 0) (point Y q 2 - c.depth (coord c y Y p)) := by
    rw [g.depth, add_zero, show point Y q 2 = q 2 from add_zero _]
    exact (f.depth hq).sub (f.depth hp)
  have ey : High (c.fee + 0) (point Y q 3 - c.Y (coord c y Y p)) := by
    rw [g.angle, add_zero, show point Y q 3 = q 3 + Y from rfl, add_sub_add_right_eq_sub]
    exact (hq.2.high f.gap).sub_trans (hp.2.high f.gap).sub_symm
  obtain ⟨s, e⟩ := g.site.proceed le_rfl ex ey
  have i : Patch c y Y q := ⟨g.toSector, g.rev, g.turn, e ▸ s.dst.short⟩
  refine ⟨i, ?_⟩
  rw [f.tuned.lit.beam i.site.wave.isPure, f.tuned.lit.beam g.site.wave.isPure]
  simpa only [zero_add, sub_zero, coord] using (hol_beam c.roof).high_sub_disc
    (fun _ _ => price01 (Signals.beam_range ..)) s.crest mem_disc_self s.crest

theorem window [Jump] [Scanner] [ArcTheory] [ElemTheory]
    (h : 0.749 ≤ glow c.wing (c.b.pocketChart p)) :
    ∃ y Y, ∀ q ∈ Glass.window d z, Flash c y Y q ∧
      c.wing.chart.light (coord c y Y q) = 1 ∧
      |glow c.wing (c.b.pocketChart q) - glow c.wing (c.b.pocketChart p)| ≤ 0.001 := by
  have hp' := lt_of_lt_of_le (by norm_num : (0 : K) < 0.749) h
  obtain ⟨y,Y,g⟩ := flash_of_pad f.tuned f.rev (f.band hp) (glow_pad f.tuned hp')
  have hs : 0 < c.wing.shine (coord c y Y p).1 := by
    have nn : 0 ≤ c.wing.shine (coord c y Y p).1 := by
      rw [f.tuned.lit.beam g.site.wave.isPure]
      exact (Signals.beam_range ..).1
    apply nn.lt_of_ne
    intro e
    rw [glow_eq f.tuned f.rev g.pos g.light, ← e, mul_zero, zero_mul] at hp'
    exact (lt_irrefl _ hp')
  have eqp := (g.full (f.above hp) hs).2
  rw [eqp] at h
  refine ⟨y,Y, fun q hq => ?_⟩
  obtain ⟨i, e⟩ := f.patch hp g.toPatch hq
  have b := e.abs_lt (show Low 0 (0.001 : K) by zprice [])
  rw [abs_of_pos (by norm_num : (0 : K) < 0.001)] at b
  obtain ⟨l, eqq⟩ := i.full (f.above hq) (by linarith only [h, (abs_lt.mp b).1])
  exact ⟨⟨i, l.symm ▸ zero_lt_one⟩, l, by rw [eqp, eqq]; exact b.le⟩

end Floor
end

/-! ## The broad extension

Use the inverse chord on its whole broad domain.
-/

def parts (c : Coil) (y Y : K) (p : K4) : Parts :=
  ((coord c y Y p).1, (c.chord y).w (coord c y Y p))

section
variable {c : Coil} {y Y : K} {p : K4}

theorem hol_parts (s : Sector c y) {S : Set K4} (m : Set.MapsTo (point Y) S (c.region y)) :
    Hol (parts c y Y) S := by
  have a : Hol (coord c y Y) S := s.hol_back.comp (.add .id (.const _)) m
  exact a.fst.pair (s.w.hol.comp a fun _ hp => s.safe.window (m hp))

namespace Patch
variable (g : Patch c y Y p)
include g

theorem disc_region : disc c.broad (point Y p) ⊆ c.region y := by
  intro u hu
  change High _ _ at hu
  constructor
  · rw [← sub_add_cancel (u 2) (point Y p 2)]
    exact (hu.apply 2).add g.region.1
  · exact (hu.apply 3).sub_trans g.region.2

theorem maps_region {r} (hr : c.broad ≤ r) :
    Set.MapsTo (point Y) (disc r p) (c.region y) := by
  intro q hq
  apply g.disc_region
  change High _ _
  rw [point, point, add_sub_add_right_eq_sub]
  exact High.mono hq hr

theorem price_parts [ArcTheory] {r} (hr : c.broad ≤ r) {q} (hq : q ∈ disc r p) :
    Price 0 (parts c y Y q - parts c y Y p) := by
  let F := Chord.vec ∘ (c.chord y).back
  let D := disc c.broad (point Y p)
  have hol := g.hol_back.mono g.disc_region
  have hF : Hol F D := by
    refine hol_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact hol.fst.apply 0
    · exact hol.fst.apply 1
    · exact hol.fst.apply 2
    · exact hol.snd
  have jac : ∀ z ∈ D, ∀ v, Price 0 v → Price 0 (difZ F z v) := by
    intro z hz v hv
    rw [← jac_mulVec ⟨_, hF.center hz⟩]
    have j : Price 0 (T.Glide.jac F z) := g.safe.readJac (g.disc_region hz)
    simpa only [add_zero] using j.mulVec hv
  have e : High c.broad (point Y q - point Y p) := by
    rw [point, point, add_sub_add_right_eq_sub]; exact High.mono hq hr
  have h := hF.price_sub_of_difZ jac e mem_disc_self (e.price.mono g.valid.broad_pos.le)
  rw [add_zero] at h
  have hw {q} (m : point Y q ∈ c.region y) : Price 0 ((c.chord y).w (coord c y Y q)) :=
    g.w.price (g.safe.window m)
  refine Price.pair (price_pi_iff.mpr fun i => ?_)
    ((hw (g.disc_region e)).sub (hw g.region))
  fin_cases i
  · exact h.apply 0
  · exact h.apply 1
  · exact h.apply 2

end Patch
end

/-! ## Put together one hue -/

variable [Request] [Design] [Forecast] {b : Book}

def fairy (b : Book) (r : Roll b.page K) : Sprite b r where
  anchor h p := focus (r.spindle h) p (b.ann.pocketChart p)

structure Stage (b : Book) (r : Roll b.page K) (h : G.Hue b.page) (c : Coil) : Prop
    extends Floor c b.d where
  ann : b.ann = c.b
  spindle : r.spindle h = c.spindle

def Period (b : Book) (r : Roll b.page K) : Prop :=
  ∀ h y l W t z, r.Key h y → Turn (t * b.ann.pocketUnit * b.ann.red) →
    Turn (z * b.ann.pocketUnit / 3 * b.mz) →
    r.Seam h (y, l + (r.spindle h).delta y t z, W) (y, l, W)

namespace Stage
variable [Jump] [Scanner] {r : Roll b.page K} {h : G.Hue b.page}
variable {c : Coil} {y Y : K} {p : K4} (s : Stage b r h c)
include s

omit [Jump] [Scanner] in
theorem wing : r.wing h = c.wing := congrArg Spindle.wing s.spindle

omit [Jump] [Scanner] in
theorem chart : r.chart h = c.wing.chart := congrArg Wing.chart s.wing

variable (g : Flash c y Y p)
include g

theorem anchor : (fairy b r).anchor h p = coord c y Y p := by
  change focus _ _ _ = _
  rw [s.spindle, s.ann, g.focus_eq]

theorem center : (r.spindle h).center ((fairy b r).anchor h p).1 = y := by
  rw [s.anchor g, s.spindle, g.site.center_eq]

theorem pos : (r.chart h).pos ((fairy b r).anchor h p) = b.ann.pocketChart p := by
  rw [s.chart, s.anchor g, g.pos, s.ann]

theorem w (u) : (r.wing h).w u ((fairy b r).anchor h p) = (c.chord y).w (coord c y Y p) := by
  rw [s.anchor g, s.wing, g.site.place.w, s.scale, one_pow, inv_one, one_smul]

theorem finds : (fairy b r).Finds h p where
  light := by rw [s.chart, s.anchor g, s.ann, g.pad_eq]
  pos := s.pos g
  play := by
    rw [s.anchor g, s.spindle, s.ann]
    exact ⟨Y, g.turn, g.point_eq⟩
  deck t z := by
    dsimp only
    rw [s.anchor (g.move t z), s.center g, s.anchor g, s.spindle, g.slide_coord,
      Chord.slide, shift_delta g.toSector]
  center t z := by rw [s.center (g.move t z), s.center g]
  w t z u := by
    rw [s.w (g.move t z), s.w g, g.slide_coord, g.safe.w_slide g.site.window]

theorem speaks (a d) :
    (fairy b r).speaks h a d p = voice r h y d a (parts c y Y p) := by
  change voice r h ((r.spindle h).center ((fairy b r).anchor h p).1) d a
    (((fairy b r).anchor h p).1, (r.wing h).w 0 ((fairy b r).anchor h p)) = _
  rw [s.center g, s.w g, s.anchor g]
  rfl

omit [Jump] [Scanner] in
theorem parts_slide (t z) :
    parts c y Y (slide t z p) = parts c y Y p + ((r.spindle h).delta y t z, 0) := by
  rw [parts, parts, g.slide_coord, g.safe.w_slide g.site.window, Chord.slide,
    shift_delta g.toSector, s.spindle, Prod.mk_add_mk, add_zero]

def slope (r : Roll b.page K) (h : G.Hue b.page) (y : K) (d : Row b.page K) (t z : K) : K :=
  voiceL r h y d ((r.spindle h).delta y t z, 0)

theorem affine (a d t z) :
    (fairy b r).speaks h a d (slide t z p) = (fairy b r).speaks h a d p +
      slope (b := b) r h y d 1 0 * t + slope (b := b) r h y d 0 1 * z := by
  have e : ((r.spindle h).delta y t z, 0) =
      t • ((r.spindle h).delta y 1 0, 0) + z • ((r.spindle h).delta y 0 1, (0 : Sym K)) := by
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true]
    funext i
    fin_cases i <;> simp [Spindle.delta, mul_comm]
  rw [s.speaks (g.move t z), s.speaks g, add_assoc, ← sub_eq_iff_eq_add',
    voice_sub, s.parts_slide g, add_sub_cancel_left, e, map_add, map_smul, map_smul]
  simp only [smul_eq_mul, slope, mul_comm]

omit g

/-- The sector of a bright window supplies every tone requirement. -/
theorem tone [Pen.Press] [ArcTheory] [ElemTheory] (well : r.Well b.f b.ann)
    (per : Period b r) {z : K}
    (hpos : 0.75 ≤ glow c.wing (c.b.pocketChart (Glass.center z))) :
    (fairy b r).Tone z h := by
  have hc := window_center b.d z
  obtain ⟨y,Y,e⟩ := s.window hc (le_trans (by norm_num) hpos)
  have g {p} (hp : p ∈ Glass.window b.d z) := (e p hp).1
  have lit {p} (hp : p ∈ Glass.window b.d z) : r.Lit h ((fairy b r).anchor h p) := by
    rw [Roll.Lit, s.chart, s.anchor (g hp), (e p hp).2.1]
    exact ⟨1, zero_lt_one, (map_one _).le⟩
  have key := well.deck.key _ _ (lit hc)
  rw [s.center (g hc)] at key
  refine ⟨fun hp => s.pos (g hp), fun hp => lit hp, ?_, ?_, ?_, ?_⟩
  · intro a d
    have hdisc := hol_parts (g hc).toSector ((g hc).maps_region s.broad)
    refine ⟨_, (fun p hp => s.speaks (g hp) a d), voice_hol r h y d hdisc a,
      fun hd p hp => ?_⟩
    rw [voice_sub]
    exact voice_price h y d well.register well.ink well.marks hd ((g hc).price_parts s.broad hp)
  · intro a d
    have hw := hol_parts (S := Glass.window b.d z) (g hc).toSector (fun _ hp => (g hp).region)
    exact (voice_hol r h y d hw a).congr fun p hp => (s.speaks (g hp) a d).symm
  · exact fun a d => ⟨_, _, fun p hp => s.affine (g hp) a d⟩
  · intro a d hd p hp t z ht hz
    rw [s.speaks ((g hp).move t z), s.speaks (g hp), s.parts_slide (g hp)]
    apply voice_turn _ _ _ _ _ hd
    rw [parts, Prod.mk_add_mk, add_zero]
    exact per _ _ _ _ _ _ key ht hz

end Stage

/-! ## Lifting -/

section
open scoped ZoomCalc.ZRead
open Ultra

variable {r : Roll b.page K} {w : Hy (Roll b.page ℝ)} (k : r.Copy w)
  (hc : LiftsOn b.ann.pocketChart b.ann.pocketBand)
include k hc

theorem glow_lifts (h) :
    LiftsOn (fun p => glow (r.wing h) (b.ann.pocketChart p)) b.ann.pocketBand := by
  have e := k.wing h
  have m : Models (glow (r.wing h)) (glow (w.wing h)) := by
    unfold glow
    zread [e.chart.pad, e.chart.share, e.chart.back, e.shine, e.canvas]
  exact m.lifts.comp hc (Set.mapsTo_univ ..)

theorem anchor_lifts (h) :
    LiftsOn ((fairy b r).anchor h) b.ann.pocketBand := by
  have e := k.spindle h
  have m : Models (fun px : K4 × K4 => focus (r.spindle h) px.1 px.2)
      (fun px => focus (w.spindle h) px.1 px.2) := by
    unfold focus align Spindle.delta pivot
    zread [e.play, e.center, e.azim, e.tilt, e.wing.chart.share, e.wing.chart.back]
  exact m.lifts.comp (LiftsOn.id.pair hc) (Set.mapsTo_univ ..)

theorem speaks_lifts (h a d) :
    LiftsOn ((fairy b r).speaks h a d) b.ann.pocketBand := by
  have i := anchor_lifts k hc h
  unfold speaks Roll.music
  apply LiftsOn.add
  · exact LiftsOn.sum fun a _ => .sum fun j _ =>
      (k.vertex h a j (.rep _) (.rep _)).lifts.comp i (Set.mapsTo_univ ..)
  · exact (LiftsOn.const _).mul
      (((k.mask h).lifts.comp i.fst (Set.mapsTo_univ ..)).sub (.const _))

end

private theorem pad_eq (r : Roll b.page K) (h) :
    pad b r h = fun p => glow (r.wing h) (b.ann.pocketChart p) := rfl

variable [Jump] [Scanner] {r : Roll b.page K} (st : ∀ h, ∃ c, Stage b r h c)

omit [Jump] [Scanner] in
theorem Stage.pad {h c} (s : Stage b r h c) (p) :
    pad b r h p = glow c.wing (c.b.pocketChart p) := by
  rw [pad_eq, s.wing, s.ann]

include st

theorem faithful : (fairy b r).Faithful where
  zero {h p} e := by
    change (r.wing h).chart.pad _ = 0 at e
    simp only [pad_eq, glow, e, zero_mul]
  pad_at {h p a} := by
    obtain ⟨c, s⟩ := st h
    rw [s.pad, s.chart, s.wing, s.ann]
    exact glow_eq s.tuned s.rev
  finds {h p} hp he := by
    obtain ⟨c, s⟩ := st h
    rw [s.ann] at hp
    rw [s.chart, s.ann] at he
    obtain ⟨y,Y,g⟩ := flash_of_pad s.tuned s.rev hp he
    exact s.finds g

theorem clear [Pen.Press] [ArcTheory] [ElemTheory] {w}
    (well : r.Well b.f b.ann) (per : Period b r) (k : r.Copy w)
    (hc : LiftsOn b.ann.pocketChart b.ann.pocketBand) :
    (fairy b r).Clear where
  pad h := by rw [pad_eq]; exact glow_lifts k hc h
  anchor := anchor_lifts k hc
  speaks := speaks_lifts k hc
  approx {y h} _ p hp := by
    obtain ⟨c, s⟩ := st h
    rw [s.pad, s.pad]
    have q := window_center b.d y
    rintro (g | g)
    · obtain ⟨_, _, i⟩ := s.window hp g
      rw [abs_sub_comm]
      exact (i _ q).2.2
    · obtain ⟨_, _, i⟩ := s.window q g
      exact (i _ hp).2.2
  tone {y h} _ := by
    obtain ⟨c, s⟩ := st h
    rw [s.pad]
    exact s.tone well per

end Sprite
end

section
namespace Sprite

open ZoomCalc T.Glide Geo G.Head
variable [Request] [Design] [Forecast] [Zoom] {b : Book}

private theorem allowance (b : Book) : Book.fare b.yr ≤ Roll.clarity b.page b.f / 10 := by
  unfold Book.fare
  eprice [b.yr.pos]

variable [Camera] [Pen.Press] [Flute]

theorem stage [CameraLaw] {p : Concert b.page} (hp : p.Ready) (rc : p.Receipt)
    (ea : p.A = b.ann) (ef : p.f = b.f)
    (h : G.Hue b.page) : ∃ c, Stage b p.roll h c := by
  obtain ⟨a,i⟩ := CameraLaw.album _ (hp.picture h.band)
  let c := a.coil h.seat
  have k := i.tuned h.seat
  have hf : c.fee < b.d := by
    rw [Book.d, ← ef]
    exact mul_lt_mul_of_pos_left ((sub_lt_self _ h.band.gap_pos).trans_le
      h.band.scope_le_db) hp.f_pos
  have hw : c.broad ≤ 0.1 * b.d := by
    have v : c.toPattern.Valid := k.pattern
    linarith only [hf, v.fee_ge, v.broad_lt_pitch]
  exact ⟨c, ⟨k, rfl, rfl, rfl, hf, hw⟩, ea.symm, rc.spindle h⟩

theorem of_concert [CameraLaw] [G.Heads] [Jump] [Scanner] [ElemTheory] [ArcTheory]
    {p : Concert b.page} (hp : p.Ready) (hb : b.Ready)
    (ea : p.A = b.ann) (ef : p.f = b.f) (hz : Reads b.mz p.mzRaw) :
    ∃ s : Sprite b p.roll, s.Clear ∧ s.Faithful := by
  have rc := hp.receipt
  have st := stage hp rc ea ef
  have mone : 1 ≤ b.mz := by simpa using IntK.zero.add_one_le hb.mz_int hb.mz_pos
  have mp : Price (-Roll.clarity b.page p.f / 10) b.mz := by
    apply hb.mz.mono
    rw [ef, hb.width, neg_div]
    exact neg_le_neg (allowance b)
  have per : Period b p.roll := by
    unfold Period
    rw [← ea]
    exact rc.period b.mz hz hb.mz_int mone mp
  have well : p.roll.Well b.f b.ann := by
    rw [← ef, ← ea]
    exact rc.well
  exact ⟨_, clear st well per rc.copy (Spring.chart hb.regular).lifts, faithful st⟩

end Sprite
end

public section
section
open ZoomCalc Geo G.Head

/-- Coherent transition pose from the G issue. -/
theorem fairy [Request] [Design] [Forecast] [Camera] [Pen.Press] [Flute]
    [CameraLaw] [G.Heads] [Jump] [Scanner] [ElemTheory] [ArcTheory] :
    Fairy where
  call h hb := Sprite.of_concert h.ready hb rfl rfl h.mz

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Place.fairy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
