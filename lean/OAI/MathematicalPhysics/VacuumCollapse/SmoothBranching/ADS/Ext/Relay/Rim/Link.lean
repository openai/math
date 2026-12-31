module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Socket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Paint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin

/-!
# Cap field renderer

For the real recipes, at linked annulus data. The proofs also
give joint liftability, by supplying links from a family.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.ZRead
open DSL Ultra ZoomCalc Geod T.Glide

variable [Zoom]

@[local zread] private theorem decimal (n : ℕ) (b : Bool) (k : ℕ) :
    Reads (OfScientific.ofScientific n b k : K) (OfScientific.ofScientific (α := ℝ) n b k) := by
  rw [← NNRat.cast_ofScientific, ← map_nnratCast K.real, NNRat.cast_ofScientific]
  exact Reads.real _

namespace Stone

/-- Annulus data read correctly and the scale denominators are nonzero. -/
structure Link (m : Stone K) (M : Hy (Stone ℝ)) : Prop where
  ann : m.b.Link M.b
  L : Reads m.L M.L
  yaw : Reads m.yaw M.yaw
  H : Reads m.H M.H
  a_ne : m.b.a ≠ 0
  red_ne : m.b.red ≠ 0
  unit_ne : m.b.pocketUnit ≠ 0
  L_ne : m.L ≠ 0
  H_ne : m.H ≠ 0

variable {m : Stone K} {M : Hy (Stone ℝ)} (h : m.Link M)

theorem turn_models (s : Bool) :
    Models (turn (A := K) s) (turn (A := ℝ) s) := by
  unfold turn; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> zread

namespace Link
include h

theorem unit : Reads m.b.pocketUnit M.b.pocketUnit :=
  h.ann.len.div h.ann.a h.a_ne

theorem level : Models m.b.level M.b.level := by
  unfold Ann.level Ann.x
  zread [h.ann.a, h.ann.pitch, h.ann.pdag]

theorem pocket : Models m.b.pocket M.b.pocket := by
  unfold Ann.pocket Ann.atDepth
  zread [h.unit, h.ann.red, h.ann.pdag, h.ann.a]
  all_goals first | exact h.a_ne | norm_num

theorem unpocket : Models m.b.unpocket M.b.unpocket := by
  unfold Ann.unpocket Ann.x
  zread [h.unit, h.ann.red, h.ann.pdag, h.ann.a]
  all_goals first | exact h.red_ne | exact h.unit_ne

variable {u x : K4} {U X : Hy (Vec4 ℝ)} (s : Bool)

theorem chart (hu : Reads u U) (hb : m.b.pocket u ∈ m.b.band) :
    Reads (m.chart s u) (M.chart s U) :=
  turn_models s trivial (h.ann.chart hb (h.pocket trivial hu))

theorem back (hu : Reads u U) (hx : Reads x X)
    (hb : ((m.b.pocket u 1, m.b.pocket u 3), turn s x) ∈ m.b.branches) :
    Reads (m.back s u x) (M.back s U X) := by
  have hp := h.pocket trivial hu
  exact h.unpocket trivial (h.ann.unchart hb
    (((hp 1).pair (hp 3)).pair (turn_models s trivial hx)))

end Link

/-- Width input, independent of any renderer. -/
structure Charts (m : Stone K) (p : ℝ) : Prop where
  hol (s : Bool) (i l) : Hol (m.chart s) (disc p (m.embed pen i l))
  band (i l u) : u ∈ disc p (m.embed pen i l) → m.b.pocket u ∈ m.b.band
  pilot (s i l) : m.chart s (m.embed pen i l) ∈ m.b.tube
  close (i) : D.Geo.Meridian.Close (m.base pen i)

end Stone

/-! ### Formula tools -/

variable (τ : Hy ℝ)

private theorem bar_read (b : Band) : Reads (b.bar : K) (b.bar (A := ℝ)) := by
  cases b <;> simp only [Band.bar] <;> zread <;> norm_num

private theorem pack_read {l : Launch K} {L : Hy (Launch ℝ)} {x : K} {X : Hy ℝ}
    (hl : Reads l L) (hx : Reads x X) :
    Reads (pack l x) (pack L X) := by
  intro i
  induction i using Fin.lastCases with
  | cast j => simpa only [pack, Fin.snoc_castSucc] using hl j
  | last => simpa only [pack, Fin.snoc_last] using hx

private theorem rise_read {a b x : K} {A B X : Hy ℝ}
    (ha : Reads a A) (hb : Reads b B) (hx : Reads x X) (hn : b-a ≠ 0) :
    Reads (pen.rise a b x) ((raw τ).rise A B X) :=
  ((hx.sub ha).div (hb.sub ha) hn).smoothTransition

private theorem band_read {a b x : K} {A B X : Hy ℝ}
    (ha : Reads a A) (hb : Reads b B) (hx : Reads x X) (hn : a-b ≠ 0) :
    Reads (pen.band a b x) ((raw τ).band A B X) :=
  (rise_read τ hb ha hx hn).mul (rise_read τ hb ha hx.neg hn)

/-! ### The launch -/

namespace Stone.Link

variable {m : Stone K} {M : Hy (Stone ℝ)} (h : m.Link M)
include h

theorem center (g : Gate) : Reads (m.center pen g) (M.center (raw τ) g) := by
  cases g
  · exact h.ann.a.mul h.ann.offR
  · exact h.ann.a.mul (Reads.pi_const.sub h.ann.offL)

theorem crop {a b : K} {A B : Hy ℝ}
    (ha : Reads a A) (hb : Reads b B) (hn : a-b ≠ 0) :
    Models (m.crop pen a b) (M.crop (raw τ) A B) := by
  intro l _ L hl i
  by_cases e : i = 2
  · subst i
    simp only [Stone.crop, Function.update_self]
    exact (band_read τ ha hb ((hl 2).div (h.L.pow _) (pow_ne_zero _ h.L_ne)) hn).mul (hl 2)
  · simpa only [Stone.crop, Function.update_of_ne e] using hl i

theorem embed (i : Seat) : Models (m.embed pen i) (M.embed (raw τ) i) := by
  intro l _ L hl
  exact pack_read (h.crop τ (.ofNat _) (.ofNat _) (by norm_num) trivial hl)
    ((h.center τ _).add ((bar_read _).mul h.L))

variable {p : ℝ} (c : m.Charts p)
include c
variable (i : Seat) (s : Bool)

theorem launch :
    Models (fun l => m.chart s (m.embed pen i l))
      (fun l => M.chart s (M.embed (raw τ) i l)) := by
  intro l _ L hl
  exact h.chart s (h.embed τ i trivial hl) (c.band _ _ _ mem_disc_self)

variable [TransferTheory] [FilterTheory] [ArcTheory] {τ} (d : Fine p τ)
include d

theorem jac :
    Models (fun l => pen.jac (m.chart s) (m.embed pen i l))
      (fun l => (raw τ).jac (M.chart s) (M.embed (raw τ) i l)) := by
  intro l _ L hl k j
  have g := c.hol s i l
  have f : ModelsOn (m.chart s) (M.chart s) (disc p (m.embed pen i l)) :=
    fun _ hu _ he => h.chart s he (c.band _ _ _ hu)
  change Reads (difZ (fun u => m.chart s u k) _ _) _
  rw [(g.atZ (.disc ..)).difZ_apply]
  obtain ⟨_, _, hx, hr, hp, hw⟩ := d
  exact f.render_difZ g hx hr hp hw (h.embed τ i trivial hl) (by
    intro r
    by_cases h : r = j
    · subst r; simp only [Pi.single_eq_same]; exact .one
    · simp only [Pi.single_eq_of_ne h]; exact .zero) k

theorem base :
    Reads (m.base pen i) (M.base (raw τ) i) := by
  unfold Stone.base
  dsimp only
  zread [h.unit, h.ann.gCart, h.launch τ c i false, h.jac c i false d]
  · exact pow_ne_zero _ h.unit_ne
  · exact c.pilot ..

variable [D.Geo.MeridianTheory] {t : K} {T : Hy ℝ} (ht : Reads t T)
include ht

theorem aim : Reads (m.aim pen i t) (M.aim (raw τ) i T) := by
  have b := h.base c i d
  have k : Reads (m.pitch i t) (M.pitch i T) := by
    unfold Stone.pitch
    zread [bar_read, ht, h.yaw]
  exact (b.mulVec (D.Geo.MeridianTheory.reads_forward b (c.close _) false k)).neg

theorem transverse : Reads (m.transverse pen i t) (M.transverse (raw τ) i T) := by
  unfold Stone.transverse
  zread [h.aim c i d ht]

theorem trial : Models (m.trial pen i t) (M.trial (raw τ) i T) := by
  unfold Stone.trial
  zread [h.H, h.aim c i d ht]

theorem phase : Models (m.phase pen i t) (M.phase (raw τ) i T) := by
  unfold Stone.phase
  zread [h.H, h.unit, h.aim c i d ht]
  norm_num

end Stone.Link

/-- The variable fields for a recipe; make a pane using a fixed
seat, palette and static geometry. -/
structure Layer (A : Type) where
  t : A
  g : Background A
  tau : A

def Layer.pane {A : Type} (e : Layer A) (m : Stone A) (k : Palette A) (i : Seat) : Pane A :=
  ⟨m, k, i, e.t, e.g, e.tau⟩

namespace Layer

/-- Static layer, used in the corners. -/
def fixed {A : Type} [Zero A] (m : Stone A) (tau : A) : Layer A :=
  ⟨0, m.b.gCart, tau⟩

structure Link (m : Stone K) (e : Layer K) (E : Hy (Layer ℝ)) : Prop where
  t : Reads e.t E.t
  g : ModelsOn e.g E.g m.b.tube
  tau : Reads e.tau E.tau

variable {m : Stone K} {M : Hy (Stone ℝ)}
  {e : Layer K} {E : Hy (Layer ℝ)}

theorem link_fixed (h : m.Link M) {x : K} {X : Hy ℝ} (hx : Reads x X) :
    (fixed m x).Link m (fixed M X) :=
  ⟨.zero, h.ann.gCart, hx⟩

end Layer

namespace Pane

/-- A model through the recipe. -/
structure Copy (w : ℝ) (τ : Hy ℝ) (p : Pane K) (P : Hy (Pane ℝ)) : Prop where
  paint_eq : p.k = paint
  colors_eq : ∀ j, (@P j).k = colors (@τ j)
  link : p.m.Link P.m
  fine : Fine w τ
  g : ModelsOn p.g P.g p.m.b.tube
  tau : Reads p.tau P.tau
  q : Models p.guide.q P.guide.q
  lead : Models p.guide.lead P.guide.lead
  j : Models p.guide.j P.guide.j
  phase : Models (p.m.phase p.k.toKit p.i p.t) (P.m.phase P.k.toKit P.i P.t)

theorem copy [D.Geo.MeridianTheory] [TransferTheory] [FilterTheory] [ArcTheory]
    {m : Stone K} {M : Hy (Stone ℝ)} (h : m.Link M)
    {e : Layer K} {E : Hy (Layer ℝ)} (l : e.Link m E)
    {w : ℝ} (c : m.Charts w) {τ : Hy ℝ} (d : Fine w τ) (i : Seat) :
    Copy w τ (e.pane m paint i) (E.pane M (colors τ) i) where
  paint_eq := rfl
  colors_eq := fun _ => rfl
  link := h
  fine := d
  g := l.g
  tau := l.tau
  q := h.launch τ c i i.south
  lead := fun _ hx _ hl =>
    (h.jac c i i.south d hx hl).mulVec (h.transverse c i d l.t)
  j := fun _ hx _ hl j => (h.unit.pow _).mul (h.trial c i d l.t hx hl j.castSucc)
  phase := h.phase c i d l.t

namespace Copy
variable {w : ℝ} {τ} {p : Pane K} {P : Hy (Pane ℝ)} (h : Copy w τ p P)
include h

theorem M : Models p.M P.M := by
  unfold Pane.M
  zread [h.link.L]
  exact pow_ne_zero _ h.link.L_ne

theorem σ : Models p.σ P.σ := by
  unfold Pane.σ
  zread [h.link.L]
  exact h.link.L_ne

theorem rise {a b x : K} {A B X : Hy ℝ}
    (ha : Reads a A) (hb : Reads b B) (hx : Reads x X) (hn : b-a ≠ 0) :
    Reads (p.k.rise a b x) (P.k.rise A B X) := by
  simp only [h.paint_eq, h.colors_eq]
  exact rise_read τ ha hb hx hn

theorem band {a b x : K} {A B X : Hy ℝ}
    (ha : Reads a A) (hb : Reads b B) (hx : Reads x X) (hn : a-b ≠ 0) :
    Reads (p.k.band a b x) (P.k.band A B X) := by
  simp only [h.paint_eq, h.colors_eq]
  exact band_read τ ha hb hx hn

theorem fit : Models p.fit P.fit := by
  have c : Models (p.m.crop p.k.toKit 90 100) (P.m.crop P.k.toKit 90 100) := by
    simp only [h.paint_eq, h.colors_eq]
    exact h.link.crop τ (.ofNat _) (.ofNat _) (by norm_num)
  unfold Pane.fit
  zread [c, h.σ, @h.band]
  norm_num

theorem gauge : Reads p.gauge P.gauge := by
  unfold Pane.gauge
  zread [h.link.unit]

theorem tick : Reads p.tick P.tick := by
  unfold Pane.tick
  zread [h.link.unit, h.link.H]
  exact h.link.H_ne

theorem base : Models p.fringe.base P.fringe.base := by
  simp only [fringe]
  zread [h.phase, h.fit]

theorem rect {m n s t : K} {m' n' s' t' : Hy ℝ}
    (hm : Reads m m') (hn : Reads n n') (hs : Reads s s') (ht : Reads t t')
    (hne : m-n ≠ 0) (hne' : s-t ≠ 0) :
    Models (p.rect m n s t) (P.rect m' n' s' t') := by
  unfold Pane.rect
  zread [hm, hn, hs, ht, h.M, h.σ, @h.band] <;> assumption

theorem tag (j : Branch) : Models (p.tag j) (P.tag j) := by
  unfold Pane.tag Pane.rect
  by_cases e : j = 0 <;> simp only [e, ↓reduceIte] <;>
    zread [h.M, h.σ, h.link.unit, @h.band] <;> norm_num

theorem readout : Models p.readout P.readout := by
  unfold Pane.readout Pane.rect
  zread [h.M, h.σ, @h.band] <;> norm_num

theorem ink : Models p.ink P.ink := by
  unfold Pane.ink Pane.rect
  zread [h.M, h.σ, @h.band] <;> norm_num

theorem hinge : Models p.hinge P.hinge := by
  unfold Pane.hinge
  zread [h.σ, h.link.L, @h.rise] <;> first | exact h.link.L_ne | norm_num

theorem plus : Models p.plus P.plus := by
  unfold Pane.plus
  zread [h.σ, h.link.L, @h.rise] <;> first | exact h.link.L_ne | norm_num

theorem minus : Models p.minus P.minus := by
  unfold Pane.minus
  zread [h.σ, h.link.L, @h.rise] <;> first | exact h.link.L_ne | norm_num

end Copy

/-- Position recipe usable at a coordinate. -/
structure Sound (w : ℝ) (p : Pane K) (a : Coord K) : Prop where
  ready : ∃ l, p.guide.Ready w l a
  tube (t) : t ∈ Set.Icc (0 : K) 1 →
    disc w (p.guide.Z (a.1, a.2*t)) ⊆ p.m.b.tube

def Fitted (w : ℝ) (p : Pane K) : Prop := ∀ a, p.Sound w (p.fit a)

abbrev OK (p : Pane K) :=
  Hammock.WindowOK Hammock.hammock.toMechanism Hammock.renderer p.win

namespace Copy
variable {w : ℝ} {τ} {p : Pane K} {P : Hy (Pane ℝ)} (h : Copy w τ p P)
include h

variable [ShootAPI]

theorem ride {a : Coord K} {A : Hy (Coord ℝ)} (r : p.Sound w a) (ha : Reads a A) :
    Reads (p.guide.ride a) (Geod.Raw.ride τ P.guide A) := by
  obtain ⟨_, b⟩ := r.ready
  exact b.ride_reads
    { q := fun _ _ => h.q trivial
      lead := fun _ _ => h.lead trivial
      j := fun _ _ => h.j trivial
      g := fun t ht _ hx => h.g (r.tube t ht hx) } h.fine ha

theorem run {a : Coord K} {A : Hy (Coord ℝ)} (r : p.Sound w a) (ha : Reads a A) :
    Reads (p.k.run p.guide a) (P.k.run P.guide A) := by
  simp only [h.paint_eq, h.colors_eq]
  exact (h.ride r ha).fst

variable (r : p.Fitted w)
include r

theorem pos : Models p.pos P.pos :=
  fun a hx _ ha => h.run (r a) (h.fit hx ha)

theorem renders : p.win.Renders P.win :=
  { pos := h.pos r
    tag := h.tag
    origin := .zero
    tau := h.tau }

variable (o : p.OK)
include o

theorem push {L : Coord K → K} {F : Hy (Coord ℝ → ℝ)} (hl : Models L F) :
    Models (p.k.loom.push p.win L) (P.k.loom.push P.win F) := by
  simp only [h.paint_eq, h.colors_eq]
  exact (o.renders (h.renders r) hl).pad

theorem halo : Models p.halo P.halo :=
  h.push r o (h.rect (.ofNat _) (.ofNat _) (.ofNat _) (.ofNat _) (by norm_num) (by norm_num))

theorem spool : Models p.spool P.spool := by
  unfold Pane.spool
  zread [h.push r o h.readout]

end Copy
end Pane

/-! ### The corner

This includes extracting the target in normalized coordinates.
For determining launch heights we additionally read another slot's
static spool at the corner position.
-/

namespace Stone

variable {A : Type} [Field A]

def cornerCoord (m : Stone A) (b : Bool) : Coord A :=
  (![0, 0, m.L^2], if b then m.L/4 else -m.L/4)

def mid (g : Gate) : Seat := ⟨g, false, .mid⟩

def static (m : Stone A) (k : Palette A) (x : A) (i : Seat) : Pane A :=
  (Layer.fixed m x).pane m k i

def cornerX [D.Geo.Roots A] (m : Stone A) (k : Kit A) (g : Gate) (b : Bool) : Vec4 A :=
  k.run (m.guide k (mid g) 0 m.b.gCart) (m.cornerCoord b)

structure Corners (w : ℝ) (m : Stone K) (x : K) : Prop extends m.Charts w where
  corner (g b) : (m.static paint x (mid g)).Sound w (m.cornerCoord b)
  branch (g b) :
    let q := m.b.pocket (m.embed pen (mid g) (m.cornerCoord b).1)
    ((q 1, q 3), m.cornerX pen g b) ∈ m.b.branches
  band_corner (g b) : m.b.pocket (m.corner pen g b).u ∈ m.b.band

structure Heights (w : ℝ) (m : Stone K) (x : K) : Prop extends m.Corners w x where
  fit (i) : (m.static paint x i).Fitted w
  ok (i) : (m.static paint x i).OK

namespace Link
variable {m : Stone K} {M : Hy (Stone ℝ)} (h : m.Link M)
include h

theorem cornerCoord (b : Bool) : Reads (m.cornerCoord b) (M.cornerCoord b) := by
  cases b <;> simp only [Stone.cornerCoord, Bool.false_eq_true, ↓reduceIte] <;>
    zread [h.L] <;> norm_num

variable [D.Geo.MeridianTheory] [TransferTheory] [FilterTheory] [ArcTheory]
  [ShootAPI] {x : K} {X : Hy ℝ} (hx : Reads x X)
  {w : ℝ} (c : m.Corners w x) {τ} (d : Fine w τ)
include hx c d

theorem corner (g : Gate) (b : Bool) :
    Reads (m.corner pen g b).u (M.corner (raw τ) g b).u :=
  h.back false
    (h.embed τ (mid g) trivial (h.cornerCoord b).fst)
    ((Pane.copy h (Layer.link_fixed h hx) c.toCharts d (mid g)).run
      (c.corner g b) (h.cornerCoord b)) (c.branch g b)

theorem cornerPoint (g : Gate) (b : Bool) :
    Reads (m.point (m.corner pen g b)) (M.point (M.corner (raw τ) g b)) :=
  h.chart false (h.corner hx c d g b) (c.band_corner g b)

theorem tip (g : Gate) (b : Bool) :
    Reads (m.tip pen g b) (M.tip (raw τ) g b) :=
  let a := h.corner hx c d g b
  ((a 2).div (h.L.pow _) (pow_ne_zero _ h.L_ne)).pair
    (((a 3).sub (h.center τ g)).div h.L h.L_ne)

omit c

private theorem height_aux (r : m.Heights w x) (i : Seat) (b : Bool) :
    Reads ((m.static paint x i).spool (m.point (m.corner pen i.gate b)))
      ((M.static (colors τ) X i).spool (M.point (M.corner (raw τ) i.gate b))) :=
  (Pane.copy h (Layer.link_fixed h hx) r.toCharts d i).spool (r.fit _) (r.ok _) trivial
    (h.cornerPoint hx r.toCorners d i.gate b)

theorem height (r : m.Heights w x) (i : Seat) :
    Reads (m.height paint x i) (M.height (colors τ) X i) := by
  rcases i with ⟨g, s, b⟩
  cases b with
  | mid => exact .one
  | left => exact h.height_aux hx d r ⟨g, false, .left⟩ false
  | right => exact h.height_aux hx d r ⟨g, false, .right⟩ true

end Link
end Stone

namespace Piece

structure Copy (w : ℝ) (τ : Hy ℝ) (p : Piece K) (P : Hy (Piece ℝ)) : Prop
    extends Pane.Copy w τ p.toPane P.toPane where
  h : Reads p.h P.h
  gap : Reads p.gap P.gap
  tide : Reads p.tide P.tide
  gap_ne : p.gap ≠ 0
  tide_ne : p.tide ≠ 0

namespace Copy
variable {w : ℝ} {τ} {p : Piece K} {P : Hy (Piece ℝ)}
  (h : Copy w τ p P)
include h

theorem U : Models p.U P.U := by
  unfold Piece.U
  zread [h.h, h.gap]
  exact h.gap_ne

theorem ratio : Models p.ratio P.ratio := by
  unfold Piece.ratio
  zread [h.link.level, h.tide]
  exact h.tide_ne

theorem shine : Models p.shine P.shine := by
  unfold Piece.shine Piece.base
  zread [h.toCopy.M, h.U, @h.toCopy.rise] <;> norm_num

variable [ShootAPI] (r : p.toPane.Fitted w)
include r

theorem coat {m n a b x y : K} {M N A B X Y : Hy ℝ}
    (hm : Reads m M) (hn : Reads n N)
    (ha : Reads a A) (hb : Reads b B)
    (hx : Reads x X) (hy : Reads y Y)
    (h₀ : n-m ≠ 0) (h₁ : b-a ≠ 0) (h₂ : y-x ≠ 0) :
    Models (p.coat m n a b x y) (P.coat M N A B X Y) := by
  unfold Piece.coat Piece.base
  zread [hm, hn, ha, hb, hx, hy, h.toCopy.M, h.U, @h.toCopy.rise, @h.toCopy.band,
    h.toCopy.σ, h.ratio, h.toCopy.pos r]
  all_goals first | assumption | norm_num

theorem canvas : Models p.canvas P.canvas := by
  unfold Piece.canvas
  apply h.coat r
  all_goals first | zread | norm_num

theorem light : Models p.light P.light := by
  unfold Piece.light
  apply h.coat r
  all_goals first | zread | norm_num

theorem haze : Models p.haze P.haze := by
  unfold Piece.haze
  apply h.coat r
  all_goals first | zread | norm_num

theorem score (o : p.toPane.OK) : Models p.score P.score := by
  unfold Piece.score
  zread [h.toCopy.spool r o, h.U, h.toCopy.halo r o, h.ratio]

end Copy
end Piece

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
