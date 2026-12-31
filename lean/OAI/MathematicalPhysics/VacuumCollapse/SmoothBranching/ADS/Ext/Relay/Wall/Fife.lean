module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.BridgeAngle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Flare.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Envelope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Gears
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.LauncherInfuse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.PegFife
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Voices
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOpens
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Inverse

/-!
# Using the wall geometry on years, scanners and the pole

Assembly from physical rays and tile tests (`Fife`) plus:
`Infuse` (same-color), `Kinematics` of bridge and mate,
course envelopes and `Teapot`, gears of the wall charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Fife

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.Brace KArith

/-!
## Encounters at the wall

* The wall colors meet at strong clearance.
* So do wall with bridge (or mate).
* Also the location condition through haze, from packing.
-/

section
open scoped KSolve

open Ultra ZoomCalc Stage Silo
open ZoomCalc.Cart Heng Canticle Merlin
open DSL Stave Set

variable [Request] [Design] [Forecast] [Block] [PiecerAll] [Grain] [Zoom] [Factory]

variable {a b : Take} {e i : Bool} {v : K} {c d : Coord K} {x : K4}

section
variable {s : K}
variable [GenericTheory] [AxK.Theory]

abbrev score (a : Take) (v : K) (x : K4) (e : Bool) (c : Coord K) : K :=
  peg x (a.b.nom v x) ((a.half e v).guide.heading c)

variable (w : At s a v e c x)
include w

/-- Wall against wall (different sides). -/
theorem duet [ArcTheory] (m : At s b v i d x) (ne : side a ≠ side b) :
    Notes (a.half e v) (b.half i v) c d := by
  constructor
  · rw [w.heard.ring m.heard]
    refine ring w.signal.toRange w.frame m.frame w.ray m.ray ?_
    have lo := w.tilt.1
    have hi := m.tilt.1
    refine le_trans (b := P) (by brace w.signal.seed) ?_
    revert ne lo hi
    cases side a <;> cases side b <;> intro ne lo hi <;> try contradiction
    · exact le_trans (by simp [Copy.sign] at lo hi; karith [lo, hi, w.signal.seed.1])
        (le_abs_self _)
    · exact le_trans (by simp [Copy.sign] at lo hi; karith [lo, hi, w.signal.seed.1])
        (neg_le_abs _)
  · rw [w.heard.chime m.heard]
    apply earn w.signal.toRange
    brace [w.signal.duo m.signal ne] w.signal.seed

/-- Wall against bridge/mate: use their axial momentum gap, plus
wall's tile test and the near-null symbol of the bridge tile
(after normalizing, the tile covector nearly gives the dual of the ray).
`Notes` records both ring and chime for each ordering. -/
theorem both {t : ℝ} (target : t ∈ Icc 2.5 2.7)
    (m : Bridge.Bodkin s x (b.b.nom v x)
      ((b.half i v).guide.heading d) ((b.half i v).grad d) t)
    (h : Heard x (b.b.nom v x) (b.half i v) d) :
    Notes (a.half e v) (b.half i v) c d ∧ Notes (b.half i v) (a.half e v) d c := by
  have peg : 2 ≤ score b v x i d := by
    have lo : (5 : K)/2 ≤ K.real t := by
      have l : 5/2 ≤ t := le_trans (by norm_num) target.1
      simpa only [map_div₀, map_ofNat] using K.real_strictMono.monotone l
    have ep := m.peg
    rw [map_pow] at ep
    change |score b v x i d - K.real t| ≤ P^20 at ep
    brace [lo, ep] w.signal.seed
  have gap : P^8 ≤ |score b v x i d - score a v x e c| := by
    refine le_trans ?_ (le_abs_self _)
    have lo : |score a v x e c| ≤ 10*P := w.bound
    brace [peg, lo] w.signal.seed
  have r := w.signal.toRange
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [w.heard.ring h]
    exact ring r w.frame m.frame w.ray m.ray (by rw [abs_sub_comm]; exact gap)
  · rw [w.heard.chime h]
    apply earn r
    have l := w.signal.test m.frame m.ray
      ((show (0.1 : K) ≤ 2 by norm_num).trans (peg.trans (le_abs_self _))) m.radial
    brace [l] w.signal.seed
  · rw [h.ring w.heard]
    exact ring r m.frame w.frame m.ray w.ray gap
  · rw [h.chime w.heard]
    have z := m.symbol
    rw [map_pow] at z
    exact chime r m.frame w.frame m.ray w.ray gap (by rw [abs_div]; brace [m.time]) z

end

variable [Aperture] [Vista] [Bell] [Rider]
variable [AlmanacTables] [Desk] [Calendar]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap]
variable [T.Bridge.Outlook] [Geod.RoundTheory]
variable [Margin] [Province.Trust] [Credit] [Broker] [Casting] [Film]
variable {p : Province}

theorem places [Pack] (av : Avail)
    (hp : p.OK) (ha : a.Valid p) (wa : a.role = .wall)
    (e v c) (hc : Bright ((a.half e v).haze a.short c)) :
    a.Places ((a.half e v).win.pos c) := by
  obtain ⟨i, t, h⟩ := ha.event
  have pack : Packed a.b := Pack.packed hp (show Stagebill.OK ⟨i, a.b, t⟩ p from h)
  have eng := (equip av hp ha wa).cinch e v
  have sheet := eng.ok.sheet (eng.haze_clear (bright hc)) (by norm_num) (by norm_num)
  have site := pack.site (x := (v, (a.half e v).win.pos c))
    (Envelope.to_band sheet) (eng.pos_parse sheet).symm
  have l : Light a.b.hall := h.hall.symm ▸ light hp
  refine ⟨?_, (pow_pos l.dpos _).le.trans site.level,
    site.off.trans (by norm_num), by intro bad; rw [wa] at bad; cases bad⟩
  rw [wa]
  refine ⟨not_le.mpr (lt_of_lt_of_le ?_ site.level), lt_of_lt_of_le (by norm_num) site.white.1.1⟩
  ksolve (dial := l.small) []

variable [GenericTheory] [AxK.Theory] [ArcTheory] [Geod.ShootAPI] [Geod.LensTheory]

theorem two (av : Avail)
    (hp : p.OK) (ha : a.Valid p) (hb : b.Valid p)
    (wa : a.role = .wall) (wb : b.role = .wall)
    (ne : a.color ≠ b.color) : Clearances a b := by
  have a₀ : (side a).color = a.color :=
    Copy.color_ofColor ((Casting.cast.plays wa).mp ha.plays)
  have b₀ : (side b).color = b.color :=
    Copy.color_ofColor ((Casting.cast.plays wb).mp hb.plays)
  intro _ _ _ _ _ _ va vb xa xb
  exact duet (observation av hp ha wa va xa) (observation av hp hb wb vb xb)
    (fun h => ne (by rw [← a₀, ← b₀, h]))

variable [Bridge.Kinematics]

theorem turns (av : Avail)
    (hp : p.OK) (ha : a.Valid p) (hb : b.Valid p)
    (wa : a.role = .wall) (br : b.role = .bridge ∨ b.role = .mate)
    (va : (a.half e v).Visible c) (vb : (b.half i v).Visible d)
    (xa : (a.half e v).win.pos c = x) (xb : (b.half i v).win.pos d = x) :
    Notes (a.half e v) (b.half i v) c d ∧ Notes (b.half i v) (a.half e v) d c := by
  obtain ⟨_, hi, m⟩ := Bridge.Kinematics.ray hp hb br
  have clean := Film.clean hp hb
  have eq : (b.half i v).ink d = 1 :=
    ((clean.solo.fit.broad i).groom v).check (.inl vb)
  have bone := m (eq.symm ▸ one_pos : 0 < (b.half i v).ink d)
  obtain ⟨_, _, event⟩ := hb.event
  rw [xb, event.hall] at bone
  exact both (observation av hp ha wa va xa) hi bone (listen clean bone.frame vb xb)

theorem mixed [Ember] (av : Avail) {r : Role} (hr : r = .bridge ∨ r = .mate) :
    Role.Mixed .wall r := by
  intro p g hp hg _ a _ b _ _ roles ha hb i
  refine Clearances.duet ?_ hp (hg.day _) (hg.day _) ha hb i
  have va := valid (hg.day _) ha
  have vb := valid (hg.day _) hb
  intro _ _ _ _ _ _ x y u v
  rcases roles with ⟨w, m⟩ | ⟨m, w⟩
  · exact (turns av hp va vb w (m.symm ▸ hr) x y u v).1
  · exact (turns av hp vb va w (m.symm ▸ hr) y x v u).2

end

/-!
## Wall activity in the polar ditch

* Ray and tile tests at the overlap between wall and pole.
* Controlling the profile data even for two brochures.
  To invoke an agreement condition, we can work from the
  landing point all the way back to launch while keeping our
  angular label (and profile depth), and the sweep estimates
  keep us on one side of the trench.
-/

section

open Ultra ZoomCalc Stage Silo DSL Set
open ZoomCalc.Cart (size)
open Canticle
open Pole Address

variable [Zoom] [Grain]

theorem caps (h : Hall K) (e) : Pole.cape h e = Address.cape P h.s e := by
  unfold Pole.cape Address.cape P
  rw [K.sqrt_real]

omit [Grain] in theorem signed (m : Bool) : ((copy m).sign : K) = bitSign m := by cases m <;> rfl

variable [Request] [Design] [Forecast] [Block] [Factory]

theorem Field.deck {Y} (f : Field Y) (w e v) :
    Ride.Deck Y.hall.s P (Factory.studio.chart Y w e v) w := by
  obtain ⟨_, h⟩ := f.page
  exact ⟨⟨f.range.range, f.range.seed.1, by brace f.range.seed⟩,
    _, _, f.fit .., h.atlas (f.fit ..)⟩

section
variable [AddressBook] [Intake]

abbrev root (Y : Brochure) (e v w) := Factory.studio.chart Y w e v

/-- Both chart laws available; the conduit comes from this printer. -/
structure Tide (Y : Brochure) : Prop extends Field Y where
  book : Book AddressBook.print Grain.p
  fitAddr (w e v) : Address.Fit P Y.hall.s w (root Y e v w)
  feed (e v) : supply Y e v = AddressBook.print.cable P (root Y e v)

namespace Tide

variable {Y : Brochure} (h : Tide Y)
include h

theorem send (w e v) :
    Transmission AddressBook.print P Y.hall.s e w (root Y e v w) :=
  h.book.transmit (h.fitAddr ..) e

theorem depth {x e m v z}
    (hx : x ∈ trench) (hz : z ∈ Course.sheet P)
    (i : inlet P Y.hall.s e (root Y e v (copy m)) x z) :
    (supply Y e v).w m x = (z.1 1 - low P (copy m)) / P := by
  rw [h.feed]
  exact ((h.send ..).through hx hz i).depth

variable [ArcTheory] [IntegrationTheory] [GenericTheory]

/-- All the way back to launch inside this lane. -/
theorem reach (e m v) {x} (ha : Pole.a x ∈ Icc 0.221 0.29)
    (xr : bitSign m * x 1 ∈ Icc (-0.53) (-0.47)) :
    x ∈ trench ∧ ∃ z ∈ Course.sheet P, inlet P Y.hall.s e (root Y e v (copy m)) x z ∧
      ∀ u ∈ route (copy m) z, ∃ y ∈ lane (supply Y e v) m x,
        Factory.studio.place Y (copy m) e v u = (Pole.cape Y.hall e).cart gloss y := by
  have hx : |x 1| ≤ 0.53 := by
    rw [← one_mul |x 1|, ← signs m, ← abs_mul]
    brace [xr]
  have tr : x ∈ trench := ⟨hx.trans (by norm_num), by brace [ha]⟩
  obtain ⟨z, hz, i⟩ := (h.send (copy m) e v).enter tr
  have mem := h.book.core_sheet (h.book.inset_core hz)
  have st := ((h.send ..).through tr mem i).state
  refine ⟨tr, z, mem, i, ?_⟩
  rintro ⟨_, t⟩ ⟨eq, r⟩
  dsimp only at eq r; subst eq
  obtain ⟨hz', y, st', g, b, s⟩ := (h.deck ..).lane mem st hx ha.2 (t := t) (by rwa [uIcc_comm])
  have j : inlet P Y.hall.s e (root Y e v (copy m)) y (z.1, t) := Ride.Deck.cart st'
  rw [caps]
  have a : Pole.a y ∈ Icc 0.2 0.31 := by brace [ha, g.angle]
  have ty : y ∈ trench := ⟨b.trans (by norm_num), by brace [a]⟩
  rw [signed] at s
  refine ⟨y, ⟨⟨b.trans (by norm_num), by brace [a]⟩, a, s, g.steep, ?_⟩, j⟩
  rw [h.depth tr mem i, h.depth ty hz' j]

/-- Recover trench data under agreement along lanes. -/
theorem recover [ElemTheory] {Z} (k : Tide Z) (eq : Y.hall = Z.hall)
    {v w} (cmp : ∀ i, Compare Factory.studio Y Z i v w) :
    Pole.Local Y Z v w := by
  intro e m x hx ha xr match_
  obtain ⟨_, z, mem, i, reach⟩ := h.reach e m v ha xr
  have near : ∀ᶠ y in nhdsZ x, y ∈ trench := by
    have b : x ∈ bank := ⟨hx.1.trans (by norm_num), by brace [hx.2]⟩
    exact (Opens.small LimZ.id (show (0:K) < 0.001 by norm_num)).mono
      fun _ d => bank_buffer b d.le
  have g := Envelope.sparks_germ h.book (h.fitAddr ..)
    (eq.symm ▸ k.fitAddr ..) (cmp (copy m)) near
    (Bay.cart_hol ..).contAtZ mem i (by
      intro u hu
      obtain ⟨y, lane, eq⟩ := reach u hu
      rw [eq]
      exact match_ y lane)
  rw [h.feed, k.feed]
  exact g.mono fun _ s => congrArg (fun y => y.2.1) s

end Tide
end

variable [PiecerAll] [ArcTheory] [AxK.Theory] [Geod.ShootAPI] [Geod.LensTheory]
variable {A : Take} {e e' : Bool} {v : K} {b : Coord K} {x : V4 K}

namespace Equipped

variable (h : Equipped A)
include h

theorem cap (hx : x ∈ quay) (vis : (A.half e v).Visible b)
    (cx : (A.half e v).win.pos b = (Pole.cape A.b.hall e').cart gloss x) :
    e' = e :=
  (h.observe vis rfl).signal.same ((caps _ e') ▸ cx) (hx.1.trans (by norm_num))

/-- Two light points on the same ray, both in the trench,
with short time separation. The positions are controlled
point-to-point in the pole coordinates. -/
theorem brief [IntegrationTheory] [GenericTheory] {l s t y}
    (xs : 0 < (A.half e v).light (l, s))
    (xt : 0 < (A.half e v).light (l, t))
    (hx : x ∈ quay) (cx : (A.half e v).win.pos (l, s) = (Pole.cape A.b.hall e').cart gloss x)
    (hy : y ∈ quay) (cy : (A.half e v).win.pos (l, t) = (Pole.cape A.b.hall e').cart gloss y)
    (short : |t - s| ≤ P^30) :
    steep (y-x) ∧ P^15 * |t-s| ≤ size (y-x) ∧ size (y-x) ≤ 1e-12 := by
  have vx := visible_light h.clean xs
  have vy := visible_light h.clean xt
  have cap := h.cap hx vx cx
  subst e'
  rw [caps] at cx cy
  have i := (h.observe vx rfl).signal
  have j := (h.observe vy rfl).signal
  have x₁ := hx.1.trans (by norm_num : (0.9 : K) ≤ 1)
  have y₁ := hy.1.trans (by norm_num : (0.9 : K) ≤ 1)
  have xa := hx.2.trans (by norm_num : (0.68 : K) ≤ 0.75)
  have ya := hy.2.trans (by norm_num : (0.68 : K) ≤ 0.75)
  have m := i.meet cx x₁
  have n := j.meet cy y₁
  have r := i.deck
  have gap : 1e5 * Merlin.ep P ≤ 1e6 * Merlin.ep P := by karith [r.ep_pos]
  have g := r.joint i.mem m xa ((r.fix i.mem m x₁ xa).2.trans gap)
    ((r.fix j.mem n y₁ ya).2.trans gap) n
  let f := pace A e (l, s)
  have ff : f ∈ Icc 0.05 12 := Rig.pace_range ..
  have eq : (addr A e (l, t)).2 - (addr A e (l, s)).2 = f * (t-s) := by
    change _ + f*t - (_ + f*s) = _
    rw [add_sub_add_left_eq_sub, mul_sub]
  rw [eq] at g
  refine ⟨g.steep, le_trans ?_ g.fast, g.slow.trans ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by brace [ff] i.seed) (abs_nonneg _)
  · brace [short, ff, r.width] r.pin

variable [AddressBook] [Intake] [ElemTheory]

/-- At a visible ray-point on the quay. It's in the actual trench.
The ray's direction corresponds, after rescaling, to
the heading reported by the conduit; the tile gradient
meets the pole-encounter test. -/
theorem angle (k : Tide A.b) {m} (c : copy m = side A)
    (vis : (A.half e v).Visible b) (hx : x ∈ quay)
    (cx : (A.half e v).win.pos b = (Pole.cape A.b.hall e').cart gloss x) :
    0.23 ≤ Pole.a x ∧
    wakes (Pole.cape A.b.hall e') x ((supply A.b e' v).H m x)
      (difZ (A.half e v).win.pos b (0, 1)) ∧
    tests (Pole.cape A.b.hall e') x ((A.half e v).shot.gradient b) := by
  have eq := h.cap hx vis cx
  subst e'
  rw [caps] at cx ⊢
  have t := h.observe vis rfl
  rw [t.heard.step, t.head, t.heard.gradient]
  have sg := t.signal
  have x₁ := hx.1.trans (by norm_num : (0.9 : K) ≤ 1)
  have st := sg.meet cx x₁
  obtain ⟨lo, tr⟩ := sg.enters st x₁ hx.2
  refine ⟨lo, ?_, fun _ i _ j _ u => sg.tests st tr i j u⟩
  have s := (k.send (side A) e v).through tr sg.mem (sg.place.symm.trans cx)
  obtain ⟨u, f, _, j⟩ := s.aim
  have ff : pace A e b ∈ Icc 0.05 12 := Rig.pace_range ..
  refine ⟨(pace A e b)⁻¹, ?_, _, s.date, _, s.R, u, f, ?_⟩
  · show _ ∈ Icc (P^10) (1/P^10)
    brace [ff] sg.seed
  · have ih : (supply A.b e v).H m x =
        (AddressBook.print.sparks P (side A) (root A.b e v (side A)) x).2.2 := by
      rw [k.feed, ← c]; rfl
    rw [inv_smul_smul₀ (by karith [ff.1]), ih]
    exact j

variable [GenericTheory] [IntegrationTheory]

theorem sounds (k : Tide A.b) (e) :
    ∃ m, ∀ b v, Sounds (Pole.cape A.b.hall b) (supply A.b b v) m (A.half e v) A.short := by
  obtain ⟨m, c⟩ : ∃ m, copy m = side A := by cases side A; exact ⟨false, rfl⟩; exact ⟨true, rfl⟩
  refine ⟨m, fun b v => ⟨?_, ?_, ?_⟩⟩
  · intro u x live
    exact h.angle k c (live.elim (visible_light h.clean) (visible_mark h.clean))
  · intro u x live hx cx u' x' b' live' hx' cx'
    have v₀ := live.elim (visible_light h.clean) (visible_mark h.clean)
    have q : b' = e := h.cap hx' (visible_light h.clean live') cx'
    exact q.trans (h.cap hx v₀ cx).symm
  · intro _ _ _ _ _ i j hx cx hy cy
    exact h.brief i j hx cx hy cy

end Equipped

end

/-!
## Assembly

It remains to supply the gears and
put the facts together.
-/

section

open Ultra ZoomCalc Stage Silo
open Set Canticle

section
variable [Zoom]

private theorem gauge {z d r : K}
    (hz : |z| ≤ 1e-150) (lo : 1e-24 ≤ |d|) (hi : r ≤ 2) :
    100*z^2*r ≤ d^2 := by
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (mul_nonneg (by norm_num) (sq_nonneg _))
    _ ≤ _ := by rw [← sq_abs d]; brace [hz, lo]
end

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [Rider]
variable [Grain] [Factory] [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook]
variable [Geod.RoundTheory] [Margin] [Province.Trust] [Credit] [Broker]
variable [Starlight] [Guidebook]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

open scoped Light in
theorem charts : Avail := by
  intro p s hp hs
  have k := gears hp hs
  refine ⟨?_, ⟨_, k.merlin k.coarse⟩, k.fit k.coarse⟩
  show Range _ Zinc.p
  exact ⟨⟨by wks [], by wks []⟩, k.scale.1, by wks k.light [], .real Grain.pos.ne'⟩

theorem tide [PiecerAll] [AddressBook] [Recipe] [Pole.Intake] [Teapot]
    {p : Province} {s : Stagebill} (hp : p.OK) (hs : s.OK p) :
    Tide s.b :=
  ⟨charts hp hs, Recipe.address, (gears hp hs).fitAddr, fun _ _ => Teapot.intake ..⟩

end

variable [PiecerAll] [Casting] [Film]
variable [ArcTheory] [GenericTheory] [AxK.Theory] [Geod.Theory] [Geod.LensTheory]

/-- Era. -/
theorem voices [Pack] [Infuse] [Ember] [Bridge.Kinematics] : Voices where
  years := fun hp hs _ _ w ha =>
    Infuse.years hp hs w ha (places charts hp (ha.valid hs) w)
  duets := by
    intro _ _ _ _ _ _ hp hg _ a _ b _ en wa wb ha hb i
    by_cases same : a.color = b.color
    · exact Infuse.duets hp hg en wa wb same ha hb i
    exact ⟨.clear, fun _ va vb =>
      (two charts hp (ha.valid (hg.day _)) (hb.valid (hg.day _)) wa wb same).duet
        hp (hg.day _) (hg.day _) va vb i⟩
  bridge := fun hp => mixed charts (.inl rfl) hp
  mate := fun hp => mixed charts (.inr rfl) hp

/-- Scanner aperture. -/
theorem flare : Flare.WallArc where
  ok := by
    intro _ _ _ _ p hp s hs _ a w plays eq _
    have va : a.Valid p := ⟨plays, s.i, s.w, eq.symm ▸ hs⟩
    have h := equip charts hp va w
    have band := small_band hp va w
    have μ := (width hp va).trans (by norm_num : (1.01e-9 : K) ≤ 0.001)
    constructor
    · intro _ _ _ lit _ unit _ cone _
      obtain ⟨hi, lo, _⟩ := scan_wall (h.observe (visible_light h.clean lit) rfl) cone μ unit
      exact gauge (band ..) lo hi
    · intro _ _ _ flag _ _ unit _ cone _
      obtain ⟨hi, _, lo⟩ := scan_wall (h.observe (.inr flag) rfl) cone μ unit
      exact gauge (band ..) (le_trans (by norm_num) lo) hi
    · intro _ _ _ _ _ ne lit lit' pos
      have si := (h.observe (visible_light h.clean lit) pos).signal.site
      have si' := (h.observe (visible_light h.clean lit') rfl).signal.site
      exact absurd (si'.unique (one_pos.trans_le si.hemisphere)) ne
    · intro _ _ _ lit
      refine le_trans ?_ (h.observe (visible_light h.clean lit) rfl).signal.time.1
      refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (band ..)) (by norm_num)).trans ?_
      norm_num

/-- Polar ditch. -/
theorem pitch [AddressBook] [Recipe] [Pole.Intake] [Teapot]
    [IntegrationTheory] [ElemTheory] : Pitch where
  sounds := by
    intro _ _ _ _ p s hp hs a play wall eq e
    have ha : a.Valid p := ⟨play, s.i, s.w, eq.symm ▸ hs⟩
    rw [← eq]
    exact (equip charts hp ha wall).sounds (eq.symm ▸ tide hp hs) e
  recover := fun hp hs ht _ v w =>
    (tide hp hs).recover (tide hp ht) (hs.hall.trans ht.hall.symm)
      (fun i => (launching hp).compare hs ht i v w)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Wall.Fife.voices
  SmoothBranching.ADS.Ext.Relay.Wall.Fife.flare
  SmoothBranching.ADS.Ext.Relay.Wall.Fife.pitch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Fife
