module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastFilm

/-!
# Comparing shifted snapshots

Actor-input conditions for symmetry of relay staves. Cf. ADS rgeo
(strip launches), bchirp (phases), rattach (prefixes).

This is like `Stagecast.Tip` but:

* No changing payslips or nominations. Within a single year at two
  spectator settings, we're translating time (and perhaps longitude);
  or reversing and swapping the two wings.
* Stronger equivalence (through all the markers).
* We can differ by label translation. We even prescribe, per pose
  comparison and wing, a single translation working through all markers.
* We check launch data in the two snapshots; tile, base, knit
  and fine correction can differ from one snapshot to the next,
  but only by a locally constant shift.
* In the fully matching case we need integral phases.
  In another regime (time translations not necessarily integral;
  axial rotations), phase shifts can be less constrained; we'll ask
  cancellation between phases in pairs (`Concord`), when required.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc Stage Silo

open DSL Rotate Stave
open scoped Matrix

section
variable [Zoom]

namespace Half

/-- Integrality at specified labels. -/
structure Repeat (ratio : K) (f g : Half K) (l k : Launch K) : Prop where
  theta : IntK (g.shot.theta k - f.shot.theta l)
  knit (j) : IntK (g.knit k j - f.knit l j)
  mask : IntK ((ratio * g.fringe.base k + g.fine k) - (ratio * f.fringe.base l + f.fine l))

/-- Same launch data up to ambient change of frame, label translation and
locally constant shifts. Pointwise requirements can matter on an open
region of marker visibility. -/
structure EchoLaunch (i : Iso) (f g : Half K) (l k : Launch K) : Prop where
  point : g.guide.q k = i.pos (f.guide.q l)
  lead : g.guide.lead k = i.m *ᵥ f.guide.lead l
  j : g.guide.j k = f.guide.j l
  q : g.q k = f.q l
  p : g.p k = f.p l
  fringe : f.fringe.Match g.fringe l (k - l)
  knit : ∀ᶠ d in nhdsZ 0, g.knit (k + d) - g.knit k = f.knit (l + d) - f.knit l
  fine : ∀ᶠ d in nhdsZ 0, g.fine (k + d) - g.fine k = f.fine (l + d) - f.fine l

structure EchoPaint (f g : Half K) (a b : Coord K) : Prop where
  haze (s) : g.haze s b = f.haze s a
  mark (s) : g.mark s b = f.mark s a
  flag : g.flag b = f.flag a
  light : g.light b = f.light a
  shine : g.shine b.1 = f.shine a.1
  plus : g.plus b = f.plus a
  minus : g.minus b = f.minus a
  canvas : g.canvas b = f.canvas a
  hinge : g.hinge b = f.hinge a

/-- Compare two halves. Test through visibility of *either* pose,
including flags and haze. At markers we also test the band in the new
frame. The integrality condition is optional. -/
def reprise (i : Iso) (int : Prop) (ratio : K) (band band' : K4 → K)
    (f g : Half K) (Δ : Launch K) : Prop :=
  ∀ l s, let k := l + Δ; let a := (l, s); let b := (k, s)
    f.Visible a ∨ g.Visible b →
      f.EchoPaint g a b ∧
      f.bare.EchoLaunch i g.bare l k ∧
      (int → f.bare.Repeat ratio g.bare l k) ∧
      band' (i.pos (f.win.pos a)) = band (f.win.pos a)

theorem Repeat.refl (ratio : K) (f : Half K) (l) : f.Repeat ratio f l l :=
  ⟨by simp, by simp, by simp⟩

theorem EchoPaint.refl (f : Half K) (a) : f.EchoPaint f a a :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem EchoLaunch.refl (f : Half K) (l) : f.EchoLaunch .ident f l l := by
  refine ⟨by rw [Iso.pos_ident], by rw [Iso.m_ident, Matrix.one_mulVec], rfl, rfl, rfl, ?_,
    .of_forall (fun _ => rfl), .of_forall (fun _ => rfl)⟩
  refine ⟨0, ?_⟩
  simp

theorem reprise.refl (int : Prop) (ratio : K) (band) (f : Half K) :
    f.reprise .ident int ratio band band f 0 := by
  intro l s
  simp only [add_zero]
  exact fun _ => ⟨.refl .., .refl .., fun _ => .refl .., by rw [Iso.pos_ident]⟩

theorem EchoPaint.visible {f g : Half K} {a b}
    (h : f.EchoPaint g a b) : f.Visible a ↔ g.Visible b := by
  unfold Visible
  simp only [h.haze, h.flag]

end Half

/-- A label shift for each wing. -/
abbrev Rhyme := Bool → Launch K

/-- Pure time translation for grazing data. -/
structure Grazing.reprise (t : K) (f g : Grazing K) : Prop where
  x (u r φ) : g.x (u + t) r φ = f.x u r φ
  ζ (u r φ) : g.ζ (u + t) r φ = f.ζ u r φ
  a (u φ) : g.a (u + t) φ = f.a u φ

/-- When we need integral phases for the axially symmetric comparison.
Motion in longitude is zero; time translation is by integral turns. -/
abbrev looped (t z : K) : Prop :=
  IntK (t / (2 * K.pi)) ∧ z = 0

end

variable [Request] [Design] [Forecast]

section
variable [Zoom]

/-- Criteria for rotating and translating between two snapshots. -/
def CanSpin (b : Brochure) (r : Year.Rank) (v w t z : K) : Prop :=
  NomMatch (.az t z) Set.univ (b.nom v) (b.nom w) ∧
  (b.ledger v).graze.reprise t (b.ledger w).graze ∧
  (z ≠ 0 → r ≠ 9 ∧ (b.ledger v).graze = .blank ∧ (b.ledger w).graze = .blank)

def CanRev (b : Brochure) (r : Year.Rank) (v w : K) : Prop :=
  NomMatch .rev Set.univ (b.nom v) (b.nom w) ∧
  r ≠ 9 ∧ (b.ledger v).graze = .blank ∧ (b.ledger w).graze = .blank

/-- Path of observers, all related to the first. -/
def Coda (b : Brochure) (r : Year.Rank) (w : K → Passport.Sky) : Prop :=
  ∀ u ∈ delta, CanSpin b r (w 0 2) (w u 2) (w u 0 - w 0 0) (w u 1 - w 0 1)

namespace Take

abbrev CanSpin (a : Take) := Relay.CanSpin a.b a.role.rank
abbrev CanRev (a : Take) := Relay.CanRev a.b a.role.rank
abbrev Coda (a : Take) := Relay.Coda a.b a.role.rank

variable [PiecerAll]

def reprise (a : Take) (v w : K) (i : Iso) (flip : Bool) (int : Prop) (Δ : Rhyme) : Prop :=
  ∀ e, (a.half e v).reprise i int a.ratio (a.band v) (a.band w) (a.half (xor e flip) w) (Δ e)

abbrev Spin (a : Take) (v w t z : K) :=
  a.reprise v w (.az t z) false (looped t z)

structure Reprise (a : Take) : Prop where
  spin (v w t z) : a.CanSpin v w t z → ∃ Δ, a.Spin v w t z Δ
  rev (v w) : a.CanRev v w → ∃ Δ, a.reprise v w .rev true True Δ

/-- The two would-be shifts from `v` to `w` give no relative
slippage, through the markers where needed. `roll` is the phase
one carries along on the second stave for comparison against
the signed tile phase on the first. -/
def Agree (a d : Take) (v w : K) (i : Bool) (roll : K → Launch K → K)
    (A D : Rhyme) : Prop :=
  ∀ (e : Bool) (c c' : Coord K),
    Bright ((a.half e v).mark a.short c) →
    Bright ((d.half i v).haze d.short c') →
    (a.half e v).win.pos c = (d.half i v).win.pos c' →
    (Wing.sign e : K) *
      ((a.half e w).shot.theta (c.1 + A e) - (a.half e v).shot.theta c.1) =
    roll w (c'.1 + D i) - roll v c'.1

def Concord (a d : Take) (i : Bool) (roll : K → Launch K → K) : Prop :=
  ∀ v w t z, a.CanSpin v w t z → d.CanSpin v w t z →
    ∃ A D, a.Spin v w t z A ∧ d.Spin v w t z D ∧ a.Agree d v w i roll A D

theorem spin_zero (a : Take) (v : K) : a.Spin v v 0 0 0 := by
  intro e
  rw [Iso.az_zero, Bool.xor_false]
  exact .refl _ _ _ _

theorem agree_zero (a d : Take) (v : K) (i : Bool) (roll) :
    a.Agree d v v i roll 0 0 := by
  intro e c c' _ _ _
  simp

end Take

end

/-- Shift matches guaranteed on a layer for any take in play at
an eligible year. -/
def Role.Reprise [Zoom] [PiecerAll] [Block] [Aperture] [Vista] [Bell]
    [Rider] [AlmanacTables] [Desk] [Calendar] (r : Role) : Prop :=
  ∀ ⦃p : Province⦄, p.OK →
    ∀ ⦃a : Take⦄, a.role = r → a.Valid p → a.Reprise

/-! ## Interface to the through-geodesic comparison

The matching helper takes our launch and visibility conditions
through to wing comparisons. -/

section
variable [Zoom] [PiecerAll]

structure Take.Matched (a : Take) (v w : K) (i : Iso) (flip : Bool)
    (int : Prop) (Δ : Rhyme) : Prop where
  through (e : Bool) (l : Launch K) (s : K) :
    let f := a.half e v
    let g := a.half (xor e flip) w
    let c := (l, s)
    let d := (l + Δ e, s)
    f.Visible c ∨ g.Visible d →
      g.win.pos d = i.pos (f.win.pos c) ∧
      Lens.Shot.Local i.m i.a f.shot g.shot c d
  light (e) :
    LightMatch i Set.univ ((a.stave v).wing e).chart ((a.stave w).wing (xor e flip)).chart
  slope (e) (l) :
    SlopePair i ((a.stave v).wing e) ((a.stave w).wing (xor e flip)) l (l + Δ e)
  flag (x) : (a.stave w).sail.flag (i.pos x) = (a.stave v).sail.flag x
  freq (x) : Bright ((a.stave v).sail.flag x) →
    (a.stave w).sail.freq (i.pos x) = (Wing.sign flip : K) • (i.m *ᵥ (a.stave v).sail.freq x)
  band (x) :
    Bright ((a.stave v).sail.flag x) ∨ (∃ e, Bright (((a.stave v).wing e).chart.pad x)) →
      a.band w (i.pos x) = a.band v x
  facing : int → Passport.Facing a.pitch a.ratio Set.univ i flip true
    (a.stave v) (a.stave w) (a.band v) (a.band w)

end

class MatchedTheory [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll] : Prop where
  matched [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province}
    {a : Take} {v w} {i : Iso} {flip} {int : Prop} {Δ} :
    p.OK → a.Valid p →
    NomMatch i Set.univ (a.b.nom v) (a.b.nom w) →
    a.reprise v w i flip int Δ →
    a.Matched v w i flip int Δ

/-! ## Press-facing symmetries

For using the symmetry principle even outside the layer constructions. -/

variable [Block] [Aperture] [Vista] [Bell] [Rider] [Press]

class Sing : Prop where
  faces [AlmanacTables] [Zoom] [Desk] [Calendar]
    {p : Province} {s : Stagebill} {k : Crop} {a : Year.Cell} {v w t : K} :
    p.OK → s.OK p → a ∈ Press.cells k → CanSpin s.b a.rank v w t 0 → IntK (t / (2 * K.pi)) →
    Passport.Facing (s.b.slip.year.pen a 20000) (s.b.slip.leaflet.ratio a) Set.univ
      (.az t 0) false true
      (Press.staveK s.b.print (s.b.ledger v) k a) (Press.staveK s.b.print (s.b.ledger w) k a)
      (Press.bandK s.b.print (s.b.ledger v) k a) (Press.bandK s.b.print (s.b.ledger w) k a)
  rev [AlmanacTables] [Zoom] [Desk] [Calendar]
    {p : Province} {s : Stagebill} {k : Crop} {a : Year.Cell} {v w : K} :
    p.OK → s.OK p → a ∈ Press.cells k → CanRev s.b a.rank v w →
    Passport.Facing (s.b.slip.year.pen a 20000) (s.b.slip.leaflet.ratio a) Set.univ
      .rev true true
      (Press.staveK s.b.print (s.b.ledger v) k a) (Press.staveK s.b.print (s.b.ledger w) k a)
      (Press.bandK s.b.print (s.b.ledger v) k a) (Press.bandK s.b.print (s.b.ledger w) k a)

theorem Sing.derive [PiecerAll] [Head] [Harmony] [MatchedTheory]
    (hr : ∀ [AlmanacTables] [Zoom] [Desk] [Calendar] (r : Role), r.Reprise) : Sing where
  faces {_ _ _ _ p s k _ _ _ _} hp hs hx hm ht := by
    obtain ⟨a, ha, e, rfl, _, rfl⟩ := take_exists s.b k false hx
    rw [← e] at hm ⊢
    have hv : a.Valid p := ⟨ha, s.i, s.w, by rw [e]; exact hs⟩
    obtain ⟨_, spin⟩ := (hr _ hp rfl hv).spin _ _ _ _ hm
    rw [a.press_stave, a.press_stave, a.press_band, a.press_band]
    exact (MatchedTheory.matched hp hv hm.1 spin).facing ⟨ht, rfl⟩
  rev {_ _ _ _ p s k _ _ _} hp hs hx hm := by
    obtain ⟨a, ha, e, rfl, _, rfl⟩ := take_exists s.b k false hx
    rw [← e] at hm ⊢
    have hv : a.Valid p := ⟨ha, s.i, s.w, by rw [e]; exact hs⟩
    obtain ⟨_, rev⟩ := (hr _ hp rfl hv).rev _ _ hm
    rw [a.press_stave, a.press_stave, a.press_band, a.press_band]
    exact (MatchedTheory.matched hp hv hm.1 rev).facing trivial

end

/-! ## Twin rulings

A weaker symmetry comparison even when phases don't repeat.
Here we compare after rotation by each wind, in a common
ambient frame. -/

open ZoomCalc Stage Silo DSL Rotate Stave Silo.Passport
open scoped Matrix

/-- After breeze, comparing two observers. -/
structure Mirror [Zoom] (g : K → Cloth K) (s : K → Stave K) (b : K → K4 → K)
    (u v : Sky) : Prop where
  glass (τ : K) :
    BandMatch .ident Set.univ τ false (base g u) (base g v)
      (stave s u) (stave s v) (band b u) (band b v)
  twin (e) : Room.Marshal.TwinDeck ((stave s u).wing e) ((stave s v).wing e)
  light (e) :
    LightMatch .ident Set.univ ((stave s u).wing e).chart ((stave s v).wing e).chart

section
variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [Press]

class Refrain : Prop where
  mirror [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill}
    {k : Crop} {a : Year.Cell} {r : Gear} {u v : Sky} :
    p.OK → s.OK p → a ∈ Press.cells k →
      CanSpin s.b a.rank (u 2) (v 2) (v 0 - u 0) (v 1 - u 1) →
      let t := fun w => Press.staveK s.b.print (s.b.ledger w) k a
      let b := fun w => Press.bandK s.b.print (s.b.ledger w) k a
      Stave.Quality r (base s.b.nom) (stave t) →
        Mirror s.b.nom t b u v

end

section
variable [Zoom]

private theorem bright_low {x : K} (h : Bright x) : 0 < x :=
  let ⟨_, hc, le⟩ := h
  lt_of_lt_of_le (by simpa using K.real_strictMono hc) le

private theorem gate_bright {x : K} (h : 1 / 8 ≤ x) : Bright x :=
  ⟨1 / 8, by norm_num, by simpa [map_ofNat] using h⟩

/-- SlopePair compares the ruling at one label in each of two wings.
We can pass to any coincident lift in the other wing, using mate
consistency there. -/
private theorem twin_of_slope {f g : Wing K} {r : Gear} {q}
    (hf : f.warp.Legal f.chart) (hg : g.Rich r q)
    (pair : ∀ l, ∃ k, SlopePair .ident f g l k) :
    Room.Marshal.TwinDeck f g := by
  intro a b ha hb h y
  obtain ⟨k, hk⟩ := pair a.1
  simp only [SlopePair, Iso.pos_ident] at hk
  let c := g.warp.unbend (k, f.warp.slope a)
  have mate : g.Mate c b := by
    have hi := hk (f.warp.slope a)
    have id : f.warp.unbend (a.1, f.warp.slope a) = a :=
      Prod.ext rfl (hf.aff_slope _ _)
    rw [id] at hi
    obtain ⟨eq, pos, _⟩ := hi (.inl ha)
    have hc := eq.symm ▸ ha
    exact ⟨hc, hb, ⟨bright_low hc, bright_low hb, pos.trans h⟩⟩
  have mate' : g.Mate b c := ⟨hb, mate.left, mate.same.symm⟩

  dsimp only
  by_cases p : Bright (f.chart.light (f.warp.unbend (a.1, y)))
  · obtain ⟨eq, pos, _⟩ := hk y (.inl p)
    have hc := eq.symm ▸ p
    have q := (hg.twins mate).along_slope (y := y) hc
    exact ⟨iff_of_true p q.right, fun _ => pos.symm.trans q.same.pos⟩
  · refine ⟨iff_of_false p (fun r => p ?_), fun h => (p h).elim⟩
    have hc := ((hg.twins mate').along_slope r).right
    rw [← (hk y (.inr hc)).1]
    exact hc

namespace Mirror

/-- Relative pose. -/
abbrev yaw (u v : Sky) :=
  Iso.az (v 0 - u 0) (v 1 - u 1)

theorem yaw_trans (u v : Sky) : (wind u).trans (yaw u v) = wind v := by
  rw [wind, yaw, ← Iso.az_add, add_sub_cancel, add_sub_cancel]

theorem yaw_id (u v : Sky) :
    ((wind u).trans (yaw u v)).trans (wind v).symm = .ident := by
  rw [yaw_trans, Iso.trans_symm]

theorem yaw_pos (u v : Sky) (x) :
    (yaw u v).pos ((wind u).pos x) = (wind v).pos x := by
  rw [← Iso.pos_trans, yaw_trans]

end Mirror
end

open Relay.Mirror Rotate.Mirror

variable [Request] [Design] [Forecast] [PiecerAll]
variable [Stave.Theory] [ArcTheory]

theorem Take.Matched.mirror [Zoom] {a : Take} {u v : Sky} {int Δ r}
    (m : a.Matched (u 2) (v 2) (yaw u v) false int Δ)
    (q : Stave.Quality r (base a.b.nom) (Passport.stave a.stave))
    (nom : NomMatch (yaw u v) Set.univ (a.b.nom (u 2)) (a.b.nom (v 2))) :
    Mirror a.b.nom a.stave a.band u v := by
  let s := Passport.stave a.stave
  have mob (z : Sky) : Mobile (a.stave (z 2)) :=
    (mobile_breeze (wind z)).mp (mobile q z)
  have light e : LightMatch .ident Set.univ ((s u).wing e).chart ((s v).wing e).chart := by
    have h := (m.light e).breeze (wind u) (wind v) (mob u e) (mob v (xor e false))
    rw [yaw_id, Bool.xor_false] at h
    exact h
  refine ⟨?_, ?_, light⟩
  · intro τ
    have n := nom.breeze (wind u) (wind v)
    rw [yaw_id] at n
    refine BandMatch.of_light_sail n ?_ ?_
      (fun e => ((q.rich u).pen e).chart)
      (fun e => ((q.rich v).pen e).chart) (by simpa using light) ?_
    · intro x _ _
      rw [Iso.pos_ident]
      change (a.stave (v 2)).sail.flag ((wind v).pos x) = _
      rw [← yaw_pos u, m.flag]
      rfl
    · intro x _ h
      have k := m.freq ((wind u).pos x) (gate_bright h)
      rw [yaw_pos] at k
      rw [Iso.pos_ident, Iso.m_ident, Matrix.one_mulVec]
      change (wind v).mᵀ *ᵥ (a.stave (v 2)).sail.freq ((wind v).pos x) =
        _ • ((wind u).mᵀ *ᵥ _)
      rw [k, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← yaw_trans u,
        Iso.m_trans, Matrix.transpose_mul, mul_assoc, Iso.orth, mul_one]
    · intro x _ j h
      rw [Iso.pos_ident]
      change a.band (v 2) ((wind v).pos x) = _
      rw [← yaw_pos u]
      refine m.band _ ?_
      cases j with
      | none => exact .inl (gate_bright h)
      | some e => exact .inr ⟨e, gate_bright h⟩
  · intro e
    refine twin_of_slope ((q.rich u).pen e).warp ((q.rich v).pen e) ?_
    intro l
    have k := (m.slope e l).breeze (wind u) (wind v)
    rw [yaw_id, Bool.xor_false] at k
    exact ⟨_, k⟩

variable [Block] [Aperture] [Vista] [Bell] [Rider] [Press]

theorem Refrain.derive [Head] [Harmony] [MatchedTheory]
    (hr : ∀ [AlmanacTables] [Zoom] [Desk] [Calendar] (r : Role), r.Reprise) : Refrain where
  mirror {_ _ _ _ p s k _ _ u v} hp hs hx hm := by
    obtain ⟨a, ha, e, rfl, _, rfl⟩ := take_exists s.b k false hx
    rw [← e] at hm ⊢
    have hv : a.Valid p := ⟨ha, s.i, s.w, by rw [e]; exact hs⟩
    obtain ⟨_, spin⟩ := (hr _ hp rfl hv).spin _ _ _ _ hm
    have m := MatchedTheory.matched hp hv hm.1 spin
    simp only [a.press_stave, a.press_band]
    exact fun q => m.mirror q hm.1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
