module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.GuestSeedMatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Pen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Porter

/-!
# Symmetry for staged solves

We give a criterion on the **inputs** for two staged solves (users and plays)
to synchronize with a specified transformation between them.

* The criterion for a leaf is local: see `PenTheory` and `CellMatch`.
* If using riders (guest, tone), match their pilots and seeds as inputs.
* `CrownGeometry`: geometric part of the criterion (gives pilot matching).
* `CrownMatch`: the full criterion. `CrownMatch.sync` gives matching of
  solutions. No veils for this comparison. `CrownMatch.scoreMatch` gives
  the intermediate score-level criterion.
* Momentum dilation case: for one solve by itself, to get the positive
  homogeneity, **only** ask for this symmetry on the rider pilots.
  See `CrownGeometry.dilate` and `CrownGeometry.sync_self`;
  veils allowed here.

Everything is exact, at the level of the series and operators.
We allow different users, economics, apertures and spectator parameters
for the two calls.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open Pen Crown
open Score (Cases)

/-- Collect the lower symmetry and solve validation results we use. -/
class CrownTheory [Request] [Design] [Forecast] [Press] [Chief] : Prop where
  forScore : Rotate.Theory
  forPen : Rotate.PenTheory
  ready [Zoom] {p : Plan} {σ β ρ : Type} [Finite σ] [Finite ρ]
      {a : Agency p σ β ρ} (ha : a.Licensed) (i b) :
    (a.snap i b).Ready (i.key a.m)
  played [Zoom] {p : Plan} {σ β ρ : Type} [Finite σ] [Finite ρ]
      {a : Agency p σ β ρ} {u : User a} {v : a.Drapes} {k : Plays p σ β ρ}
      (ha : a.Licensed) (hu : u.Booking) (hv : a.Allows v) (hk : u.Use k) :
    ∃ G, a.hall.Played (u.lines v) G (u.ink v k)

variable [Request] [Design] [Forecast] {p : Plan} {σ β ρ β' ρ' : Type}

section Stamps

/-- Transport the stamp data on equal years. -/
def restamp {ys ys' : p.Leaf → Year} (e : ys = ys') (s : Stamps p (fun i => (ys i).menu) σ) :
    Stamps p (fun i => (ys' i).menu) σ :=
  e ▸ s

@[simp] theorem restamp_rfl {ys : p.Leaf → Year}
    (s : Stamps p (fun i => (ys i).menu) σ) :
    restamp rfl s = s := rfl

theorem restamp_guest {ys ys' : p.Leaf → Year} (e : ys = ys')
    (s : Stamps p (fun i => (ys i).menu) σ) :
    (restamp e s).guest = s.guest := by cases e; rfl

end Stamps

variable [Zoom] {a : Agency p σ β ρ} {a' : Agency p σ β' ρ'}

section Criteria

variable (φ : Map) (U : Set K4) (Y : Avg.Port) (c : K) (f : Switch p)
  (full : p.Leaf → Bool)

/-- Criterion for pilot matching. The years need only agree for occupied stands.
Use the original terrain (no guard relaxation) in the criterion. -/
structure CrownGeometry (u : User a) (b : Cases β ρ)
    (u' : User a') (b' : Cases β' ρ') : Prop where
  domains : Domains φ U Y c (a.Ω b) (a'.Ω b')
  years : p.years a'.m = p.years a.m
  leaflet (i) : a'.terrain.leaflet i = a.terrain.leaflet i
  cell (i) : CellMatch φ U Y c (i.year a.m) (a.terrain.leaflet i) i.cell (f.pen i) (full i)
    (a.terrain.stage b i).lobby (a'.terrain.stage b' i).lobby
  guest (v) ⦃θ θ'⦄ : Mirrors f.note θ θ' →
    PilotMatch φ U Y c f.guest (a.Ω b) (a'.Ω b')
      ((u.guest v).line.pilot b θ) ((u'.guest v).line.pilot b' θ')
  tone (v j) ⦃θ θ'⦄ : Mirrors f.note θ θ' →
    PilotMatch φ U Y c (f.tone j) (a.Ω b) (a'.Ω b')
      (((u.tone v).part j).pilot b θ) (((u'.tone v).part j).pilot b' θ')

/-- Criterion on the inputs, for comparisons without veils. -/
structure CrownMatch
    (pg : Equiv.Perm (Fin p.cameo.colors)) (π : Equiv.Perm σ) (D : Set (MI σ))
    (u : User a) (k : Plays p σ β ρ) (b : Cases β ρ)
    (u' : User a') (k' : Plays p σ β' ρ') (b' : Cases β' ρ') :
    Prop extends CrownGeometry φ U Y c f full u b u' b' where
  coverage : Coverage π D a.D a'.D
  token : TokenMatch φ pg π a.stamps (restamp years a'.stamps)
  lambda : a'.Λ = φ.scalar a.Λ
  bed : InSync π D (FieldMatch φ U) (k.bed b) (k'.bed b')
  pen (i : p.Leaf) ⦃θ θ'⦄ : Mirrors f.note θ θ' →
    InkMatch φ U ((i.year a.m).pen i.cell 20000) (f.pen i) (full i)
      ((a.terrain.stage b i).lobby.stave i.cell)
      ((a'.terrain.stage b' i).lobby.stave i.cell)
      (i.staff a.m) (k.pen i b θ) (k'.pen i b' θ')
  guestSeed (v) : GuestSeedMatch φ U f.guest pg
    ((u.guest v).single b) ((u'.guest v).single b')
  toneSeed (v j) : InSync π D (ProfileMatch φ U (Mirrors f.note))
    (k.tone v j b) (k'.tone v j b')

end Criteria

omit [Forecast] [Zoom] in
theorem Switch.flips (f : Switch p) (i : p.Leaf) :
    Flips (f.pen i) i.seat f.note :=
  ⟨f.note_hard i, f.note_mask i, f.note_tile i⟩

variable {φ : Map} {U : Set K4} {Y : Avg.Port} {c : K} {f : Switch p}
  {full : p.Leaf → Bool}
  {pg : Equiv.Perm (Fin p.cameo.colors)} {π : Equiv.Perm σ} {D : Set (MI σ)}
  {u : User a} {k : Plays p σ β ρ} {b : Cases β ρ}
  {u' : User a'} {k' : Plays p σ β' ρ'} {b' : Cases β' ρ'}

section Comparison

variable [Press] [Chief]

/-! ### Annual transport

Working with the first set of years on both sides.
-/

private theorem ink_transport (t : Tape p) {ys ys' : p.Leaf → Year} (e : ys = ys')
    (s : Stamps p (fun i => (ys i).menu) σ) (k : Play p σ) :
    t.ink ys s 0 k = t.ink ys' (restamp e s) 0 k := by cases e; rfl

omit [Chief] in
private theorem periodic (hk : u.Use k) (b : Cases β ρ) (ys) (e : p.years a.m = ys)
    (i : p.Leaf) (θ) :
    ((u.tape b).snap ys i).Periodic (k.pen i b θ) := by
  cases e
  change (a.snap i b).Periodic _
  rw [← Snap.periodic_free, ← a.rig_free 0, Snap.periodic_free]
  exact (hk.pen i).permit.legible.periodic b θ

private theorem pilot_tape (u : User a) (v : a.Drapes) (b : Cases β ρ)
    (ys) (e : p.years a.m = ys) (i : p.Leaf) (j : Fin 3) :
    (u.lines v (i.seat.note j)).pilot b = ((u.tape b).device ys i).pilot i.seat j := by
  cases e
  exact u.pilot_pen ..

variable [Finite σ] [Finite ρ] [Finite ρ'] [th : CrownTheory]
include th

private theorem snap_ready (ha : a.Licensed) (u : User a) (b : Cases β ρ)
    (ys) (e : p.years a.m = ys) (i : p.Leaf) :
    ((u.tape b).snap ys i).Ready ((ys i).key i.cell) := by
  cases e
  exact CrownTheory.ready (self := th) ha i b

namespace CrownGeometry

/-- Matching snapshots on the first set of years. -/
theorem snapMatch (h : CrownGeometry φ U Y c f full u b u' b')
    (ha : a.Licensed) (ha' : a'.Licensed) (i : p.Leaf) :
    SnapMatch φ U (f.pen i) (full i) (i.key a.m)
      ((u.tape b).snap (p.years a.m) i)
      ((u'.tape b').snap (p.years a.m) i) where
  left := snap_ready ha u b _ rfl i
  right := snap_ready ha' u' b' _ h.years i
  mill := congrArg (fun l : Leaflet K => l.mill (i.menu a.m) i.cell) (h.leaflet i)
  nom := (h.cell i).nom
  stave := (h.cell i).stave

/-- Matching pilots only requires the geometric part of the criterion;
doesn't involve plays or stamps, and works for any drapes. -/
theorem pilot (h : CrownGeometry φ U Y c f full u b u' b')
    (ha : a.Licensed) (ha' : a'.Licensed) (v : a.Drapes) (v' : a'.Drapes)
    (j) ⦃θ θ'⦄ (hm : Mirrors f.note θ θ') :
    PilotMatch φ U Y c (f.note j) (a.Ω b) (a'.Ω b')
      ((u.lines v j).pilot b θ) ((u'.lines v' j).pilot b' θ') := by
  cases j using p.noteCases with
  | pen i j =>
    have := CrownTheory.forPen (self := th)
    rw [pilot_tape _ _ _ _ rfl, pilot_tape _ _ _ _ h.years]
    exact ((h.snapMatch ha ha' i).pilots (h.cell i).glass h.domains).pilot (f.flips i) hm j
  | guest v =>
    rw [User.lines_guest, User.lines_guest, Switch.note_guest]
    exact h.guest v hm
  | tone v j =>
    rw [User.lines_tone, User.lines_tone, Switch.note_tone]
    exact h.tone v j hm

omit th [Press] [Chief] [Finite σ] [Finite ρ] [Finite ρ'] in
private theorem drum (h : CrownGeometry φ U Y c f full u b u' b')
    (ys) (i : p.Leaf) :
    DrumMatch φ (f.pen i) ((u.tape b).drum ys i) ((u'.tape b').drum ys i) := by
  change DrumMatch φ _ ((a.terrain.leaflet i).drum (ys i).menu i.cell)
    ((a'.terrain.leaflet i).drum _ _)
  rw [h.leaflet i]
  exact .leaflet _ _ _ _ _

end CrownGeometry

namespace CrownMatch

theorem scoreMatch (h : CrownMatch φ U Y c f full pg π D u k b u' k' b')
    (ha : a.Licensed) (hk : u.Use k)
    (ha' : a'.Licensed) (hk' : u'.Use k') :
    ScoreMatch φ U Y c f.note π D
      a.hall (u.lines 0) (u.ink 0 k) b a'.hall (u'.lines 0) (u'.ink 0 k') b' where
  coverage := h.coverage
  domains := h.domains
  pilot := h.pilot ha ha' _ _
  lambda := h.lambda
  bed := h.bed
  seed j := by
    cases j using p.noteCases with
    | pen i j =>
      change InSync _ _ _
        (((u.tape b).ink _ _ 0 _).seed _)
        (((u'.tape b').ink (p.years a'.m) _ 0 _).seed _)
      rw [ink_transport (u'.tape b') h.years, Tape.seed_pen, Tape.seed_pen]
      have := CrownTheory.forPen (self := th)
      exact (h.snapMatch ha ha' i).seed (f.flips i) (h.token.pen i) (h.drum _ i)
        (periodic hk b _ rfl i) (periodic hk' b' _ h.years i)
        (fun _ _ hm => h.pen i hm) j D
    | guest v =>
      rw [User.seed_guest, User.seed_guest]
      have ht := h.token.guest
      rw [restamp_guest] at ht
      exact (h.guestSeed v).thread ht v D
    | tone v j =>
      rw [User.seed_tone, User.seed_tone]
      exact h.toneSeed v j

end CrownMatch

theorem ScoreMatch.sync_user {flip : p.tune.Note → Bool} {v : a.Drapes} {v' : a'.Drapes}
    (h : ScoreMatch φ U Y c flip π D
      a.hall (u.lines v) (u.ink v k) b a'.hall (u'.lines v') (u'.ink v' k') b')
    (ha : a.Licensed) (hu : u.Booking) (hv : a.Allows v) (hk : u.Use k)
    (ha' : a'.Licensed) (hu' : u'.Booking) (hv' : a'.Allows v') (hk' : u'.Use k') :
    ScoreSync φ U Y c flip π D (u.score b) (u'.score b') (u.ink v k b) (u'.ink v' k' b') := by
  rw [← hu.score v, ← hu'.score v']
  obtain ⟨_, hl⟩ := CrownTheory.played ha hu hv hk
  obtain ⟨_, hr⟩ := CrownTheory.played ha' hu' hv' hk'
  have := CrownTheory.forScore (self := th)
  exact h.sync hl hr

/-- Synchronization from the criterion. -/
theorem CrownMatch.sync (h : CrownMatch φ U Y c f full pg π D u k b u' k' b')
    (ha : a.Licensed) (hu : u.Booking) (hk : u.Use k)
    (ha' : a'.Licensed) (hu' : u'.Booking) (hk' : u'.Use k') :
    ScoreSync φ U Y c f.note π D
      (u.score b) (u'.score b') (u.ink 0 k b) (u'.ink 0 k' b') :=
  (h.scoreMatch ha hk ha' hk').sync_user ha hu a.allows_zero hk ha' hu' a'.allows_zero hk'

namespace CrownGeometry

theorem scoreMatch_self (h : CrownGeometry .ident U Y c .off full u b u b)
    (ha : a.Licensed) (v : a.Drapes) (k : Plays p σ β ρ) :
    ScoreMatch .ident U Y c Switch.off.note (Equiv.refl σ) a.D
      a.hall (u.lines v) (u.ink v k) b a.hall (u.lines v) (u.ink v k) b where
  coverage := ⟨ha.down, fun _ hx => hx, fun _ hx => hx⟩
  domains := h.domains
  pilot := h.pilot ha ha _ _
  lambda := (Map.scalar_ident _).symm
  bed _ _ _ _ := by rw [Map.iso_ident, Iso.pos_ident, perm_refl, Map.mat_ident]
  seed _ _ _ _ _ hm _ _ := by
    rw [Mirrors.off_iff.mp hm, Map.iso_ident, Iso.pos_ident, perm_refl, Map.mat_ident]

theorem sync_self (h : CrownGeometry .ident U Y c .off full u b u b)
    (ha : a.Licensed) (hu : u.Booking) {v : a.Drapes} (hv : a.Allows v) (hk : u.Use k) :
    ScoreSync .ident U Y c Switch.off.note (Equiv.refl σ) a.D
      (u.score b) (u.score b) (u.ink v k b) (u.ink v k b) :=
  (h.scoreMatch_self ha v k).sync_user ha hu hv hk ha hu hv hk

end CrownGeometry

end Comparison

/-! ### Dilation -/

theorem CrownGeometry.dilate [Finite σ] (ha : a.Licensed)
    (hc : 0 < c) (hy : PhaseDomain .ident Y c (a.Ω b) (a.Ω b))
    (guest : ∀ v θ, PilotMatch .ident Set.univ Y c false (a.Ω b) (a.Ω b)
      ((u.guest v).line.pilot b θ) ((u.guest v).line.pilot b θ))
    (tone : ∀ v j θ, PilotMatch .ident Set.univ Y c false (a.Ω b) (a.Ω b)
      (((u.tone v).part j).pilot b θ) (((u.tone v).part j).pilot b θ)) :
    CrownGeometry .ident Set.univ Y c .off (fun _ => true) u b u b where
  domains := ⟨fun _ _ => .univ, hy, fun _ _ => Set.mem_univ _⟩
  years := rfl
  leaflet _ := rfl
  cell i := by
    refine ⟨.refl .., .refl .., ?_⟩
    apply GlassMatch.dilate ((ha.aperture.deserves i b.1).test b.2) hc
    intro z hz
    have e : c • z.2 = (Map.ident.lift c z).2 := by simp [Map.lift]
    rw [e]
    exact ⟨ha.aperture.ports.low _ _ (hy.sub hz),
      ha.aperture.ports.low _ _ (hy.mapsTo hz)⟩
  guest v _ _ hm := by rw [Mirrors.off_iff.mp hm]; exact guest v _
  tone v j _ _ hm := by rw [Mirrors.off_iff.mp hm]; exact tone v j _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
