module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Pupil
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Mirror

/-!
# Starting ink at the full bay

Use Paints in the Db mint literally. The resulting positive
reading is first in raw framed wires. Rebase through the gain.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S}
variable [Db.Law]
open Brine

namespace Aperture

variable {σ : Type} [Fintype σ] {d : σ → ℕ}
    (a : Aperture z F d) (b : Dock z F L) (m : S.Move)

/-- The print roll of the chosen bay. -/
@[instance_reducible] def log (L : Layout S) :
    Roll (z.plate F L).graph (Line ℚ d) x.C.Obj where
  live u := a.Sees u.y
  obj u t := wearing (a.row u t)
  map u _ _ k := dye (x.Ws.F.map (u.X ◁ₐ a.tick u.y k))
  stroke e t := dye (a.stroke m (Bow.read e) t)

variable {a b m}

theorem log_positive (o : a.Opens b) (m : S.Move) :
    (x.metal.portrait d).Positive (a.log m L) :=
  ⟨fun u => o.high u.y, fun {u t} _ => Db.lands x.E (x.Ws.F (a.row u t))⟩

theorem Inked.mirror (h : a.Inked b m) :
    Mirror (R := a.log m L) (X := b.batch.post (a.lamp b m).h)
      (fun u => a.ink b m u.y u.X) :=
  ⟨fun u => h.iso u.y u.X, fun u _ _ => h.tick u.y u.X, h.edge⟩

theorem start_from (o : a.Opens b) {j : Light b.D x.metal d}
    (s : Light.Shines j (Lab.orthant F) a.stencil b.price 1)
    {p : Badge (a.log m L) (b.batch.post j.h)}
    (h : Mirror p) : a.Inked b m := by
  let r : Ray a b := ⟨j, fun y V => p ⟨y, V⟩⟩
  have w : a.Works b m r :=
    ⟨s, fun y V => h.iso ⟨y, V⟩,
      fun y V _ _ => h.tick ⟨y, V⟩, h.edge⟩
  exact ⟨o, Classical.epsilon_spec (p := a.Works b m) ⟨r, w⟩⟩

/-- The uncompressed roll furnished by the screen. -/
abbrev journal (a : Aperture z F d) (L : Layout S) :
    Roll (z.plate F L).graph (Line ℚ d) x.C.Obj :=
  ((a.rig L).roll.post x.mint.up).pre (z.names F L)

@[instance_reducible] def card (a : Aperture z F d) (u : z.Cell F L) (t : Line ℚ d) :
    Spot (a.rawRow u t) ((a.journal L).obj u t) :=
  (report (a.raw u t)).under (fun i => (a.key u t i).hom) (a.row u t)

namespace Opens
variable (o : a.Opens b)
include o

theorem clears (u : z.Cell F L) (t : Line ℚ d) (e : a.Sees u.y t) :
    (a.card u t).Clear :=
  (clear_report (o.short u.X e)).under (.of_forall fun _ => IsoA.hom_isIso _)
    (a.fits_row (fits_live o e))

theorem under (u : z.Cell F L) (t : Line ℚ d) (e : a.Sees u.y t) :
    (a.card u t).Seen (report (a.raw u t)) (𝟙 _) (fun i => (a.key u t i).hom) :=
  Spot.seen_under (clear_report (o.short u.X e)) _ (o.clears u t e).ok

theorem tick [Rollout.Tools] (u : z.Cell F L) {t t'} (k : t ⟶ t')
    (e : a.Sees u.y t) (e' : a.Sees u.y t') :
    (a.card u t).Seen (a.card u t') ((a.journal L).map u k) (a.rowPulse u k) := by
  have p := seen_report (o.short u.X e) (o.short u.X e') (a.pulse u k)
  exact p.rephase (o.clears u _ e) (o.clears u _ e') (o.under u _ e) (o.under u _ e')
    ((a.key_tick u o.passive k).mono fun _ hi => hi.symm)

theorem edge {u v : z.Cell F L} (f : z.Edge F L u v) (t)
    (e : a.Sees u.y t) (e' : a.Sees v.y t) :
    (a.card u t).Seen (a.card v t) ((a.journal L).stroke f t)
      (a.annual 1 (Bow.read f) t) := by
  have p := seen_report (o.short u.X e) (o.short v.X e') (fun i =>
    Rollout.edge z.M i (a.stamp i) ((Bow.read f).atYear i) (a.reel.packet t i))
  refine p.rephase (o.clears u _ e) (o.clears v _ e') (o.under u _ e) (o.under v _ e')
    (.of_forall fun i => ?_)
  rw [key_feed, feed_one]

variable [Rollout.Tools]

theorem map (u : z.Cell F L) {t t'} (k : t ⟶ t')
    (e : a.Sees u.y t) (e' : a.Sees u.y t') :
    (a.log 1 L).map u k ≫ (a.card u t').mark =
      (a.card u t).mark ≫ (a.journal L).map u k :=
  (o.tick u k e e').square (a.pulse_shows u o.passive k (fits_live o e) (fits_live o e'))

omit [Rollout.Tools] in
theorem stroke {u v} (f : z.Edge F L u v) (t)
    (e : a.Sees u.y t) (e' : a.Sees v.y t) :
    (a.log 1 L).stroke f t ≫ (a.card v t).mark =
      (a.card u t).mark ≫ (a.journal L).stroke f t :=
  (o.edge f t e e').square (a.view 1 _ (fits_live o e) (fits_live o e'))

@[instance_reducible]
def cardIso (u : z.Cell F L) (t) (e : a.Sees u.y t) :
    (a.log 1 L).obj u t ≅ (a.journal L).obj u t :=
  have := (o.clears u t e).iso
  asIso (a.card u t).mark

@[instance_reducible]
def journalMatch : (a.log 1 L).Match (a.journal L) where
  live g := g
  iso := o.cardIso
  test := o.map
  edge := o.stroke

theorem inked_top (m : x.mint.Good 1) : a.Inked b 1 := by
  have p := (o.paints.2 x.mint 1 m).pre (z.names F L)
  rw [one_mul] at p
  obtain ⟨j, s, g⟩ := p
  obtain ⟨_, h, _⟩ := Mirror.fromFrame (R := a.journal L) g.some
  exact start_from o s (h.adjust (R' := a.log 1 L) (fun _ _ r => r)
    (fun u t => (a.card u t).mark) (fun u t e => (o.clears u t e).iso) o.map o.stroke)

end Opens

@[instance_reducible] def Inked.rawFrame [Rollout.Tools] (h : a.Inked b 1) :
    (a.journal L).Frame
      ((b.batch.post (a.lamp b 1).h).post (panel ℚ d x.C).flip) :=
  h.mirror.frame.restrict h.opens.journalMatch

end Aperture
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
