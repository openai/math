module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Ink

/-!
# Raw pupil

The aperture-calibrated ink and the raw packet-calibrated pupil
are related by one annual gauge change (the `Rollout` gain). At
the pupil,
* Dock arrows read out directly in terms of firing.
* A chosen bay differs only in that the input arrow's storage
  must first be uncompressed.

Also constructors for spots at readings using `totalObj` in the step.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S}
open Brine

namespace Brine

abbrev series (a : x.Bundle) := fun i => (x.B i).F (a i)

abbrev table (a : x.Bundle) : x.E := x.deck.totalObj (series a)

variable {a b : x.Bundle}

theorem Short.wind (h : x.Short a) : (x.wind a).1 = a :=
  congrArg Subtype.val (x.wind_pos h)

open Classical in
def report (a : x.Bundle) : Spot a ((Db.up x.E).obj (table a)) :=
  if h : x.Short a then
    ⟨⟨a, h⟩, (Db.up x.E).map (x.deck.totalIso _ ((short_iff _).mp h)).inv.cat⟩
  else ⟨0, 0⟩

theorem clear_report (h : x.Short a) : (report a).Clear := by
  rw [report, dite_eq_left h]
  refine ⟨rfl, ?_⟩
  let i := x.deck.totalIso _ ((short_iff _).mp h)
  have : IsIso i.inv.cat := ⟨i.hom.cat, i.inv_hom, i.hom_inv⟩
  change IsIso ((Db.up _).map i.inv.cat)
  infer_instance

theorem seen_report (ha : x.Short a) (hb : x.Short b) (g : Thick a b) :
    (report a).Seen (report b) ((Db.up x.E).map (x.deck.totalMap _ _ g).cat) g := by
  let i := x.deck.totalIso _ ((short_iff _).mp ha)
  let j := x.deck.totalIso _ ((short_iff _).mp hb)
  let p := x.cast ⟨a, ha⟩ ⟨b, hb⟩ g
  rw [report, dite_eq_left ha, report, dite_eq_left hb]
  refine ⟨p, (shows_iff ..).mpr rfl, ?_⟩
  change (Db.up _).map p.cat ≫ (Db.up _).map j.inv.cat = (Db.up _).map i.inv.cat ≫ _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  change p ≫ₐ j.inv = i.inv ≫ₐ _
  rw [ULPlan.totalMap, dite_eq_left (And.intro ((short_iff _).mp ha) ((short_iff _).mp hb))]
  rw [← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]
  rfl

namespace Spot

variable {A B : x.C.Obj}

/-- Change readings at source and target through annual gauge edges. -/
theorem Seen.rephase {t : Spot a A} {s : Spot b B} {a' b' : x.Bundle}
    {t' : Spot a' A} {s' : Spot b' B} {f g} (h : t.Seen s f g)
    (ht : t'.Clear) (hs' : s'.Clear)
    {p q} (l : t'.Seen t (𝟙 A) p) (r : s'.Seen s (𝟙 B) q)
    {g' : Thick a' b'}
    (e : ∀ᶠ i in U.f, g' i ≫ₐ q i = p i ≫ₐ g i) :
    t'.Seen s' f g' := by
  obtain ⟨f₀, seen⟩ := lift ht hs' g'
  have k := (seen.seq r).eq (l.seq h) e ht
  rw [Category.id_comp, Category.comp_id] at k
  exact k ▸ seen

/-- Move a reading through arrows in the room. -/
theorem Seen.across {t : Spot a A} {s : Spot b B} {A' B' : x.C.Obj}
    {f g} (h : t.Seen s f g) (l : A ⟶ A') (r : B ⟶ B')
    (f' : A' ⟶ B') (e : l ≫ f' = f ≫ r) :
    (t.across l).Seen (s.across r) f' g := by
  obtain ⟨p, hp, k⟩ := h
  refine ⟨p, hp, ?_⟩
  change dye p ≫ s.mark ≫ r = (t.mark ≫ l) ≫ f'
  rw [Category.assoc, e, ← Category.assoc, k, Category.assoc]

end Spot
end Brine

namespace Aperture

variable {σ : Type} {d : σ → ℕ}
    (a : Aperture z F d) (b : Dock z F L) (m : S.Move)
    (u : z.Cell F L) (t : Line ℚ d)

abbrev raw : x.Bundle := z.M.value (a.box u.y u.X t)

abbrev key (i : I) : IsoA ((x.B i).F (a.rawRow u t i)) ((x.B i).F (a.raw u t i)) :=
  Rollout.key z.M i (a.stamp i) (a.reel.packet t i) (z.atom F L u i)

variable {t}

abbrev feed {u v : z.Cell F L} (f : z.Arrow F L u v) (t : Line ℚ d) :
    Thick (a.raw u t) (a.raw v t) :=
  fun i => Rollout.edge z.M i (a.stamp i) (out m f i) (a.reel.packet t i)

abbrev pulse {t'} (k : t ⟶ t') :
    Thick (a.raw u t) (a.raw u t') :=
  fun i => Rollout.ray z.M i (a.stamp i) (z.atom F L u i) ((a.reel.map k).val i ())

abbrev rowPulse {t'} (k : t ⟶ t') :
    Thick (a.rawRow u t) (a.rawRow u t') :=
  fun i => (x.B i).A.wl (u.X.1 i) (a.rawTick u.y k i)

theorem pulse_shows (p : a.Passive) {t'} (k : t ⟶ t')
    (h : a.Fits u.y t) (h' : a.Fits u.y t') :
    Shows (x.Ws.F.map (u.X ◁ₐ a.tick u.y k)) (a.rowPulse u k) := by
  rw [← x.Ws.A.wl_passive]
  exact (a.shows_tick u.y p k h h').wl rfl

theorem key_tick [Rollout.Tools] (p : a.Passive) {t'} (k : t ⟶ t') :
    ∀ᶠ i in U.f, (a.key u t i).hom ≫ₐ a.pulse u k i =
      a.rowPulse u k i ≫ₐ (a.key u t' i).hom := by
  refine (p k).mono fun i hi => ?_
  exact Rollout.ray_gain z.M i (a.stamp i) (a.reel.packet t i)
    (f := (a.reel.map k).val i ()) (by
      intro j l
      obtain ⟨_, e⟩ := hi j l
      rw [←e]
      exact Stored.supports_passive ..)
    (deg (u.y.w i)) (u.X.1 i)

theorem key_feed {u v : z.Cell F L} (f : z.Arrow F L u v) (t) (i) :
    a.annual m f t i ≫ₐ (a.key v t i).hom =
      (a.key u t i).hom ≫ₐ a.feed m f t i :=
  Rollout.stroke_gain z.M i (a.stamp i) (a.reel.packet t i) (out m f i)

theorem feed_one {u v : z.Cell F L} (f : z.Arrow F L u v) (t) (i) :
    a.feed 1 f t i =
      Rollout.edge z.M i (a.stamp i) (f.atYear i) (a.reel.packet t i) := by
  have k : out 1 f i = f.atYear i :=
    Car.ext (free_one (x.B i).s _)
  unfold feed
  rw [k]

variable [Db.Law] [Fintype σ] (t)

@[instance_reducible] def faceSpot :
    Spot (a.rawRow u t) ((a.snapshot b m t).obj (b.cell u.y u.X)) where
  wire := a.row u t
  mark := a.ink b m u.y u.X t

/-- Pupil for a raw packet reading. -/
@[instance_reducible] def pupil :
    Spot (a.raw u t) ((a.snapshot b m t).obj (b.cell u.y u.X)) :=
  (a.faceSpot b m u t).under (fun i => (a.key u t i).inv)

namespace Inked
variable {a b m} (h : a.Inked b m)
include h

theorem face_clear (e : a.Sees u.y t) : (a.faceSpot b m u t).Clear :=
  ⟨a.fits_row (fits_live h.opens e), h.iso u.y u.X t e⟩

theorem pupil_clear (e : a.Sees u.y t) : (a.pupil b m u t).Clear :=
  (h.face_clear u t e).under (.of_forall fun _ => IsoA.inv_isIso _)
    ((h.opens.short u.X e).wind)

theorem pupil_under (e : a.Sees u.y t) :
    (a.pupil b m u t).Seen (a.faceSpot b m u t) (𝟙 _) (fun i => (a.key u t i).inv) :=
  Spot.seen_under (h.face_clear u t e) _ (h.pupil_clear u t e).ok

theorem pupil_gain (e : a.Sees u.y t) :
    (a.faceSpot b m u t).Seen (a.pupil b m u t) (𝟙 _) (fun i => (a.key u t i).hom) :=
  (h.pupil_under u t e).back (h.pupil_clear u t e) (h.face_clear u t e)
    _ (Category.id_comp _) _ (.of_forall fun _ => IsoA.inv_hom _)

theorem face_edge {u v} (f : z.Edge F L u v) (e : a.Sees u.y t) (k : a.Sees v.y t) :
    (a.faceSpot b m u t).Seen (a.faceSpot b m v t)
      ((a.snapshot b m t).map (b.batch.map f)) (a.annual m (Bow.read f) t) :=
  ⟨_, a.view m _ (fits_live h.opens e) (fits_live h.opens k), h.edge f t e k⟩

theorem pupil_edge {u v} (f : z.Edge F L u v) (e : a.Sees u.y t) (k : a.Sees v.y t) :
    (a.pupil b m u t).Seen (a.pupil b m v t)
      ((a.snapshot b m t).map (b.batch.map f)) (a.feed m (Bow.read f) t) := by
  have p := (h.pupil_under _ _ e).seq ((h.face_edge t f e k).seq (h.pupil_gain _ _ k))
  rw [Category.id_comp, Category.comp_id] at p
  exact p.congr (.of_forall fun i => by rw [key_feed, ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq])

theorem pupil_send {y y' V V'} (f : z.Arrow F L ⟨y, V⟩ ⟨y', V'⟩)
    (e : a.Sees y t) (k : a.Sees y' t) :
    (a.pupil b m ⟨y, V⟩ t).Seen (a.pupil b m ⟨y', V'⟩ t)
      ((a.snapshot b m t).map (b.send f)) (a.feed m f t) :=
  h.pupil_edge t (z.write F L f) e k

variable {t}

theorem face_tick {t'} (k : t ⟶ t') (e : a.Sees u.y t) (e' : a.Sees u.y t') :
    (a.faceSpot b m u t).Seen (a.faceSpot b m u t')
      ((Probe.lines ((a.lamp b m).ob (b.cell u.y u.X))).map k) (a.rowPulse u k) :=
  ⟨_, a.pulse_shows u h.opens.passive k (fits_live h.opens e) (fits_live h.opens e'),
    h.tick u.y u.X k e e'⟩

theorem pupil_tick [Rollout.Tools] {t'} (k : t ⟶ t') (e : a.Sees u.y t) (e' : a.Sees u.y t') :
    (a.pupil b m u t).Seen (a.pupil b m u t')
      ((Probe.lines ((a.lamp b m).ob (b.cell u.y u.X))).map k) (a.pulse u k) := by
  have p := (h.pupil_under _ _ e).seq ((h.face_tick u k e e').seq (h.pupil_gain _ _ e'))
  rw [Category.id_comp, Category.comp_id] at p
  refine p.congr ((a.key_tick u h.opens.passive k).mono ?_)
  intro i hi
  rw [←hi, ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]

end Inked
end Aperture
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
