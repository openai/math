module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRYRibbon
public import OAI.NumberTheory.Langlands.Evening
public import OAI.NumberTheory.Langlands.LatticeModifications.Throne
public import OAI.NumberTheory.Langlands.LatticeModifications.Moon
import OAI.NumberTheory.Langlands.LatticeModifications.Privilege

/-!
# Sashes: salary desks for Arc campaigns
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

open Wall Supply ArcRY

variable {F : Type} [Field F] [NumberField F]
    (g : Config F) {p : Nat.Primes} (l : g.setup.Scope p)

namespace Config

abbrev ArcTerrain := Terrain l (fun _ => g.slot l)

def PaleAt (t : g.ArcTerrain l) (j : ℕ) : Prop :=
  ∀ i, ArcRY.Pale (t.venue.tag j i)

abbrev arcForm := (g.arcRise l).shape (g.arcRise l).base

abbrev ArcPaint (c : Face) := (c → ℝ) →ₗ[ℝ] g.setup.clock.Pigment → ℝ

abbrev arcDial (c : Face) (paint : g.ArcPaint c) : Wall.Dial (g.arcForm l) c :=
  ((g.arcRise l).solo (fun _ _ => Coil.beta p)).dial
    ((g.arcRise l).solo_sound _) c paint

end Config

/-- Shallow unary campaign for terrains in original-order shape. -/
structure Sash (floor : ℕ) where
  k : Crown (g.ribbon (l.twilight floor))

namespace Sash

variable {g l} {floor : ℕ} (r : Sash g l floor)

abbrev A (_r : Sash g l floor) : Ordnance (g.arcForm l) :=
  (g.ribbon (l.twilight floor)).A

abbrev P : Province l := r.k.province

abbrev legend (j : ℕ) := r.P.legend (fun _ => g.slot l) j

abbrev book (c : Face) (paint : g.ArcPaint c) :=
  r.A.alcove (g.arcDial l c paint)

abbrev price (c : Face) (paint : g.ArcPaint c) (X : r.A.Rig) :
    r.P.O.Prices ((r.book c paint).q X) where
  pigment := paint
  read := r.k.bill X
  depth := r.A.depth

abbrev table (j : ℕ) (t : g.ArcTerrain l) :=
  r.k.table (fun _ => t.venue.tag j)

abbrev court (j : ℕ) (t : g.ArcTerrain l) := (r.table j t).forecourt

abbrev stage (j : ℕ) (c : Face) (t : g.ArcTerrain l) :
    (r.court j t).Stage c where
  book := r.book c (t.sched.paint c)
  price := r.price c (t.sched.paint c)

abbrev Accepted (a : Census) : Prop := a.accept r.k

variable {a : Census}

theorem exists_accepted (ha : a.Basic) (h : l.moon a.min ≤ floor) :
    ∃ r : Sash g l floor, r.Accepted a := by
  obtain ⟨k,hk⟩ := ha.issue _ (g.ribbon_opens (l.twilight floor)) (Diadem.high h)
  exact ⟨⟨k⟩,hk⟩

variable {j : ℕ} {t : g.ArcTerrain l} {c : Face}

lemma fits (_r : Sash g l floor) (hs : (t.venue.quake j).Standard) (hp : g.PaleAt l t j) :
    (g.ribbon (l.twilight floor)).Fits (fun _ => t.venue.tag j) :=
  g.ribbon_fits _ (l.twilight_sq _) _ hs hp

open Polynomial in
lemma fits_of (_r : Sash g l floor) {z : g.setup.clock.Panel → StringTag p}
    (hs : ∀ i, (l.twilight floor).Taggable (z i)) :
    (g.ribbon (l.twilight floor)).Fits (fun _ => z) := by
  intro _ i
  obtain ⟨u,hu,a⟩ := hs i
  have e : X ∣ u := by simpa using (dvd_iff_isRoot.mpr (show IsRoot u 0 from hu))
  obtain ⟨v,rfl⟩ := e
  refine ⟨l.field.evalAt (l.twilight floor).t v, ?_⟩
  rw [map_mul] at a
  change (z i).α = _
  rw [a]
  simp [FieldOver.evalAt, Precision.power]

variable [Bunker.EstateAPI l.ground] {r}

lemma Accepted.worthy (a' : r.Accepted a)
    (hs : (t.venue.quake j).Standard) (hp : g.PaleAt l t j) :
    (r.table j t).Worthy (a.emblem l) :=
  r.k.worthy a' (r.fits hs hp)

lemma Accepted.openAt (a' : r.Accepted a)
    (hs : (t.venue.quake j).Standard) (hp : g.PaleAt l t j) :
    (a.emblem l).OpenAt (r.legend j) t.venue :=
  (a'.worthy hs hp).sound.magic _ _ rfl

lemma Accepted.active (a' : r.Accepted a)
    (hc : c.slots = {j}) (ht : t.Legal c) (hp : g.PaleAt l t j) :
    (r.stage j c t).Active (a.emblem l) t j :=
  (a'.worthy (ht.standard _ (by simp [hc])) hp).active_plain
    (g.slot_ordinary _) hc ht rfl

lemma Accepted.worthy_of (a' : r.Accepted a)
    (ht : (l.twilight floor).Fits (t.venue.quake j)) :
    (r.table j t).Worthy (a.emblem l) :=
  r.k.worthy a' (r.fits_of ht)

end Sash
end OAI.NumberTheory.Langlands.ArithmeticShtukas
