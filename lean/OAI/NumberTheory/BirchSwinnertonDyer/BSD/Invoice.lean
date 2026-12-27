module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Coupon.Coupon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Recorder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.StudioPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.StudioFilm

/-!
# Proof of the quote by cabin Euler length
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P2.Film
open SharedCat

variable {I T U C D : Type*} [Finite I] [LinearOrder I]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [Category* C] [Abelian C] [Category* D] [Abelian D]
  {τ : TMap T U} {F : C ⥤ D} [PreservesFiniteColimits F] [PreservesFiniteLimits F]
  {X : Sh I U C} {Y : Sh I T D} (P : Film τ F X Y)

include P
lemma conc (ps : List (Cut T)) (d : T)
    (h : Concentrated (QSlot X (ps.map τ.cut)) (τ d)) :
    Concentrated (QSlot Y ps) d := by
  change Concentrated (τ.functor ⋙ QSlot X (ps.map τ.cut)) d at h
  exact (Concentrated.push F h).of_iso (P.slotIso ps)

end BSD.P2.Film

namespace BSD.P3.Raw.Cabin

open scoped ENNReal
open P2 P4 SharedCat

variable {C : Context} {b : Cabin C}

lemma Caption.conc {x : Folio b.T} {D : Dress C} (c : b.Caption x D)
    (M : ModuleCat.{0} ℤ) :
    Concentrated (QSlot (b.studio M) x.ps) x.d :=
  (b.film M).conc _ _ (c.sees.sound (inferInstanceAs (Subsingleton Unit))).conc

variable {D : Sheet C} {a : Spokes} (M : FAb)

lemma Covers.conc (h : b.Covers D a) {o} (ho : (D.wide a M).High o) :
    Concentrated (b.Y M a) (b.top D a o) :=
  (h.shot.captionE ((D.high_iff _ _ _).mp ho)).conc _

lemma Covers.conc_slice (h : b.Covers D a) (v k l) :
    Concentrated (b.Marked M a v (l-k)) (b.slice D a v k l).d :=
  (h.shot.captionB ..).conc _

abbrev rate (b : Cabin C) (M : FAb) :=
  Real.log (Nat.card M.obj) / C.R.b ^ Fintype.card b.I

lemma priced (b : Cabin C) (M : FAb) : Priced (b.X M) (LocalLen.gauge _) (b.rate M) :=
  C.R.studio_priced ..

lemma Room.charge (h : b.Room D) :
    D.charge M.obj = b.rate M * ∏ i, D.width (b.k i) := by
  have e : D.charge M.obj = (elen (D.W.obj M.obj)).toReal := (D.flen_W _).symm
  rw [e,← elen_iso (h.imageW M)]
  exact (b.priced M).len_rectangle _ (fun i => (D.width_pos (b.k i)).le)

theorem Covers.quote (h : b.Covers D a) (o) (ho : (D.wide a M).High o) :
    elen ((D.wide a M).E o) ≠ ∞ ∧
    (elen ((D.wide a M).E o)).toReal * D.area a =
      D.charge M.obj * D.census a (Wide.deg o) := by
  have p := b.priced M
  have r : QSlot.Regular (b.X M) (b.spokes a) := h.fits.regular _
  rw [← elen_iso (h.imageE M ho),h.room.charge,
    ← Coupon.euler D o h.fits p.agrees]
  exact ⟨p.ok_slot r _,congrArg (· * _) (p.len_slot_of_concentrated r (h.conc M ho))⟩

theorem costed (D : Sheet C) : D.Costed :=
  fun _ M h =>
    let ⟨_,hb⟩ := (eventually_covers D h).exists
    hb.quote M

end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
