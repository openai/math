module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PinCrown
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Roll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers.TurnAccessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers.ColAccessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Flare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Vent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Anchor.Shelter

/-!
# A leg slot in a cabin

For the base sheet on a coast. Present the leg-filtered slots of a
step packet by actual chamber slots in the cabin. Sensor evaluation
gives albums at the addresses required for slot calculations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite

namespace BSD.P3.Raw.Cabin.Seats

open P4 Pin P2 Sound WX Rect Backdrop

variable {C : Context} {b : Cabin C} {a : C.Coast}
variable (e : b.Seats a) (Y : Primary) (I : Slab) (c : ℝ) (p : Nat.Primes)

lemma layout :
    e.covers.pose.Lays (fun _ => ((nominal C).ribbon a.val).tag 1) :=
  e.covers.lays 1

abbrev legCuts :=
  have : Subsingleton b.W.α := inferInstanceAs (Subsingleton Unit)
  e.layout.pants Y.height I

lemma legAnchor :
    b.W.Anchor () (nominal C) Y.height (.step a.val I)
      (e.legCuts Y I) (b.dock a.val.uniform) :=
  have : Subsingleton b.W.α := inferInstanceAs (Subsingleton Unit)
  e.layout.legging () Y.height I

abbrev legTw (t) :=
  e.layout.twist + b.W.pole (b.dock a.val.uniform) (b.cap0 t)

lemma legDeck (t) :
    b.W.Deck () (nominal C) (.step a.val I) t (e.legTw t) :=
  e.layout.legging_deck () I (b.cap0 t)

lemma legClasp (t) :
    b.Clasp (.base C) a.val.uniform p (e.legCuts Y I) (e.legTw t)
      (Y.height • Leg.strip I.bottom_hi) t := by
  rewrite [legCuts, Pose.Lays.pants, legBand_eq]
  exact e.covers.clasp_band p t 1 _ _ _

lemma legFilm (t) :
    (b.locket a.val.uniform (Y.pitch c) (e.legCuts Y I) (e.legTw t)).Film ()
      ((nominal C).legging Y a.val I c t) where
  sees := Dress.Valid.sees _
    ((nominal C).cuff_valid Y (e.legAnchor Y I).here c t)
    (e.legAnchor Y I).covers
    ((e.legAnchor Y I).addr_plus (e.legDeck I t) Y c)
  solid := (e.legAnchor Y I).orderly (b.W.voice_ok Y _ c (e.legAnchor Y I).light)

lemma legFilmZero :
    (b.locket a.val.uniform 1 (e.legCuts Y I) (e.legTw 0)).Film ()
      ((nominal C).legging_zero Y.height a.val I) where
  sees := Dress.Valid.sees _
    ((nominal C).pocket_valid Y.height (e.legAnchor Y I).here _)
    (e.legAnchor Y I).covers
    ((e.legAnchor Y I).addr_one (e.legDeck I 0))
  solid := (e.legAnchor Y I).orderly b.W.one_ok

abbrev legAlbum (t) :=
  (e.legClasp Y I p t).cuff (e.legFilm Y I c t)

lemma clad (t) :
    Album.Clad _ (e.legAlbum Y I c p t) :=
  (e.legClasp Y I p t).clad (e.legFilm Y I c t)

lemma recites_legInc {t u} (l : t ≤ u) (n : ℕ) :
    ((e.legAlbum Y I c p t).tape n).Recites ((e.legAlbum Y I c p u).tape n)
      ((channel C p n).map ((nominal C).legInc Y a.val I c t u)) :=
  (e.clad Y I c p t).recites_res (e.clad Y I c p u)
    (e.legAnchor Y I).one ((nominal C).legging_refines Y a.val I c l) n

abbrev legLit (a : C.Coast) :=
  (Sheet.base C).lampDress.res ((nominal C).legging_zero Y.height a.val I)

lemma recites_legLit (n) :
    (e.covers.room.tapeW p n).Recites
      (((e.legClasp Y I p 0).cuff (e.legFilmZero Y I)).tape n)
      ((channel C p n).map (legLit Y I a)) :=
  (e.covers.room.cladW p).recites_res ((e.legClasp Y I p 0).clad (e.legFilmZero Y I))
    (e.legAnchor Y I).one (nominal_refines_legging_zero C Y.height a.val I) n

open Local

lemma slab_inside {q} (lo : 0 ≤ I.lo) (hi : I.hi ≤ grid p q) :
    Vapor.Inside p I.bottom I.hi q := by
  rintro t ⟨k,l⟩
  exact ⟨lo.trans ((min_le_iff.mp k).resolve_right (not_le.mpr l)),l.trans_le hi⟩

lemma chamber :
    b.W.Chamber (e.legCuts Y I) (b.dock a.val.uniform) I.bottom I.hi Y.height :=
  ⟨(e.legAnchor Y I).holster,I.bottom_hi,(e.legAnchor Y I).band_restr⟩

end BSD.P3.Raw.Cabin.Seats

end OAI.NumberTheory.BirchSwinnertonDyer
