module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Faithful

/-!
# Fixed bead, raw integral and sensor versions

For comparisons by reduction to prime powers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 Log SharedCat Scroll

abbrev Small (τ : ℕ) : Prop := τ = 1 ∨ τ = 2

variable {C : Context} (B : Bead C)
variable {P Q : Width} {w : Wrd Unit}

/-- A gauge of the width sheet, evaluated here. -/
abbrev page (A : Book C B.toSpec w) (P) := (A.vp P).raw B.x

/-- Width threshold for a word. -/
abbrev top (w : Wrd Unit) : Width := eaves C B.toSpec w

/-- At band, width P. -/
abbrev bandObj (w P τ) := (bandVP C B.toSpec w P τ).raw B.x

/-- Increase to band at width P. -/
abbrev rise (w) (hp : nominal C ≤ P) (τ) : B.word w τ ⟶ B.bandObj w P τ :=
  (elevate C B.toSpec w hp τ).raw B.x

instance rise_iso (w) (hp : nominal C ≤ P) (τ) : IsIso (B.rise w hp τ).rational :=
  letI := elevate_iso C B.toSpec w hp τ
  (VP.eval B.x).map_isIso ((hubQ C).map (elevate C B.toSpec w hp τ))

abbrev bandMap (w) (le : P ≤ Q) (τ) : B.bandObj w P τ ⟶ B.bandObj w Q τ :=
  (bandGo C B.toSpec w τ le).raw B.x

theorem rise_map (w) (hp : nominal C ≤ P) (le : P ≤ Q) (τ) :
    B.rise w hp τ ≫ B.bandMap w le τ = B.rise w (hp.trans le) τ :=
  congrArg (fun f => f.raw B.x) (elevate_bandGo C B.toSpec w hp le τ)

theorem reaches (hp : B.top w ≤ P) : nominal C ≤ P :=
  (eaves_nominal _ _ _).trans hp

section Book

variable (A : Book C B.toSpec w)

/-- Width restriction. Works above top. -/
abbrev take (hp : B.top w ≤ P) (τ) : B.page A P ⟶ B.bandObj w P τ :=
  (A.take hp τ).raw B.x

theorem take_epi (hp : B.top w ≤ P) {τ} (ht : Small τ) : IsSplitEpi (B.take A hp τ) := by
  have := A.split_take hp ht
  exact (inferInstance : IsSplitEpi ((VP.eval B.x).map (A.take hp τ)))

/-- Nominal rational restriction, above top. -/
abbrev file (P : Width) (τ) : (B.page A P).rational ⟶ (B.word w τ).rational :=
  (A.restrict P τ).raw B.x

theorem file_rise (hp : B.top w ≤ P) (τ) :
    B.file A P τ ≫ (B.rise w (B.reaches hp) τ).rational =
      (B.take A hp τ).rational :=
  congrArg (fun f => f.raw B.x) (A.restrict_elevate hp τ)

/-- Integral lift. -/
abbrev place (P : Width) (τ) : B.word w τ ⟶ B.page A P :=
  (A.split P τ).raw B.x

theorem place_file (hp : B.top w ≤ P) {τ} (ht : Small τ) :
    (B.place A P τ).rational ≫ B.file A P τ = 𝟙 _ :=
  congrArg (fun f => f.raw B.x) (A.split_restrict hp ht)

theorem file_epi (hp : B.top w ≤ P) {τ} (ht : Small τ) : IsSplitEpi (B.file A P τ) :=
  IsSplitEpi.mk' ⟨_, B.place_file A hp ht⟩

end Book

abbrev moreWire (le : P ≤ Q) : B.wireSec P ⟶ B.wireSec Q :=
  (B.wire.go (Pole.uniform_le.mpr le)).raw

theorem moreWire_restrict (hp : B.roofS ≤ P) (le : P ≤ Q) (τ) :
    (B.moreWire le).rational ≫ B.restrictS Q τ = B.restrictS P τ := by
  have h := B.bookS.go_restrict hp le τ
  unfold bookS at h
  rewrite [wireBook_go] at h
  exact congrArg (fun f => f.raw B.x) h

theorem restrictS_epi (hp : B.roofS ≤ P) {τ} (ht : Small τ) :
    IsSplitEpi (B.restrictS P τ) :=
  B.file_epi B.bookS hp ht

/-- Marker for a sensor reducing at this bead. -/
structure Day (B : Bead C) where
  p : Nat.Primes
  n : ℕ

namespace Day
variable {B} (d : B.Day)

abbrev k : (master C).W.Probe := ⟨B.x, d.p, d.n⟩

abbrev watch := d.k.sense
abbrev chip := d.k.Chip
abbrev red : Raw C.R.A ⥤ d.chip := d.k.raw

theorem red_joint (p : Nat.Primes) {X Y : Raw C.R.A} {f g : X ⟶ Y}
    (h : ∀ n, (Day.mk (B := B) p n).red.map f = (Day.mk (B := B) p n).red.map g) :
    f = g := by
  apply Proj.Hom.ext_matrix
  funext i j
  exact C.R.reduce_jointly p (fun n => congrArg (fun a => a.matrix i j) (h n))

open WX.Box

abbrev house (w : Wrd Unit) := d.watch.X w
abbrev cuts (τ) := d.k.cuts (master C).W.dial [hubCut C B.toSpec τ]
abbrev hall (w : Wrd Unit) (τ) := QSlot (d.house w) (d.cuts τ)

abbrev date (P) := tw d.k ((master C).twist P)
abbrev zero := tw d.k (master C).datum

lemma zero_date (hp : nominal C ≤ P) : d.zero ≤ d.date P :=
  (tw d.k).monotone ((master C).datum_le hp)

abbrev pageView (A : Book C B.toSpec w) (hp : B.top w ≤ P) :
    Viewer d.k.forget ((Γ (d.house w)).obj (d.date P)) (d.red.obj (B.page A P)) :=
  (lamp d.k ((master C).sheetSolid w) (A.rep hp) : _)

abbrev bandView (w : Wrd Unit) (P) (τ) :
    Viewer d.k.forget ((Γ (d.hall w τ)).obj (d.date P)) (d.red.obj (B.bandObj w P τ)) :=
  (lamp d.k (tray_solid ..) (bandRep C B.toSpec w P τ) : _)

abbrev beadView (w : Wrd Unit) (τ) :
    Viewer d.k.forget ((Γ (d.hall w τ)).obj d.zero) (d.red.obj (B.word w τ)) :=
  (lamp d.k (tray_solid ..) (boxRep C B.toSpec w τ) : _)

abbrev takeArrow (w P τ) :=
  (Γmap (QSlot.π (d.house w) (d.cuts τ))).app (d.date P)

abbrev riseArrow (w) (hp : nominal C ≤ P) (τ) :=
  (Γ (d.hall w τ)).go (d.zero_date hp)

lemma peer_take (A : Book C B.toSpec w) (hp : B.top w ≤ P) (τ) :
    (d.pageView A hp).peer (d.bandView w P τ) (d.takeArrow w P τ) =
      d.red.map (B.take A hp τ) :=
  peer_lamp d.k ((master C).sheetSolid w) (tray_solid ..)
    (A.rep hp) (bandRep C B.toSpec w P τ) (A.rel_take hp τ)
    (tracks_π d.k (tray C B.toSpec w τ) (tray_solid ..) ((master C).sheetSolid w) _)

lemma peer_rise (w : Wrd Unit) (hp : nominal C ≤ P) (τ) :
    (d.beadView w τ).peer (d.bandView w P τ) (d.riseArrow w hp τ) =
      d.red.map (B.rise w hp τ) :=
  peer_lamp d.k (tray_solid ..) (tray_solid ..) (boxRep C B.toSpec w τ)
    (bandRep C B.toSpec w P τ) (rel_elevate C B.toSpec w hp τ)
    (tracks_go d.k (tray C B.toSpec w τ) (tray_solid ..) ((master C).datum_le hp))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day
