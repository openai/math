module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Pages
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Iris

/-!
# Unary wide sections at fixed widths — API

See `Pages`. Use `P : Width`, a **total** uniform profile,
above the indicated thresholds. Bead multiplicity one or two.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory

variable {C : Context} (B : Bead C)

@[expose] public noncomputable section

abbrev bookS := wireBook C B.toSpec
abbrev book (V : Primary) := primaryBook C B.toSpec V

def pages : Pages B where
  roofS := eaves C B.toSpec 1
  roof V := eaves C B.toSpec (plus V B.lo)
  sec V P := ((B.book V).vp P).raw B.x
  expand V i P h j := Scroll.flash V B.lo i (B.book V) B.x P h j
  restrictS P τ := (B.bookS.restrict P τ).raw B.x
  splitS P τ := (B.bookS.split P τ).raw B.x
  restrict V P τ := ((B.book V).restrict P τ).raw B.x
  split_restrict hp _ ht :=
    congrArg (fun u => u.raw B.x) (B.bookS.split_restrict hp ht)

abbrev roofS : Width := B.pages.roofS
abbrev roof (V : Primary) : Width := B.pages.roof V
abbrev sec (V : Primary) (P : Width) := B.pages.sec V P

/-- Primary expansion. Use when `P infinity = h`. -/
abbrev expand (V : Primary) (i : V.obj.ι) (P : Width) (h : ℝ) (j : ℕ) :
    B.sec V P ⟶ B.paneObj h j :=
  B.pages.expand V i P h j

abbrev restrictS (P : Width) (τ : ℕ := 1) :
    (B.wireSec P).rational ⟶ (B.S τ).rational :=
  B.pages.restrictS P τ

abbrev splitS (P : Width) (τ : ℕ := 1) : B.S τ ⟶ B.wireSec P :=
  B.pages.splitS P τ

abbrev restrict (V : Primary) (P : Width) (τ : ℕ := 1) :
    (B.sec V P).rational ⟶ (B.L V τ).rational :=
  B.pages.restrict V P τ

lemma split_restrict {P : Width} (hp : B.roofS ≤ P) {τ : ℕ} (ht : τ = 1 ∨ τ = 2) :
    (B.splitS P τ).rational ≫ B.restrictS P τ = 𝟙 _ :=
  B.pages.split_restrict hp ht

lemma nominal_roofS : nominal C ≤ B.roofS := eaves_nominal _ _ _
lemma nominal_roof (V) : nominal C ≤ B.roof V := eaves_nominal _ _ _

namespace Scroll

variable (S : Scroll C) (s : Spec) {P : Width} {h : ℝ}

lemma pageRestrict_scalar (P : Width) (τ) (a : S.α) :
    (S.pageRestrict (wireBook C s) P τ).raw a = (S.bead s a).restrictS P τ := rfl

lemma pageRestrict_primary (V : Primary) (P : Width) (τ) (a : S.α) :
    (S.pageRestrict (primaryBook C s V) P τ).raw a = (S.bead s a).restrict V P τ := rfl

variable {S}

namespace Run

variable (n : S.Run)

lemma rel_readPage (hp : eaves C s 1 ≤ P) (he : P infinity = h) :
    (S.pageRep (wireBook C s) hp).Rel (n.paneRep he)
      ((P2.Γmap (n.paneTray 1).π).app (S.twist P)) (n.read he) := by
  rewrite [show S.pageRep (wireBook C s) hp =
    S.wireRep ((eaves_nominal _ _ _).trans hp) from S.pageRep_wire hp]
  exact n.paneRep_read _ _

abbrev readPrimary (V : Primary) (i : V.obj.ι)
    (hp : eaves C s (plus V s.lo) ≤ P) (he : P infinity = h) :=
  n.sweep V s.lo i (primaryBook C s V) hp he

lemma readPrimary_raw (V : Primary) (i : V.obj.ι)
    (hp : eaves C s (plus V s.lo) ≤ P) (he : P infinity = h) (a : S.α) :
    (n.readPrimary s V i hp he).raw a = (S.bead s a).expand V i P h (n.j a) :=
  n.sweep_raw ..

lemma rel_readPrimary (V : Primary) (i : V.obj.ι)
    (hp : eaves C s (plus V s.lo) ≤ P) (he : P infinity = h) :
    (S.pageRep (primaryBook C s V) hp).Rel (n.paneRep he)
      ((P2.Γmap (n.iris V s.lo i)).app (S.twist P)) (n.readPrimary s V i hp he) :=
  n.rel_sweep ..

end Run
end Scroll
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
