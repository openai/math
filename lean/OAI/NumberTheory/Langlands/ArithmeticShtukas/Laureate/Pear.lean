module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Tavern
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Torchlight

/-!
# Pouring the cider
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open Probe DG.Brand

private theorem am {A B : Type} [Category* A] [Category* B]
    {F G : A ⥤ B} (h : F = G) {a b} (f : a ⟶ b) : HEq (F.map f) (G.map f) := by
  cases h; rfl

lemma tickPost {σ : Type} {d : σ → ℕ} {A B : DGCat.{0}}
    (f : Enh A B) (X : (cat ℚ d A).Obj)
    {t u : Line ℚ d} (k : t ⟶ u) :
    (lines (f.comp X)).map k = f.h.map ((lines X).map k) :=
  eq_of_heq (am (lines_comp f X) k)


set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)

open SSP DG.Brand Vat
open scoped Ac

variable {X Y Z : x.Spool} {X' Y' Z' : y.Spool}

variable {b : U.Branch V} {H : Galley.Flight z w b g}
variable {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D} (W : Wake H A B η)

open Probe Filter
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable {a : Aperture z F d} {a' : Aperture w F d}
variable (R : Antenna H a a') (m : S.Move)


variable {m} (l : a.Inked A m)
include l

omit l [Db.Law] in
lemma rainbow_passive (f : Mor X Y) :
    (rainbow p).F.map f = p.add.map (x.Ws.F.map f) :=
  (p.add.passive (x.t.map f)).symm

lemma flame (v) (X) :
    Candle (rainbow p) (a.page v) (a.tick v) (a.Sees v)
      X ((turret p d).j.ob ((a.lamp A m).ob (A.cell v X)))
      (well p a A m v X) where
  high := l.opens.high v
  fits := well_fits l X
  tick {t u} k s h := by
    have Z := tickPost (plain p) ((a.lamp A m).ob (A.cell v X)) k
    rw [rainbow_passive]
    erw [Z]
    have := l.iso v X t s
    have := l.iso v X u h
    refine Across.trans ((addMark p).across _) (Across.push ?_ _)
    erw [trail_eq, trail_eq, across]
    exact l.tick v X k s h


/-- Even live readings. -/
def Sparkles (u : Cider p a A m) : Prop :=
  ∀ v ⦃X Y⦄ (f : (rainbow p).arr X Y) (t), a.Sees v t →
    Across (well p a A m v X t) (well p a A m v Y t)
      (printWire (rainbow p) ((rainbow p).A.wr f (a.page v t)))
      (atV (u.act v f) (corner d t.level))

variable {p} {u : Cider p a A m}

lemma fragrant (h : Sparkles p u) : Fragrant u :=
  fun v _ _ f => (l.opens.high v).mono (h v f)

theorem serve_cider [PrismLaw] (c : Currency p) :
    ∃ u : Cider p a A m, Sparkles p u := by
  choose s e using fun v X Y f =>
    (flame p l v X).lift (flame p l v Y) (clear _ c.color) f
  exact ⟨⟨fun v {_ _} => s v _ _⟩,fun v X Y => e v X Y⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
