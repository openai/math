module

public import OAI.NumberTheory.Langlands.AddEnv.API
public import OAI.NumberTheory.Langlands.AR.Basic
public import OAI.NumberTheory.Langlands.SbFactor
public import OAI.NumberTheory.Langlands.AF.AFPair
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.MapWire
import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor

/-!
# Reduction arrows in the additive bundle interpretation

The Ledger *lattice* specification suffices, even for actual
arrows between reductions on a window (graphs!). We make this
explicit here, for any Ledger: the additive isomorphisms of Hom
groups of window objects at a place onto the Hom groups of the
corresponding reductions.

See `Real.hulls`.
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.AddEnv.Ledger
open scoped Ac
variable {I : Type} {n : I → ℝ} {R : AR n} (L : Ledger R) (v : I)
variable {X Y : R.C} {a b c d : ℝ}

/-! ## Actual reduction and step -/

@[expose] public section

abbrev toe (h : a ≤ b) (X : R.C) := L.M.base v (L.row X) h

theorem send (h : a ≤ b) (f : Mor X Y) :
    ((L.M.go v b).map (L.row.map f)).Sends (L.toe v h X) (L.toe v h Y) := by
  rw [Mor.sends_iff_push, toe, toe, Game.base, Game.base, ← Mor.range_seq,
    ← AT.natural, Mor.range_seq]
  exact Mor.push_le_range ..

/-- Reduction at a window. -/
def red (h : a ≤ b) : AF R.C L.W.C where
  obj X := (L.toe v h X).quot
  map f := (L.send v h f).onQuot
  map_aid X := (L.toe v h X).proj_epic.cancel.mp (by simp)
  map_add {X _} _ _ := (L.toe v h X).proj_epic.cancel.mp (by
    simp [Mor.seq_add, Mor.add_seq])
  map_seq {X Y Z} f g := (L.toe v h X).proj_epic.cancel.mp (by
    rw [← Mor.seq_assoc, Mor.Sends.proj_onQuot, Mor.Sends.proj_onQuot]
    simp [Mor.seq_assoc])

/-- Lattice reading into reduction subobjects. -/
def crib (h : a ≤ b) (X : R.C) :
    Sb (R.winAt v a b X) ≃o Sb (L.red v h X) :=
  (L.read v X h).trans (L.toe v h X).quotSub.symm

namespace Real
variable {L} (A : L.Real)
include A

theorem step (h : a ≤ b) (k : c ≤ d) (ac : a ≤ c) (bd : b ≤ d) (X : R.C) :
    ((L.M.step v bd).app (L.row X)).Sends (L.toe v h X) (L.toe v k X) := by
  have e := A.change v X h k ac bd ⊥
  rw [Mor.push_bot, map_bot, map_bot] at e
  exact Mor.sends_iff_push.mpr (sup_eq_left.mp e.symm)

/-- The actual transition arrow. -/
def turn (h : a ≤ b) (k : c ≤ d) (ac : a ≤ c) (bd : b ≤ d) :
    AT (L.red v h) (L.red v k) where
  app X := (A.step v h k ac bd X).onQuot
  natural {X} _ f := by
    apply (L.toe v h X).proj_epic.cancel.mp
    dsimp only [red]
    simp only [← Mor.seq_assoc, Mor.Sends.proj_onQuot]
    simp only [Mor.seq_assoc, Mor.Sends.proj_onQuot]
    rw [← Mor.seq_assoc, AT.natural, Mor.seq_assoc]

end Real

def drift (R : AR n) (v : I) (ac : a ≤ c) (bd : b ≤ d) :
    AT (R.winAt v a b) (R.winAt v c d) where
  app X := (R.win v X).ch a b c d
  natural f := (((R.win v).map f).seg_nat ac bd).symm

local notation "W" => R.winAt v
local notation "D" => L.red v

/-- Identification of reduction arrows via the ledger. -/
structure Hulls (A : L.Real) where
  take {a b : ℝ} (h : a ≤ b) {X Y : R.C} :
    Mor (W a b X) (W a b Y) ≃+ Mor (D h X) (D h Y)
  graph {a b : ℝ} (h : a ≤ b) {X Y : R.C} (f : Mor (W a b X) (W a b Y)) :
    L.crib v h _ ((W a b).graphSb f) = (D h).graphSb (take h f)
  row {a b : ℝ} (h : a ≤ b) {X Y : R.C} (f : Mor X Y) :
    take h ((W a b).map f) = (D h).map f
  seq {a b : ℝ} (h : a ≤ b) {X Y Z : R.C}
    (f : Mor (W a b X) (W a b Y)) (g : Mor (W a b Y) (W a b Z)) :
    take h (f ≫ₐ g) = take h f ≫ₐ take h g
  push {a b : ℝ} (h : a ≤ b) {X Y : R.C} (f : Mor (W a b X) (W a b Y)) (U) :
    L.crib v h Y (f.push U) = (take h f).push (L.crib v h X U)
  pull {a b : ℝ} (h : a ≤ b) {X Y : R.C} (f : Mor (W a b X) (W a b Y)) (U) :
    L.crib v h X (f.pull U) = (take h f).pull (L.crib v h Y U)
  monic {a b : ℝ} (h : a ≤ b) {X Y : R.C} (f : Mor (W a b X) (W a b Y)) :
    (take h f).Monic ↔ f.Monic
  epic {a b : ℝ} (h : a ≤ b) {X Y : R.C} (f : Mor (W a b X) (W a b Y)) :
    (take h f).Epic ↔ f.Epic
  square {a b c d : ℝ} (h : a ≤ b) (k : c ≤ d) (ac : a ≤ c) (bd : b ≤ d) {X Y : R.C}
    (f : Mor (W a b X) (W a b Y)) (g : Mor (W c d X) (W c d Y)) :
    (A.turn v h k ac bd).app X ≫ₐ take k g = take h f ≫ₐ (A.turn v h k ac bd).app Y ↔
      (drift R v ac bd).app X ≫ₐ g = f ≫ₐ (drift R v ac bd).app Y

end

namespace Real
variable {L} (A : L.Real)
local notation "W" => R.winAt v
local notation "D" => L.red v

private lemma fold {C : Ac} [Abel C] {X Y : C} {U : Sb X} {V : Sb Y}
    {f : Mor X Y} (s : f.Sends U V) {x : Sb X} {y : Sb Y} (e : y = V ⊔ f.push x) :
    V.proj.push y = s.onQuot.push (U.proj.push x) := by
  rw [e, ← Mor.seq_push, s.proj_onQuot, Mor.seq_push, sup_comm,
    show f.push x ⊔ V = V.proj.pull (V.proj.push (f.push x)) by simp [Mor.pull_push],
    V.proj_epic.push_pull]

include A

private lemma foldMap (h : a ≤ b) (f : Mor X Y) (Z) :
    L.crib v h Y (((W a b).map f).push Z) =
      ((D h).map f).push (L.crib v h X Z) :=
  fold (L.send v h f) (A.push v f h Z)

public theorem foldTurn (h : a ≤ b) (k : c ≤ d) (ac : a ≤ c) (bd : b ≤ d) (X : R.C) (Z) :
    L.crib v k X (((drift R v ac bd).app X).push Z) =
      ((A.turn v h k ac bd).app X).push (L.crib v h X Z) :=
  fold (A.step v h k ac bd X) (A.change v X h k ac bd Z)

private def chits (h : a ≤ b) : (W a b).pp.Hom (D h).pp where
  app {X} := L.crib v h X
  app_top {X} := map_top (L.crib v h X)
  app_bot {X} := map_bot (L.crib v h X)
  app_sup {X} := map_sup (L.crib v h X)
  app_inf {X} := map_inf (L.crib v h X)
  app_map f Z := A.foldMap v h f Z
  app_pre {X Y} f Z := by
    change L.crib v h X (((W a b).map f).pull Z) =
      ((D h).map f).pull (L.crib v h Y Z)
    refine eq_of_forall_le_iff fun U => ?_
    obtain ⟨U,rfl⟩ := (L.crib v h X).surjective U
    rw [OrderIso.le_iff_le, ← Mor.push_le_iff, ← Mor.push_le_iff,
      ← A.foldMap, OrderIso.le_iff_le]

private lemma chitsIn (h : a ≤ b) : (A.chits v h).Injective := by
  intro X; exact (L.crib v h X).injective

private lemma chitsOut (h : a ≤ b) : (A.chits v h).Surjective := by
  intro X; exact (L.crib v h X).surjective

private def tally (h : a ≤ b) :
    Mor (W a b X) (W a b Y) ≃+ Mor (D h X) (D h Y) where
  toFun := (A.chits v h).mapWire
  invFun := ((A.chits v h).inv (A.chitsIn ..) (A.chitsOut ..)).mapWire
  left_inv f := by
    apply (W a b).graphSb_inj.mp
    rw [← RawPP.Hom.wireSb_graph, ← RawPP.Hom.wireSb_graph]
    exact (A.chits v h).inv_app _ _ _
  right_inv f := by
    apply (D h).graphSb_inj.mp
    rw [← RawPP.Hom.wireSb_graph, ← RawPP.Hom.wireSb_graph]
    exact (A.chits v h).app_inv _ _ _
  map_add' := (A.chits v h).mapWire_add

private lemma ropeGraph (h : a ≤ b) (f : Mor (W a b X) (W a b Y)) :
    L.crib v h _ ((W a b).graphSb f) = (D h).graphSb (A.tally v h f) :=
  (A.chits v h).wireSb_graph f
private lemma ropePush (h : a ≤ b) (f : Mor (W a b X) (W a b Y)) (U) :
    L.crib v h _ (f.push U) = (A.tally v h f).push (L.crib v h _ U) :=
  (A.chits v h).wireSb_push f U
private lemma ropePull (h : a ≤ b) (f : Mor (W a b X) (W a b Y)) (U) :
    L.crib v h _ (f.pull U) = (A.tally v h f).pull (L.crib v h _ U) :=
  (A.chits v h).wireSb_pull f U

public theorem hulls : Nonempty (L.Hulls v A) :=
  ⟨{
    take h := A.tally v h
    graph h := A.ropeGraph v h
    row h _ _ f := (A.chits v h).mapWire_map f
    seq h _ _ _ f g := (A.chits v h).mapWire_seq f g
    push h := A.ropePush v h
    pull h := A.ropePull v h
    monic h X Y f := by
      rw [Mor.monic_iff_ker, Mor.monic_iff_ker, ← Mor.pull_bot, ← Mor.pull_bot,
        ← map_bot (L.crib v h Y), ← A.ropePull, ← map_bot (L.crib v h X),
        (L.crib v h X).injective.eq_iff]
    epic h X Y f := by
      rw [Mor.epic_iff_range, Mor.epic_iff_range, ← Mor.push_top, ← Mor.push_top,
        ← map_top (L.crib v h X), ← A.ropePush, ← map_top (L.crib v h Y),
        (L.crib v h Y).injective.eq_iff]
    square h k ac bd _ _ f g := by
      rw [← AT.graphSb_inc, ← AT.graphSb_inc, ← A.ropeGraph, ← A.ropeGraph,
        ← A.foldTurn, OrderIso.le_iff_le]
  }⟩

end Real
end OAI.NumberTheory.Langlands.AddEnv.Ledger
