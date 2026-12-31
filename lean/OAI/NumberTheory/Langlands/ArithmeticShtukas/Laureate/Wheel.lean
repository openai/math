module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Coach
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Round
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Cure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Chart.Lines
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Palette

/-!
# Wheel calibration
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
lemma both_refl {A B : DGCat.{0}} {F G : Enh A B} (β : F ⟶ G) (x) :
    both β (𝟙 x) = atV β x := by
  unfold both
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable [Probe.PricingAPI]
variable {p} {b : U.Branch V} {H : Flight z w b g}
variable {ap : Aperture z F d} {ap' : Aperture w F d}
  {R : Antenna H ap ap'} {m : S.Move}

variable {T : Type}
variable {W : Wake H r.a r.o r.η}
  {t : T → z.Y F L}
  {a : Chart p F d} {u : Cider p ap r.a m}

variable {Q : Pot (castle r W R t a u)}

open Press DG.Brand
open scoped Ac

variable {X Y Z Z' : x.Spool}
variable {e : Stock.Tandem (warehouse p)} {k : Ties p L d z F} {c : Q.Cycle}

local notation "Rho" => rainbow p
local notation "Lft" => light Rho e d

variable {q : King Q} {s : Playbill (c e)} {b₀ : Fringe Q} (h : Coach q k s b₀)

abbrev wheel (k : Ties p L d z F) (s : Playbill (c e)) (b₀ : Fringe Q) (Z : x.Spool) :
    Round (vivid p t).graph Q.c.C (turret p d).C :=
  ⟨s.act Z,Lft Z,Cell.lay Z,b₀ Z,fun i => k Z (t i.y) i.X⟩

abbrev streak (Q : Pot (castle r W R t a u)) (U) :=
  vertex U Q.γ.blue⁻¹

abbrev flood (Q : Pot (castle r W R t a u)) (v X) :=
  streak Q (r.a.cell v X)

abbrev wash (Q : Pot (castle r W R t a u)) (i : Cell x.Spool T) :=
  flood Q (t i.y) i.X

lemma King.path (q : King Q) :
    Path (Q.t.rep.post Q.γ.c.h) (dew t u).rep (wash Q) :=
  q.fuel.small.path

abbrev Layer (Q : Pot (castle r W R t a u)) :=
  x.Spool → Brand (Enh Q.c.C (turret p d).C)

def Rolls (k : Ties p L d z F) (s : Playbill (c e)) (b₀ : Fringe Q) (l : Layer Q) :=
  ∀ Z, (wheel k s b₀ Z).Passage Q.t.rep Q.γ.c (wash Q) (l Z)

namespace Coach

include h

variable [S.Pulls] [PIT.Rollout.Tools] [PrismLaw]
lemma good (Z) : (wheel k s b₀ Z).Good Q.t.rep (dew t u).rep where
  here := h.hem.fits Z
  there i := by with_unfolding_all exact h.opal.fits Z (t i.y) i.X
  synced g := ⟨_, h.hem.right Z g,
    h.opal.sent_id t (fragrant q.medal.ink q.medal.spark) _ g Z⟩

variable [Probe.ComparisonAPI] [Price.Brody]

omit h [S.Pulls] [PIT.Rollout.Tools] [PrismLaw] [Price.Brody] in
lemma pace (Z) :
    Speed a.onC a.onC ((Rho).rank Z) (Lft Z) :=
  fun j => (beacon_pace Rho e Z).air d a.currency.color a.currency.color (a.positive j)

lemma rolls : ∃ l, Rolls k s b₀ l := by
  choose l w using fun Z => (h.good Z).opening q.path
    (q.fuel.basis q.fuel.helm) a.color.rich q.fuel.cured.speed (h.speed Z) (pace Z)
  exact ⟨l,w⟩

lemma follow {l} (r : Rolls k s b₀ l)
    {f : (Rho).arr Z Z'} {α} (wa : s.Copies f α)
    {β} (wb : Gleam Rho e f β) (Y) :
    Across (vertex Y (l Z)) (vertex Y (l Z'))
      (Q.γ.c.h.map (atV α Y)) (atV (post2 _ β) (Q.γ.c.ob Y)) := by
  refine (r Z).follow q.path (r Z') (q.fuel.basis q.fuel.helm)
    a.color.rich q.fuel.cured.speed (pace Z) (pace Z') ?_ Y
  intro i
  obtain ⟨g,id⟩ := h.loop i
  refine ⟨_,h.hem.left f wa g id,?_⟩
  have j := h.opal.sent t (fragrant q.medal.ink q.medal.spark) q.medal.royal.snug g wb
  have t := q.path.natural g
  have id' := (q.path.fits i).id
  change Across _ _ (Q.γ.c.h.map (Q.t.rep.map g)) _ at t
  rw [id,CategoryTheory.Functor.map_id] at t
  rw [t.unique id',both_refl] at j
  exact j


end Coach

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
