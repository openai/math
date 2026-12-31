module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Aim

/-!
# Spectator reads through viewer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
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


local notation "pear" => pearl Q
local notation "D" => Q.γ.c
variable {τ : Sight Q} (q : King Q) (g₀ : Prism c e k τ)

open Probe
variable {v : z.Y F L} {s : Line ℚ d}

local notation "page" => ap.page v s
local notation "pt" => corner d s.level
local notation "wide" => Recipe.stir (expand p m)

variable {b₀ : Enamel p Q.c} [PrismLaw] (j : Gloss Q b₀)
local notation "star" => pear v (tUnit _)

local notation "knot" => g₀.lace q j v
local notation "fee" => g₀.charge q j v s
variable (live : ap.Sees v s)


variable (Q)
abbrev listen (v s) :=
  up Rho (ap.page v s) * blot Q s v (tUnit _)
variable {Q}

namespace Prism

variable {e' : Stock.Tandem (warehouse p)}
  {B : Q.c.C.Obj} {g' : pearl Q v (tUnit _) ⟶ B} {a' : (rainbow p).arr (ap.page v s) Z}

include live

omit live [Serre.Available] [Db.Law] [PricingAPI] [PrismLaw] in
private lemma expose {B D' : DGCat.{0}} (F : Enh B D') {T : DG.Shape}
    {X Y : Diag T B} {X' Y' : Diag T D'} {p q : Brand (Diag T D')} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : Across p q g ((F.post T).h.map f)) (i) :
    Across (vertex i p) (vertex i q) (atV g i) (F.h.map (atV f i)) := by
  have b := h.vertex i
  rewrite [atV_post_enh] at b
  with_unfolding_all exact b

lemma second (w : Warp m e e')
    (h : Flash (listen Q v s) (printWire Rho a') ((iris Q s).map g')) (X) :
    Flash (fee X)
      (printWire Rho ((Rho).join e' (aid ((Rho).F X)) a'))
      ((iris Q s).map ((c e).map (aid ((Rho).on X)) g')) := by
  rewrite [iris_map,listen,blot,← spread_neutral] at h
  have z := spread_lumen w X ((neutral_fits Rho _).trans (raw_fits q live _)) h
  have k := (expose (beacon Rho e X) (g₀.right X g') pt).push wide
  rewrite [g₀.aim q j live, iris_map]
  exact z.then_across k.symm

set_option backward.isDefEq.respectTransparency.types false in
lemma both (w : Warp m e e')
    (h : Flash (listen Q v s) (printWire Rho a') ((iris Q s).map g'))
    (f : (Rho).arr X Y) :
    Flash (fee X)
      (printWire Rho ((Rho).join e' f a'))
      ((iris Q s).map ((c e).map (f : Mor ((Rho).on X) ((Rho).on Y)) g')) := by
  have r := (g₀.second q j live w h Y).pre (g₀.first q j live w f)
  rewrite [← print_seq, ← Stock.join_seq, Mor.seq_aid,Mor.aid_seq,
    ← (iris Q s).map_comp, ← (c e).map_comp] at r
  erw [Mor.seq_aid, Category.id_comp] at r
  exact r

end Prism

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
