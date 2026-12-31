module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Iris
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Varnish
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Triangle

/-!
# Lace a reel onto the star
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


namespace Prism

def lace (v) (X : x.Spool) :=
  (g₀.lift X v (tUnit _)).choose * sig (j.iso q v (tRUnit X))

local notation "knot" => g₀.lace q j v

lemma laced (v X) : Fits (g₀.lace q j v X)
    (c e ((Rho).on X) (pear v (tUnit _))) (pear v X) :=
  ((g₀.lift X v (tUnit _)).choose_spec.1).trans (Brand.fits _)

lemma lace_left (f : (Rho).arr X Y) :
    Across (knot X) (knot Y)
      ((c e).map (f : Mor ((Rho).on X) ((Rho).on Y)) (𝟙 star))
      (b₀.act v ((Rho).stored.move e.l f)) := by
  obtain ⟨_,h,n⟩ := g₀.acts q (g₀.lift X v (tUnit _)).choose_spec
    (g₀.lift Y v (tUnit _)).choose_spec f
  rw [h.unique q (j.seen v _)] at n
  refine n.trans (j.passive q ?_)
  exact (Rho).A.wr_unit _


def charge (v s X) :=
  blot Q s v X * map (iris Q s) (g₀.lace q j v X)⁻¹

variable (live : ap.Sees v s) {e' : Stock.Tandem (warehouse p)}

include live

lemma first (w : Warp m e e') (f : (Rho).arr X Y) :
    Across (g₀.charge q j v s X) (g₀.charge q j v s Y)
      (printWire Rho ((Rho).join e' f (aid ((Rho).F page))))
      ((iris Q s).map ((c e).map (f : Mor ((Rho).on X) ((Rho).on Y)) (𝟙 star))) := by
  refine Across.trans ?_ ((g₀.lace_left q j f).symm.map _)
  rw [Stock.join_aid, ← w.left, Stored.move_mul]
  exact (j.seen v _).blot q live

end Prism

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
