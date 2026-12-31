module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Rising
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Cure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Stock

/-!
# Passive paths in enamel
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.post DGCat.instCategoryObj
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


variable {v : z.Y F L}
include q

lemma Seen.unique {f : (Rho).arr X Y} {a b} (h : Seen Q v f a) (k : Seen Q v f b) :
    a = b :=
  (q.pearlBright v).faithful q.fuel.cured.speed X Y
    ((Across.symm h).unique (Across.symm k))

variable [PrismLaw]

lemma King.seenId (v X) :
    Seen Q v (aid ((Rho).F X)) (𝟙 (pear v X)) := by
  have p : u.act v (aid ((Rho).F X)) = 𝟙 _ := by
    apply q.shows
    have h := q.medal.ink
    apply (h.opens.high v).mono
    intro s hs
    have print_aid (X) : printWire Rho (aid ((Rho).F X)) = 𝟙 _ := (Rho).wires.map_id _
    rw [Active.wr_aid,print_aid]
    erw [atV_id]
    exact (well_fits h _ hs).id
  unfold Seen
  rw [p,CategoryTheory.Functor.map_id]
  exact (q.floodFits v X).id

namespace Gloss

variable {b₀ : Enamel p Q.c} (j : Gloss Q b₀)
include j

omit [Probe.PricingAPI] q [PrismLaw] in
lemma seen (v) (f : (Rho).arr X Y) : Seen Q v f (b₀.act v f) :=
  j.2 v f


lemma seq (v) (f : (Rho).arr X Y) (g : (Rho).arr Y Z) :
    b₀.act v (f ≫ₐ g) = b₀.act v f ≫ b₀.act v g :=
  (j.seen v _).unique q ((j.seen v f).seq q (j.seen v g))

lemma id (v X) : b₀.act v (aid ((Rho).F X)) = 𝟙 _ :=
  (j.seen v _).unique q (q.seenId v X)

def iso (v) (i : IsoA X Y) : pear v X ≅ pear v Y where
  hom := b₀.act v ((Rho).F.map i.hom)
  inv := b₀.act v ((Rho).F.map i.inv)
  hom_inv_id := by rw [← j.seq q, ← AF.map_seq,i.hom_inv,AF.map_aid,j.id q]; rfl
  inv_hom_id := by rw [← j.seq q, ← AF.map_seq,i.inv_hom,AF.map_aid,j.id q]; rfl

lemma passive {f : (Rho).arr X Y} {g : (Rho).arr Z Z'} {i : IsoA X Z} {n : IsoA Y Z'}
    (e : f ≫ₐ (Rho).F.map n.hom = (Rho).F.map i.hom ≫ₐ g) :
    Across (sig (j.iso q v i)) (sig (j.iso q v n)) (b₀.act v f) (b₀.act v g) :=
  (across ..).mpr ((j.seq q v _ _).symm.trans
    ((congrArg (b₀.act v) e).trans (j.seq q v _ _)))

end Gloss

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
