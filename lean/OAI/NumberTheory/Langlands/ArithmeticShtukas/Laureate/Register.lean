module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Iris
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Throwback
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bounce

/-!
# Stamp evaluation under palette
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


namespace King

variable [S.Pulls] [U.CI] [InkLaw]
include q

lemma inkedOne : ap.Inked r.a 1 :=
  q.medal.royal.opens.inked W.left.ready (bay_one L)

theorem register (live : ap.Sees v s) {M : Type} {y : r.a.D.Obj}
    {f : M → (r.a.cell v X ⟶ y)} {g : M → x.Ws.arr (X ⊗ₒ page) Y}
    (h : Beam (trail (ap.ink r.a 1 v X s)) (fun i => printWire x.Ws (g i))
      (fun i => (ap.snapshot r.a 1 s).map (f i))) :
    Beam (blot Q s v X) (fun i => printWire Rho ((pigment p).map (g i)))
      (fun i => (iris Q s).map (Q.c.j.h.map (f i))) := by
  have tick : ap.Ticket r.a m :=
    q.medal.royal.opens.ticket W.left.ready q.medal.royal.snug.le
  have b := cashBack p tick live q.medal.ink q.inkedOne h
  have e := bounce₂ q.fuel.small.fits.symm f pt
  have z := b.trans (e.push (wide : Enh (Db (Rho).C) (Db (Rho).C)))
  simp only [iris_map,blot,spread,raw,map_mul, ← mul_assoc]
  simpa only [map_inv] using! z

end King

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
