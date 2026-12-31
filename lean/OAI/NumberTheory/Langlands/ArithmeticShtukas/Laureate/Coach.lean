module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Vista
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Selvedge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Shear
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Ray
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Easel.Prime.Certain

/-!
# Coach for one synchronized action
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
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

abbrev Fringe (Q : Pot (castle r W R t a u)) :=
  x.Spool → Cell x.Spool T → Brand Q.c.C.Obj

/-- Small-panel data for one spectator. -/
structure Coach (q : King Q) (k : Ties p L d z F)
    (s : Playbill (c e)) (b : Fringe Q) : Prop where
  opal : Opal ap r.a m e k
  taped : s.Taped
  speed (X : x.Spool) : Speed Q.c.priceC Q.c.priceC (len _ ((Rho).on X)) (s.act X)
  hem : s.Selvedge Q.t.rep (shears p t q.medal.royal.snug) ((copse t).colorChain Rho) e b
  loop (i) : ∃ g : (vivid p t).edge i i, Q.t.rep.map g = 𝟙 _

theorem Masquerade.coach [PrismLaw] {q : King Q} (mc : Masquerade q c) (e) :
    ∃ k, ∃ s : Playbill (c e), ∃ b, Coach q k s b := by
  obtain ⟨k,o⟩ := opal a.currency q.medal.ink e
  obtain ⟨_,h,n⟩ := mc
  obtain ⟨s,ts⟩ := Playbill.make (n.spins e).lifts
  obtain ⟨_,h'⟩ := (n.spins e).selvedge s
  refine ⟨k,s,_,o,ts,fun X => s.speed (n.projects e) _, h', fun i => ?_⟩
  exact ⟨_, (easel _ _).frame.ofPost.id h.certain h.staff i⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
