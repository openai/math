module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Fender

/-!
# The calibrated prism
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

variable {e : Stock.Tandem (warehouse p)} {k : Ties p L d z F} {c : Q.Cycle}

local notation "Rho" => rainbow p
local notation "Lft" => light Rho e d


local notation "pear" => pearl Q
local notation "D" => Q.γ.c

abbrev Sight (Q : Pot (castle r W R t a u)) :=
  x.Spool → Q.c.C.Obj → Brand (turret p d).C.Obj

structure Prism (c : Q.Cycle) (e : Stock.Tandem (warehouse p)) (k : Ties p L d z F) (τ : Sight Q) : Prop where
  opal : Opal ap r.a m e k
  fits (Z P) : Fits (τ Z P)
    (Q.γ.c.ob (c e ((rainbow p).on Z) P))
    ((light (rainbow p) e d Z).ob (Q.γ.c.ob P))
  right (Z) {P N} (g : P ⟶ N) :
    Across (τ Z P) (τ Z N)
      (Q.γ.c.h.map ((c e).map (aid ((rainbow p).on Z)) g))
      ((light (rainbow p) e d Z).h.map (Q.γ.c.h.map g))
  left {Z Z'} {f : (rainbow p).arr Z Z'} {β} (h : Gleam (rainbow p) e f β) (P) :
    Across (τ Z P) (τ Z' P)
      (Q.γ.c.h.map ((c e).map (f : Mor ((rainbow p).on Z) ((rainbow p).on Z')) (𝟙 P)))
      (atV (post2 _ β) (Q.γ.c.ob P))
  lift (Z v X) :
    ∃ pth, Fits pth (c e ((rainbow p).on Z) (pearl Q v X)) (pearl Q v (Z ⊗ₒ X)) ∧
      push Q.γ.c pth = τ Z (pearl Q v X) * outer Q e k Z v X

def LitUp (c : Q.Cycle) : Prop := ∀ e, ∃ k τ, Prism c e k τ

variable {q : King Q} {s : Playbill (c e)} {b₀ : Fringe Q} (h : Coach q k s b₀)
variable [S.Pulls] [PIT.Rollout.Tools] [PrismLaw] [Probe.ComparisonAPI] [Price.Brody]
include h

theorem Coach.prism : ∃ τ, Prism c e k τ := by
  obtain ⟨l,y⟩ := h.rolls
  refine ⟨fun Z P => (push D (s.note Z P))⁻¹ * vertex P (l Z),
    h.opal, fun Z P => ((s.note_fits Z P).push D).symm.trans ((y Z).fits.vertex P),
    ?_,?_,?_⟩
  · intro Z P N g
    have j := vertex_natural (y Z).fits g
    rw [DGCat.Obj.comp_h_map,DGCat.Obj.comp_h_map] at j
    exact ((s.note_map Z g).push D).symm.trans j
  · intro Z Z' f β r P
    obtain ⟨_,a⟩ := h.taped.copy f
    exact ((a P).push D).symm.trans (h.follow y a r P)
  · intro Z v X
    obtain ⟨p,w,z⟩ := h.lifts y Z v X
    exact ⟨_, (s.note_fits ..).symm.trans w, by rw [map_mul,map_inv,z,mul_assoc]⟩

omit h in
theorem Masquerade.litUp (mc : Masquerade q c) : LitUp c := by
  intro e
  obtain ⟨_,_,_,h⟩ := mc.coach e
  exact ⟨_,h.prism⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
