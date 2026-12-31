module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Blow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Tavern
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bounce

/-!
# Reading at full width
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

open SSP DG.Brand Vat
open scoped Ac

variable {X Y Z : x.Spool} {X' Y' Z' : x.Spool}

variable {b : U.Branch V} {H : Galley.Flight z w b g}
variable {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D} (W : Wake H A B η)

open Probe Filter
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable {a : Aperture z F d} {a' : Aperture w F d}
variable (R : Antenna H a a') (m : S.Move)


open Press
variable {T : Type} (t : T → z.Y F L)


variable {m} {s : Line ℚ d} {v : z.Y F L} (τ : a.Ticket A m)
variable (live : a.Sees v s) (h : a.Inked A m) (full : a.Inked A 1)

local notation "Rho" => rainbow p
local notation "page" => a.page v s
local notation "pt" => corner d s.level
local notation "fee" => a.snapshot A 1 s
local notation "lamp" => a.lamp A m
local notation:max "slot" X:max => A.cell v X
local notation "wide" => Recipe.stir (expand p m)
local notation "Haul" => Recipe.stir (x.haul m)

abbrev aboard (m : S.Move) (X : x.Spool) :=
  sig ((x.draft m).cmp X)
abbrev onboard (m : S.Move) (X : x.Spool) :=
  aboard m (X ⊗ₒ page) * push (x.haul m).stir (trail (a.ink A m v X s))

omit [Serre.Available] [Db.Law] in
private lemma three {C : Type} [Category C] {x y z w : C}
    {i : x ≅ y} {j : y ≅ z} {k : z ≅ w} {l : x ≅ w}
    (h : i.hom ≫ j.hom ≫ k.hom = l.hom) :
    sig i * sig j * sig k = sig l := by
  rw [mul_assoc,← sig_trans,← sig_trans]
  exact congrArg sig (Iso.ext h)

include live h full in
lemma credit (X) :
    onboard (a := a) (A := A) (v := v) (s := s) m X *
      vertex pt (vertex (slot X) (sig τ.iso)) = trail (a.ink A 1 v X s) := by
  have := h.iso v X s live
  have := full.iso v X s live
  rw [onboard, aboard, push, trail_eq, trail_eq, ← sig_map, ← sig_vertex,
    ← sig_vertex]
  with_unfolding_all refine three ?_
  exact τ.pays v X s live


abbrev ferryAdd (X : x.Spool) := added p (x.t X)

omit [Fintype σ] in
lemma addHere :
    Mark (.fuse (pigment p)) (plain p) (ferryAdd p) :=
  ⟨fun X => (addMark p).fits (x.t X),fun f => (addMark p).across f⟩

omit [Fintype σ] [Db.Law] in
lemma commute (m : S.Move) :
    (Recipe.fuse (pigment p)).seq (expand p m) =
    (x.haul m).seq (.fuse (pigment p)) := by
  refine congrArg (Recipe.mk _) ?_
  funext X Y f
  have hum : hum p (stretch p m) = U.std m := hum_cls ..
  exact (pigment_move p (stretch p m) f).symm.trans (by rw [hum]; rfl)


include τ live h full

lemma cashBack {M : Type} {y : A.D.Obj}
    {f : M → (slot X ⟶ y)} {g : M → x.Ws.arr (X ⊗ₒ page) Z}
    (b : Beam (trail (a.ink A 1 v X s)) (fun i => printWire x.Ws (g i))
      (fun i => (fee).map (f i))) :
    Beam (spread p m (X ⊗ₒ page) (well p a A m v X s))
      (fun i => printWire Rho ((pigment p).map (g i)))
      (fun i => (wide).h.map ((plain p).h.map (atV ((lamp).h.map (f i)) pt))) := by

  have b' := b.trans (bounce (Brand.fits τ.iso) f pt).symm
  rewrite [← credit τ live h full, mul_inv_cancel_right] at b'
  have v' := (addHere p).emit (f := g) b'

  have h₁ := (mark (x.draft m)).trans (addHere p)
  rw [← commute] at h₁
  have h₂ := (addHere p).trans (blowMark p m)
  have c := h₁.bend h₂ (X := X ⊗ₒ page)
    (trail_fits _ (h.iso v X s live))
    (g := fun i => atV ((lamp).h.map (f i)) pt)
    (f := fun i => printWire Rho ((pigment p).map (g i)))
  simp only [DGCat.Obj.comp_h_map,push_comp,mul_assoc,← map_mul] at c
  exact c v'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
