module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Lace

/-!
# Calibration of lace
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


namespace Prism

include live

include g₀ in
omit [PrismLaw] [PricingAPI] in
lemma through (Z X) :
    bulb Rho e Z X page (raw Q s v X) * vertex pt (outer Q e k Z v X) =
      raw Q s v (Z ⊗ₒ X) := by
  have hz : vertex pt (push (Lft Z) (flood Q v X)) =
      push (beacon Rho e Z) (vertex pt (flood Q v X)) :=
    vertex_post ..
  unfold raw outer
  rw [← g₀.opal.sees _ _ _ _ live]
  rewrite [map_mul,map_mul,hz]
  simp only [map_mul,map_inv,bulb,lumen,mul_assoc,inv_mul_cancel_left]

lemma unit_step (Z) :
    over Rho Z page * blot Q s v Z =
      blot Q s v (Z ⊗ₒ tUnit _) * map (iris Q s) (sig (j.iso q v (tRUnit Z))) := by
  rw [over,neutral, ← sig_map]
  apply (Across.sig_iff (blot_fits q live _) (blot_fits q live _) ..).mp
  have e := (j.seen v ((Rho).F.map (tRUnit Z).hom)).blot q live
  have n : (expand p m).map ((Rho).F.map (tRUnit Z).hom) = (Rho).F.map (tRUnit Z).hom :=
    (Rho).stored.move_passive ..
  rewrite [n,(Rho).A.wr_passive] at e
  exact e


lemma aim (Z) :
    fee Z =
      spread p m (Z ⊗ₒ page)
        (lumen Rho e Z page (up Rho page * raw Q s v (tUnit _))) *
      (push wide (vertex pt (τ Z star)))⁻¹ := by
  apply mul_left_cancel (a := over Rho Z page)
  rewrite [charge, ← mul_assoc, unit_step q j live, lace, mul_inv_rev, map_mul,
    map_inv, mul_assoc, mul_inv_cancel_left]
  rewrite [← mul_assoc (over ..), ← spread_neutral, bulb_unit, map_inv, iris_path,
    (g₀.lift Z v _).choose_spec.2]
  unfold blot
  rewrite [← g₀.through live]
  simp only [spread,map_mul,mul_inv_rev,mul_assoc,mul_inv_cancel_left]

end Prism

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
