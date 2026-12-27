module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass.Augment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass.Orbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass.Scalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CommonWeilTate
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.CoindCharacter

import OAI.NumberTheory.BirchSwinnertonDyer.Decomposition

/-!
# Recovering the isogeny class

To fit the hypotheses of the orbit argument we restore the elliptic
curve summand. This gives a coinduction for the canonical trace kernel;
in particular its character is supported on the absolute subgroup of H.

Now if another variety has the right dimension and gives the right
traces off that subgroup, we can again apply the orbit argument.
Thus all traces agree, yielding an isogeny.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Common P8.Quintic Fiber

local notation "Ω'" => Ω ℚ

variable (E : EC ℚ) (i : H →ₐ[ℚ] Ω')

local notation "Y" => Fiber.A E
local notation "W" => Fiber.X E


open _root_.Representation Representation
open scoped RepNotation

variable (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

local instance : NumberField H := {}

lemma restore :
    (E.ρVC ℓ).character + ((Y).ρVC ℓ).character = ((W).ρVC ℓ).character := by
  rw [add_comm, ← character_prod, ← char_iso (GS.prodVpC ℓ (Y).toGS E.toGS)]
  exact (GS.isogenous_iff_ρVC_character ((Y).prod E.toAV).toGS _ ℓ).mp
    (E.traceKernel_isogenous H)

open scoped Classical in
lemma restored (g : GalAbs ℚ) :
    (E.ρVC ℓ).character g + ((Y).ρVC ℓ).character g =
      (if GalAbs.quotient i g = 1 then 5 else 0) * (E.ρVC ℓ).character g := by
  let j := GalAbs.lift ℚ H
  let φ := (GalAbs.restrict j).toMonoidHom
  have hj : Function.Injective φ := GalAbs.restrict_injective _
  have ker : φ.range = (GalAbs.quotient i).ker := (GalAbs.ker_quotient i j).symm
  have index : φ.range.index = 5 := (GalAbs.index_range_restrict j).trans finrank_H
  have : φ.range.Normal := by rw [ker]; infer_instance
  have : φ.range.FiniteIndex := ⟨by simp [index]⟩
  have hc : ((FH E).ρVC ℓ).character = (E.ρVC ℓ).character ∘ φ :=
    char_iso (E.resVpC ℓ j).symm
  have hw : ((W).ρVC ℓ).character = (coind φ ((FH E).ρVC ℓ)).character :=
    char_iso ((FH E).resCoindVpC ℓ j)
  have ind := induceCharacter_mul φ hj 1 (E.ρVC ℓ).character (fun x y => by
    simpa using char_conj (E.ρVC ℓ) x y⁻¹)
  rw [mul_one] at ind
  rw [← Pi.add_apply, restore, hw, character_coind _ _ hj, hc, ind, Pi.mul_apply,
    induceCharacter_one_normal, index, mul_comm]
  simp [ker]

def chord (a : Five) : GalAbs ℚ →* ℂ :=
  (omega ^ a.val).comp (GalAbs.quotient i).toMonoidHom

lemma chord_injective : Function.Injective (chord i) := by
  obtain ⟨g,hg⟩ := GalAbs.quotient_surjective i (rot 1)
  intro a b h
  have t : (omega ^ a.val) (GalAbs.quotient i g) = (omega ^ b.val) (GalAbs.quotient i g) :=
    DFunLike.congr_fun h g
  rw [hg, omega_pow, omega_pow, mul_one, mul_one] at t
  exact neg_injective (z_inj t)

lemma chord_one (a) {g} (h : GalAbs.quotient i g = 1) : chord i a g = 1 := by
  change (omega ^ _) (GalAbs.quotient i g) = _
  rw [h,map_one]

lemma centralizer (h : Full E) : ScalarCentralizer (E.ρVC ℓ) (chord i) := by
  intro f hf
  have ker : (wheel i).ker = (GalAbs.quotient i).ker := by
    ext g
    exact turn.symm.map_eq_one_iff
  obtain ⟨t⟩ := tables E i h 2
  refine scalar t (GalAbs.lift ℚ H) (ker.trans (GalAbs.ker_quotient ..)) ℓ f ?_
  rw [ker]
  exact fun g hg => hf g (fun a => chord_one i a hg)

variable (B : AV ℚ)

lemma fill (h : Full E)
    (hb : ∀ g, GalAbs.quotient i g ≠ 1 ∨ g = 1 →
      (B.ρVC ℓ).character g = ((Y).ρVC ℓ).character g) :
    (E.ρVC ℓ).character + (B.ρVC ℓ).character =
      (pi fun a => (E.ρVC ℓ).twist (chord i a)).character := by
  rw [← character_prod]
  apply orbit_fill _ _ _ (chord_injective i) (centralizer E i ℓ h)
    (E.ρVC_isSemisimple _) (B.ρVC_isSemisimple _)
  · intro a g hg
    have ne := mt (chord_one i a) hg
    rw [character_prod, Pi.add_apply, hb _ (.inl ne), restored E i, _root_.ite_eq_right ne, zero_mul]
  · rw [character_prod, Pi.add_apply, hb _ (.inr rfl), restored E i,
      show Fintype.card Five = 5 by decide]
    simp

lemma recover (h : Full E)
    (hb : ∀ g, GalAbs.quotient i g ≠ 1 ∨ g = 1 →
      (B.ρVC ℓ).character g = ((Y).ρVC ℓ).character g) :
    Nonempty ((Y).toGS ≅ B.toGS) :=
  rigid E h B ((GS.isogenous_iff_ρVC_character _ _ ℓ).mpr <|
    add_left_cancel <|
      (fill E i ℓ Y h (by intros; rfl)).trans (fill E i ℓ B h hb).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass
