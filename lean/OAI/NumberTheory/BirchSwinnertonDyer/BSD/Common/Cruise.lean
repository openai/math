module
public import OAI.NumberTheory.BirchSwinnertonDyer.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.ModLev
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Parity

/-!
# Arithmetic hypotheses for a stable run

`Cruise` records the assumptions on the AV, its principal
self-duality, p and q used in testing stability. `Even`ness
of the valuation of #Sha over any extension, for odd p.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open _root_.CategoryTheory CategoryTheory _root_.Function Function

lemma NoP.iff_ord {G : Type} [AddCommGroup G] [Finite G] (p : Nat.Primes) :
    NoP G p ↔ padicValNat p (Nat.card G) = 0 := by
  rw [← PPrimary.card]
  constructor
  · intro h
    have := h.pri_subsingleton
    rw [Nat.card_unique,padicValNat_one_right]
  · intro h
    apply NoP.of_pri
    exact ⟨fun x y => (PPrimary.eq_zero G p x h).trans (PPrimary.eq_zero G p y h).symm⟩

namespace AV

variable (E : AV ℚ) (p : Nat.Primes) (L : Type) [Field L] [NumberField L] [Places L]

def MinSel :=
  Nat.card ((E.bc (algebraMap ℚ L)).SelLev p.val) = p.val ^ E.rank

def Stable :=
  (E.bc (algebraMap ℚ L)).rank = E.rank ∧ NoP (E.bc (algebraMap ℚ L)).Sha p

attribute [local instance] AV.fg

omit [Places L] in
lemma rank_le_bottom :
    E.rank ≤ (E.bc (algebraMap ℚ L)).rank :=
  LinearMap.finrank_le_finrank_of_injective (f := (E.extend ℚ L).toIntLinearMap)
    (E.extend_injective ℚ L)

lemma test_minSel (ht : NoP (E.pts L) p) :
    E.MinSel p L ↔ E.Stable p L :=
  (E.bc _).card_selLev_min p ht (E.rank_le_bottom L)

end AV


structure Cruise {E : AV ℚ} (P : Biext E.toGS E.toGS) (p q : Nat.Primes) : Prop where
  dual : P.IsDuality
  symm : P.flip.linear = P.linear
  good : E.GoodAt (ratPlace q)
  tame : E.ComponentUnit p.val
  base : NoP (E.pts ℚ) p
  sha : NoP E.Sha p

namespace Cruise

variable {E : AV ℚ} {P : Biext E.toGS E.toGS} {p q : Nat.Primes} (c : Cruise P p q)

def iso : E.toGS ≅ E.dual.toGS :=
  have := P.isDuality_iff.mp c.dual
  asIso P.linear

include c

lemma adjoint : P.IsAdjoint P.flip (𝟙 _) (𝟙 _) :=
  (P.isAdjoint_id_iff _).mpr c.symm.symm

lemma square (hp : p.val ≠ 2) (L : Type) [Field L] [NumberField L] [Places L] :
    Even (padicValNat p (Nat.card (E.bc (algebraMap ℚ L)).Sha)) := by
  let A := E.bc (algebraMap ℚ L)
  change Even (padicValNat p (Nat.card A.Sha))
  cases finite_or_infinite A.Sha with
  | inr h => rw [Nat.card_eq_zero_of_infinite,padicValNat_zero_right]; exact Even.zero
  | inl h =>
    rw [← A.card_sha_primary]
    have hh : Double (A.ShaPrimary p) :=
      (c.dual.bc (algebraMap ℚ L)).double p (𝟙 _) (fun _ _ h => h)
        (.inl ⟨hp,c.adjoint.bc (algebraMap ℚ L)⟩)
    obtain ⟨k,hk⟩ := hh.card_square
    have hk0 : k ≠ 0 := by rintro rfl; exact Nat.card_pos.ne' hk
    rw [hk,padicValNat.mul hk0 hk0]
    exact ⟨_,rfl⟩

end Cruise
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
