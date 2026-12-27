module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.HomologicalComplex.Sub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Close

/-!
# Seals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject
open BSD.SharedCat

namespace BSD.P4.Landing

open Adic Local

variable {C : Type*} [Category C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C] {p : Nat.Primes}

structure Buoy (H : CochainComplex C ℤ) (U : ∀ i, Slot p (H.X i)) where
  net (i) : Subobject (H.X i)
  net_sub : H.IsSub net
  le_all (r : ℝ) (i : ℤ) : (U i).U r 0 ≤ net i
  net_le {i : ℤ} (T : Subobject (H.X i)) : (∀ r, (U i).U r 0 ≤ T) → net i ≤ T

variable {H R : CochainComplex C ℤ} {U : ∀ i, Slot p (H.X i)} {c t : ℝ}

namespace Buoy
variable (b : Buoy H U)

lemma net_eq [SubobjectComplete C] (i) : b.net i = ⨆ r, (U i).U r 0 :=
  le_antisymm (b.net_le _ (fun r => le_iSup (fun r => (U i).U r 0) r))
    (iSup_le fun r => b.le_all r i)

abbrev netC := b.net_sub.complex

abbrev set (r : ℝ) (i : ℤ) : ((U i).U r 0 : C) ⟶ b.netC.X i :=
  ofLE _ _ (b.le_all r i)
end Buoy

structure Seal (H : CochainComplex C ℤ) (U : ∀ i, Slot p (H.X i))
    (R : CochainComplex C ℤ) (c t : ℝ) extends Buoy H U where
  ct : c ≤ t
  rat (i) : IsIso ((p : ℕ) • 𝟙 (R.X i))
  shifts (i) : MapsTo (H.d i (i+1)) ((U i).U c 0) ((U (i+1)).U t 0)
  MC : CochainComplex C ℤ
  cross : toBuoy.netC ⟶ MC
  pr : MC ⟶ R
  M (i : ℤ) : Subobject (R.X i)
  incl (i : ℤ) : (M i : C) ⟶ MC.X i
  incl_pr (i) : incl i ≫ pr.f i = (M i).arrow
  stitch (i) : (imageSubobject (incl i)).pull (cross.f i) = imageSubobject (toBuoy.set c i)
  pushes (i) : Epi (cross.f i ≫ (imageSubobject (incl i)).proj)
  shift (i) : imageSubobject (incl i ≫ MC.d i (i+1)) ≤
    imageSubobject (incl (i+1)) ⊔ imageSubobject (toBuoy.set t (i+1) ≫ cross.f (i+1))

namespace Seal
variable (s : Seal H U R c t)

attribute [reassoc (attr := simp)] incl_pr

instance (i : ℤ) : Mono (s.incl i) := by
  apply mono_of_mono_fac (s.incl_pr i)

def boundary (r : ℝ) (i : ℤ) : ((U i).U r 0 : C) ⟶ R.X i :=
  s.set r i ≫ s.cross.f i ≫ s.pr.f i

structure Secure (q : ℕ) : Prop where
  complete (i) : Adic.Complete p (s.M i : C)
  bounded : Bounded p Int.cast s.M (fun i => s.M (i+1)) (fun i => R.d i (i+1))
  decay (r : ℝ) : Bound.Big Int.cast fun (i : ℤ) (k : ℕ) => ∀ j,
    imageSubobject (((U i).maps_x j r 0).restrict ≫ s.boundary r i)
      ≤ scale p ((j / p.val^q : ℕ) - (k : ℤ)) (s.M i)

end Seal
end BSD.P4.Landing

end OAI.NumberTheory.BirchSwinnertonDyer
