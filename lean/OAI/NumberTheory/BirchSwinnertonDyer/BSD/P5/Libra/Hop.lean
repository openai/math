module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.LightAQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Route
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF

/-!
# Reading the finite sensor after arithmetic unpacking
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Module Common P4
open scoped _root_.Matrix ComplexConjugate

open Petal Log Proj.Hom Rect

variable {C : Context} (B : Bead C)
variable (Y : GS ℚ) [Y.IsSplitSemiAV] {ι : Type} [Fintype ι] (b : Basis ι ℚ Y.Lie)
variable (h : Y.primary.obj.DRWeights 0 1)
variable {a : Caps} (p : Nat.Primes) (v : Matrix Unit Y.primary.obj.ι ℤ)

private lemma dir_coil : dir B p = (coil B).hom.toFinite p := by
  let e := (Raw.baseChange (C.R.af p)).mapIso (coil B)
  change _ = e.hom
  rw [← cancel_epi e.inv, Iso.inv_hom_id]
  change (coil B).inv.toFinite p ≫ _ = _
  rw [(coiled B).fin, direction]

lemma hop (ha : 0 ≤ a) (high : ((Backdrop.nominal C).wide Y.primary B.scene B.hi).High a)
    {z} (hz : Picket B Y.primary h a p v z)
    (d : ι → Y.primary.dR p)
    (hd : ∀ i, Y.primary.tan p (d i) = Y.emptyMotive.tangentBasis p b i) :
    z ≫ (B.flame a).toFinite p =
      ∑ i, (B.spark Y b a i).toFinite p ≫ B.liftS.finite p ≫
        (B.jet p 2 (rain Y.primary h p v (d i))).coeHom := by
  rw [Bead.flame, toFinite_comp, ← dir_coil, route B Y.primary h ha p v hz _ d hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv => rhs; rw [Bead.spark, ← B.bill_short Y.primary ha high]
  rw [toFinite_comp, toFinite_comp, toFinite_comp, (rimmed B Y b).fin]
  simp only [low, Category.assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
