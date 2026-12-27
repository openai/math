module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Breeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Money
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlopePitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Reciprocity

/-!
# Match the integral pairing at positive against negative
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Early

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Module Common Common.Hodge Brand
open scoped BSD.ModuleTop

variable (p : Nat.Primes) (E : EC ℚ)
local notation "k" => ℚ_[p]
local notation "K" => base p

section

variable {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]
    (P : CRep.Pair V V (tateQ ℚ_[p] p 1))

@[expose] def swing (n : ℤ) :
    CRep.Pair (V.tateTwist p n) (V.tateTwist p (-n)) (tateQ k p 1) where
  map := P.map
  cont := P.cont
  comm g x y := by
    change P.map (tateChar k p k n g • V.ρ g x) (tateChar k p k (-n) g • V.ρ g y) = _
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul,
      ← tateChar_add, neg_add_cancel, tateChar_zero, one_smul]
    exact P.comm ..

private lemma swing_dr [Module.Finite k V] (n : ℤ) (x y : DR K V) :
    (swing p P n).dr K (DR.twist K V n x) (DR.twist K V (-n) y) =
      P.dr K x y := by
  apply (algebraMap K (BDR p)).injective
  rw [CRep.Pair.algebraMap_dr, CRep.Pair.algebraMap_dr, DR.twist, DR.twist,
    D.val_twist, D.val_twist, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
    ← zpow_add₀ (BDR.t_ne_zero p), neg_add_cancel, zpow_zero, one_smul,
    CRep.Pair.per_def, CRep.Pair.per_def]
  rfl

end

local notation "R" => ellHue p E
local notation "P" => EC.cofPairAt E p p

@[expose] def strike : Strike R where
  q := (E.luff.castInt ℤ_[p]).submatrix (order E) (order E)
  unit := by
    erw [Matrix.det_submatrix_equiv_self, EC.luff_cast_det]
    exact isUnit_one
  pair := swing p P
  entry n i j := by
    change (P).map ((R).b i) ((R).b j) = _
    rw [EC.cofPairAt_apply]
    simp [ellHue]

private lemma cup_det (n : ℤ) (hn : 2 ≤ n)
    {x : ((R).atT n).Frame} {y : ((R).atT (-n)).Frame}
    (hx : ((R).atT n).BK n x) (hy : ((R).atT (-n)).BK (-n) y) :
    (Matrix.of fun i j =>
      tateQ.inv p (ratPlace p).prolong.toRingHom
        (((strike p E).pair n).cup (x i) (y j))).det = 1 := by
  have cell (i j) :
      tateQ.inv p (K).orientation
        (((strike p E).pair n).cup (x i) (y j)) =
        -(P).dr K ((R).d i) ((R).d j) := by
    rw [← hx.pos i (by unfold wt; omega),
      CRep.Pair.reciprocity _ _ ((nice p E).dr_atT (-n)), hy.nonpos j (by unfold wt; omega)]
    congr 1
    refine (Algebra.trace_self_apply _).trans ?_
    simp only [Hue.atT, Basis.map_apply]
    exact swing_dr p P ..
  have h :
      (-Matrix.of fun i j => (P).dr K ((R).d i) ((R).d j)).det = 1 := by
    rw [Matrix.det_neg, gram]
    simp
  refine Eq.trans ?_ h
  congr 1
  ext i j
  exact cell i j

private lemma ratio_mul (n : ℤ) (hn : 2 ≤ n) :
    ratio ((R).atT n) 1 * ratio ((R).atT (-n)) 1 = 1 := by
  obtain ⟨h,⟨a,b⟩,_⟩ := factors p E n (by omega) (by omega)
    ((R).atT n).V (CategoryTheory.Iso.refl _)
  obtain ⟨-,⟨c,d⟩,_⟩ := factors p E (-n) (by omega) (by omega)
    ((R).atT (-n)).V (CategoryTheory.Iso.refl _)
  apply Eq.trans _ (mul_inv_cancel₀ (ratio_ne _ h))
  congr 1
  rw [ratio, ratio, inv_one, a, b, c, d, neg_neg, inv_div]

private lemma step_mul (n : ℤ) (hn : 2 ≤ n) :
    step p n * step p (-n) = -1 := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
  rw [step_pos, step_neg p n (by omega), mul_neg, mul_inv_cancel₀ (fact_ne p n)]

lemma pair (A : Accounts R) (x : (R).Frames) :
    Kiss A.wire x (A.coin (strike p E)) := by
  intro b n hn
  have a := A.duality (strike p E) b n n.property.1
    (x.x n n.property.2) (x.x (-n) n.flip.property.2)
  rw [cup_det p E n hn (x.bk ..) (x.bk ..)] at a
  simp only [Wire.y, mul_zero, zpow_zero, mul_one, Target.flip]
  have h := congrArg₂ (· * ·)
    (congrArg₂ (· * ·) a (ratio_mul p E n hn)) (step_mul p n hn)
  rw [one_mul, one_mul] at h
  refine Eq.trans ?_ h
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Early
