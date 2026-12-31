module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Ocean
public import OAI.NumberTheory.Langlands.BlochKato.SplittingAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.LegalGood
import OAI.NumberTheory.Langlands.FRep.Geo
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Arithmetic verification for Tate Toy

Use Greenberg–Wiles on Tate.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticGeometry.Langlands

open FRep Module

variable (p : ℕ) [Fact p.Prime]

private theorem chassis_iso :
    ((pRep (chassis p)).baseChange (QpBar p)).Iso (tateLine ℚ p 1) := by
  let b : Basis Unit (QpBar p) (tateLine ℚ p 1) := Basis.singleton Unit (QpBar p)
  apply iso_of_toMatrix (Algebra.TensorProduct.basis _ (pRepB (chassis p))) b
  rw [toMatrix_baseChange]
  refine MonoidHom.ext fun g => ?_
  rw [MonoidHom.comp_apply, toMatrix_apply, pRep_matrix, chassis_apply]
  refine Matrix.ext ?_
  rintro ⟨⟩ ⟨⟩
  have h := (tateLine ℚ p 1).char_eq_trace_toMatrix b g
  simp only [Matrix.trace, Fintype.sum_unique, Matrix.diag_apply] at h
  change (tateLine ℚ p 1).char g = (tateLine ℚ p 1).toMatrix b g () () at h
  rw [← h]
  change _ = (line (cycloPowOver ℚ p (QpBar p) 1)).char g
  rw [char_line, cycloPowOver_apply, zpow_one]
  change algebraMap ℚ_[p] _ ((↑((cyclo ℚ p g).val * 1) : ℚ_[p])) = _
  rw [mul_one]

private theorem trivial_iso : (tateLine ℚ p 1).dagger.Iso 1 := by
  refine ((dual_tateLine ℚ p 1).tate 1).trans ((tensor_tateLine ..).symm.trans ?_)
  simpa using tateLine_tensor ℚ p (-1) 1

variable [PeriodRings] [GeoAPI] [NonnegativeVanishing]

private theorem pair [GlobalBK] (ι : QpBar p ≃+* ℂ) :
    (tateLine ℚ p 1).hSelmer ∅ = 0 ∧ (tateLine ℚ p 1).dPlus = 0 := by
  let X := tateLine ℚ p 1
  let J : FRep (QpBar p) (AbsGal ℚ) := 1
  have hw : J.WeightsIn ι (Set.Ici 0) := hasWeight_one.weightsIn (by simp)
  have j : J.hSelmer ∅ = 0 := by
    have e : J.selmer ∅ = ⊥ := le_bot_iff.mp ((J.selmer_le_geomExt ∅).trans
      (NonnegativeVanishing.vanishing geometric_one hw).le)
    rw [hSelmer, e]; simp
  have z : X.h0 = 0 :=
    (homDim_eq_zero ..).mpr (hw.hom_eq_zero
      ((hasWeight_tateLine 1).weightsIn (s := Set.Iio 0) (by decide))
      (Set.disjoint_left.mpr fun x h h' => not_lt_of_ge (show 0 ≤ x from h) h'))
  have g : (X.hSelmer ∅ : ℤ) - X.h0 - ((X.dagger.hSelmer ∅ : ℤ) - X.dagger.h0) =
      (X.posHT : ℤ) - X.dPlus := (geometric_tateLine 1).gw_finrank
  have one : X.posHT = 1 := by
    let : Unique (ℚ →+* QpBar p) :=
      ⟨⟨algebraMap _ _⟩, fun _ => Subsingleton.elim _ _⟩
    rw [posHT, Fintype.sum_unique, ht_tateLine]
    decide
  have e : X.dagger.Iso J := trivial_iso p
  rw [e.hSelmer, e.h0, z, j, one] at g
  have : 0 < J.h0 := simple_one.homDim_self_pos
  change X.hSelmer ∅ = 0 ∧ X.dPlus = 0
  omega

public theorem tateOK [LocalZero] [GlobalBK] : TateOK p := by
  obtain ⟨ι⟩ := exists_padic_complex_equiv p
  obtain ⟨h,d⟩ := pair p ι
  obtain ⟨f,e⟩ := flutters_of_geom
    (pRep_continuous _ (chassis_continuous p)) (chassis_iso p) (geometric_tateLine _)
    (hasWeight_tateLine (ι := ι) _) (by decide)
  refine ⟨f,?_,e.trans h⟩
  rw [FRep.dPlus, Fintype.sum_unique] at d
  apply h0_down (l := QpBar p)
  exact ((chassis_iso p).galRes archSpot.loc).h0.trans d

end OAI.NumberTheory.Langlands.BlochKato.TP
