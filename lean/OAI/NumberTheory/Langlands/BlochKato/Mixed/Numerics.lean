module

public import OAI.NumberTheory.Langlands.MixedAPI
public import OAI.NumberTheory.Langlands.BlochKato.Mixed.Increments
import OAI.NumberTheory.Langlands.FRep.Geo
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.PlacesLocal
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.SubquotAPI

/-!
# Numerical conclusion of the mixed reduction

Combine increments with the splitting / weight-filtration results,
duality formula and normalization to complete the reduction to weight −1.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Mixed

open Langlands

open Langlands.FRep

variable [PeriodRings] [LocalWDData] {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime]

variable {X Y Z : FRep (QpBar p) (AbsGal F)}
variable {ι : QpBar p ≃+* ℂ}

section
omit [PeriodRings] [LocalWDData]
private theorem finite_absGal (K : Type) [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K] :
    Finite (AbsGal K) := by
  let A := AlgClosure K
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance,inferInstance⟩
  have : IsAlgClosure ℝ A := ⟨inferInstance, Algebra.IsAlgebraic.trans ℝ K A⟩
  have : Module.Finite ℝ A :=
    Module.Finite.equiv (IsAlgClosure.equiv ℝ ℂ A).toLinearEquiv
  have : Module.Finite K A := Module.Finite.of_restrictScalars_finite ℝ K A
  exact inferInstanceAs (Finite (A ≃ₐ[K] A))

private theorem dPlus_add (e : SES X Y Z) : Y.dPlus = X.dPlus + Z.dPlus := by
  unfold FRep.dPlus
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  let := finite_absGal v.toPlace.Comp
  exact ((e.galRes v.loc).split (semisimple_of_finite _)).h0.trans (homDim_prod_right ..)

omit [NumberField F]
private theorem ses_self (h : X.dim = 0) : SES X X X := by
  have : Subsingleton X := by exact Module.finrank_zero_iff.mp h
  exact ⟨0,0,fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0,Subsingleton.elim ..⟩,
    fun _ => ⟨fun _ => ⟨0,Subsingleton.elim ..⟩, fun _ => Subsingleton.elim ..⟩⟩
end

variable [AnalyticOrders]

private theorem centralDefect (h : X.Geometric) (w : X.HasWeight ι (-1)) :
    Δ ι X = X.ordL ι ∅ - X.hSelmer ∅ := by
  have : X.h0 = 0 :=
    (homDim_eq_zero ..).mpr (hasWeight_one.hom_eq_zero w (by decide))
  rw [Δ, (h.normalization ι).central_dual w, selmerChi, this, Nat.cast_zero, sub_zero]

variable [Fss] [LocalWDTheory] [PeriodRingFacts] [LocalWDCrisAPI] [GeoAPI] [BK.Geo] [GlobalBK]

private theorem delta (h : X.Geometric) (T) :
    Δ ι X = X.dagger.ordL ι T - X.selmerChi T := by
  have hd : X.dagger.Geometric := h.dual.tate 1
  rw [Δ, increment h T, (hd.normalization ι).increment T]
  simp only [c_count h, add_sub_add_right_eq_sub]

variable [NonnegativeVanishing] [GeoWeightPurity]

private noncomputable def reflectionError (ι : QpBar p ≃+* ℂ)
    (X : FRep (QpBar p) (AbsGal F)) : ℤ :=
  (X.dagger.ordL ι ∅ - X.ordL ι ∅) - ((X.posHT : ℤ) - X.dPlus)

private theorem reflection_add (e : SES X Y Z) (hy : Y.Geometric) :
    reflectionError ι Y = reflectionError ι X + reflectionError ι Z := by
  have ht : Y.posHT = X.posHT + Z.posHT := by
    unfold posHT
    simp only [e.ht hy, Multiset.countP_add, Finset.sum_add_distrib]
  have := dPlus_add e
  obtain ⟨i,q,e⟩ := e
  obtain ⟨_,_,_,orders,dual,_⟩ := increments (ι := ι) e hy
  unfold reflectionError
  omega

public theorem reflection (h : X.Geometric) (ι : QpBar p ≃+* ℂ) :
    X.dagger.ordL ι ∅ - X.ordL ι ∅ = (X.posHT : ℤ) - X.dPlus := by
  rw [← sub_eq_zero]
  change reflectionError ι X = 0
  induction X using ses_induction with
  | zero X h₀ =>
    have := reflection_add (ι := ι) (ses_self h₀) h
    omega
  | step X Y Z e hs ih =>
    obtain ⟨hx,hz⟩ := e.geometric h
    rw [reflection_add e h, ih hz, add_zero]
    exact sub_eq_zero.mpr ((hx.normalization ι).reflection hs)

public theorem duality (h : X.Geometric) : Δ ι X = Δ ι X.dagger := by
  unfold Δ
  rw [← (h.normalization ι).iso X.dagger_dagger.symm]
  have := reflection h ι
  have := h.gw_finrank
  unfold selmerChi hSelmer
  omega

private theorem plus (e : SES X Y Z) (hy : Y.Geometric) (w : Z.WeightsIn ι (Set.Ici 0)) :
    Δ ι Y = Δ ι X + Δ ι Z := by
  obtain ⟨i,q,e⟩ := e
  obtain ⟨_,_,_,_,_,add⟩ := increments (ι := ι) e hy
  exact (add w.weightSet_subset).2

public theorem high (h : X.Geometric) (w : X.WeightsIn ι (Set.Ici 0)) :
    Δ ι X = 0 := by
  induction X using ses_induction with
  | zero X h₀ =>
    have := plus (ses_self h₀) h w
    omega
  | step X Y Z e hs ih =>
    obtain ⟨hx,hz⟩ := e.geometric h
    obtain ⟨wx,wz⟩ := e.weightsIn_iff.mp w
    obtain ⟨j,hw⟩ := hx.simple_weight hs ι
    rw [plus e h wz, ih hz wz, add_zero]
    rw [Δ, (hx.normalization ι).right hs hw (wx.mem hw hs.dim_pos), selmerChi,
      hSelmer_eq_zero _ _ (no_selmer hx wx ∅)]
    simp

private theorem rmHigh (e : SES X Y Z) (hy : Y.Geometric) (w : Z.WeightsIn ι (Set.Ici 0)) :
    Δ ι Y = Δ ι X := by
  rw [plus e hy w, high (e.geometric hy).2 w, add_zero]

private theorem rmLow (e : SES X Y Z) (hy : Y.Geometric) (w : X.WeightsIn ι (Set.Iic (-2))) :
    Δ ι Y = Δ ι Z := by
  rw [duality hy, duality (e.geometric hy).2]
  apply rmHigh (e.dual.twist _) (hy.dual.tate 1)
  apply (w.dual.tate 1).mono
  rintro _ ⟨a,ha,_,rfl,rfl⟩
  change -a ≤ -2 at ha
  change (0 : ℤ) ≤ a + -(2*1)
  omega

variable [WeightFiltrationTheory]

private theorem remove (h : X.Geometric) : Δ ι X = Δ ι (X.weightGr ι (-1)) := by
  have f := h.mixed ι
  calc
    _ = Δ ι (X.sub (X.weightFil ι (-1))) :=
      rmHigh (X.ses_sub_quot _) h ((f.cut _).high.mono (by
        intro j hj
        rw [Set.mem_Ioi] at hj
        rw [Set.mem_Ici]
        omega))
    _ = _ :=
      rmLow (X.ses_subquot (X.weightFil_mono ι (show (-2:ℤ) ≤ -1 by decide)))
        (h.sub _) (f.cut _).low

public theorem defect (h : X.Geometric) (ι : QpBar p ≃+* ℂ) (T) :
    X.dagger.ordL ι T - X.selmerChi T =
      (X.weightGr ι (-1)).ordL ι ∅ - (X.weightGr ι (-1)).hSelmer ∅ :=
  (delta h T).symm.trans ((remove h).trans
    (centralDefect ((h.mixed ι).geometric_gr _) ((h.mixed ι).weight_gr _)))

end OAI.NumberTheory.Langlands.BlochKato.Mixed
