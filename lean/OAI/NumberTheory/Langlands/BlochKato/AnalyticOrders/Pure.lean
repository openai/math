module

public import OAI.NumberTheory.Langlands.NormalizationAPI
public import OAI.NumberTheory.Langlands.PureAPI
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.TateBasic

/-!
Pure analytic orders from P8 continuation and functional equations.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders

open FRep

variable [PeriodRings] [LocalWDData]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X Y : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ} {w : ℤ}

omit [PeriodRings] in
lemma local_ord (X : FRep (QpBar p) (AbsGal F)) (ι : QpBar p ≃+* ℂ)
    (v : FinPlace F) :
    ((X.eulerData ι).localFinite v).ord 0 = -(X.oneCount v : ℤ) := by
  classical
  have hc := Multiset.count_map_eq_count' ι (X.wd v).eulerRoots ι.injective 1
  rw [map_one] at hc
  rw [EulerData.ord_localFinite, Complex.cpow_zero]
  exact congrArg (fun n : ℕ => -(n : ℤ)) hc

variable [PureAnalytic] (g : X.Geometric) (wgt : X.HasWeight ι w)
include g wgt

lemma continuation_pure : (X.eulerData ι).HasContinuation :=
  (g.pureLaw wgt).continuation.congr_roots rfl

lemma no_one (wn : w < 0) (v : FinPlace F) : X.oneCount v = 0 := by
  have h : (X.eulerData ι).HasGrowth (w/2) :=
    (g.pureLaw wgt).growth.congr_roots rfl
  have hz : (w : ℝ) < 0 := by exact_mod_cast wn
  simpa [local_ord] using h.ord_localFinite (s := 0) v
    (by rw [Complex.zero_re]; linarith)

lemma pure_ord :
    (X.pureData ι w).L.ord 0 = X.ordL ι ∅ := by
  rw [ordL, FRep.L, EulerData.omit_empty,
    (g.pureLaw wgt).continuation.L_eq_of_roots (E := X.eulerData ι) rfl]

lemma lambda_ord :
    ((X.pureData ι w).Lambda w).ord 0 =
      (X.pureData ι w).archFactor.ord 0 + X.ordL ι ∅ := by
  simp [EulerData.Lambda, pure_ord g wgt]

lemma lambda_neg (wn : w < 0) :
    ((X.pureData ι w).Lambda w).ord 0 = X.ordL ι ∅ := by
  rw [lambda_ord g wgt, EulerData.ord_archFactor_eq_zero, zero_add]
  intro μ hm
  rw [Complex.zero_re]
  have hn : (w : ℝ) < 0 := by exact_mod_cast wn
  linarith [((g.pureLaw wgt).arch μ hm).2]

lemma central_nonneg (h : w = -1) : 0 ≤ X.ordL ι ∅ := by
  subst w
  rw [← pure_ord g wgt]
  by_contra! hn
  have := (g.pureLaw wgt).poles_L hn
  norm_num at this

lemma reflect_lambda :
    ((X.pureData ι w).Lambda w).ord 0 =
      ((X.dagger.pureData ι (-w-2)).Lambda (-w-2)).ord 0 := by
  obtain ⟨ε, -, h⟩ := (g.pureLaw wgt).fe
  rw [h]
  simp

variable [GeoAPI] (d : X.dagger.HasWeight ι (-w-2))
include d

lemma reflection :
    X.dagger.ordL ι ∅ - X.ordL ι ∅ = (X.posHT : ℤ) - X.dPlus := by
  have h := reflect_lambda g wgt
  rw [lambda_ord g wgt, lambda_ord (g.dual.tate 1) d] at h
  linarith [(g.pureLaw wgt).gamma]

lemma central_dual (h : w = -1) : X.dagger.ordL ι ∅ = X.ordL ι ∅ := by
  subst w
  rw [← lambda_neg g wgt (by decide), reflect_lambda g wgt,
    lambda_neg (g.dual.tate 1) d (by decide)]

lemma right (hx : X.Simple) (hn : 0 ≤ w) :
    X.dagger.ordL ι ∅ = -(X.h0 : ℤ) := by
  have gd : X.dagger.Geometric := g.dual.tate 1
  rcases hn.eq_or_lt with rfl | hp
  · rw [← lambda_neg gd d (by decide), ← reflect_lambda g wgt]
    have rk : X.tateRank 0 = X.h0 := by
      simpa [tateRank] using ((ss_iso X).mpr hx.semisimple).h0
    simpa [rk] using (g.pureLaw wgt).left
  have h0 : X.h0 = 0 := by
    let : Subsingleton ((1 : FRep (QpBar p) (AbsGal F)).Hom X) :=
      ⟨fun x y => (hasWeight_one.hom_eq_zero wgt hp.ne x).trans
        (hasWeight_one.hom_eq_zero wgt hp.ne y).symm⟩
    exact Module.finrank_zero_of_subsingleton
  rw [← pure_ord gd d, h0, Int.natCast_zero, neg_zero]
  exact (gd.pureLaw d).continuation.ord_L (gd.pureLaw d).growth <| by
    have hp' : (0 : ℝ) < w := by exact_mod_cast hp
    push_cast
    rw [Complex.zero_re]
    linarith


end OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders
