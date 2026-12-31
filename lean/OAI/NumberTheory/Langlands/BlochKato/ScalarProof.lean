module

public import OAI.NumberTheory.Langlands.BlochKato.Combine
public import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Reduction of scalar formulas to simple rational case

Also continuation and basic properties.
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open FRep

variable [PeriodRings] [LocalWDData]

public theorem RatWith.ratAllWith
    [AnalyticOrders] [FiniteSelmer] [GeoAPI] [WeightFiltrationTheory]
    {R : ℤ → ℤ → Prop} (z : R 0 0)
    (add : ∀ {a b a' b'}, R a b → R a' b' → R (a + a') (b + b'))
    (h : RatWith R) : RatAllWith R := by
  intro p _ V ι hg hw
  let zero : FRep (QpBar p) (AbsGal ℚ) := 0
  refine (hg.pure_semisimple hw).induction
    (P := fun X => X.Geometric → X.HasWeight ι (-1) → R (X.hSelmer ∅) (X.ordL ι ∅))
    ?_ ?_ ?_ hg hw
  · intro X Y e ih gy wy
    rw [e.symm.hSelmer, (gy.normalization ι).iso e.symm]
    exact ih (e.geometric_iff.mpr gy) (e.hasWeight_iff.mpr wy)
  · intro g _
    have := g.finite_selmer ∅
    have n := zero.prod_zero.hSelmer ∅
    dsimp only [zero] at n
    rw [hSelmer_prod] at n
    rw [show _ = (0 : ℕ) from Nat.add_left_cancel n, Int.ofNat_zero,
      (g.normalization ι).dim_zero (by simp)]
    exact z
  · intro X Y simpX _ ih g w
    obtain ⟨gx,gy⟩ := geometric_prod_iff.mp g
    obtain ⟨wx,wy⟩ := hasWeight_prod.mp w
    have := gx.finite_selmer ∅
    have := gy.finite_selmer ∅
    rw [hSelmer_prod, Nat.cast_add, (gx.normalization ι).prod gy]
    exact add (h gx simpX wx) (ih gy wy)

public theorem products_of_analytic [AnalyticOrders] : Products := by
  intro F _ _ p _ X hg ι T
  let D := (X.eulerData ι).omit T
  have cont := (hg.normalization ι).continuation T
  have hc : D.HasContinuation := ⟨_,cont⟩
  obtain ⟨a,ha⟩ := cont.exists_growth
  refine ⟨a + 1, fun s hs => ?_⟩
  let term (v) := D.localFinite v s
  have off (v) (nv : v ∉ T) : term v = (denominator X ι v s)⁻¹ := by
    unfold term D
    rw [EulerData.localFinite_omit, ite_eq_right nv, EulerData.localFinite_apply]
    simp only [eulerData, denominator, Multiset.map_map, Function.comp_def, mul_comm]
  refine ⟨fun v nv => ?_, ?_, hc.L_ne_zero ha hs⟩
  · have hz : term v ≠ 0 := ha.localFinite_ne_zero v (by linarith)
    simpa [off v nv] using hz
  · have hp : HasProd (fun v : {v // v ∉ T} => term v.val) (X.L ι T s) := by
      apply (Subtype.val_injective.hasProd_iff _).mpr (hc.hasProd ha hs)
      intro v hv
      have : v ∈ T := not_not.mp fun nv => hv ⟨⟨v,nv⟩,rfl⟩
      simp [D, EulerData.localFinite_omit, this]
    exact hp.congr_fun fun v => (off v.val v.property).symm

public theorem AllOrders.headline [GeoAPI] (bas : ScalarBasics) (ord : AllOrders) :
    MixedOrder := by
  intro F _ _ p _ ι X hg T
  refine ⟨((bas _ (hg.dual.tate 1)).2 T).2.2 ι, ((bas X hg).2 T).1, ?_⟩
  rw [← homDim_one]
  exact (ord hg ι T).symm

public theorem AllOrders.at_int [GeoAPI] [AnalyticOrders] (ord : AllOrders)
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (ι : QpBar p ≃+* ℂ) {Y : FRep (QpBar p) (AbsGal F)} (hg : Y.Geometric)
    (T : Finset (FinPlace F)) (a : ℤ) :
    (Y.L ι T).ord a = (Y.dual.tate (1 - a)).selmerChi T := by
  have hy := hg.tate a
  have he : Y.dual.tate (1 - a) = (Y.tate a).dagger := by
    simp [dagger, dual_tate, sub_eq_add_neg, add_comm]
  have ht : (Y.tate a).dagger.Geometric := hy.dual.tate _
  rw [he, ord ht ι, ← (hy.normalization ι).iso (dagger_dagger _).symm, ordL,
    (hg.normalization ι).tate]
  simp

end OAI.NumberTheory.Langlands.BlochKato
