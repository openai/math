module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Split
public import OAI.NumberTheory.Langlands.BlochKato.EquivariantProof
public import OAI.NumberTheory.Langlands.BlochKato.Poly.Twist

import OAI.NumberTheory.Langlands.AlgClosure.Countable
import OAI.NumberTheory.Langlands.FRep.GlobalDescent
import OAI.NumberTheory.Langlands.FRep.Geo
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.Newton
import OAI.NumberTheory.Langlands.FRep.ScalarBasic

/-! # Arithmetic part of coefficient-field descent -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Poly

open Filter

variable [PeriodRings]

@[expose] def WDMatches [LocalWDData] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F)), X.Geometric →
    ∀ᶠ w : FinPlace F in cofinite, (X.wd w).eulerRoots = X.roots w.gFrob

namespace Family

open Extensions

variable {E F H : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Group H]

omit [PeriodRings] [NumberField F] in
lemma projector [Fintype H] (Y : Family E F H) (x : View E)
    (χ : FRep ℂ (H × AbsGal F)) (g) :
    x.ι ((Y.twist x χ).char g) = (Fintype.card H : ℂ)⁻¹ *
      ∑ h, χ.char (h,g)⁻¹ * x.cast ((Y.M x.v).char (h,g)) := by
  rw [twist, char_part, map_mul, map_sum, map_inv₀, map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [twAll, ← (FRep.dual_tensor_hom ..).char, FRep.char_tensor, Pi.mul_apply,
      FRep.char_dual, map_mul, transferRep, split, FRep.char_map, FRep.char_map]
  exact congrArg (· * _) (x.ι.apply_symm_apply _)

omit [PeriodRings] in
private lemma same_spectrum (u v : Multiset ℂ) (hu : 0 ∉ u) (hv : 0 ∉ v)
    (h : ∀ n, 0 < n → u.powerSum n = v.powerSum n) :
    u = v := by
  classical
  have e : u + Multiset.replicate v.card 0 = v + Multiset.replicate u.card 0 := by
    refine Multiset.eq_of_powerSum_eq _ _ (by simp [add_comm]) fun n hn _ => ?_
    rw [Multiset.add_powerSum, Multiset.add_powerSum, h n hn]
    simp [Multiset.powerSum, hn.ne']
  have c := congrArg (Multiset.count 0) e
  simp [Multiset.count_eq_zero.mpr hu, Multiset.count_eq_zero.mpr hv] at c
  rw [c] at e
  exact add_right_cancel e

lemma Healthy.spectrum [Finite H] {Y : Family E F H} (h : Y.Healthy) (x y : View E)
    (he : x.foot = y.foot) (χ : FRep ℂ (H × AbsGal F)) :
    ∀ᶠ w : FinPlace F in cofinite,
      ((Y.twist x χ).roots w.gFrob).map x.ι = ((Y.twist y χ).roots w.gFrob).map y.ι := by
  let := Fintype.ofFinite H
  filter_upwards [h.compat x y he] with w hw
  refine same_spectrum _ _ (by simp [FRep.zero_notMem_roots]) (by simp [FRep.zero_notMem_roots]) ?_
  intro n hn
  rw [Multiset.powerSum_map, Multiset.powerSum_map, FRep.powerSum_roots, FRep.powerSum_roots,
      projector, projector]
  simp_rw [fun j => hw j n hn]

omit [PeriodRings] in
private lemma agree_aux (D D' : EulerData F) (ha : D.arch = D'.arch)
    (hc : D.conductor = D'.conductor)
    (hf : ∀ᶠ w in cofinite, D.roots w = D'.roots w) :
    ∃ T, D.omit T = D'.omit T := by
  classical
  have fin := mem_cofinite.mp hf
  let T := fin.toFinset
  refine ⟨T, EulerData.ext (funext fun w => ?_) ha hc⟩
  have hw : w ∉ T → D.roots w = D'.roots w := by simp [T]
  by_cases ht : w ∈ T
  · simp [EulerData.omit, ht]
  · simpa [EulerData.omit, ht] using hw ht

lemma Healthy.compat_order [LocalWDData] [AnalyticOrders] (matchWD : WDMatches)
    [Finite H] {Y : Family E F H} (h : Y.Healthy) (x y : View E) (he : x.foot = y.foot)
    (χ : FRep ℂ (H × AbsGal F))
    (g : ∀ z, (Y.twist z χ).Geometric ∧ (Y.twist z χ).HasWeight z.ι (-1)) :
    Y.order x χ = Y.order y χ := by
  classical
  let D (z : View E) := (Y.twist z χ).eulerData z.ι
  have hf : ∀ᶠ w in cofinite, (D x).roots w = (D y).roots w := by
    filter_upwards [h.spectrum x y he χ, matchWD _ (g x).1, matchWD _ (g y).1]
      with w hw hx hy
    have i (z : View E)
        (hz : ((Y.twist z χ).wd w).eulerRoots = (Y.twist z χ).roots w.gFrob) :
        (D z).roots w = ((Y.twist z χ).roots w.gFrob).map z.ι :=
      congrArg (Multiset.map z.ι) hz
    exact (i x hx).trans (hw.trans (i y hy).symm)
  have a (z : View E) : (D z).arch = fun _ => 0 := rfl
  have c (z : View E) : (D z).conductor = 1 := rfl
  obtain ⟨T,d⟩ := agree_aux (D x) (D y) ((a x).trans (a y).symm) ((c x).trans (c y).symm) hf
  have i (z : View E) : Y.order z χ = ((D z).omit T).L.ord 0 :=
    (((g z).1.normalization z.ι).central (g z).2 T).symm
  exact (i x).trans ((congrArg (fun t : EulerData F => t.L.ord 0) d).trans (i y).symm)

end Family
end OAI.NumberTheory.Langlands.BlochKato.Poly

namespace OAI.NumberTheory.Langlands.BlochKato.Poly

variable [PeriodRings] [GeoAPI]

variable {E F H : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Group H]

namespace Family

variable [TopologicalSpace H] [DiscreteTopology H]
  {Y : Family E F H}

lemma Healthy.twist_ok (h : Y.Healthy) (x : View E) {χ : FRep ℂ (H × AbsGal F)}
    (hχ : χ.OpenKer) :
    (Y.twist x χ).Geometric ∧ (Y.twist x χ).HasWeight x.ι (-1) := by
  let τ := down (transferRep x χ)
  have hτ := openKer_transfer x hχ
  have wτ : τ.HasWeight x.ι 0 := τ.hasWeight_of_finite (by
    simpa using hτ.finite_image isCompact_univ)
  let e : (down (Y.twAll x χ)).Equiv (τ.linHom (Y.S x)) := downLinHom ..
  have i : (Y.twist x χ).Embeds (τ.linHom (Y.S x)) :=
    ⟨e.toIntertwiningMap.comp (addBack _), e.injective.comp (addBack_injective _)⟩
  exact ⟨(hτ.geometric.linHom (h.geometric x)).of_embeds i,
    by simpa using (wτ.linHom (h.weight x)).of_embeds i⟩

variable [Finite H] [LocalWDData]

lemma Healthy.mult_order (bk : Central) (h : Y.Healthy) (x : View E)
    {χ : FRep ℂ (H × AbsGal F)} (hχ : χ.OpenKer) :
    (Y.shadows.mult x χ : ℤ) = Y.order x χ := by
  rw [h.mult x hχ]
  exact bk (h.twist_ok x hχ).1 (h.twist_ok x hχ).2

lemma Healthy.consistent [AnalyticOrders] (hw : WDMatches) (bk : Central)
    (adm : AdmissibleSelmer) (parity : ParityTheorem) (h : Y.Healthy) :
    Y.shadows.Consistent where
  sound := h.sound (fun x => adm (h.geometric x) _)
  compat x y he χ hχ := Int.ofNat_inj.mp <|
    (h.mult_order bk x hχ).trans ((h.compat_order hw x y he χ (fun z =>
      h.twist_ok z hχ)).trans (h.mult_order bk y hχ).symm)
  parity σ x χ hχ ha := by
    have q := parity Y h σ x χ ha hχ (h.twist_ok x hχ).1 (h.twist_ok x hχ).2
    rw [← h.mult_order bk x hχ] at q
    exact_mod_cast q

end Family

theorem proveCommon [LocalWDData] [AnalyticOrders]
    (hw : WDMatches) (bk : Central) (adm : AdmissibleSelmer)
    (parity : ParityTheorem) (hasse : HasseTheorem) : CommonTheorem := by
  intro E F H _ _ _ _ _ _ _ _ Y h
  obtain ⟨s,hs,unique⟩ := hasse Y.shadows (h.consistent hw bk adm parity)
  refine ⟨h, h.continuous, fun x _ => h.twist_ok x, ⟨s, hs⟩,
    fun _ _ ht hu => (unique _ ht).symm.trans (unique _ hu), fun t ht x χ hχ => ?_⟩
  rw [ht.mult_eq]
  exact h.mult_order bk x hχ

end OAI.NumberTheory.Langlands.BlochKato.Poly
