module


public import OAI.AlgebraicTopology.Winding.Cohomology
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Separation.Profinite
import Mathlib.Data.Rat.Encodable


noncomputable section

namespace OAI.AlgebraicTopology.Winding

open Cohomology.Rational Topology ConnectedComponents Cardinal

variable {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]

def rep (c : ConnectedComponents K) : K := (surjective_coe c).choose

lemma mk_rep (c : ConnectedComponents K) : ConnectedComponents.mk (rep c) = c :=
  (surjective_coe c).choose_spec

public section

/-- Evaluation at a component (equivalently at any representative point). -/
def ev (c : ConnectedComponents K) : Module.Dual ℚ (VSpace K) :=
  LocallyConstant.evalₗ ℚ (rep c)

lemma ev_mk (k : K) : ev (ConnectedComponents.mk k) = LocallyConstant.evalₗ ℚ k :=
  LinearMap.ext fun v ↦ v.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (coe_eq_coe'.mp (mk_rep _)) mem_connectedComponent

lemma ev_independent [CompactSpace K] [T2Space K] : LinearIndependent ℚ (ev (K := K)) := by
  classical
  rw [linearIndependent_iff']
  intro s f hf i hi
  obtain ⟨U, hU, hiU, hU'⟩ := compact_exists_isClopen_in_isOpen
    (s.erase i).finite_toSet.isClosed.isOpen_compl (x := i) (by simp)
  have hc := hU.preimage continuous_coe
  let v : VSpace K := LocallyConstant.charFn ℚ hc
  apply_fun (· v) at hf
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem i hi] at hf
  · have : ev i v = 1 := (LocallyConstant.charFn_eq_one _ _ hc).mpr
      (show ConnectedComponents.mk (rep i) ∈ U from (mk_rep i).symm ▸ hiU)
    simpa [this] using hf
  · intro j hj hji
    have : ev j v = 0 := (LocallyConstant.charFn_eq_zero _ _ hc).mpr fun h ↦
      hU' (show j ∈ U from (mk_rep j) ▸ h) (Finset.mem_erase.mpr ⟨hji, hj⟩)
    simp [this]

section

variable (K) [CompactSpace K] [T2Space K] [Finite (ConnectedComponents K)]

private def coords : VSpace K ≃ₗ[ℚ] (ConnectedComponents K → ℚ) where
  toFun v c := ev c v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f ∘ ConnectedComponents.mk,
    IsLocallyConstant.comp_continuous (fun _ ↦ isOpen_discrete _) continuous_coe⟩
  left_inv v := LocallyConstant.ext fun k ↦ DFunLike.congr_fun (ev_mk k) v
  right_inv f := funext fun c ↦ congrArg f (mk_rep c)

/-- For finitely many components, their indicator functions are a basis. -/
def indicators : Module.Basis (ConnectedComponents K) ℚ (VSpace K) :=
  (Pi.basisFun ℚ _).map (coords K).symm

lemma indicators_apply [DecidableEq (ConnectedComponents K)]
    (c : ConnectedComponents K) (k : K) :
    indicators K c k = if ConnectedComponents.mk k = c then 1 else 0 := by
  rw [indicators, Module.Basis.map_apply, Pi.basisFun_apply]
  exact Pi.single_apply ..

open scoped Classical in
def evBasis : Module.Basis (ConnectedComponents K) ℚ (Module.Dual ℚ (VSpace K)) :=
  (indicators K).dualBasis

lemma evBasis_apply (c : ConnectedComponents K) : evBasis K c = ev c := by
  classical
  ext v
  rw [evBasis, Module.Basis.dualBasis_apply, indicators, Module.Basis.map_repr,
    LinearEquiv.trans_apply, Pi.basisFun_repr]
  rfl

end

section

variable (K) [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  [Infinite (ConnectedComponents K)]

lemma rank_VSpace : Module.rank ℚ (VSpace K) = ℵ₀ := by
  apply le_antisymm
  · exact (rank_le_card _ _).trans (mk_le_aleph0_iff.mpr countable_lc)
  · by_contra! h
    have := Module.rank_lt_aleph0_iff.mp h
    exact @not_finite _ _ (ev_independent (K := K)).finite

lemma card_dual : #(Module.Dual ℚ (VSpace K)) = 𝔠 := by
  let b := Module.Free.chooseBasis ℚ (VSpace K)
  have : #ℚ = ℵ₀ := mk_eq_aleph0 _
  rw [mk_congr (b.constr (M' := ℚ) ℚ).symm.toEquiv, mk_arrow,
    b.mk_eq_rank'', rank_VSpace, this, lift_aleph0, lift_aleph0, aleph0_power_aleph0]

lemma rank_dual : Module.rank ℚ (Module.Dual ℚ (VSpace K)) = 𝔠 :=
  (rank_dual_eq_card_dual_of_aleph0_le_rank (rank_VSpace K).ge).trans (card_dual K)

end

namespace Complete

variable [CompactSpace K] [T2Space K] {f : K → C(X, UnitAddCircle)}
variable (h : Complete f)

/-- Classes given by evaluation at one viscosity per connected component. -/
def classes : ConnectedComponents K → H X 1 := h.dual.symm ∘ ev

omit [T2Space K] in
lemma classes_mk (k : K) : h.classes (ConnectedComponents.mk k) = evaluation f k := by
  rw [classes, Function.comp_apply, ev_mk, ← h.dual_evaluation, LinearEquiv.symm_apply_apply]

lemma independent : LinearIndependent ℚ h.classes :=
  ev_independent.map' h.dual.symm.toLinearMap (by simp)

/-- In the finite-component case, these classes are a basis. -/
def basis [Finite (ConnectedComponents K)] :
    Module.Basis (ConnectedComponents K) ℚ (H X 1) :=
  (evBasis K).map h.dual.symm

lemma basis_apply [Finite (ConnectedComponents K)] (c) : h.basis c = h.classes c := by
  rw [basis, Module.Basis.map_apply, evBasis_apply]; rfl

include h

lemma rank [Infinite (ConnectedComponents K)] [SecondCountableTopology K] :
    Module.rank ℚ (H X 1) = 𝔠 := by
  have e := h.dual.lift_rank_eq
  rw [rank_dual, lift_continuum] at e
  exact lift_inj.mp (e.trans lift_continuum.symm)

end Complete

end
end OAI.AlgebraicTopology.Winding


namespace OAI.AlgebraicTopology.Winding

open scoped Classical
open Set Filter Cardinal Topology Cohomology.Rational

variable {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
  {f : K → C(X, UnitAddCircle)}

public lemma Complete.cantor [CompactSpace K] [T2Space K] (h : Complete f)
    (e : K ≃ₜ (ℕ → Bool)) :
    #K = 𝔠 ∧ LinearIndependent ℚ (evaluation f) := by
  have hinj : Function.Injective (ConnectedComponents.mk (α := K)) :=
    fun a b hab ↦ e.injective (congrArg (e.continuous.connectedComponentsLift) hab)
  refine ⟨?_, ?_⟩
  · simpa [mk_arrow] using (lift_mk_eq.{_, _, 0}).mpr ⟨e.toEquiv⟩
  · rw [← show h.classes ∘ ConnectedComponents.mk = evaluation f from funext h.classes_mk]
    exact h.independent.comp _ hinj

/-- K consists of a convergent sequence of distinct points and its limit. -/
@[expose] public def SequenceLimit (l : K) : Prop :=
  ∃ u : ℕ → K, Function.Injective u ∧ Tendsto u atTop (𝓝 l) ∧ ∀ k, k = l ∨ k ∈ range u

namespace SequenceLimit

variable {l : K} (h : SequenceLimit l)

public lemma eventual {u : ℕ → K} (hu : Tendsto u atTop (𝓝 l)) (v : VSpace K) :
    ∀ᶠ n in atTop, v (u n) = v l :=
  hu.eventually (v.isLocallyConstant.eventually_eq l)

include h

public lemma countable : Countable K := by
  obtain ⟨u, -, -, h⟩ := h
  exact countable_univ_iff.mp (((countable_range u).insert l).mono fun k _ ↦ h k)

public lemma infinite : Infinite K := by
  obtain ⟨u, hu, -⟩ := h
  exact Infinite.of_injective _ hu

lemma cofin : cofinite ≤ 𝓝 l := by
  obtain ⟨u, -, hu, hr⟩ := h
  intro s hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (eventually_mem_set.mpr hs))
  refine mem_cofinite.mpr (((finite_Iio N).image u).subset ?_)
  intro k hk
  rcases hr k with rfl|⟨n, rfl⟩
  · exact (hk (mem_of_mem_nhds hs)).elim
  · exact ⟨n, lt_of_not_ge fun h ↦ hk (hN n h), rfl⟩

variable [T2Space K]

lemma lc (v : K → ℚ) (hv : ∀ᶠ k in cofinite, v k = v l) : IsLocallyConstant v := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro k
  rw [← nhdsNE_sup_pure, eventually_sup]
  refine ⟨?_, by simp⟩
  by_cases hk : k = l
  · subst k
    exact hv.filter_mono (nhdsNE_le_cofinite l)
  · rw [show 𝓝[≠] k = ⊥ from le_bot_iff.mp <|
      disjoint_nhds_nhds.mpr hk nhdsWithin_le_nhds ((nhdsNE_le_cofinite k).trans h.cofin)]
    simp

def equiv : VSpace K ≃ₗ[ℚ] K →₀ ℚ where
  toFun v := Finsupp.ofSupportFinite
    (fun k ↦ if k = l then v l else v k - v l) (by
      change ∀ᶠ k in cofinite, (if k = l then v l else v k - v l) = 0
      filter_upwards [(v.isLocallyConstant.eventually_eq l).filter_mono h.cofin,
        eventually_cofinite_ne l] with k hk hne
      rw [ite_eq_right hne, sub_eq_zero]; exact hk)
  map_add' _ _ := by ext; simp; split <;> abel
  map_smul' _ _ := by ext; simp; split <;> ring
  invFun c := ⟨fun k ↦ if k = l then c l else c k + c l, h.lc _ (by
    filter_upwards [show ∀ᶠ k in cofinite, c k = 0 from c.hasFiniteSupport]
      with k hk
    simp [hk])⟩
  left_inv v := LocallyConstant.ext fun k ↦ by
    by_cases e : k = l <;> simp [e]
  right_inv c := Finsupp.ext fun k ↦ by
    by_cases e : k = l <;> simp [e]

/-- Coordinates given by the value at l and finitely supported deviations. -/
public def basis : Module.Basis K ℚ (VSpace K) := .ofRepr h.equiv

public lemma basis_repr (v : VSpace K) (k : K) :
    h.basis.repr v k = if k = l then v l else v k - v l := by
  rfl

public lemma components_infinite [CompactSpace K] : Infinite (ConnectedComponents K) := by
  have := h.infinite
  by_contra! hfin
  have e : #K = #(ConnectedComponents K) :=
    h.basis.mk_eq_rank''.trans (indicators K).mk_eq_rank''.symm
  exact (aleph0_le_mk K).not_gt (e.trans_lt (mk_lt_aleph0_iff.mpr hfin))

end SequenceLimit

public section

namespace Complete

variable [CompactSpace K] [T2Space K] (h : Complete f) {l : K} (hl : SequenceLimit l)

/-- Arbitrary weights give arbitrary cohomology classes. -/
def weights : (K → ℚ) ≃ₗ[ℚ] H X 1 :=
  (hl.basis.constr ℚ).trans h.dual.symm

lemma weights_apply (g : K → ℚ) (v : VSpace K) :
    h.dual (h.weights hl g) v = (hl.basis.repr v).sum fun k a ↦ a * g k := by
  rw [weights, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    Module.Basis.constr_apply]
  rfl

include h hl in
lemma sequence_rank [SecondCountableTopology K] : Module.rank ℚ (H X 1) = 𝔠 :=
  have := hl.components_infinite
  h.rank

end Complete

end

end OAI.AlgebraicTopology.Winding
