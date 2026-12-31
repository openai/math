module

public import OAI.NumberTheory.Langlands.FlathBasic
public import OAI.NumberTheory.Langlands.HilbRep.ASmooth
public import OAI.NumberTheory.Langlands.HilbRep.LocalSmooth
public import Mathlib.Analysis.LocallyConvex.Barrelled
import OAI.NumberTheory.Langlands.HilbRep.Smoothing
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import OAI.NumberTheory.Langlands.HilbRep.SmBasic
import OAI.NumberTheory.Langlands.MGL.Topology
import OAI.Topology.Langlands.TotallyDisconnected
import OAI.LieTheory.Langlands.Ops
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-!
# Smooth pure vectors in Flath factorization
-/

@[expose] public section

noncomputable section

open Filter Topology Function

namespace OAI.NumberTheory.Langlands

open Langlands

namespace HilbRep

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {n : ℕ}
  (π : HilbRep (MGL n K))

theorem dense_localSmooth : Dense (π.localSmooth : Set π) := by
  rcases LocalFld.dichotomy (K := K) with h|h
  · rw [localSmooth_arch]
    exact π.denseRange_sVal
  · rw [localSmooth_nonarch]
    exact π.dense_smSub

theorem exists_mem_localSmooth_norm_one [Nontrivial π] :
    ∃ x ∈ π.localSmooth, ‖x‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : π)
  obtain ⟨y, hy, hm⟩ := mem_closure_iff.mp (π.dense_localSmooth x)
    {y | y ≠ 0} (isOpen_ne_fun continuous_id continuous_const) hx
  have hn := norm_ne_zero_iff.mpr hy
  refine ⟨_, π.localSmooth.smul_mem (‖y‖⁻¹ : ℂ) hm, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg y), inv_mul_cancel₀ hn]

end HilbRep

open _root_.NumberField Langlands.MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

namespace FlathData

open LieTheory LieTheory.Langlands

variable {π : HilbDual (MGL n (Adele F))} (p : FlathData π)

lemma eventually_base_localSmooth :
    ∀ᶠ v in cofinite, p.base v ∈ (π.loc v).rep.localSmooth := by
  rw [Place.eventually_iff_finite]
  filter_upwards [Place.eventually_iff_finite.mp p.eventually_base] with v hv
  rw [HilbRep.localSmooth_nonarch]
  exact (π.loc v).rep.fixed_le_smSub (isOpen_maxK ..) hv

lemma exists_good_smooth :
    ∃ x, p.Good x ∧ (∀ v, x v ∈ (π.loc v).rep.localSmooth) ∧
      (∀ v, ‖x v‖ = 1) ∧ p.pure x ≠ 0 := by
  classical
  choose y hy hn using fun v => (π.loc v).rep.exists_mem_localSmooth_norm_one
  let x v := if p.base v ∈ (π.loc v).rep.localSmooth then p.base v else y v
  have h : p.Good x := p.eventually_base_localSmooth.mono fun _ h => ite_eq_left h
  have hu (v) : ‖x v‖ = 1 := by
    unfold x
    split
    · exact p.norm_base v
    · exact hn v
  refine ⟨x, h, fun v => ?_, hu, norm_ne_zero_iff.mp ?_⟩
  · unfold x
    split
    · assumption
    · exact hy v
  · simp [p.norm_pure h, hu]

private lemma eventually_act_eq {x : π.loc.Vectors} (h : p.Good x)
    (hx : ∀ v, x v ∈ (π.loc v).rep.localSmooth) :
    ∀ᶠ k : FinGL n F in 𝓝 1, ∀ v, (π.loc v).rep.ρ (MGL.eval v k) (x v) = x v := by
  let P (v) (k : FinGL n F) := (π.loc v).rep.ρ (MGL.eval v k) (x v) = x v
  have hp : ∀ᶠ z in 𝓝 1 ×ˢ cofinite, P z.2 z.1 := by
    unfold Good at h
    filter_upwards [eventually_maxK_prod (continuous_subtype_val.tendsto (1 : FinGL n F)),
      tendsto_snd.eventually h, tendsto_snd.eventually p.eventually_base] with z hm he hb
    unfold P
    exact (congrArg _ he).trans ((hb _ hm).trans he.symm)
  obtain ⟨s, hs, t, ht, hh⟩ := mem_prod_iff.mp hp
  have hv (v) : ∀ᶠ k in 𝓝 1, P v k := by
    cases v with
    | infinite v =>
      exact Eventually.of_forall fun k => by
        unfold P
        rw [mem_finGL.mp k.property v, HilbRep.ρ_one]
    | finite v =>
      have hm := hx v
      rw [HilbRep.localSmooth_nonarch, HilbRep.mem_smSub] at hm
      have ht : Tendsto (fun k : FinGL n F => MGL.eval v.toPlace k.val) (𝓝 1) (𝓝 1) := by
        simpa [Function.comp_def] using
          ((MGL.continuous_eval v.toPlace).comp continuous_subtype_val).tendsto (1 : FinGL n F)
      exact ht.eventually hm
  have he : ∀ᶠ k in 𝓝 1, ∀ v ∈ tᶜ, P v k := (eventually_all_finite ht).mpr (fun v _ => hv v)
  filter_upwards [hs, he] with k hk he v
  by_cases hvt : v ∈ t
  · exact hh (show (k,v) ∈ s ×ˢ t from ⟨hk,hvt⟩)
  · exact he v hvt

/-- Replace the archimedean components. -/
def withInfinity (x : π.loc.Vectors) (y : ∀ v : InfinitePlace F, (π.loc v).rep) :
    π.loc.Vectors
  | .finite v => x v
  | .infinite v => y v

open scoped Classical in
private lemma withInfinity_update [DecidableEq (InfinitePlace F)]
    (x : π.loc.Vectors) (y) (v : InfinitePlace F) (z) :
    withInfinity x (update y v z) = update (withInfinity x y) v.toPlace z := by
  funext w
  cases w with
  | finite w =>
    rw [update_of_ne (by intro h; cases h)]
    rfl
  | infinite w =>
    by_cases hw : w = v
    · subst w
      exact (update_self ..).trans (update_self v.toPlace _ (withInfinity x y)).symm
    · rw [update_of_ne (mt Place.infinite_inj.mp hw)]
      exact update_of_ne hw ..

lemma exists_continuousMultilinearMap_withInfinity {x} (h : p.Good x) :
    ∃ T : ContinuousMultilinearMap ℂ (fun v : InfinitePlace F => (π.loc v).rep) π.rep,
      ∀ y, T y = p.pure (withInfinity x y) := by
  classical
  let T : MultilinearMap ℂ (fun v : InfinitePlace F => (π.loc v).rep) π.rep :=
    { toFun := fun y => p.pure (withInfinity x y)
      map_update_add' := by intros; simp only [withInfinity_update, p.pure.map_update_add]
      map_update_smul' := by intros; simp only [withInfinity_update, p.pure.map_update_smul] }
  obtain ⟨s, hs⟩ := h.exists_finset
  let t := Finset.univ.map (⟨Place.infinite, fun _ _ => Place.infinite.inj⟩ : InfinitePlace F ↪ Place F)
  have ht (v : InfinitePlace F) : v.toPlace ∈ t :=
    Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩
  refine ⟨⟨T, T.continuous_of_bound (∏ v ∈ s \ t, ‖x v‖) (fun y => ?_)⟩, fun _ => rfl⟩
  change ‖p.pure (withInfinity x y)‖ ≤ _
  have he (v : Place F) (hv : v ∉ t) : withInfinity x y v = x v := by
    cases v with
    | finite v => rfl
    | infinite v => exact (hv (ht v)).elim
  have htail (v) (hv : v ∉ s \ t ∪ t) : withInfinity x y v = p.base v := by
    have hnt : v ∉ t := fun hm => hv (Finset.mem_union_right _ hm)
    rw [he v hnt]
    exact hs v (fun hm => hv (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hm, hnt⟩)))
  rw [p.norm_pure_of_tail _ htail, Finset.prod_union Finset.sdiff_disjoint]
  apply le_of_eq
  congr 1
  · exact Finset.prod_congr rfl fun v hv => congrArg _ (he v (Finset.mem_sdiff.mp hv).2)
  · rw [Finset.prod_map]
    rfl

lemma pure_mem_aVal {x} (hx : ∀ v, x v ∈ (π.loc v).rep.localSmooth) :
    p.pure x ∈ π.rep.aVal.range := by
  by_cases h : p.Good x
  swap
  · rw [p.pure_bad h]
    exact Submodule.zero_mem _
  obtain ⟨T, hT⟩ := p.exists_continuousMultilinearMap_withInfinity h
  let y (g : ArchGL n F) (v : InfinitePlace F) := (π.loc v).rep.ρ (g v) (x v)
  have hy : Smooth y := by
    refine isC_pi.mpr fun v => ?_
    have hm := hx v
    rw [HilbRep.localSmooth_arch] at hm
    obtain ⟨a, ha⟩ := hm
    unfold y
    rw [← ha]
    let φ : ArchGL n F →ₜ* MGL n v.Comp :=
      ⟨Pi.evalMonoidHom (fun v : InfinitePlace F => MGL n v.Comp) v, continuous_apply v⟩
    exact a.property.comp_hom φ
  have he (g) : π.rep.arch.ρ g (p.pure x) = T (y g) := by
    change π.rep.ρ (ofArch g) (p.pure x) = _
    rw [ρ_pure, hT]
    apply congrArg _
    funext v
    cases v with
    | infinite v => rfl
    | finite v => exact (π.loc v).rep.ρ_one (x v)
  have hs : Smooth (fun g => π.rep.arch.ρ g (p.pure x)) := by
    rw [funext he]
    exact hy.postcomp (T.restrictScalars ℝ).contDiff
  refine ⟨⟨⟨_, hs⟩, π.rep.mem_aSub.mpr ?_⟩, rfl⟩
  exact (p.eventually_act_eq h hx).mono fun k hk =>
    (p.ρ_pure _ x).trans (congrArg _ (funext hk))

end FlathData

namespace HilbRep

variable (π : HilbRep (MGL n (Adele F)))
  {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [ContinuousSMul ℂ E]

lemma exists_aSmooth_lift [BarrelledSpace ℂ E] (T : E →L[ℂ] π)
    (h : ∀ v, T v ∈ π.aVal.range) :
    ∃ L : E →L[ℂ] π.ASmooth, ∀ v, π.aVal (L v) = T v := by
  choose L hL using h
  obtain ⟨S, hS⟩ := π.arch.exists_smooth_lift T fun v => by
    rw [← hL v]
    exact (L v).val.property
  have he (v) : S v = (L v).val := Smooth.ext ((hS v).trans (hL v).symm)
  exact ⟨S.codRestrict π.aSub fun v => by rw [he]; exact (L v).property, hS⟩

lemma exists_aLevel_forall_mem [BaireSpace E] (L : E →L[ℂ] π.ASmooth)
    (h : ∀ v, ∃ m, m ≠ 0 ∧ L v ∈ π.aLevel m) :
    ∃ m, m ≠ 0 ∧ ∀ v, L v ∈ π.aLevel m := by
  let S (m : {m : ℕ // m ≠ 0}) := (π.aLevel m).comap L.toLinearMap
  have hc (m) : IsClosed (S m : Set E) :=
    (π.isClosed_fixed _).preimage (π.aVal.comp L).continuous
  have hu : ⋃ m, (S m : Set E) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x => ?_
    obtain ⟨m, hm, hx⟩ := h x
    exact Set.mem_iUnion.mpr ⟨⟨m, hm⟩, hx⟩
  obtain ⟨m, hm⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  have ht := (S m).eq_top_of_nonempty_interior' hm
  exact ⟨m, m.property, fun v => show v ∈ S m from ht.ge Submodule.mem_top⟩

end HilbRep

namespace FlathData

variable {π : HilbDual (MGL n (Adele F))} (p : FlathData π)
  [DecidableEq (Place F)]

lemma exists_pure_update_aSmooth {x : π.loc.Vectors}
    (hx : ∀ v, x v ∈ (π.loc v).rep.localSmooth) (v : InfinitePlace F) :
    ∃ L : (π.loc v).rep.Smooth →L[ℂ] π.rep.ASmooth,
      ∀ y, π.rep.aVal (L y) = p.pure (update x v.toPlace y.val) := by
  refine π.rep.exists_aSmooth_lift ((p.slice x v).comp (π.loc v).rep.sVal)
    (fun y => p.pure_mem_aVal (x := update x v.toPlace y.val) ?_)
  intro w
  by_cases hw : w = v.toPlace
  · subst w
    rw [update_self]
    exact (π.loc v).rep.sVal_mem_localSmooth y
  · rw [update_of_ne hw]
    exact hx w

lemma exists_pure_update_aLevel (h : ∀ z, ∃ m, m ≠ 0 ∧ z ∈ π.rep.aLevel m)
    {x : π.loc.Vectors} (hx : ∀ v, x v ∈ (π.loc v).rep.localSmooth) (v : InfinitePlace F) :
    ∃ m, m ≠ 0 ∧ ∃ L : (π.loc v).rep.Smooth →L[ℂ] π.rep.aLevel m,
      ∀ y, π.rep.aVal (L y) = p.pure (update x v.toPlace y.val) := by
  obtain ⟨L, hL⟩ := p.exists_pure_update_aSmooth hx v
  obtain ⟨m, hm, hh⟩ := π.rep.exists_aLevel_forall_mem L (fun _ => h _)
  exact ⟨m, hm, L.codRestrict _ hh, hL⟩

end FlathData

end OAI.NumberTheory.Langlands
