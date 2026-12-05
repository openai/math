module
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import OAI.Analysis.Fredholm.IndexAlgebra
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Local behavior of Fredholm operators

Finite augmentations, splittings, parametrices, openness.
-/

noncomputable section
public section

namespace OAI.Analysis.Fredholm

open _root_.ContinuousLinearMap

open Module Function

variable {E F G E' F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {L : E →L[ℝ] F} {M : F →L[ℝ] G} {L' : E' →L[ℝ] F'}
  {p : E →L[ℝ] E'} {q : F →L[ℝ] F'}

open Filter Topology

/-- There is a bounded column presenting the cokernel bijectively. -/
theorem exists_minimal_column
    (h : FiniteDimensional ℝ (F ⧸ L.range)) :
    ∃ (n : ℕ) (C : (Fin n → ℝ) →L[ℝ] F),
    Bijective (fun v => L.range.mkQ (C v)) := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective L.range.mkQ
    (LinearMap.range_eq_top.mpr L.range.mkQ_surjective)
  let e := (Module.finBasis ℝ (F ⧸ L.range)).equivFun.symm
  let C := (s.comp e.toLinearMap).toContinuousLinearMap
  refine ⟨_, C, ?_⟩
  have hc : (fun v => L.range.mkQ (C v)) = e := by
    exact funext fun v => LinearMap.congr_fun hs (e v)
  exact hc.symm ▸ e.bijective

theorem surjective_coprod_iff (C : G →L[ℝ] F) :
    Surjective (L.coprod C) ↔ Surjective (fun v => L.range.mkQ (C v)) := by
  constructor
  · intro h y
    obtain ⟨y, rfl⟩ := L.range.mkQ_surjective y
    obtain ⟨⟨x, v⟩, rfl⟩ := h y
    refine ⟨v, ?_⟩
    change _ = L.range.mkQ (L x + C v)
    have : L.range.mkQ (L x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    rw [map_add, this, zero_add]
  · intro h y
    obtain ⟨v, hv⟩ := h (L.range.mkQ y)
    dsimp only at hv
    have hz : L.range.mkQ (y - C v) = 0 := by rw [map_sub, hv, sub_self]
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero L.range).mp hz
    change L x = _ at hx
    exact ⟨(x, v), show L x + C v = y by rw [hx, sub_add_cancel]⟩

theorem IsFredholm.exists_column (h : L.IsFredholm) :
    ∃ (n : ℕ) (C : (Fin n → ℝ) →L[ℝ] F), Surjective (L.coprod C) := by
  obtain ⟨n, C, hC⟩ := exists_minimal_column h.cok_finiteDimensional
  exact ⟨n, C, (surjective_coprod_iff _).mpr hC.surjective⟩

theorem exists_ker_retraction (h : FiniteDimensional ℝ L.ker) :
    ∃ R : E →L[ℝ] L.ker, ∀ x : L.ker, R x = x :=
  Submodule.ClosedComplemented.of_finiteDimensional _

theorem IsFredholm.exists_row (h : L.IsFredholm) :
    ∃ (n : ℕ) (R : E →L[ℝ] (Fin n → ℝ)), Bijective (fun x : L.ker => R x) := by
  have := h.ker_finiteDimensional
  let e := (Module.finBasis ℝ L.ker).equivFun
  obtain ⟨R, hR⟩ := exists_ker_retraction (L := L) this
  refine ⟨_, e.toLinearMap.toContinuousLinearMap.comp R, ?_⟩
  change Bijective (fun x : L.ker => e (R x))
  simpa only [hR] using e.bijective

theorem bijective_prod_iff (R : E →L[ℝ] G) :
    Bijective (L.prod R) ↔ Surjective L ∧ Bijective (fun x : L.ker => R x) := by
  constructor
  · intro h
    constructor
    · intro y
      obtain ⟨x, hx⟩ := h.surjective (y, 0)
      exact ⟨x, congrArg Prod.fst hx⟩
    constructor
    · intro x y e
      exact Subtype.ext (h.injective (Prod.ext
        ((show L x = 0 from x.property).trans (show L y = 0 from y.property).symm) e))
    · intro v
      obtain ⟨x, hx⟩ := h.surjective (0, v)
      exact ⟨⟨x, congrArg Prod.fst hx⟩, congrArg Prod.snd hx⟩
  · rintro ⟨hs, h⟩
    constructor
    · refine (injective_iff_map_eq_zero _).mpr ?_
      intro x hx
      have : (⟨x, congrArg Prod.fst hx⟩ : L.ker) = 0 := by
        apply h.injective
        exact (congrArg Prod.snd hx).trans (map_zero R).symm
      exact congrArg Subtype.val this
    · rintro ⟨y, v⟩
      obtain ⟨x, rfl⟩ := hs y
      obtain ⟨w, hw⟩ := h.surjective (v - R x)
      change R w = _ at hw
      refine ⟨w.val + x, Prod.ext ?_ ?_⟩
      · change L (w.val + x) = L x
        rw [map_add, show L w = 0 from w.property, zero_add]
      · change R (w.val + x) = v
        rw [map_add, hw, sub_add_cancel]

section
variable {X : Type*} {l : Filter X} {f : X → E →L[ℝ] F}

theorem clmCompBlock {g : X → F →L[ℝ] G}
    (hg : Tendsto g l (𝓝 M)) (hf : Tendsto f l (𝓝 L)) :
    Tendsto (fun x => (g x).comp (f x)) l (𝓝 (M.comp L)) := by
  have c : Continuous (fun z : (F →L[ℝ] G) × (E →L[ℝ] F) => z.1.comp z.2) :=
    continuous_fst.clm_comp continuous_snd
  exact (c.tendsto (M, L)).comp (hg.prodMk_nhds hf)

theorem clmProdBlock {g : X → E →L[ℝ] G} {N : E →L[ℝ] G}
    (hf : Tendsto f l (𝓝 L)) (hg : Tendsto g l (𝓝 N)) :
    Tendsto (fun x => (f x).prod (g x)) l (𝓝 (L.prod N)) :=
  ((prodL ℝ).continuous.tendsto (L, N)).comp (hf.prodMk_nhds hg)

theorem clmCoprodBlock {g : X → G →L[ℝ] F} {N : G →L[ℝ] F}
    (hf : Tendsto f l (𝓝 L)) (hg : Tendsto g l (𝓝 N)) :
    Tendsto (fun x => (f x).coprod (g x)) l (𝓝 (L.coprod N)) :=
  (clmCompBlock hf (tendsto_const_nhds (x := fst ℝ E G))).add
    (clmCompBlock hg (tendsto_const_nhds (x := snd ℝ E G)))

end

variable [CompleteSpace E] [CompleteSpace F]

theorem bijective_isInvertible_real (h : Bijective L) : L.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h.injective)
    (LinearMap.range_eq_top.mpr h.surjective), rfl⟩

theorem bijective_eventually (h : Bijective L) :
    ∀ᶠ L' : E →L[ℝ] F in 𝓝 L, Bijective L' := by
  have o : IsOpen {L' : E →L[ℝ] F | L'.IsInvertible} := ContinuousLinearEquiv.isOpen
  have n : ∀ᶠ L' : E →L[ℝ] F in 𝓝 L, L'.IsInvertible := o.mem_nhds (bijective_isInvertible_real h)
  exact n.mono fun _ hx => hx.bijective

theorem IsFredholm.eventually_all_of_surjective (h : L.IsFredholm) (hs : Surjective L) :
    ∀ᶠ L' : E →L[ℝ] F in 𝓝 L, Surjective L' ∧ L'.IsFredholm ∧ L'.index = L.index := by
  obtain ⟨n, R, hR⟩ := h.exists_row
  have b : Bijective (L.prod R) := (bijective_prod_iff R).mpr ⟨hs, hR⟩
  filter_upwards [(clmProdBlock tendsto_id tendsto_const_nhds).eventually
      (bijective_eventually b)] with L' b'
  change Bijective (L'.prod R) at b'
  have hf' := (isFredholm_prod_iff R).mp (isFredholm_of_bijective b')
  refine ⟨((bijective_prod_iff R).mp b').1, hf', ?_⟩
  have i := index_of_bijective b
  have j := index_of_bijective b'
  rw [h.index_prod] at i
  rw [hf'.index_prod] at j
  omega

theorem IsFredholm.eventually_surjective (h : L.IsFredholm) (hs : Surjective L) :
    ∀ᶠ L' : E →L[ℝ] F in 𝓝 L, Surjective L' :=
  (h.eventually_all_of_surjective hs).mono fun _ hx => hx.1

/-- Fredholmness is open, index locally constant. -/
theorem IsFredholm.eventually (h : L.IsFredholm) :
    ∀ᶠ L' : E →L[ℝ] F in 𝓝 L, L'.IsFredholm ∧ L'.index = L.index := by
  obtain ⟨n, C, hC⟩ := h.exists_column
  filter_upwards [(clmCoprodBlock tendsto_id tendsto_const_nhds).eventually
    ((h.coprod C).eventually_all_of_surjective hC)] with L' h'
  dsimp only [_root_.id] at h'
  have hf' := (isFredholm_coprod_iff C).mp h'.2.1
  have hi := h'.2.2
  rw [h.index_coprod, hf'.index_coprod] at hi
  exact ⟨hf', by omega⟩

theorem isOpen_isFredholm : IsOpen {L : E →L[ℝ] F | L.IsFredholm} :=
  isOpen_iff_mem_nhds.mpr fun _ (hL : IsFredholm _) =>
    hL.eventually.mono fun _ h => h.1

theorem IsFredholm.continuousAt_index (h : L.IsFredholm) : ContinuousAt index L :=
  tendsto_const_nhds.congr' (h.eventually.mono fun _ h => h.2.symm)

theorem index_constantOn
    {X : Type*} [TopologicalSpace X] {f : X → E →L[ℝ] F} {s : Set X}
    (hs : IsPreconnected s) (hc : ContinuousOn f s)
    (hf : ∀ x ∈ s, (f x).IsFredholm) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    (f x).index = (f y).index := by
  have c : ContinuousOn (fun x => (f x).index) s :=
    fun x h => (hf x h).continuousAt_index.comp_continuousWithinAt (hc x h)
  exact (hs.image _ c).subsingleton ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

theorem index_constant
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → E →L[ℝ] F}
    (hc : Continuous f) (hf : ∀ x, (f x).IsFredholm) (x y : X) :
    (f x).index = (f y).index :=
  index_constantOn isPreconnected_univ hc.continuousOn (fun x _ => hf x)
    (Set.mem_univ x) (Set.mem_univ y)

theorem IsFredholm.exists_rightInverse (h : L.IsFredholm) (hs : Surjective L) :
    ∃ R : F →L[ℝ] E, ∀ y, L (R y) = y := by
  obtain ⟨n, S, hS⟩ := h.exists_row
  obtain ⟨e, he⟩ := bijective_isInvertible_real ((bijective_prod_iff S).mpr ⟨hs, hS⟩)
  refine ⟨e.symm.toContinuousLinearMap.comp (inl ..), fun y => ?_⟩
  have : L.prod S (e.symm (y, 0)) = (y, 0) := he ▸ e.apply_symm_apply _
  exact congrArg Prod.fst this

theorem IsFredholm.exists_regular (h : L.IsFredholm) :
    ∃ R : F →L[ℝ] E, ∀ x, L (R (L x)) = L x := by
  obtain ⟨n, C, hC⟩ := exists_minimal_column h.cok_finiteDimensional
  obtain ⟨R, hR⟩ := (h.coprod C).exists_rightInverse
    ((surjective_coprod_iff _).mpr hC.surjective)
  refine ⟨(fst ..).comp R, fun x => ?_⟩
  have he : L (R (L x)).1 + C (R (L x)).2 = L x := hR _
  have hd : L.range.mkQ (C (R (L x)).2) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨x - (R (L x)).1, show L _ = _ by rw [map_sub]; exact sub_eq_of_eq_add' he.symm⟩
  have hz : (R (L x)).2 = 0 := hC.injective (by simpa using hd)
  rw [hz, map_zero, add_zero] at he
  exact he

theorem IsFredholm.exists_leftInverse (h : L.IsFredholm) (hi : Injective L) :
    ∃ R : F →L[ℝ] E, ∀ x, R (L x) = x := by
  obtain ⟨R, hR⟩ := h.exists_regular
  exact ⟨R, fun x => hi (hR x)⟩

theorem IsFredholm.isClosed_range (h : L.IsFredholm) : IsClosed (L.range : Set F) := by
  obtain ⟨R, hR⟩ := h.exists_regular
  have : (L.range : Set F) = {y | L (R y) = y} :=
    Set.ext fun y => ⟨by rintro ⟨x, rfl⟩; exact hR x, fun e => ⟨_, e⟩⟩
  rw [this]; exact isClosed_eq (L.comp R).continuous continuous_id

theorem IsFredholm.parametrix (h : L.IsFredholm) :
    ∃ R : F →L[ℝ] E, FiniteDimensional ℝ (L.comp R - .id ℝ F).range ∧
      FiniteDimensional ℝ (R.comp L - .id ℝ E).range := by
  obtain ⟨R, hR⟩ := h.exists_regular
  refine ⟨R, ?_, ?_⟩
  · have := h.cok_finiteDimensional
    let A := L.comp R - .id ℝ F
    apply FiniteDimensional.of_injective (L.range.mkQ.comp A.range.subtype)
    rw [injective_iff_map_eq_zero]
    rintro ⟨_, y, rfl⟩ hy
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero L.range).mp hy
    change L x = L (R y) - y at hx
    have he : L x = 0 := by
      calc L x = L (R (L x)) := (hR x).symm
           _ = 0 := by rw [hx, map_sub, map_sub, hR, sub_self]
    exact Subtype.ext (hx.symm.trans he)
  · have := h.ker_finiteDimensional
    apply Submodule.finiteDimensional_of_le (S₂ := L.ker)
    rintro _ ⟨x, rfl⟩
    change L (R (L x) - x) = 0
    rw [map_sub, hR, sub_self]

theorem IsFredholm.eventually_injective (h : L.IsFredholm) (hi : Injective L) :
    ∀ᶠ L' : E →L[ℝ] F in 𝓝 L, Injective L' := by
  obtain ⟨R, hR⟩ := h.exists_leftInverse hi
  have b : Bijective (R.comp L) := by
    have : R.comp L = .id .. := ContinuousLinearMap.ext hR
    rw [this]
    exact bijective_id
  filter_upwards [(clmCompBlock tendsto_const_nhds tendsto_id).eventually
    (bijective_eventually b)] with L' h'
  exact fun _ _ e => h'.injective (congrArg R e)

end OAI.Analysis.Fredholm

namespace ContinuousLinearMap

export OAI.Analysis.Fredholm
  (exists_minimal_column surjective_coprod_iff exists_ker_retraction bijective_prod_iff
    bijective_isInvertible_real bijective_eventually isOpen_isFredholm index_constantOn
    index_constant)

end ContinuousLinearMap

namespace ContinuousLinearMap.IsFredholm

export OAI.Analysis.Fredholm.IsFredholm
  (exists_column exists_row eventually_all_of_surjective eventually_surjective eventually
    continuousAt_index exists_rightInverse exists_regular exists_leftInverse isClosed_range
    parametrix eventually_injective)

end ContinuousLinearMap.IsFredholm

namespace Filter.Tendsto

export OAI.Analysis.Fredholm (clmCompBlock clmProdBlock clmCoprodBlock)

end Filter.Tendsto
