module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fredholm.WaveSpectralFredholmDefs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach -- internal
import Mathlib.Analysis.Normed.Operator.Banach -- internal
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension -- internal
import Mathlib.Analysis.RCLike.Lemmas -- internal
import Mathlib.Analysis.Normed.Ring.Units -- internal
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps -- internal
import Mathlib.Analysis.Normed.Module.HahnBanach -- internal
import Mathlib.Analysis.Normed.Group.Quotient -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Fredholm theory via borders

A Fredholm operator can be bordered (finite rows and columns) to
an isomorphism. Conversely, given such a border, both kernel and
cokernel are isomorphic to those of a finite dimensional operator:
the opposite corner of the inverse border. This proves Fredholm
with index the number of added rows minus the number of added columns
(`of_border`). Borders compose (just rewire products), and a border
persists for all nearby operators. Thus composition and openness at
constant index.

We also prove the compact-parametrix criterion. Combined with openness
this gives invariance of the index under compact perturbation. Finally,
finite-dimensional linear algebra for constructing corrections via
prescribed rank-one operators.

See `Fredholm` API (`comp`, `prodMap`, `eventually`, `of_parametrix`,
`parametrix`, `add_compact`, `prod`, `coprod`, `correct`, `correct_dense`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fredholm

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Filter
open scoped Topology

open Function

variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {A : E →L[𝕜] F} {i j : ℤ}

/-! ## Basic facts -/

public theorem of_bijective (h : Bijective A) : Fredholm A 0 := /-impl-/ by
  have hk : A.ker = ⊥ := LinearMap.ker_eq_bot.mpr h.1
  have : Subsingleton (F ⧸ A.range) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr h.2)
  refine ⟨by rw [h.2.range_eq]; exact isClosed_univ, hk.symm ▸ inferInstance, inferInstance, ?_⟩
  rw [hk, Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton, sub_self]

public theorem id : Fredholm (ContinuousLinearMap.id 𝕜 E) 0 := /-impl-/ by
  exact of_bijective Function.bijective_id

public theorem surjective_iff (h : Fredholm A i) :
    Surjective A ↔ (Module.finrank 𝕜 A.ker : ℤ) ≤ i := /-impl-/ by
  have := h.finite_quot
  rw [show Surjective A ↔ A.range = ⊤ from LinearMap.range_eq_top.symm,
    ← Submodule.Quotient.subsingleton_iff, ← Module.finrank_zero_iff (R := 𝕜), ← h.index]
  omega

public theorem injective_iff_surjective (h : Fredholm A 0) :
    Injective A ↔ Surjective A := /-impl-/ by
  have := h.finite_ker
  rw [h.surjective_iff, show Injective A ↔ A.ker = ⊥ from LinearMap.ker_eq_bot.symm,
    ← Submodule.finrank_eq_zero]
  omega

public theorem finiteDimension [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] :
    Fredholm A ((Module.finrank 𝕜 E : ℤ) - Module.finrank 𝕜 F) := /-impl-/ by
  refine ⟨A.range.closed_of_finiteDimensional, inferInstance, inferInstance, ?_⟩
  have := A.range.finrank_quotient_add_finrank
  have := A.toLinearMap.finrank_range_add_finrank_ker
  omega

open ContinuousLinearMap Module

/-! ## Characterization by borders -/

-- begin internal

/-- Kernel identification when vectors in the kernel are in linear
bijection with vectors in another kernel. -/
theorem ker_aux (f : E →L[𝕜] H) (C : H →ₗ[𝕜] G)
    (hs : ∀ h, (∃ x, A x = 0 ∧ f x = h) ↔ C h = 0)
    (hi : ∀ x, A x = 0 → f x = 0 → x = 0) :
    Nonempty (A.ker ≃ₗ[𝕜] C.ker) := by
  let L := (f.toLinearMap.comp A.ker.subtype).codRestrict C.ker
    fun x => (hs _).mp ⟨x, x.property, rfl⟩
  refine ⟨LinearEquiv.ofBijective L ⟨?_, ?_⟩⟩
  · exact (injective_iff_map_eq_zero L).mpr fun x hx =>
      Subtype.ext (hi x x.property (congrArg Subtype.val hx))
  · intro h
    obtain ⟨x, hx, hf⟩ := (hs h).mpr h.property
    exact ⟨⟨x, hx⟩, Subtype.ext hf⟩

/-- Read the kernel and cokernel from an exact sequence
`0 → E → F × H → G → 0`, where the maps are `(A, f)` and `[B C]`. -/
theorem border_aux [FiniteDimensional 𝕜 G] [FiniteDimensional 𝕜 H]
    (f : E →L[𝕜] H) (B : F →L[𝕜] G) (C : H →ₗ[𝕜] G)
    (hex : ∀ y h, (∃ x, A x = y ∧ f x = h) ↔ B y + C h = 0)
    (hi : ∀ x, A x = 0 → f x = 0 → x = 0)
    (hs : ∀ g, ∃ y h, B y + C h = g) :
    Fredholm A ((finrank 𝕜 H : ℤ) - finrank 𝕜 G) := by
  obtain ⟨e⟩ := ker_aux f C (fun h => by simpa only [map_zero, zero_add] using hex 0 h) hi
  have hr (y : F) : y ∈ A.range ↔ B y ∈ C.range := by
    constructor
    · rintro ⟨x, rfl⟩
      have hz := (hex _ _).mp ⟨x, rfl, rfl⟩
      exact ⟨-f x, (map_neg C _).trans ((eq_neg_of_add_eq_zero_left hz).symm)⟩
    · rintro ⟨h, hh⟩
      obtain ⟨x, hx, _⟩ := (hex y (-h)).mpr (by rw [map_neg, hh, add_neg_cancel])
      exact ⟨x, hx⟩
  let q := C.range.mkQ
  let l := q.comp B.toLinearMap
  have hl : A.range = l.ker := Submodule.ext fun y =>
    (hr y).trans (Submodule.Quotient.mk_eq_zero _).symm
  have hs' : Surjective l := by
    intro z
    obtain ⟨g, rfl⟩ := C.range.mkQ_surjective z
    obtain ⟨y, h, rfl⟩ := hs g
    have hz : q (C h) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
    exact ⟨y, by change q (B y) = q _; rw [map_add, hz, add_zero]⟩
  let e' := (A.range.quotEquivOfEq _ hl).trans (l.quotKerEquivOfSurjective hs')
  refine ⟨?_, e.symm.finiteDimensional, e'.symm.finiteDimensional, ?_⟩
  · have hr' : Set.range A = B ⁻¹' (C.range : Set G) := Set.ext hr
    rw [hr']
    exact C.range.closed_of_finiteDimensional.preimage B.continuous
  · rw [e.finrank_eq, e'.finrank_eq]
    have := C.finrank_range_add_finrank_ker
    have := C.range.finrank_quotient_add_finrank
    omega

/-- The border identity. -/
theorem of_border [FiniteDimensional 𝕜 G] [FiniteDimensional 𝕜 H]
    (e : (E × G) ≃L[𝕜] F × H) (he : ∀ x, (e (x, 0)).1 = A x) :
    Fredholm A ((finrank 𝕜 H : ℤ) - finrank 𝕜 G) := by
  let f := (snd 𝕜 _ _).comp (e.toContinuousLinearMap.comp (inl 𝕜 _ _))
  let T := (snd 𝕜 _ _).comp e.symm.toContinuousLinearMap
  let B := T.comp (inl 𝕜 _ _)
  let C := (T.comp (inr 𝕜 _ _)).toLinearMap
  have he' (x) : e (x, 0) = (A x, f x) := Prod.ext (he x) rfl
  have hs (y h) : B y + C h = (e.symm (y, h)).2 := by
    change T (y, 0) + T (0, h) = T _
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  apply border_aux f B C
  · intro y h
    rw [hs]
    constructor
    · rintro ⟨x, rfl, rfl⟩
      rw [← he', e.symm_apply_apply]
    · intro h'
      have h'' := e.apply_symm_apply (y, h)
      set x := (e.symm (y, h)).1
      rw [show e.symm (y, h) = (x, 0) from Prod.ext rfl h', he', Prod.mk.injEq] at h''
      exact ⟨x, h''⟩
  · intro x hx hx'
    have hz : e (x, 0) = e 0 := by rw [he', hx, hx', map_zero]; rfl
    exact congrArg Prod.fst (e.injective hz)
  · intro g
    exact ⟨_, _, (hs _ _).trans (congrArg Prod.snd (e.symm_apply_apply (0, g)))⟩

section
variable [CompleteSpace E] [CompleteSpace F]

def upgraded (h : Bijective A) : E ≃L[𝕜] F :=
  .ofBijective A (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2)

/-- Standard border constructed using finite-dimensional complements.
For it, the inverse border's opposite corner vanishes. -/
theorem exists_border (h : Fredholm A i) :
    FiniteDimensional 𝕜 A.ker ∧
    ∃ p : Submodule 𝕜 F, FiniteDimensional 𝕜 p ∧
      ((finrank 𝕜 A.ker : ℤ) - finrank 𝕜 p = i) ∧
      ∃ e : (E × p) ≃L[𝕜] F × A.ker, (∀ x, (e (x, 0)).1 = A x) ∧
        ∀ z, (e.symm (0, z)).2 = 0 := by
  obtain ⟨p, hp⟩ := A.range.exists_isCompl
  have := h.finite_ker
  have := h.finite_quot
  let ep := A.range.quotientEquivOfIsCompl p hp
  have := ep.finiteDimensional
  have : CompleteSpace p := FiniteDimensional.complete 𝕜 _
  have : CompleteSpace A.ker := FiniteDimensional.complete 𝕜 _
  refine ⟨h.finite_ker, p, ep.finiteDimensional, (by rw [← ep.finrank_eq]; exact h.index), ?_⟩
  obtain ⟨L, hL⟩ := Submodule.ClosedComplemented.of_finiteDimensional A.ker
  let T := (A.coprod p.subtypeL).prod (L.comp (fst 𝕜 E p))
  have tk (z : A.ker) : T (z, 0) = (0, z) :=
    Prod.ext (show A z + 0 = _ by rw [add_zero]; exact z.property) (hL z)
  have ht : Bijective T := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨x, z⟩ hx
      have he : A x + z = 0 := congrArg Prod.fst hx
      have he' : L x = 0 := congrArg Prod.snd hx
      have hz : (z : F) = 0 := Submodule.disjoint_def.mp hp.disjoint z
        ⟨-x, by change A _ = _; rw [map_neg]; exact (eq_neg_of_add_eq_zero_right he).symm⟩ z.property
      rw [hz, add_zero] at he
      exact Prod.ext (congrArg Subtype.val ((hL ⟨x, he⟩).symm.trans he')) (Subtype.ext hz)
    · rintro ⟨y, z⟩
      have : y ∈ A.range ⊔ p := hp.sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨_, ⟨x, rfl⟩, w, hw, hy⟩ := Submodule.mem_sup.mp this
      have ht : T (x, ⟨w, hw⟩) = (y, L x) := Prod.ext hy rfl
      exact ⟨(x, (⟨w, hw⟩ : p)) + ((z - L x).val, (0 : p)), by
        rw [map_add, ht, tk, Prod.mk_add_mk, add_zero, add_sub_cancel]⟩
  let e := upgraded ht
  refine ⟨e, fun x => add_zero (A x), ?_⟩
  intro z
  rw [← show e (z, 0) = (0, z) from tk z, e.symm_apply_apply]

/-- Inner inverse by the standard border. -/
theorem inner_inverse (h : Fredholm A i) :
    ∃ B : F →L[𝕜] E, A.comp (B.comp A) = A := by
  obtain ⟨_, p, _, _, e, he, hz⟩ := h.exists_border
  refine ⟨(fst 𝕜 _ _).comp (e.symm.toContinuousLinearMap.comp (inl 𝕜 _ _)), ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  let y := (e (x, 0)).2
  have hxy : (A x, (0 : A.ker)) = e (x, 0) - (0, y) :=
    Prod.ext (by rw [Prod.fst_sub, he]; exact (sub_zero _).symm) (sub_self y).symm
  have h0 : (e.symm (A x, 0)).2 = 0 := by
    rw [hxy, map_sub, Prod.snd_sub, hz, e.symm_apply_apply, sub_zero]
  change A (e.symm (A x, 0)).1 = _
  rw [← he, show (_, 0) = e.symm (A x, 0) from Prod.ext rfl h0.symm, e.apply_symm_apply]

end

-- end internal

/-! ## Composition, product and openness via borders -/

-- begin internal

section
variable {P Q R S : Type*}
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  [NormedAddCommGroup R] [NormedSpace 𝕜 R]
  [NormedAddCommGroup S] [NormedSpace 𝕜 S]
  [FiniteDimensional 𝕜 P] [FiniteDimensional 𝕜 Q]
  [FiniteDimensional 𝕜 R] [FiniteDimensional 𝕜 S]

open ContinuousLinearEquiv

theorem border_comp {B : F →L[𝕜] G}
    (e : (E × P) ≃L[𝕜] F × Q) (he : ∀ x, (e (x, 0)).1 = A x)
    (f : (F × R) ≃L[𝕜] G × S) (hf : ∀ x, (f (x, 0)).1 = B x) :
    Fredholm (B.comp A) (((finrank 𝕜 S : ℤ) - finrank 𝕜 R) +
      ((finrank 𝕜 Q : ℤ) - finrank 𝕜 P)) := by
  let g : (E × P × R) ≃L[𝕜] G × S × Q :=
    (prodAssoc 𝕜 E P R).symm.trans <|
    (e.prodCongr (.refl 𝕜 R)).trans <|
    (prodAssoc 𝕜 F Q R).trans <|
    (prodCongr (.refl 𝕜 F) (prodComm 𝕜 Q R)).trans <|
    (prodAssoc 𝕜 F R Q).symm.trans <|
    (f.prodCongr (.refl 𝕜 Q)).trans <|
    prodAssoc 𝕜 G S Q
  have hg : ∀ x, (g (x, 0)).1 = B.comp A x := by
    intro x
    change (f ((e (x, 0)).1, 0)).1 = _
    rw [he, hf]; rfl
  convert of_border g hg using 1
  rw [finrank_prod, finrank_prod, Int.natCast_add, Int.natCast_add]
  omega

theorem border_prodMap {B : G →L[𝕜] H}
    (e : (E × P) ≃L[𝕜] F × Q) (he : ∀ x, (e (x, 0)).1 = A x)
    (f : (G × R) ≃L[𝕜] H × S) (hf : ∀ x, (f (x, 0)).1 = B x) :
    Fredholm (A.prodMap B) (((finrank 𝕜 Q : ℤ) - finrank 𝕜 P) +
      ((finrank 𝕜 S : ℤ) - finrank 𝕜 R)) := by
  let g := (prodProdProdComm 𝕜 E G P R).trans <|
    (e.prodCongr f).trans (prodProdProdComm 𝕜 F Q H S)
  have hg : ∀ x, (g (x, 0)).1 = A.prodMap B x := fun x => Prod.ext (he x.1) (hf x.2)
  convert of_border g hg using 1
  rw [finrank_prod, finrank_prod, Int.natCast_add, Int.natCast_add]
  omega

theorem eventually_bijective [CompleteSpace F] (e : E ≃L[𝕜] F) :
    ∀ᶠ (T : E →L[𝕜] F) in 𝓝 e.toContinuousLinearMap, Bijective T := by
  have hc : Continuous (fun T : E →L[𝕜] F => T.comp e.symm.toContinuousLinearMap) :=
    continuous_id.clm_comp continuous_const
  have hi : IsUnit (e.toContinuousLinearMap.comp e.symm.toContinuousLinearMap) :=
    isUnit_iff_bijective.mpr (e.bijective.comp e.symm.bijective)
  filter_upwards [hc.continuousAt.eventually (Units.isOpen.mem_nhds hi)] with T hT
  exact (Bijective.of_comp_iff T e.symm.bijective).mp (isUnit_iff_bijective.mp hT)

theorem border_eventually [CompleteSpace E] [CompleteSpace F]
    (e : (E × P) ≃L[𝕜] F × Q) (he : ∀ x, (e (x, 0)).1 = A x) :
    ∀ᶠ B in 𝓝 A, Fredholm B ((finrank 𝕜 Q : ℤ) - finrank 𝕜 P) := by
  have : CompleteSpace P := FiniteDimensional.complete 𝕜 P
  have : CompleteSpace Q := FiniteDimensional.complete 𝕜 Q
  let T (B : E →L[𝕜] F) := e.toContinuousLinearMap +
    (inl 𝕜 F Q).comp ((B - A).comp (fst 𝕜 E P))
  have hc : Continuous T := continuous_const.add (continuous_const.clm_comp
    ((continuous_id.sub continuous_const).clm_comp continuous_const))
  have ht := hc.tendsto A
  rw [show T A = e.toContinuousLinearMap from by simp [T]] at ht
  filter_upwards [ht.eventually (eventually_bijective e)] with B hB
  apply of_border (upgraded hB)
  intro x
  change (e (x, 0)).1 + (B x - A x) = _
  rw [he, add_sub_cancel]

end

-- end internal

section
variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace H]

public theorem comp {B : F →L[𝕜] G} (hB : Fredholm B j) (hA : Fredholm A i) :
    Fredholm (B.comp A) (j + i) := /-impl-/ by
  obtain ⟨h₁, _, h₂, h, e, he, _⟩ := hA.exists_border
  obtain ⟨h₃, _, h₄, k, f, hf, _⟩ := hB.exists_border
  rw [← h, ← k]
  exact border_comp e he f hf

public theorem prodMap {B : G →L[𝕜] H} (hA : Fredholm A i) (hB : Fredholm B j) :
    Fredholm (A.prodMap B) (i + j) := /-impl-/ by
  obtain ⟨h₁, _, h₂, h, e, he, _⟩ := hA.exists_border
  obtain ⟨h₃, _, h₄, k, f, hf, _⟩ := hB.exists_border
  rw [← h, ← k]
  exact border_prodMap e he f hf

public theorem eventually (h : Fredholm A i) : ∀ᶠ B in 𝓝 A, Fredholm B i := /-impl-/ by
  obtain ⟨h₁, _, h₂, h, e, he, _⟩ := h.exists_border
  rw [← h]
  exact border_eventually e he

end

/-! ## Characterization by parametrix and stability under compact perturbation -/

-- begin internal

/-- Finite rank operators are compact. -/
theorem compact_of_range [FiniteDimensional 𝕜 A.range] : IsCompactOperator A := by
  have h : IsCompactOperator (_root_.id : A.range → A.range) :=
    isCompactOperator_id_iff_finiteDimensional (𝕜 := 𝕜) |>.mpr inferInstance
  exact (h.comp_clm A.rangeRestrict).clm_comp A.range.subtypeL

section
variable {L R : F →L[𝕜] E}

theorem left_finite (h : IsCompactOperator (L.comp A - 1 : E →L[𝕜] E)) :
    FiniteDimensional 𝕜 A.ker := by
  have hk := h.neg.comp_clm A.ker.subtypeL
  have hh : IsCompactOperator A.ker.subtypeL := by
    convert! hk using 1
    funext x
    change x.val = -(L (A x) - x.val)
    rw [show A x = 0 from x.property, map_zero, zero_sub, neg_neg]
  apply FiniteDimensional.of_isCompactOperator_id
  exact hh.codRestrict (fun x => x.property) A.isClosed_ker

theorem right_finite (h : IsCompactOperator (A.comp R - 1 : F →L[𝕜] F))
    (hc : IsClosed (Set.range A)) :
    FiniteDimensional 𝕜 (F ⧸ A.range) := by
  have : IsClosed (A.range : Set F) := hc
  have hq : IsCompactOperator A.range.mkQL := by
    convert! h.neg.clm_comp A.range.mkQL using 1
    funext x
    change A.range.mkQ x = A.range.mkQ (-(A (R x) - x))
    have hz : A.range.mkQ (A (R x)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
    rw [neg_sub, map_sub, hz, sub_zero]
  apply FiniteDimensional.of_isCompactOperator_id
  obtain ⟨K, hK, hK'⟩ := hq
  exact ⟨K, hK, by
    simpa only [map_zero, Set.preimage_id] using
      mem_of_superset (A.range.isOpenMap_mkQ.image_mem_nhds hK')
        (Set.image_preimage_subset _ K)⟩

theorem left_closed [CompleteSpace E] (h : IsCompactOperator (L.comp A - 1 : E →L[𝕜] E)) :
    IsClosed (Set.range A) := by
  have := A.isClosed_ker
  let q := A.ker.mkQL
  let K := (L.comp A - 1 : E →L[𝕜] E).toLinearMap
  obtain ⟨s, hs, hsub⟩ := (show IsCompactOperator K from h).image_closedBall_subset_compact 2
  -- If y = A x then x = L y − z for z = K x. With z in this compact set,
  -- there's no solution with y = 0 and ‖q x‖ = 1, hence uniformly for y small.
  have hne : ∀ᶠ y in 𝓝 (0 : F), ∀ z ∈ s, ¬(A (L y - z) = y ∧ ‖q (L y - z)‖ = 1) := by
    refine hs.eventually_forall_of_forall_eventually fun z _ => ?_
    have hc : IsClosed {p : F × E | A (L p.1 - p.2) = p.1 ∧ ‖q (L p.1 - p.2)‖ = 1} :=
      (isClosed_eq (by fun_prop) continuous_fst).inter
        (isClosed_eq (by fun_prop) continuous_const)
    refine hc.isOpen_compl.mem_nhds ?_
    rintro ⟨he, hn⟩
    rw [show q (L 0 - z) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr he, norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hne
  let B := A.ker.liftQL A le_rfl
  have bound w (hw : ‖w‖ = 1) : r ≤ ‖B w‖ := by
    obtain ⟨x, hx, hn⟩ := Submodule.Quotient.norm_mk_lt w one_pos
    rw [hw, one_add_one_eq_two] at hn
    subst w
    change r ≤ ‖A x‖
    refine le_of_not_gt fun hy => hb ((dist_zero_right _).trans_lt hy) (K x)
      (hsub ⟨_, mem_closedBall_zero_iff.mpr hn.le, rfl⟩) ?_
    rw [show L (A x) - K x = x from sub_sub_cancel _ _]
    exact ⟨rfl, hw⟩
  have ha : ∃ c, AntilipschitzWith c B := by
    refine antilipschitzWith_iff_exists_mul_le_norm.mpr ⟨r, hr, fun w => ?_⟩
    by_cases hw : w = 0
    · simp [hw]
    have := bound ((‖w‖ : 𝕜)⁻¹ • w) (by simp [norm_smul, hw])
    rwa [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      le_inv_mul_iff₀ (norm_pos_iff.mpr hw), mul_comm] at this
  obtain ⟨_, ha⟩ := ha
  rw [show Set.range A = Set.range B from congrArg SetLike.coe
    (A.ker.range_liftQ A.toLinearMap le_rfl).symm]
  exact ha.isClosed_range B.uniformContinuous

end

-- end internal

section
variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace H]

omit [CompleteSpace F] in
/-- A parametrix modulo compact terms implies Fredholm. -/
public theorem of_parametrix (L R : F →L[𝕜] E)
    (hL : IsCompactOperator (L.comp A - 1 : E →L[𝕜] E))
    (hR : IsCompactOperator (A.comp R - 1 : F →L[𝕜] F)) : ∃ k, Fredholm A k := /-impl-/ by
  have hc := left_closed hL
  exact ⟨_, hc, left_finite hL, right_finite hR hc, rfl⟩

/-- A Fredholm operator has an inner inverse; the defects are finite rank. -/
public theorem parametrix (h : Fredholm A i) : ∃ B : F →L[𝕜] E,
    A.comp (B.comp A) = A ∧
    FiniteDimensional 𝕜 (B.comp A - 1 : E →L[𝕜] E).range ∧
    FiniteDimensional 𝕜 (A.comp B - 1 : F →L[𝕜] F).range := /-impl-/ by
  obtain ⟨B, hB⟩ := h.inner_inverse
  have hBx (x) : A (B (A x)) = A x := DFunLike.congr_fun hB x
  refine ⟨B, hB, ?_, ?_⟩
  · have := h.finite_ker
    refine Submodule.finiteDimensional_of_le (S₂ := A.ker) ?_
    rintro _ ⟨x, rfl⟩
    change A (B (A x) - x) = 0
    rw [map_sub, hBx, sub_self]
  · have := h.finite_quot
    let T : F →L[𝕜] F := A.comp B - 1
    have ht : A.range ≤ T.ker := by
      rintro _ ⟨x, rfl⟩
      exact sub_eq_zero.mpr (hBx x)
    let l := A.range.liftQ T.rangeRestrict.toLinearMap
      (by exact fun x hx => show T.rangeRestrict x = 0 from Subtype.ext (ht hx))
    refine FiniteDimensional.of_surjective l ?_
    rintro ⟨_, x, rfl⟩
    exact ⟨A.range.mkQ x, rfl⟩

public theorem rightInverse (h : Fredholm A i) (hs : Surjective A) :
    ∃ B : F →L[𝕜] E, A.comp B = 1 := /-impl-/ by
  obtain ⟨B, hB⟩ := h.inner_inverse
  refine ⟨B, ContinuousLinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hs y
  exact DFunLike.congr_fun hB x

/-- Constancy of the index on a continuous preconnected family. -/
public theorem propagate {S : Type*} [TopologicalSpace S] [PreconnectedSpace S]
    {X : S → E →L[𝕜] F} (hc : Continuous X) (hall : ∀ t, ∃ k, Fredholm (X t) k)
    {t : S} (ht : Fredholm (X t) i) (s : S) : Fredholm (X s) i := /-impl-/ by
  have hcl : IsClopen {t | Fredholm (X t) i} := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_),
      isOpen_iff_mem_nhds.mpr (fun t (ht : Fredholm (X t) i) =>
        (hc.tendsto t).eventually ht.eventually)⟩
    intro t ht
    obtain ⟨k, hk⟩ := hall t
    exact ((hc.tendsto t).eventually hk.eventually).mono fun s hs (he : Fredholm (X s) i) =>
      ht ((hs.index.symm.trans he.index) ▸ hk : Fredholm (X t) i)
  exact (hcl.eq_univ ⟨t, ht⟩).ge (Set.mem_univ s)

public theorem add_compact (h : Fredholm A i) {K : E →L[𝕜] F} (hK : IsCompactOperator K) :
    Fredholm (A + K) i := /-impl-/ by
  obtain ⟨B, _, hL, hR⟩ := h.parametrix
  let X (t : ℝ) := A + (t : 𝕜) • K
  have hc : Continuous X := by unfold X; fun_prop
  have hall (t : ℝ) : ∃ k, Fredholm (X t) k := by
    apply of_parametrix B B
    · unfold X
      rw [comp_add, add_sub_right_comm]
      exact compact_of_range.add ((hK.smul (t : 𝕜)).clm_comp B)
    · unfold X
      rw [add_comp, add_sub_right_comm]
      exact compact_of_range.add ((hK.smul (t : 𝕜)).comp_clm B)
  have h0 : Fredholm (X 0) i := by simpa only [X, RCLike.ofReal_zero, zero_smul, add_zero]
  simpa only [X, RCLike.ofReal_one, one_smul] using propagate hc hall h0 1

/-! ## Adding rows or columns -/

public theorem prod [FiniteDimensional 𝕜 G] (h : Fredholm A i) (L : E →L[𝕜] G) :
    Fredholm (A.prod L) (i - Module.finrank 𝕜 G) := /-impl-/ by
  have hf : Fredholm (inl 𝕜 F G) (-finrank 𝕜 G : ℤ) := by
    simpa using (of_border (A := inl 𝕜 F G)
      (ContinuousLinearEquiv.prodUnique 𝕜 (F × G) (Fin 0 → 𝕜)).symm (fun _ => rfl))
  have hEq : A.prod L = (inl 𝕜 F G).comp A + (inr 𝕜 F G).comp L :=
    ContinuousLinearMap.ext fun x => Prod.ext (add_zero _).symm (zero_add _).symm
  rw [hEq, sub_eq_add_neg, add_comm i]
  apply (hf.comp h).add_compact
  exact (show IsCompactOperator L from compact_of_range).clm_comp (inr 𝕜 F G)

public theorem coprod [FiniteDimensional 𝕜 G] (h : Fredholm A i) (L : G →L[𝕜] F) :
    Fredholm (A.coprod L) (i + Module.finrank 𝕜 G) := /-impl-/ by
  have hf : Fredholm (fst 𝕜 E G) (finrank 𝕜 G : ℤ) := by
    simpa using (of_border (A := fst 𝕜 E G)
      (ContinuousLinearEquiv.prodUnique 𝕜 (E × G) (Fin 0 → 𝕜)) (fun _ => rfl))
  have hEq : A.coprod L = A.comp (fst 𝕜 E G) + L.comp (snd 𝕜 E G) := rfl
  rw [hEq]
  apply (h.comp hf).add_compact
  exact (show IsCompactOperator L from compact_of_range).comp_clm _

end

/-! ## Correction -/

-- begin internal

section Selection

section
variable {K : Type*} [Field K]
variable {ι V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {n : ℕ}

theorem select_basis (hn : finrank K V = n) (v : ι → V)
    (hs : Submodule.span K (Set.range v) = ⊤) :
    ∃ (p : Fin n → ι) (b : Basis (Fin n) K V), ∀ i, v (p i) = b i := by
  obtain ⟨κ, a, _, hv, hli⟩ := exists_linearIndependent' K v
  let b := Basis.mk hli (by rw [hv, hs])
  let e := b.indexEquiv (Module.finBasisOfFinrankEq _ _ hn)
  exact ⟨a ∘ e.symm, b.reindex e, by simp [b]⟩

theorem select_dual (hn : finrank K V = n) (l : ι → Dual K V)
    (hs : ∀ x, (∀ i, l i x = 0) → x = 0) :
    ∃ p : Fin n → ι, ∀ x, (∀ i, l (p i) x = 0) → x = 0 := by
  induction n generalizing V with
  | zero =>
    have := finrank_zero_iff.mp hn
    exact ⟨Fin.elim0, fun _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    have : Nontrivial V := (finrank_pos_iff (R := K)).mp (hn.symm ▸ Nat.succ_pos _)
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    obtain ⟨i, hi⟩ := not_forall.mp (mt (hs x) hx)
    have hs' : Surjective (l i) := LinearMap.surjective_of_ne_zero
      (fun h => hi (by rw [h]; rfl))
    have hn' : finrank K (l i).ker = n := by
      have := (l i).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hs', finrank_top, finrank_self, hn] at this
      omega
    obtain ⟨p, hp⟩ := ih hn' (fun j => (l j).comp (l i).ker.subtype)
      (fun y hy => Subtype.ext (hs y hy))
    refine ⟨Fin.cons i p, fun y hy => congrArg Subtype.val
      (hp ⟨y, hy 0⟩ (fun j => hy j.succ))⟩

end

variable {ι : Type*} {n : ℕ}

theorem select_quot (h : Fredholm A i) (w : ι → F)
    (hd : Dense ((A.range ⊔ Submodule.span 𝕜 (Set.range w) : Submodule 𝕜 F) : Set F))
    (hn : finrank 𝕜 (F ⧸ A.range) = n) :
    ∃ (p : Fin n → ι) (b : Basis (Fin n) 𝕜 (F ⧸ A.range)),
      ∀ i, A.range.mkQ (w (p i)) = b i := by
  have := h.finite_quot
  have : IsClosed (A.range : Set F) := h.closed
  apply select_basis hn (A.range.mkQ ∘ w)
  let W := Submodule.span 𝕜 (Set.range (A.range.mkQ ∘ w))
  have hd' := A.range.mkQ_surjective.denseRange.dense_image A.range.mkQL.continuous hd
  have hw : Dense (W : Set (F ⧸ A.range)) := by
    have he : W = (A.range ⊔ Submodule.span 𝕜 (Set.range w)).map A.range.mkQ := by
      rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq,
        Submodule.map_span, ← Set.range_comp]
    rw [he]
    exact hd'
  exact SetLike.coe_injective (W.closed_of_finiteDimensional.closure_eq.symm.trans hw.closure_eq)

end Selection

theorem finite_term {ι : Type*} [Fintype ι]
    (w : ι → F) (l : ι → E →L[𝕜] 𝕜) (c : 𝕜) :
    ∃ K : E →L[𝕜] F, FiniteDimensional 𝕜 K.range ∧
      ∀ x, K x = c • ∑ i, l i x • w i := by
  let K := c • ∑ i, (l i).smulRight (w i)
  have hk (x) : K x = c • ∑ i, l i x • w i := by simp [K]
  have := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range w)
  refine ⟨K, Submodule.finiteDimensional_of_le
    (S₂ := Submodule.span 𝕜 (Set.range w)) ?_, hk⟩
  rintro _ ⟨x, rfl⟩
  change K x ∈ _
  rw [hk]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

-- end internal

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace H]

/-- Rank-one corrections using prescribed test and output sets [V, G1.1]. -/
public theorem correct (h : Fredholm A 0) {ι κ : Type*} (w : ι → F) (l : κ → E →L[𝕜] 𝕜)
    (hd : Dense ((A.range ⊔ Submodule.span 𝕜 (Set.range w) : Submodule 𝕜 F) : Set F))
    (hl : ∀ x, A x = 0 → (∀ k, l k x = 0) → x = 0) :
    ∃ (n : ℕ) (p : Fin n → ι) (q : Fin n → κ),
      ∀ c : 𝕜, c ≠ 0 →
        Bijective (fun x => A x + c • ∑ k, l (q k) x • w (p k)) := /-impl-/ by
  have := h.finite_ker
  obtain ⟨p, b, hb⟩ := h.select_quot w hd rfl
  have hr : finrank 𝕜 A.ker = finrank 𝕜 (F ⧸ A.range) := by
    have := h.index; omega
  obtain ⟨q, hq⟩ := select_dual hr (fun k => (l k).toLinearMap.comp A.ker.subtype)
    (fun x hx => Subtype.ext (hl x x.property hx))
  refine ⟨_, p, q, fun c hc => ?_⟩
  obtain ⟨K, hK, hk⟩ := finite_term (w ∘ p) (l ∘ q) c
  have hi : Injective (A + K : E →L[𝕜] F) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change A x + K x = 0 at hx
    rw [hk] at hx
    have ha : A.range.mkQ (A x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
    have hy := congrArg A.range.mkQ hx
    simp only [map_add, ha, zero_add, map_smul, map_sum, Function.comp_apply, hb, map_zero] at hy
    have hz := Fintype.linearIndependent_iff.mp b.linearIndependent _
      ((smul_eq_zero.mp hy).resolve_left hc)
    simp only [Function.comp_apply, hz, zero_smul, Finset.sum_const_zero, smul_zero, add_zero] at hx
    exact congrArg Subtype.val (hq ⟨x, hx⟩ hz)
  have hk' : Fredholm (A + K) 0 := h.add_compact compact_of_range
  have hh : Bijective (A + K : E →L[𝕜] F) := ⟨hi, hk'.injective_iff_surjective.mp hi⟩
  convert hh using 1
  funext x
  change _ = A x + K x
  rw [hk]
  rfl

public theorem correct_dense (h : Fredholm A 0) (D : Submodule 𝕜 F) (hd : Dense (D : Set F)) :
    ∃ K : E →L[𝕜] F, FiniteDimensional 𝕜 K.range ∧ K.range ≤ D ∧
      Bijective (A + K : E →L[𝕜] F) := /-impl-/ by
  let w : D → F := Subtype.val
  have hw : Dense ((A.range ⊔ Submodule.span 𝕜 (Set.range w) : Submodule 𝕜 F) : Set F) :=
    hd.mono fun x hx => (le_sup_right : Submodule.span 𝕜 (Set.range w) ≤ A.range ⊔ _)
      (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
  have hl : ∀ x, A x = 0 → (∀ k : E →L[𝕜] 𝕜, k x = 0) → x = 0 := by
    intro x _ hx
    obtain ⟨l, _, h⟩ := exists_dual_vector'' 𝕜 x
    simpa using h.symm.trans (hx l)
  obtain ⟨n, p, q, hq⟩ := h.correct w (fun f => f) hw hl
  obtain ⟨K, hK, hk⟩ := finite_term (w ∘ p) q 1
  refine ⟨K, hK, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    change K x ∈ D
    rw [hk, one_smul]
    exact D.sum_mem fun i _ => D.smul_mem _ (p i).property
  · convert hq 1 one_ne_zero using 1
    funext x
    change A x + K x = _
    rw [hk]
    rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fredholm
