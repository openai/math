module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate.Constants
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate.Generic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Invert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ChartCore

/-!
# Shrinking an arithmetic scheme to a smooth chart over the constants
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate

open AlgebraicGeometry CategoryTheory BSDSpec.Moon
open scoped NumberField

open Land

variable {K k : Type} [Field k] [Field K] [Countable k] [Countable K] [Algebra K k]
variable {X B X' B' : Land}

variable (K k) in
abbrev res : GalAbs k →* GalAbs K :=
  (GalAbs.restrict (GalAbs.lift K k)).toMonoidHom

structure Stage (ℓ : Nat.Primes) (d : ℕ)
    (η : spec k ⟶ X) (θ : spec K ⟶ B) (g : X ⟶ B) : Prop where
  model : Model η.scm
  base : Base θ.scm
  comm : η ≫ g = specMap (algebraMap K k) ≫ θ
  chart : Chart d g
  aff : IsAffine X.scm
  affB : IsAffine B.scm
  inv : B.Inv ℓ
  surj : Function.Surjective g.scm
  closed : algebraicClosure K k = ⊥

variable {ℓ : Nat.Primes} {d : ℕ}
variable {η : spec k ⟶ X} {θ : spec K ⟶ B} {g : X ⟶ B} (s : Stage ℓ d η θ g)

private theorem affine_bc [IsAffine X.scm] [IsAffine B.scm] [IsAffine B'.scm]
    {a : X' ⟶ X} {g' : X' ⟶ B'} {j : B' ⟶ B} (hp : PB a g' g j) :
    IsAffine X'.scm := by
  have : IsAffineHom g'.scm :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) hp.scm inferInstance
  exact isAffine_of_isAffineHom g'.scm

include s in
theorem Stage.generic {a : X' ⟶ X} {f : X' ⟶ spec K} (hp : PB a f g θ) :
    IsAffine X'.scm ∧ ∃ z : spec k ⟶ X',
      z ≫ a = η ∧ z ≫ f = specMap (algebraMap K k) ∧ NormalGeneric z.scm := by
  have := s.aff
  have := s.affB
  have : IsAffine (spec K).scm := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨z, hz, hw⟩ := hp.exists_lift _ _ s.comm
  exact ⟨affine_bc hp, z, hz, hw,
    generic_fiber hp.scm s.base.model.toNormalGeneric s.model.toNormalGeneric
      (by rw [← comp_scm, hz])⟩

include s in
theorem Stage.above (y : CP B.scm) : ∃ x : CP X.scm, g.scm x = y := by
  have h : IsClosed (g.scm ⁻¹' {y.val}) := IsClosed.preimage g.scm.continuous y.property
  obtain ⟨x, hx, hxc⟩ := h.exists_closed_singleton (s.surj y)
  exact ⟨⟨x, hxc⟩, hx⟩

include s in
theorem Stage.onto : Function.Surjective (res K k) :=
  have : PerfectField K := by
    rcases s.base with ⟨_, _⟩|⟨_, _⟩ <;> infer_instance
  surjective s.closed _

private theorem open_lift (h : Model η.scm)
    {i : X' ⟶ X} (hi : Op i) (hne : Nonempty X'.scm) :
    ∃ z : spec k ⟶ X', z ≫ i = η ∧ Model z.scm := by
  obtain ⟨z, hz, hm⟩ := h.exists_open i.scm
  exact ⟨arrow z, arrow_ext (by rw [comp_scm, arrow_scm]; exact hz), by
    rw [arrow_scm]; exact hm⟩

private theorem restrict (d : ℕ)
    (model : Model η.scm) (base : Base θ.scm)
    (comm : η ≫ g = specMap (algebraMap K k) ≫ θ)
    (chart : Chart d g) (closed : algebraicClosure K k = ⊥)
    [IsAffine X.scm] [IsAffine B.scm]
    (j : B' ⟶ B) (hj : Op j) [Nonempty B'.scm] [IsAffine B'.scm]
    (hit : Set.range j.scm ⊆ Set.range g.scm) (inv : B'.Inv ℓ) :
    ∃ (X' : Land) (i : X' ⟶ X) (η' : spec k ⟶ X') (θ' : spec K ⟶ B')
      (g' : X' ⟶ B'), PB i g' g j ∧ η' ≫ i = η ∧ θ' ≫ j = θ ∧
      Stage ℓ d η' θ' g' := by
  obtain ⟨X', i, g', hp⟩ := chart.sm.ft.pb j
  obtain ⟨θ', w, _⟩ := open_lift base.model hj inferInstance
  rw [← w, ← Category.assoc] at comm
  obtain ⟨η', h, c⟩ := hp.exists_lift _ _ comm
  have := hj.bc hp.flip
  refine ⟨_, i, η', θ', g', hp, h, w,
    model.of_open i.scm (by rw [← comp_scm, h]),
    base.of_open j.scm (by rw [← comp_scm, w]),
    c, chart.bc hp, affine_bc hp, inferInstance, inv, ?_, closed⟩
  intro y
  obtain ⟨x, hx⟩ := hit ⟨y, rfl⟩
  obtain ⟨p, _, h⟩ := Scheme.exists_preimage_of_isPullback hp.scm x y hx
  exact ⟨p, h⟩

include s in
theorem Stage.restrict (j : B' ⟶ B) (hj : Op j) [Nonempty B'.scm] [IsAffine B'.scm] :
    ∃ (X' : Land) (i : X' ⟶ X) (η' : spec k ⟶ X') (θ' : spec K ⟶ B')
      (g' : X' ⟶ B'), PB i g' g j ∧ η' ≫ i = η ∧ θ' ≫ j = θ ∧
      Stage ℓ d η' θ' g' :=
  have := s.aff
  have := s.affB
  Tate.restrict d s.model s.base s.comm s.chart s.closed j hj
    (fun y _ => s.surj y) (s.inv.pull j)

theorem affine_refine (U : B.scm.Opens) (h : (U : Set B.scm).Nonempty) :
    ∃ (B' : Land) (j : B' ⟶ B), Op j ∧ Nonempty B'.scm ∧ IsAffine B'.scm ∧
      Set.range j.scm ⊆ U := by
  obtain ⟨x, hx⟩ := h
  -- Basis pattern as in Mathlib.AlgebraicGeometry.AffineScheme
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    B.scm.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  refine ⟨_, B.ι V, B.op_ι _, ⟨⟨x, hxV⟩⟩, hV, ?_⟩
  erw [ι_scm, Scheme.Opens.range_ι V]
  exact hVU

/-! ## Constructing a stage -/

private theorem refine_base (hg : SM g) (hne : ringChar k ≠ ℓ)
    (η : spec k ⟶ X) :
    ∃ (B' : Land) (j : B' ⟶ B), Op j ∧ Nonempty B'.scm ∧ IsAffine B'.scm ∧
      Set.range j.scm ⊆ Set.range g.scm ∧ B'.Inv ℓ := by
  let U : B.scm.Opens :=
    ⟨_, g.scm.isOpenMap.isOpen_range⟩ ⊓ invert B.scm ℓ
  let x : Spec (.of k) := default
  obtain ⟨B', j, hj, hn, ha, h⟩ := affine_refine U
    ⟨g.scm (η.scm x), ⟨_, rfl⟩, (mem_invert_spec ℓ (η.scm ≫ g.scm) x).mpr hne⟩
  refine ⟨_, j, hj, hn, ha, fun _ hy => (h hy).1, ?_⟩
  rw [inv_iff, ← preimage_invert ℓ j.scm]
  exact top_unique fun y _ => (h ⟨y, rfl⟩).2

private theorem chart_open [PerfectField K]
    (model : Model η.scm) (base : Base θ.scm)
    (comm : η ≫ g = specMap (algebraMap K k) ≫ θ) :
    ∃ (X' : Land) (i : X' ⟶ X) (d : ℕ),
      Op i ∧ Nonempty X'.scm ∧ Chart d (i ≫ g) ∧ IsAffine X'.scm := by
  have := model.ft
  have := FiniteTypeZ.loft g.scm
  let U := g.scm.smoothLocus
  obtain ⟨x, hx⟩ := smooth_nonempty base.model.toNormalGeneric model.toNormalGeneric
    (scm_sq comm)
  have sm : SM (X.ι U ≫ g) := by
    rw [SM, comp_scm, ι_scm, ← Scheme.Hom.smoothLocus_eq_top_iff,
      ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun y _ => y.property
  obtain ⟨pt, _⟩ := (X.cut U).top_surjective ⟨x, hx⟩
  obtain ⟨X', j, d, hj, ⟨t, _⟩, chart, aff⟩ := sm.chart pt
  exact ⟨_, j ≫ _, d, hj.comp (X.op_ι _), ⟨t.top⟩, chart, aff⟩

-- The base (before shrinking).
private theorem integers (K : Type) [Field K] (h : Finite K ∨ NumberField K) :
    PerfectField K ∧ ∃ (O : Type) (_ : CommRing O) (_ : Algebra O K),
      Algebra.IsIntegral ℤ O ∧
      Base (Spec.map (CommRingCat.ofHom (algebraMap O K))) := by
  rcases h with h|h
  · refine ⟨inferInstance, K, _, Algebra.id _, inferInstance, ?_⟩
    change Base (Spec.map (𝟙 _))
    rw [Spec.map_id]
    exact Base.finite K
  · exact ⟨inferInstance, 𝓞 K, _, _, inferInstance, Base.integers K⟩

variable {T : Scheme.{0}} {z : Spec (.of k) ⟶ T}

private theorem setup (h : Model z) :
    ∃ (K : Type) (_ : Field K) (_ : Countable K) (_ : Algebra K k)
      (X B : Land) (u : X.scm ⟶ T) (η : spec k ⟶ X) (θ : spec K ⟶ B) (g : X ⟶ B),
      PerfectField K ∧ algebraicClosure K k = ⊥ ∧ IsAffine B.scm ∧
      IsOpenImmersion u ∧ η.scm ≫ u = z ∧ Base θ.scm ∧
      η ≫ g = specMap (algebraMap K k) ≫ θ := by
  obtain ⟨R, _, _, u, hu, -, w, _, _, _, _⟩ := h.exists_chart (z default)
  obtain ⟨K, _, _, hK, hclosed⟩ := constants R k
  obtain ⟨perfect, O, _, _, _, hb⟩ := integers K hK
  obtain ⟨_, _, _, _⟩ := (Model.spec_iff O K).mp hb.model
  have := hb.model.countable
  have := (IsFractionRing.injective O K).countable
  have := (IsFractionRing.injective R k).countable
  have := Algebra.FiniteType.isNoetherianRing ℤ O
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  obtain ⟨g, hg⟩ :=
    extend_constants R k ((algebraMap K k).comp (algebraMap O K))
  refine ⟨K, _, _, _, spec R, spec O, u, specMap (algebraMap R k),
    specMap (algebraMap O K), specMap g,
    perfect, hclosed, inferInstanceAs (IsAffine (Spec _)), hu, ?_, ?_, ?_⟩
  · rw [specMap_scm]; exact w
  · rw [specMap_scm]; exact hb
  · rw [← specMap_comp, ← specMap_comp, hg]

/-- We can reach a stage by passing to a nonempty open. -/
theorem stage (h : Model z) (hne : ringChar k ≠ ℓ) :
    ∃ (K : Type) (_ : Field K) (_ : Countable K) (_ : Algebra K k)
      (X B : Land) (u : X.scm ⟶ T) (η : spec k ⟶ X) (θ : spec K ⟶ B)
      (g : X ⟶ B) (d : ℕ),
      IsOpenImmersion u ∧ η.scm ≫ u = z ∧ Stage ℓ d η θ g := by
  obtain ⟨K, _, _, _, X, B, u, η, θ, g, _, closed, _, _, w, base, comm⟩ := setup h
  -- Shrink to a chart.
  have hm := h.of_open u w
  obtain ⟨Y, i, d, hi, hn, chart, _⟩ := chart_open hm base comm
  obtain ⟨y, wy, hy⟩ := open_lift hm hi hn
  have cy : y ≫ i ≫ g = _ := (Category.assoc y i g).symm.trans (wy.symm ▸ comm)
  -- Then shrink base.
  obtain ⟨B', j, hj, _, _, hit, inv⟩ := refine_base chart.sm hne y
  obtain ⟨X', a, η', θ', g', hp, w', -, stage⟩ :=
    restrict d hy base cy chart closed j hj hit inv
  have := hj.bc hp.flip
  refine ⟨K, _, _, _, X', B', a.scm ≫ i.scm ≫ u, η', θ', g', d, inferInstance, ?_, stage⟩
  rw [← Category.assoc, ← comp_scm, w',
    ← Category.assoc, ← comp_scm, wy, w]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate
