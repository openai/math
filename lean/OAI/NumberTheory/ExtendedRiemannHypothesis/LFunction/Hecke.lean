module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.Nonvanishing
public import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.EulerFactors
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import OAI.NumberTheory.Transcendence.Arith.CFT.HeckeNorm
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.FinitePlace

/-!
# Transporting the Hecke critical-line assertion

We compare the place-indexed idèles of `Transcendence.Arith` with
the units of Mathlib's adèle ring. Pullback along the comparison map
preserves the Euler factors of finite-order Hecke characters.
Invariance of those factors under field isomorphisms lets us
transport the assertion from subfields of ℂ to any number field.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField OAI.NumberTheory.Transcendence Arith Filter

variable {K : Type} [Field K] [NumberField K]

namespace HeckeTransport

/-! ### Comparison on idèles -/

section Finite
variable (v : FinPlace K)

def finiteSeed : WithAbs v.abv →+* v.adicCompletion K :=
  (FinitePlace.embedding v).comp (WithAbs.equiv _).toRingHom

lemma continuous_finiteSeed : Continuous (finiteSeed v) := by
  have eq (x) : ‖finiteSeed v x‖ = ‖x‖ ^ v.deg :=
    (v.abv_pow_deg x.ofAbs).symm
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [eq]
  have h : Continuous fun x : WithAbs v.abv => ‖x‖ ^ v.deg := by fun_prop
  simpa [v.deg_pos.ne'] using h.tendsto 0

/-- Canonical comparison on local fields by continuity. -/
def finiteMap : v.place.Completion →+* v.adicCompletion K :=
  (UniformSpace.Completion.extensionHom _ (continuous_finiteSeed v)).comp
    v.place.completionEquiv.toRingHom

lemma finiteMap_algebraMap (x : K) :
    finiteMap v (algebraMap K _ x) = algebraMap K _ x :=
  UniformSpace.Completion.extensionHom_coe _ (continuous_finiteSeed v) (.toAbs _ x)

lemma continuous_finiteMap : Continuous (finiteMap v) :=
  (UniformSpace.Completion.continuous_extension (f := finiteSeed v)).comp
    v.place.completionEquiv_isometry.continuous

lemma norm_finiteMap (x) : ‖finiteMap v x‖ = ‖x‖ ^ v.deg := by
  refine v.place.denseRange_algebraMap.induction_on x
    (isClosed_eq (continuous_finiteMap v).norm (continuous_norm.pow _)) fun t => ?_
  rw [finiteMap_algebraMap, Place.norm_algebraMap]
  exact (v.abv_pow_deg t).symm

lemma surjective_finiteMap : Function.Surjective (finiteMap v) := by
  have proper : IsProperMap (finiteMap v) := by
    -- Proper since the two norms are related by taking positive powers.
    apply isProperMap_of_comp_of_t2 (continuous_finiteMap v)
      (continuous_norm.rpow_const (p := (v.deg : ℝ)⁻¹) (fun _ => .inr (by positivity)))
    convert isProperMap_dist (0 : v.place.Completion) using 1
    ext x
    rw [Function.comp_apply, norm_finiteMap, dist_zero_left,
      Real.pow_rpow_inv_natCast (norm_nonneg _) v.deg_pos.ne']
  intro y
  exact v.denseRange_algebraMap K |>.induction_on y proper.isClosedMap.isClosed_range
    (fun t => ⟨_, finiteMap_algebraMap v t⟩)

/-- Comparison of valuation and additive order in the two conventions. -/
lemma valuation_finiteMap_iff (x : v.place.Completionˣ) (n : ℤ) :
    Valued.v (finiteMap v x) = WithZero.exp (-n) ↔ v.ord x = n := by
  -- Compare with a global element of order n.
  obtain ⟨t, ht⟩ := v.exists_abv_eq_step_zpow (-n)
  let y := algebraMap K v.place.Completion t
  have hn : ‖y‖ = v.step ^ (-n) := (Place.norm_algebraMap _ _).trans ht
  have hv : Valued.v (finiteMap v y) = WithZero.exp (-n) := by
    rw [finiteMap_algebraMap]
    exact (v.valuedAdicCompletion_eq_valuation' t).trans ((v.abv_eq_step_zpow_iff t _).mp ht)
  rw [v.ord_eq_iff, ← hv, ← hn]
  rw [le_antisymm_iff, ← Valued.toNormedField.norm_le_iff,
    ← Valued.toNormedField.norm_le_iff, ← le_antisymm_iff,
    norm_finiteMap, norm_finiteMap, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) v.deg_pos.ne']

def localUnits : v.place.Completionˣ →* (v.adicCompletion K)ˣ :=
  Units.map (finiteMap v).toMonoidHom

lemma surjective_localUnits : Function.Surjective (localUnits v) :=
  IsLocalRing.surjective_units_map_of_local_ringHom _ (surjective_finiteMap v) inferInstance

def localComponent : v.place.Completionˣ →* v.adicCompletion K :=
  (finiteMap v).toMonoidHom.comp (Units.coeHom _)

lemma continuous_localComponent : Continuous (localComponent v) :=
  (continuous_finiteMap v).comp Units.continuous_val

lemma mapsTo_localComponent :
    Set.MapsTo (localComponent v) v.place.subgroup (v.adicCompletionIntegers K) := by
  intro x hx
  rw [SetLike.mem_coe, v.mem_adicCompletionIntegers _ K]
  change Valued.v (finiteMap v x) ≤ 1
  rw [← Valued.toNormedField.norm_le_one_iff, norm_finiteMap,
    (Place.mem_subgroup_fin _ _).mp hx, one_pow]

end Finite

section Global

omit [NumberField K] in
lemma tendsto_fin : Tendsto (@Place.fin K _) cofinite cofinite :=
  Function.Injective.tendsto_cofinite (fun _ _ => Place.fin.inj)

def finiteComponent : Idele K →* IsDedekindDomain.FiniteAdeleRing (𝓞 K) K :=
  RestrictedProduct.mapAlongMonoidHom
    (B₁ := Place.subgroup)
    (B₂ := fun v : FinPlace K => v.adicCompletionIntegers K)
    _ _ Place.fin tendsto_fin localComponent (.of_forall mapsTo_localComponent)

lemma continuous_finiteComponent : Continuous (finiteComponent (K := K)) :=
  RestrictedProduct.mapAlong_continuous
    (fun v : Place K => v.Completionˣ) (fun v : FinPlace K => v.adicCompletion K)
    (A₁ := fun v => v.subgroup) (A₂ := fun v => v.adicCompletionIntegers K)
    Place.fin tendsto_fin
    (fun v : FinPlace K => localComponent v) (.of_forall mapsTo_localComponent)
    continuous_localComponent

def infiniteMap (v : InfinitePlace K) : (Place.inf v).Completion ≃+* v.Completion :=
  (Place.inf v).completionEquiv.trans (InfinitePlace.Completion.equiv v).symm

lemma continuous_infiniteMap (v : InfinitePlace K) : Continuous (infiniteMap v) :=
  (show Isometry (infiniteMap v) from Isometry.of_dist_eq fun _ _ => rfl).continuous

def infiniteComponent : Idele K →* InfiniteAdeleRing K :=
  MonoidHom.pi fun v => (infiniteMap v).toRingHom.toMonoidHom.comp
    ((Units.coeHom _).comp (Idele.eval (.inf v)))

lemma continuous_infiniteComponent : Continuous (infiniteComponent (K := K)) :=
  continuous_pi fun v => (continuous_infiniteMap v).comp
    (Units.continuous_val.comp (Idele.continuous_eval _))

/-- The map on idèles. -/
def ideleMap : Idele K →* (AdeleRing (𝓞 K) K)ˣ :=
  (infiniteComponent.prod finiteComponent).toHomUnits

lemma continuous_ideleMap : Continuous (ideleMap (K := K)) := by
  have c := (continuous_infiniteComponent (K := K)).prodMk continuous_finiteComponent
  exact Units.continuous_iff.mpr ⟨c, c.comp continuous_inv⟩

lemma ideleMap_diag (x : Kˣ) :
    ideleMap (Idele.diag x) =
      Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom x := by
  apply Units.ext
  exact Prod.ext rfl (IsDedekindDomain.FiniteAdeleRing.ext K (fun v => finiteMap_algebraMap v x))

open scoped Classical in
lemma ideleMap_single (v : FinPlace K) (x) :
    ideleMap (Idele.single (.fin v) x) = ideleSingle v (localUnits v x) := by
  apply Units.ext
  refine Prod.ext ?_ (IsDedekindDomain.FiniteAdeleRing.ext K ?_)
  · funext w
    change infiniteMap w ((Idele.single (.fin v) x) (.inf w)) = 1
    rw [Idele.single_ne (by simp), Units.val_one, map_one]
  · intro w
    change localComponent w (Idele.single (.fin v) x (.fin w)) =
      RestrictedProduct.mulSingle
        (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers K) v (localComponent v x) w
    by_cases h : w = v
    · subst w
      rw [Idele.single_same, RestrictedProduct.mulSingle_eq_same]
    · rw [Idele.single_ne (by simpa), map_one, RestrictedProduct.mulSingle_eq_of_ne _ _ h]

end Global

open scoped Classical

/-! ### Comparison on characters -/

variable (χ : HeckeCharacter K)

lemma mem_qbar (x) : χ.character x ∈ qbar := by
  obtain ⟨n, hn, h⟩ := χ.finite_order
  exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hn ((h x).symm ▸ isAlgebraic_one))

def asChar : CFT.Char (Ideles K) where
  toMonoidHom := χ.character.toMonoidHom.codRestrict qbar (mem_qbar χ)
  isOpen_ker := by
    obtain ⟨n, hn, h⟩ := χ.finite_order
    let S := (Polynomial.nthRoots n (1 : ℂ)).toFinset
    have hx (x) : χ.character x ∈ S :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hn).mpr (h x))
    convert (isOpen_discrete {z : S | (z : ℂ) = 1}).preimage (χ.character.continuous.subtype_mk hx)
    ext x
    exact Subtype.ext_iff

/-- The character viewed in the place-indexed model. -/
def asHecke : CFT.Hecke K where
  toChar := (asChar χ).comp ideleMap continuous_ideleMap
  principal x := Subtype.ext <| by
    change χ.character (ideleMap (Idele.diag x)) = (1 : ℂ)
    rw [ideleMap_diag, χ.principal]

lemma component_asHecke (v : FinPlace K) (x) :
    ((asHecke χ).component (.fin v) x : ℂ) = χ.character (ideleSingle v (localUnits v x)) :=
  congrArg χ.character (ideleMap_single v x)

lemma asHecke_unramified (v : FinPlace K) :
    (asHecke χ).Unramified v ↔ IsUnramifiedAt χ v := by
  rw [CFT.Hecke.unramified_iff, IsUnramifiedAt, (surjective_localUnits v).forall]
  refine forall_congr' fun x => imp_congr ?_ ?_
  · simpa using! (valuation_finiteMap_iff v x 0).symm
  · rw [← component_asHecke]
    exact Subtype.ext_iff

theorem euler_asHecke : HasHeckeEulerFactors χ (asHecke χ).eulerDen where
  exists_uniformizer (v : FinPlace K) :=
    ⟨localUnits v v.uniformizer, (valuation_finiteMap_iff _ _ 1).mpr v.ord_uniformizer⟩
  formula v u hu s := by
    obtain ⟨x, rfl⟩ := surjective_localUnits v u
    have hx := (valuation_finiteMap_iff v x 1).mp hu
    rw [CFT.Hecke.eulerDen, ← asHecke_unramified, ← component_asHecke]
    split
    · next h => rw [h.component_eq, hx, zpow_one]
    · next h => simp [CFT.Hecke.euler, h]

/-! ### Transport along isomorphisms -/

variable {F : Type} [Field F] [NumberField F]

lemma euler_baseChange_equiv (ψ : CFT.Hecke K) (e : K ≃+* F) (w : FinPlace F) :
    (ψ.baseChange e.toRingHom).euler w = ψ.euler (w.comap e.toRingHom) := by
  by_cases hv : ψ.Unramified (w.comap e.toRingHom)
  · rw [hv.euler_baseChange rfl, FinPlace.relF_equiv, pow_one]
  · have hw : ¬ (ψ.baseChange e.toRingHom).Unramified w := by
      intro h
      have hw : (w.comap e.toRingHom).comap e.symm.toRingHom = w :=
        (finPlaceEquiv e).symm_apply_apply w
      have := h.baseChange hw
      rw [← CFT.Hecke.baseChange_comp,
        show e.symm.toRingHom.comp e.toRingHom = RingHom.id K from
          RingHom.ext e.symm_apply_apply, CFT.Hecke.baseChange_id] at this
      exact hv this
    rw [CFT.Hecke.euler, ite_eq_right hw, CFT.Hecke.euler, ite_eq_right hv]

lemma transport [Thesis.LTheory.{0}] (ψ : CFT.Hecke K)
    (S : Finset (FinPlace K)) (e : K ≃+* F) :
    IsLFunction ψ.eulerDen S
      ((ψ.baseChange e.toRingHom).L ((finPlaceEquiv e).symm.finsetCongr S)) where
  nf := CFT.Hecke.L_meromorphicNFOn ..
  ne _ hs := CFT.Hecke.L_ne_zero _ _ hs
  euler s hs := by
    apply (finPlaceEquiv e).hasProd_iff.mp
    convert (ψ.baseChange e.toRingHom).L_hasProd ((finPlaceEquiv e).symm.finsetCongr S) hs using 1
    funext w
    rw [Function.comp_apply, CFT.Hecke.eulerDen, absNorm_finPlaceEquiv, CFT.Hecke.eulerDen,
      euler_baseChange_equiv, ← finPlaceEquiv_apply]
    simp

end HeckeTransport

open HeckeTransport

/-- The Hecke corollary in terms of idèles and ℂ-valued characters
follows from the corresponding critical-line assertion for subfields of ℂ. -/
public theorem heckeCriticalStrip_of_nonvanishing [Thesis.LTheory.{0}]
    (h : HeckeNonvanishing) : HeckeCriticalStrip := by
  intro K _ _ χ
  refine ⟨_, euler_asHecke χ, fun S => ?_⟩
  -- Embed the base number field into ℂ.
  let i : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e := i.equivFieldRange.toRingEquiv
  have : NumberField i.fieldRange := NumberField.of_ringEquiv _ _ e
  let ψ := (asHecke χ).baseChange e.toRingHom
  let T := (finPlaceEquiv e).symm.finsetCongr S
  have hol {s : ℂ} (hs : s.re < 1) : AnalyticAt ℂ (ψ.L T) s :=
    ψ.L_analyticAt T (fun _ => ne_of_apply_ne Complex.re hs.ne)
  exact ⟨ψ.L T, transport (asHecke χ) S e, fun _ _ => hol,
    fun s lo hi off => ⟨hol hi, h i.fieldRange ψ T s lo hi off⟩⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis
