module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Soft
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Small
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FixedField

/-!
# Rational ℓ-adic forms with projectors

A semisimple complex representation of a compact group with weak
ℓ-adic trace can be handled by rational ℓ-adic representations.
The ℚℓ-span of orbits of a ℂ-basis is finite-dimensional. Its
scalar extension maps onto the original representation, and is
jointly detected in all its conjugates. Thus semisimple as well,
and we can project to the desired summand.

We also give an idempotent lifting lemma.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Trace Function
open scoped Abelian RepNotation TensorProduct

private lemma minimal {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Type*} (P : T → Prop) (F : T → Submodule ℂ V) (hne : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → F y ≤ F x → F x ≤ F y := by
  obtain ⟨x, hx, hm⟩ := (InvImage.wf F wellFounded_lt).has_min {x | P x} hne
  exact ⟨x, hx, fun y hy hl => by_contra fun h => hm y hy ⟨hl, h⟩⟩

/-- Lift a projector across a multiplicative correspondence. -/
public lemma lift_idem {B C : Type*} [Ring B] [Ring C] [Algebra ℂ B] [Algebra ℂ C]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]
    (S : Set (B × C)) (hm : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    (h1 : 1 ∈ S) (e : B) (he : e * e = e) (hs : e ∈ Submodule.span ℂ (Prod.fst '' S)) :
    ∃ f : C, f * f = f ∧ (e, f) ∈ Submodule.span ℂ S := by
  let D := Submodule.span ℂ S
  have hd : D * D ≤ D := by
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨x, hx, y, hy, rfl⟩; exact hm x hx y hy
  -- Choose t over e with minimal right ideal. Squaring shows left
  -- multiplication by t is an automorphism on that right ideal.
  let F (x) := D.map (LinearMap.mulLeft ℂ x)
  change e ∈ Submodule.span ℂ ((LinearMap.fst ℂ _ _) '' S) at hs
  rw [Submodule.span_image] at hs
  obtain ⟨t, ⟨ht, ht'⟩, hmin⟩ := minimal (fun x => x ∈ D ∧ x.1 = e) F hs
  let l : F t →ₗ[ℂ] F t := (LinearMap.mulLeft ℂ t).restrict (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hd (Submodule.mul_mem_mul ht hx), rfl⟩)
  have hl : Surjective l := by
    have hf : F t ≤ F (t * t) := by
      refine hmin _ ⟨hd (Submodule.mul_mem_mul ht ht), by simp [ht', he]⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hd (Submodule.mul_mem_mul ht hx), (mul_assoc ..).symm⟩
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := hf hy
    exact ⟨⟨_, x, hx, rfl⟩, Subtype.ext (mul_assoc ..).symm⟩
  obtain ⟨⟨u, hu⟩, hu'⟩ := hl ⟨t, 1, Submodule.subset_span h1, mul_one _⟩
  have tu : t * u = t := congrArg Subtype.val hu'
  obtain ⟨a, ha, ha'⟩ := hu
  change t * a = u at ha'
  have huD : u ∈ D := ha' ▸ hd (Submodule.mul_mem_mul ht ha)
  have hu2 : u * u ∈ F t :=
    ⟨a * u, hd (Submodule.mul_mem_mul ha huD), (mul_assoc ..).symm.trans (congrArg (· * u) ha')⟩
  have hi : (⟨_, hu2⟩ : F t) = ⟨u, a, ha, ha'⟩ :=
    (LinearMap.injective_iff_surjective.mpr hl) (Subtype.ext
      (show t * (u * u) = t * u by rw [← mul_assoc, tu, tu]))
  have hu1 : u.1 = e := calc
    _ = (t * u).1 := by rw [← ha']; simp [ht', ← mul_assoc, he]
    _ = e := by rw [tu, ht']
  exact ⟨u.2, congrArg (fun x => x.val.2) hi, hu1 ▸ huD⟩

variable {G : Type} [Group G]

-- Independence over K remains visible on testing relations against
-- all automorphisms: a minimal normalized relation descends.
private lemma joint_coeff {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
    {E : Type} [AddCommGroup E] [Module ℂ E] [Module K E] [IsScalarTower K ℂ E]
    {ι : Type} {b : ι → E} (hb : LinearIndependent K b)
    (S : Finset ι) (a : ι → ℂ)
    (h : ∀ σ : ℂ ≃ₐ[K] ℂ, ∑ i ∈ S, σ (a i) • b i = 0) :
    ∀ i ∈ S, a i = 0 := by
  classical
  induction S using Finset.induction_on generalizing a with
  | empty => simp
  | @insert j S hj ih =>
    by_cases h0 : a j = 0
    · have := ih a (fun σ => by simpa [hj, h0] using h σ)
      simpa [h0]
    let d (i) := (a j)⁻¹ * a i
    have hd : d j = 1 := inv_mul_cancel₀ h0
    have h' (σ : ℂ ≃ₐ[K] ℂ) : ∑ i ∈ insert j S, σ (d i) • b i = 0 := by
      simp_rw [d, map_mul, mul_smul, ← Finset.smul_sum, h, smul_zero]
    have hfix (τ : ℂ ≃ₐ[K] ℂ) (i) (hi : i ∈ insert j S) : τ (d i) = d i := by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [hd, map_one]
      · refine sub_eq_zero.mp (ih (fun i => τ (d i) - d i) (fun σ => ?_) i hi)
        have : ∑ k ∈ insert j S, σ (τ (d k) - d k) • b k = 0 := by
          simp_rw [map_sub, sub_smul, Finset.sum_sub_distrib]
          rw [show (∑ k ∈ insert j S, σ (τ (d k)) • b k) = 0 from h' (τ.trans σ),
            h' σ, sub_zero]
        simpa [hj, hd] using this
    choose! c hc using fun i hi =>
      BSD.Common.fixed_aut (K := K) (d i) (fun σ hs => hfix { σ with commutes' := hs } i hi)
    have he : ∑ i ∈ insert j S, c i • b i = 0 :=
      (Finset.sum_congr rfl fun i hi => (algebraMap_smul ℂ (c i) (b i)).symm.trans
        (congrArg (· • b i) (hc i hi))).trans (h' (.refl ..))
    have hz := linearIndependent_iff'.mp hb _ _ he j (Finset.mem_insert_self ..)
    have hh := hc j (Finset.mem_insert_self ..)
    rw [hz, map_zero, hd] at hh
    exact (zero_ne_one hh).elim

/-- Control of the larger representation used to realize coefficients. -/
public structure Coloured (V W : Rho G) : Prop where
  semisimple : W.Semisimple
  roots (g) : ∀ z ∈ W.roots g, ∃ u ∈ V.roots g, ∃ σ : ℂ →+* ℂ, σ u = z

-- Closed under joint embeddings: just combine into a finite product
-- with minimal kernel.
private lemma of_detected (V W : Rho G) (h : ∀ x : W,
    (∀ T : Rho G, Coloured V T → ∀ f : W.ρ →ᵣ T.ρ, f x = 0) → x = 0) :
    Coloured V W := by
  have h0 : Coloured V (.zero G) :=
    ⟨Rho.semisimple_zero G, fun g => by simp [Rho.roots_zero]⟩
  obtain ⟨⟨T, f⟩, ht, hm⟩ := minimal (fun d : Σ T : Rho G, W.ρ →ᵣ T.ρ => Coloured V d.1)
    (fun d => d.2.toLinearMap.ker) ⟨⟨_, 0⟩, h0⟩
  change Coloured V T at ht
  have hf : Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine h x fun R hr g => ?_
    have hv : Coloured V (T.prod R) := by
      refine ⟨ht.semisimple.prod hr.semisimple, fun i z hz => ?_⟩
      rw [Rho.roots_prod, Multiset.mem_add] at hz
      exact hz.elim (ht.roots i z) (hr.roots i z)
    exact congrArg Prod.snd (hm ⟨T.prod R, f.prod g⟩ hv (fun _ h => congrArg Prod.fst h) hx)
  obtain ⟨Y, e⟩ := ht.semisimple.split_of_injective f hf
  refine ⟨ht.semisimple.of_injective f hf, fun i z hz => ht.roots i z ?_⟩
  rw [e.roots_eq, Rho.roots_prod, Multiset.mem_add]; exact .inl hz

section

variable {K : Type} [Field K] [Algebra K ℂ] {E : Type} [AddCommGroup E]
  [Module K E] [FiniteDimensional K E]

private def lift (ρ : Representation K G E) (V : Rho G)
    [Module K V] [IsScalarTower K ℂ V]
    (p : E →ₗ[K] V) (hc : ∀ g x, p (ρ g x) = V.ρ g (p x)) :
    ρ.baseChange ℂ →ᵣ V.ρ :=
  .ofLinearMap (p.liftBaseChange ℂ) (by
    intro g x
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul => simp [hc])

private lemma coloured_of_restriction [CharZero K]
    (V : Rho G) (hv : V.Semisimple) [Module K V] [IsScalarTower K ℂ V]
    (ρ : Representation K G E)
    (p : E →ₗ[K] V) (hp : Injective p)
    (hc : ∀ g x, p (ρ g x) = V.ρ g (p x)) :
    Coloured V (Rho.of (ρ.baseChange ℂ)) := by
  let b := Module.finBasis K E
  refine of_detected _ _ fun x h => ?_
  obtain ⟨a, rfl⟩ : ∃ a : _ → ℂ, ∑ i, a i • ((1 : ℂ) ⊗ₜ[K] b i) = (x : ℂ ⊗[K] E) := by
    have ee := (b.baseChange ℂ).sum_repr x
    simp_rw [Module.Basis.baseChange_apply] at ee
    exact ⟨_, ee⟩
  suffices ∀ i ∈ Finset.univ, a i = 0 by
    exact Finset.sum_eq_zero (fun i hi => by simp [this i hi])
  refine joint_coeff (b.linearIndependent.map' p (LinearMap.ker_eq_bot.mpr hp)) _ _ (fun σ => ?_)
  let τ := σ.symm.toRingEquiv
  let T := V.transform τ
  let : Module K T := Module.compHom T (algebraMap K ℂ)
  have : IsScalarTower K ℂ T := ⟨fun _ _ _ => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let e := V.transformEquiv τ
  let q : E →ₗ[K] T := {
    toFun y := e (p y)
    map_add' := by intros; simp
    map_smul' := by
      intro c y
      rw [p.map_smul, ← algebraMap_smul ℂ, e.map_smulₛₗ]
      change σ.symm (algebraMap K ℂ c) • _ = _
      rw [σ.symm.commutes]; rfl
  }
  have ht : Coloured V T := by
    refine ⟨hv.transform τ, fun g z hz => ?_⟩
    rw [show T = V.transform τ from rfl, V.roots_transform] at hz
    obtain ⟨u, hu, he⟩ := Multiset.mem_map.mp hz
    exact ⟨u, hu, τ.toRingHom, he⟩
  have he := h T ht (lift ρ T q (fun g x =>
    (congrArg e (hc g x)).trans (V.transform_comm ..)))
  change q.liftBaseChange ℂ _ = 0 at he
  simp only [map_sum, map_smul, LinearMap.liftBaseChange_tmul, one_smul] at he
  apply e.injective
  rw [map_sum, map_zero, ← he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e.map_smulₛₗ]
  exact congrArg (· • q (b i)) (σ.symm_apply_apply _)

end

section

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
    [TopologicalSpace G] {V : Rho G}

section

variable [Module ℚ_[ℓ] V] [IsScalarTower ℚ_[ℓ] ℂ V]

private lemma orbit_finite [CompactSpace G] (h : Soft ℓ V) (x : V) :
    (Submodule.span ℚ_[ℓ] (Set.range (fun g => V.ρ g x))).FG := by
  let b := Module.finBasis ℂ V
  let c i := Submodule.span ℚ_[ℓ] (Set.range (fun g => b.coord i (V.ρ g x)))
  have : ∀ i, FiniteDimensional ℚ_[ℓ] (c i) := fun i => (h x _).finite_span
  let d := Submodule.span ℚ_[ℓ] (Set.range (fun g => V.ρ g x))
  let f i := (b.coord i).restrictScalars ℚ_[ℓ]
  have hf i : d ≤ (c i).comap (f i) :=
    Submodule.span_le.mpr (by
      rintro _ ⟨g, rfl⟩; exact Submodule.subset_span (Set.mem_range_self _))
  let l : d →ₗ[ℚ_[ℓ]] (∀ i, c i) := .pi (fun i => (f i).restrict (fun _ hx => hf i hx))
  exact Module.Finite.iff_fg.mp (Module.Finite.of_injective l (by
    intro x y e
    exact Subtype.ext (b.repr.injective
      (Finsupp.ext (fun i => congrArg Subtype.val (congrFun e i))))))

private lemma probe_continuous (h : Soft ℓ V) (x : V) (f : V →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) :
    Continuous (fun g => f (V.ρ g x)) := by
  let b := Module.finBasis ℂ V
  have hh : Continuous (fun g => ∑ i, f (b.coord i (V.ρ g x) • b i)) :=
    continuous_finsetSum _ fun i _ => h x (b.coord i)
      (f ∘ₗ (LinearMap.toSpanSingleton ℂ V (b i)).restrictScalars ℚ_[ℓ])
  refine hh.congr fun g => ?_
  rw [← map_sum]; exact congrArg f (b.sum_repr _)

end

/-- Restriction of coefficients. Enlarge a semisimple complex
representation V with weak character to a semisimple representation
defined over ℚℓ, with the same kernel, controlling all eigenvalues
by conjugates of those of V. -/
public lemma rational_enlargement [CompactSpace G] [ContinuousMul G]
    (hv : V.Semisimple) (h : Weak ℓ V.char) :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ_[ℓ] E) (_ : FiniteDimensional ℚ_[ℓ] E)
      (ρ : Representation ℚ_[ℓ] G E),
      (∀ x (f : E →ₗ[ℚ_[ℓ]] ℚ_[ℓ]), Continuous (fun g => f (ρ g x))) ∧
      V.ρ.ker ≤ ρ.ker ∧ Coloured V (Rho.of (ρ.baseChange ℂ)) ∧
      ∃ p : ρ.baseChange ℂ →ᵣ V.ρ, Surjective p := by
  have hs := hv.soft h
  let : Module ℚ_[ℓ] V := Module.compHom V (algebraMap ℚ_[ℓ] ℂ)
  have : IsScalarTower ℚ_[ℓ] ℂ V := ⟨fun _ _ _ => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let b := Module.finBasis ℂ V
  let d i := Submodule.span ℚ_[ℓ] (Set.range (fun g => V.ρ g (b i)))
  let E := ⨆ i, d i
  have he g i : V.ρ g (b i) ∈ E := (le_iSup d i) (Submodule.subset_span ⟨g, rfl⟩)
  have : FiniteDimensional ℚ_[ℓ] E := Module.Finite.iff_fg.mpr
    (Submodule.fg_iSup d fun i => orbit_finite hs (b i))
  let ρ := (V.ρ.restrictScalars ℚ_[ℓ]).subrepresentation E (by
    intro g
    refine iSup_le (fun i => Submodule.span_le.mpr ?_)
    rintro _ ⟨g', rfl⟩
    simpa [map_mul] using he (g * g') i)
  have hc (g) (x) : E.subtype (ρ g x) = V.ρ g (E.subtype x) := rfl
  refine ⟨E, inferInstance, inferInstance, inferInstance, ρ, ?_, ?_,
    coloured_of_restriction V hv ρ E.subtype E.subtype_injective hc,
    lift ρ V _ hc, ?_⟩
  · intro x f
    obtain ⟨f', rfl⟩ := f.exists_extend
    exact probe_continuous hs x f'
  · intro g hg
    exact LinearMap.ext fun x => Subtype.ext (show V.ρ g x.val = x.val from by
      rw [show V.ρ g = 1 from hg]; rfl)
  · change Surjective (E.subtype.liftBaseChange ℂ)
    intro x
    refine ⟨∑ i, (b.repr x i) ⊗ₜ[ℚ_[ℓ]] (⟨b i, by simpa using he 1 i⟩ : E), ?_⟩
    rw [map_sum]
    simp_rw [LinearMap.liftBaseChange_tmul]
    exact b.sum_repr _

end

/-- Formation of Hom commutes with field extension (spanning aspect).
Here we need it for endomorphisms. -/
public lemma baseChange_span {K L : Type} [Field K] [Field L] [Algebra K L]
    {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (ρ : Representation K G E)
    (D : Submodule L (Module.End L (L ⊗[K] E)))
    (h : ∀ f : ρ →ᵣ ρ, f.toLinearMap.baseChange L ∈ D)
    (φ : (ρ.baseChange L) →ᵣ (ρ.baseChange L)) :
    φ.toLinearMap ∈ D := by
  classical
  let b := Module.Free.chooseBasis K L
  let q := TensorProduct.equivFinsuppOfBasisLeft (N := E) b
  have hq (g : G) (y) (i) : q ((ρ.baseChange L) g y) i = ρ g (q y i) := by
    induction y with
    | tmul => simp [q]
    | add _ _ h₁ h₂ => simp [h₁, h₂]
  let c i : ρ →ᵣ ρ :=
    .ofLinearMap
      (Finsupp.lapply i ∘ₗ q.toLinearMap ∘ₗ φ.toLinearMap.restrictScalars K ∘ₗ
        TensorProduct.mk K _ _ 1)
      (by
        intro g x
        change q (φ ((ρ.baseChange L) g (1 ⊗ₜ x))) i = _
        rw [φ.comm, hq]; rfl)
  let e := (Module.finBasis K E).baseChange L
  let s := Finset.univ.biUnion fun j => (q (φ (e j))).support
  suffices φ.toLinearMap = ∑ i ∈ s, b i • (c i).toLinearMap.baseChange L from
    this ▸ D.sum_mem (fun i _ => D.smul_mem _ (h _))
  refine e.ext fun j => ?_
  have hs : (q (φ (e j))).support ⊆ s :=
    Finset.subset_biUnion_of_mem (fun k => (q (φ (e k))).support) (Finset.mem_univ j)
  rw [LinearMap.sum_apply]
  change φ (e j) = _
  refine (q.symm_apply_apply _).symm.trans ?_
  unfold q
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply,
    Finsupp.sum_of_support_subset _ hs _ (by intros; simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.smul_apply, e, Module.Basis.baseChange_apply,
    LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon
