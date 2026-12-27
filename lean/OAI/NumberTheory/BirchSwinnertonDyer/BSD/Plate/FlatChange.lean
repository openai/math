module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGChange
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.Algebra.FiveLemma

/-!
# Flat base change

Preserving and reflecting injections/surjections/exact sequences,
and BC versions of five lemmas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Function
open scoped TensorProduct

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {σ : R →+* S} {τ : S →+* T}
  {M M' : Type}
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {N N' : Type}
  [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']
  {P P' : Type}
  [AddCommGroup P] [Module T P] [AddCommGroup P'] [Module T P']
  {f : M → N} {f' : M' → N'} {g : N → P}
  {M'' : Type}
  [AddCommGroup M''] [Module R M'']
  {N'' : Type}
  [AddCommGroup N''] [Module S N'']
  {f'' : M'' → N''}

namespace Extend

variable {u : M →ₗ[R] M'} {v : M' →ₗ[R] M''}

theorem map_surjective (σ : R →+* S) (h : Surjective u) : Surjective (map σ u) := by
  let := σ.toAlgebra
  exact LinearMap.baseChange_surjective S h

theorem map_exact_right (σ : R →+* S) (h : Exact u v) (s : Surjective v) :
    Exact (map σ u) (map σ v) := by
  let := σ.toAlgebra
  exact lTensor_exact S h s

section

variable (hσ : σ.Flat)
include hσ

theorem map_injective (h : Injective u) : Injective (map σ u) := by
  let := σ.toAlgebra
  have : Module.Flat R S := hσ
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := S) u h

theorem map_exact (h : Exact u v) : Exact (map σ u) (map σ v) := by
  let := σ.toAlgebra
  have : Module.Flat R S := hσ
  exact Module.Flat.lTensor_exact S h

end

variable (hσ : σ.FaithfullyFlat) (u v)
include hσ

theorem unit_injective : Injective (unit σ (M := M)) := by
  let := σ.toAlgebra
  have : Module.FaithfullyFlat R S := hσ
  exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) M

theorem map_injective_iff : Injective (map σ u) ↔ Injective u := by
  let := σ.toAlgebra
  have : Module.FaithfullyFlat R S := hσ
  exact Module.FaithfullyFlat.lTensor_injective_iff_injective R S u

theorem map_surjective_iff : Surjective (map σ u) ↔ Surjective u := by
  let := σ.toAlgebra
  have : Module.FaithfullyFlat R S := hσ
  exact Module.FaithfullyFlat.lTensor_surjective_iff_surjective R S u

theorem map_exact_iff : Exact (map σ u) (map σ v) ↔ Exact u v := by
  let := σ.toAlgebra
  have : Module.FaithfullyFlat R S := hσ
  exact Module.FaithfullyFlat.lTensor_exact_iff_exact R S u v


end Extend

namespace IsBC

theorem injective (hf : IsBC σ f) (hσ : σ.FaithfullyFlat) : Injective f := by
  intro x y h
  apply Extend.unit_injective hσ
  apply hf.extend_bijective.1
  rw [IsSL.extend_unit, IsSL.extend_unit, h]

section Transfer

variable (hf : IsBC σ f) (hf' : IsBC σ f')
  (u : M →ₗ[R] M') (v : N →ₗ[S] N') (e : ∀ x, v (f x) = f' (u x))
include hf hf' e

theorem extend_map (x : Extend σ M) :
    v (hf.extend x) = hf'.extend (Extend.map σ u x) :=
  hf.extend_naturality hf'.sl u v e x

theorem comp_extend :
    v ∘ hf.extend = hf'.extend ∘ Extend.map σ u :=
  funext (hf.extend_map hf' u v e)

theorem injective_iff_map : Injective v ↔ Injective (Extend.map σ u) := by
  rw [← Injective.of_comp_iff' v hf.extend_bijective,
      hf.comp_extend hf' u v e, hf'.extend_bijective.1.of_comp_iff]

theorem surjective_iff_map : Surjective v ↔ Surjective (Extend.map σ u) := by
  rw [← Surjective.of_comp_iff v hf.extend_bijective.2,
      hf.comp_extend hf' u v e, Surjective.of_comp_iff' hf'.extend_bijective]

theorem transfer_injective (hσ : σ.Flat) (h : Injective u) : Injective v :=
  (hf.injective_iff_map hf' u v e).mpr (Extend.map_injective hσ h)

theorem transfer_surjective (h : Surjective u) : Surjective v :=
  (hf.surjective_iff_map hf' u v e).mpr (Extend.map_surjective _ h)

theorem transfer_bijective (h : Bijective u) : Bijective v := by
  have hb : IsBC σ (v ∘ f) := (hf'.pre (.of_linear u) h).congr fun x => (e x).symm
  exact (hf.post_iff (.of_linear v)).mp hb

theorem injective_iff (hσ : σ.FaithfullyFlat) : Injective v ↔ Injective u :=
  (hf.injective_iff_map hf' u v e).trans (Extend.map_injective_iff _ hσ)

theorem surjective_iff (hσ : σ.FaithfullyFlat) : Surjective v ↔ Surjective u :=
  (hf.surjective_iff_map hf' u v e).trans (Extend.map_surjective_iff _ hσ)

theorem bijective_iff (hσ : σ.FaithfullyFlat) : Bijective v ↔ Bijective u :=
  and_congr (hf.injective_iff hf' u v e hσ) (hf.surjective_iff hf' u v e hσ)

variable (hf'' : IsBC σ f'')
  (u' : M' →ₗ[R] M'') (v' : N' →ₗ[S] N'') (e' : ∀ x, v' (f' x) = f'' (u' x))
include hf'' e'

theorem exact_iff_map :
    Exact v v' ↔ Exact (Extend.map σ u) (Extend.map σ u') :=
  Exact.iff_of_ladder_linearEquiv
    (e₁ := .ofBijective _ hf.extend_bijective)
    (e₂ := .ofBijective _ hf'.extend_bijective)
    (e₃ := .ofBijective _ hf''.extend_bijective)
    (LinearMap.ext (hf.extend_map hf' u v e))
    (LinearMap.ext (hf'.extend_map hf'' u' v' e'))

theorem transfer_exact (hσ : σ.Flat) (h : Exact u u') : Exact v v' :=
  (hf.exact_iff_map hf' u v e hf'' u' v' e').mpr (Extend.map_exact hσ h)

theorem transfer_exact_right (h : Exact u u') (s : Surjective u') : Exact v v' :=
  (hf.exact_iff_map hf' u v e hf'' u' v' e').mpr (Extend.map_exact_right _ h s)

theorem exact_iff (hσ : σ.FaithfullyFlat) : Exact v v' ↔ Exact u u' :=
  (hf.exact_iff_map hf' u v e hf'' u' v' e').trans (Extend.map_exact_iff _ _ hσ)

end Transfer

theorem of_comp_right (hg : IsBC τ g) (hτ : τ.FaithfullyFlat)
    (hf : IsSL σ f) (h : IsBC (τ.comp σ) (g ∘ f)) : IsBC σ f := by
  rw [iff_extend hf]
  have hh : IsBC τ (g ∘ hf.extend) := by
    apply (Extend.bc σ M).of_comp (show IsSL τ (g ∘ hf.extend) from
      hg.sl.comp (.of_linear hf.extend))
    exact h.congr (by simp)
  exact (hh.bijective_iff hg hf.extend .id (fun _ => rfl) hτ).mp bijective_id

theorem comp_right_iff (hg : IsBC τ g) (hτ : τ.FaithfullyFlat)
    (hf : IsSL σ f) : IsBC (τ.comp σ) (g ∘ f) ↔ IsBC σ f :=
  ⟨hg.of_comp_right hτ hf, hg.comp⟩

section

variable (u : M →ₗ[R] M') (v : M' →ₗ[R] M'')
  (u' : N →ₗ[S] N') (v' : N' →ₗ[S] N'')
  (ex : Exact u v) (ex' : Exact u' v')
  (eu : ∀ x, u' (f x) = f' (u x))
  (ev : ∀ x, v' (f' x) = f'' (v x))
include ex ex' eu ev

theorem left_exact (hσ : σ.Flat)
    (iu : Injective u) (iu' : Injective u')
    (hf' : IsBC σ f') (hf'' : IsBC σ f'') : IsBC σ f := by
  have hf : IsSL σ f :=
    ⟨fun x y => iu' (by simp [eu,hf'.map_add]), fun r x => iu' (by simp [eu,hf'.map_smul])⟩
  rw [iff_extend hf]
  exact LinearMap.bijective_of_bijective_of_injective_of_left_exact
    (Extend.map σ u) (Extend.map σ v) u' v' hf.extend hf'.extend hf''.extend
    (LinearMap.ext (hf.extend_naturality hf'.sl u u' eu))
    (LinearMap.ext (hf'.extend_map hf'' v v' ev))
    (Extend.map_exact hσ ex) ex'
    hf'.extend_bijective hf''.extend_bijective.1 (Extend.map_injective hσ iu) iu'

theorem right_exact
    (sv : Surjective v) (sv' : Surjective v')
    (hf : IsBC σ f) (hf' : IsBC σ f') : IsBC σ f'' := by
  have hf'' : IsSL σ f'' := by
    constructor
    · intro x y
      obtain ⟨x,rfl⟩ := sv x
      obtain ⟨y,rfl⟩ := sv y
      rw [← map_add, ← ev, hf'.map_add, map_add, ev, ev]
    · intro r x
      obtain ⟨x,rfl⟩ := sv x
      rw [← map_smul, ← ev, hf'.map_smul, map_smul, ev]
  rw [iff_extend hf'']
  exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    (Extend.map σ u) (Extend.map σ v) u' v' hf.extend hf'.extend hf''.extend
    (LinearMap.ext (hf.extend_map hf' u u' eu))
    (LinearMap.ext (hf'.extend_naturality hf'' v v' ev))
    (Extend.map_exact_right σ ex sv) ex'
    hf.extend_bijective.2 hf'.extend_bijective (Extend.map_surjective σ sv) sv'

end

section

variable {A B : Type}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {A' B' : Type}
  [AddCommGroup A'] [Module S A'] [AddCommGroup B'] [Module S B']

theorem five (hσ : σ.Flat)
    (i : A →ₗ[R] M) (u : M →ₗ[R] M') (v : M' →ₗ[R] M'') (j : M'' →ₗ[R] B)
    (i' : A' →ₗ[S] N) (u' : N →ₗ[S] N') (v' : N' →ₗ[S] N'') (j' : N'' →ₗ[S] B')
    (hi : Exact i u) (ex : Exact u v) (hj : Exact v j)
    (hi' : Exact i' u') (ex' : Exact u' v') (hj' : Exact v' j')
    {a : A → A'} {b : B → B'}
    (ha : IsBC σ a) (hf : IsBC σ f) (hf' : IsSL σ f') (hf'' : IsBC σ f'') (hb : IsBC σ b)
    (ei : ∀ x, i' (a x) = f (i x)) (eu : ∀ x, u' (f x) = f' (u x))
    (ev : ∀ x, v' (f' x) = f'' (v x)) (ej : ∀ x, j' (f'' x) = b (j x)) :
    IsBC σ f' := by
  rw [iff_extend hf']
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (Extend.map σ i) (Extend.map σ u) (Extend.map σ v) (Extend.map σ j) i' u' v' j'
    ha.extend hf.extend hf'.extend hf''.extend hb.extend
    (LinearMap.ext (ha.extend_map hf i i' ei))
    (LinearMap.ext (hf.extend_naturality hf' u u' eu))
    (LinearMap.ext (hf'.extend_naturality hf''.sl v v' ev))
    (LinearMap.ext (hf''.extend_map hb j j' ej))
    (Extend.map_exact hσ hi) (Extend.map_exact hσ ex) (Extend.map_exact hσ hj)
    hi' ex' hj' ha.extend_bijective.2 hf.extend_bijective hf''.extend_bijective hb.extend_bijective.1

end

/-- Middle term comparison. Only right exactness needed upstairs and
left exactness downstairs (other assertions follow after tensoring). -/
theorem middle_exact
    (u : M →ₗ[R] M') (v : M' →ₗ[R] M'')
    (u' : N →ₗ[S] N') (v' : N' →ₗ[S] N'')
    (ex : Exact u v) (ex' : Exact u' v')
    (sv : Surjective v) (iu' : Injective u')
    (hf : IsBC σ f) (hf' : IsSL σ f') (hf'' : IsBC σ f'')
    (eu : ∀ x, u' (f x) = f' (u x)) (ev : ∀ x, v' (f' x) = f'' (v x)) : IsBC σ f' := by
  rw [iff_extend hf']
  have eu' := hf.extend_naturality hf' u u' eu
  have ev' := hf'.extend_naturality hf''.sl v v' ev
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x,rfl⟩ := (Extend.map_exact_right σ ex sv x).mp
      (hf''.extend_bijective.1 (by rw [← ev', hx, map_zero, map_zero]))
    have : x = 0 := hf.extend_bijective.1 (iu' (by rw [eu', hx, map_zero, map_zero]))
    rw [this,map_zero]
  · intro y
    obtain ⟨x,hx⟩ := hf''.extend_bijective.2 (v' y)
    obtain ⟨x,rfl⟩ := Extend.map_surjective σ sv x
    obtain ⟨z,hz⟩ := (ex' (y - hf'.extend x)).mp (by rw [map_sub,ev',hx,sub_self])
    obtain ⟨z,rfl⟩ := hf.extend_bijective.2 z
    exact ⟨Extend.map σ u z + x, by rw [map_add,← eu',hz,sub_add_cancel]⟩

end IsBC

theorem IsSL.range_extend (hf : IsSL σ f) :
    hf.extend.range = Submodule.span S (Set.range f) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x,rfl⟩
    induction x using (Extend.bc σ M).induction with
    | smul =>
      rw [_root_.map_smul, extend_unit]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
    | add _ _ h k =>
      rw [_root_.map_add]
      exact Submodule.add_mem _ h k
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,hf.extend_unit x⟩

theorem IsSL.extend_surjective_iff (hf : IsSL σ f) :
    Surjective hf.extend ↔ Submodule.span S (Set.range f) = ⊤ := by
  rw [← LinearMap.range_eq_top, hf.range_extend]

namespace IsBC

theorem of_injective_span (hf : IsBC σ f) (hσ : σ.Flat) (hf' : IsSL σ f')
    (u : M' →ₗ[R] M) (v : N' →ₗ[S] N) (e : ∀ x, v (f' x) = f (u x))
    (iu : Injective u)
    (h : Submodule.span S (Set.range f') = ⊤) :
    IsBC σ f' := by
  rw [iff_extend hf']
  refine ⟨fun x y hxy => Extend.map_injective hσ iu (hf.extend_bijective.1 ?_),
    hf'.extend_surjective_iff.mpr h⟩
  rw [← hf'.extend_naturality hf.sl u v e, ← hf'.extend_naturality hf.sl u v e, hxy]

theorem span_range (hf : IsBC σ f)
    (u : M →ₗ[R] M') (v : N →ₗ[S] N') (e : ∀ x, v (f x) = f' (u x)) :
    Submodule.span S (f' '' (u.range : Set M')) = v.range := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,e x⟩
  · rintro _ ⟨y,rfl⟩
    induction y using hf.induction with
    | smul s x =>
      rw [map_smul,e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,⟨x,rfl⟩,rfl⟩)
    | add _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k

theorem sub_iff (hf : IsBC σ f) (hσ : σ.Flat)
    (u : M' →ₗ[R] M) (v : N' →ₗ[S] N) (e : ∀ x, v (f' x) = f (u x))
    (iu : Injective u) (iv : Injective v) :
    IsBC σ f' ↔ Submodule.span S (f '' (u.range : Set M)) = v.range := by
  refine ⟨fun hf' => hf'.span_range u v e, fun h => ?_⟩
  have hf' : IsSL σ f' :=
    ⟨fun _ _ => iv (by simp [e,hf.map_add]), fun _ _ => iv (by simp [e,hf.map_smul])⟩
  apply hf.of_injective_span hσ hf' u v e iu
  apply Submodule.map_injective_of_injective iv
  rw [Submodule.map_span, Submodule.map_top, ← h]
  congr 1
  rw [← Set.range_comp, LinearMap.coe_range, ← Set.range_comp]
  exact congrArg Set.range (funext e)

theorem submodule_iff (hf : IsBC σ f) (hσ : σ.Flat)
    {s : Submodule R M} {t : Submodule S N} {g : s → t} (e : ∀ x, (g x).val = f x) :
    IsBC σ g ↔ Submodule.span S (f '' s) = t := by
  rw [hf.sub_iff hσ s.subtype t.subtype e s.subtype_injective t.subtype_injective]
  simp

theorem quotient (hf : IsBC σ f)
    {s : Submodule R M} {t : Submodule S N} (ht : Submodule.span S (f '' s) = t)
    {g : M ⧸ s → N ⧸ t} (e : ∀ x, t.mkQ (f x) = g (s.mkQ x)) :
    IsBC σ g := by
  -- `right_exact` using extension of s → t (s itself needn't BC to t).
  let u := s.subtype
  let v := (show IsSL σ (f ∘ u) from hf.sl.comp (.of_linear u)).extend
  have hov (x) : v (Extend.unit σ x) = f (u x) := IsSL.extend_unit ..
  have hv : v.range = t := ((Extend.bc _ _).span_range u v hov).symm.trans (by simpa [u] using ht)
  exact right_exact u s.mkQ v t.mkQ
    (LinearMap.exact_subtype_mkQ _) (by
      rw [LinearMap.exact_iff, Submodule.ker_mkQ, hv])
    hov e s.mkQ_surjective t.mkQ_surjective (Extend.bc ..) hf

theorem quotient_iff (hf : IsBC σ f)
    {s : Submodule R M} {t : Submodule S N}
    {g : M ⧸ s → N ⧸ t} (e : ∀ x, t.mkQ (f x) = g (s.mkQ x)) :
    IsBC σ g ↔ Submodule.span S (f '' s) = t := by
  refine ⟨fun hg => ?_, fun ht => hf.quotient ht e⟩
  let u := s.subtype
  let v := (show IsSL σ (f ∘ u) from hf.sl.comp (.of_linear u)).extend
  have hov (x) : v (Extend.unit σ x) = f (u x) := IsSL.extend_unit ..
  have he := (Extend.bc _ _).transfer_exact_right hf u v hov hg s.mkQ t.mkQ e
    (LinearMap.exact_subtype_mkQ _) s.mkQ_surjective
  rw [LinearMap.exact_iff, Submodule.ker_mkQ, ← (Extend.bc _ _).span_range u v hov] at he
  simpa [u] using he.symm

theorem mem_span_iff (hf : IsBC σ f) (hσ : σ.FaithfullyFlat)
    (s : Submodule R M) (x : M) :
    f x ∈ Submodule.span S (f '' s) ↔ x ∈ s := by
  let t := Submodule.span S (f '' s)
  let g := s.mapQ t hf.map (fun x hx => Submodule.subset_span ⟨x,hx,rfl⟩)
  have e (x) : t.mkQ (f x) = g (s.mkQ x) := rfl
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_eq_zero]
  change t.mkQ (f x) = 0 ↔ s.mkQ x = 0
  rw [e, map_eq_zero_iff g ((hf.quotient rfl e).injective hσ)]

theorem span_ker (hf : IsBC σ f) (hf' : IsBC σ f') (hσ : σ.Flat)
    (u : M →ₗ[R] M') (v : N →ₗ[S] N') (e : ∀ x, v (f x) = f' (u x)) :
    Submodule.span S (f '' u.ker) = v.ker := by
  let i := u.ker.subtype
  let j := (show IsSL σ (f ∘ i) from hf.sl.comp (.of_linear i)).extend
  have hij (x) : j (Extend.unit σ x) = f (i x) := IsSL.extend_unit ..
  have he := (Extend.bc _ _).transfer_exact hf i j hij hf' u v e hσ
    (by rw [LinearMap.exact_iff]; simp [i])
  rw [LinearMap.exact_iff, ← (Extend.bc _ _).span_range i j hij] at he
  simpa [i] using he.symm

end IsBC

variable {K : Type} [Field K]

theorem field_flat (σ : K →+* S) : σ.Flat := by
  let := σ.toAlgebra
  exact (inferInstance : Module.Flat K S)

theorem field_faithfullyFlat [Nontrivial S] (σ : K →+* S) : σ.FaithfullyFlat := by
  let := σ.toAlgebra
  exact (inferInstance : Module.FaithfullyFlat K S)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
