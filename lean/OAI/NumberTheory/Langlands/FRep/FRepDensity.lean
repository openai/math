module

public import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Density

Apply Jacobson density to direct sums: we realize compatible families of operators
simultaneously (in particular arbitrary operators on inequivalent simples over an
algebraically closed field).
-/

public section

set_option autoImplicit false

universe u

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Langlands

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

open scoped MonoidAlgebra

variable {X Y}

theorem Hom.comm_alg (f : X.Hom Y) (a : k[G]) (x : X) :
    f (X.ρ.asAlgebraHom a x) = Y.ρ.asAlgebraHom a (f x) :=
  (X.asL Y f).map_smul a x

/-- Double centralizer theorem. -/
theorem Semisimple.density (h : X.Semisimple) (p : Module.End k X)
    (hp : ∀ (f : X.Hom X) x, f (p x) = p (f x)) :
    ∃ a : k[G], X.ρ.asAlgebraHom a = p := by
  have := X.semisimple_iff_module.mp h
  have : Module.Finite (Module.End k[G] X.asModule) X.asModule :=
    Module.Finite.of_restrictScalars_finite k _ _
  let q : Module.End (Module.End k[G] X.asModule) X.asModule :=
    { toFun := p
      map_add' := p.map_add'
      map_smul' := fun f x => (hp ((X.asL X).symm f) x).symm }
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective q
  have := DFunLike.congr_fun ha
  exact ⟨a, LinearMap.ext this⟩

theorem Simple.centralizes [IsAlgClosed k] (h : X.Simple) (p : Module.End k X)
    (f : X.Hom X) (x : X) : f (p x) = p (f x) := by
  obtain ⟨a, rfl⟩ := h.exists_smul f
  exact (p.map_smul a x).symm

theorem Simple.density [IsAlgClosed k] (h : X.Simple) :
    Function.Surjective X.ρ.asAlgebraHom :=
  fun p => h.semisimple.density p (h.centralizes p)

variable (X) in
theorem alg_mem_span (a : k[G]) : X.ρ.asAlgebraHom a ∈ Submodule.span k (Set.range X.ρ) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [Representation.asAlgebraHom_of]
    exact Submodule.subset_span (Set.mem_range_self _)
  | add _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem Simple.span_range [IsAlgClosed k] (h : X.Simple) :
    Submodule.span k (Set.range X.ρ) = ⊤ := by
  refine top_unique fun p _ => ?_
  obtain ⟨a, rfl⟩ := h.density p
  exact X.alg_mem_span a

theorem simple_of_span_range (hd : 0 < X.dim) (h : Submodule.span k (Set.range X.ρ) = ⊤) :
    X.Simple := by
  refine X.simple_iff.mpr ⟨hd, fun S => ?_⟩
  by_cases hs : ∃ x ∈ S, x ≠ (0 : X)
  · right
    obtain ⟨x, hx, hx0⟩ := hs
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hx0
    have hstable : ∀ a ∈ Submodule.span k (Set.range X.ρ), a x ∈ S := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem _ ha => obtain ⟨g, rfl⟩ := ha; exact S.apply_mem g hx
      | zero => exact S.zero_mem
      | add _ _ _ _ h₁ h₂ => exact S.add_mem h₁ h₂
      | smul _ _ _ h => exact S.smul_mem _ h
    rw [h] at hstable
    exact top_unique fun y _ => by simpa [hf] using hstable (f.smulRight y) (Submodule.mem_top)
  · push Not at hs
    exact Or.inl (bot_unique fun x hx => Subrepresentation.mem_bot.mpr (hs x hx))

/-! ### Simultaneous density -/

private theorem simultaneous_density_small {ι : Type} [Fintype ι] (A : ι → FRep k G)
    (h : ∀ i, (A i).Semisimple) (p : ∀ i, Module.End k (A i))
    (hp : ∀ i j (f : (A i).Hom (A j)) x, f (p i x) = p j (f x)) :
    ∃ a : k[G], ∀ i, (A i).ρ.asAlgebraHom a = p i := by
  classical
  let q : Module.End k (pi A) := LinearMap.pi fun i => p i ∘ₗ LinearMap.proj i
  have qs (i : ι) (x : A i) : q (single A i x) = single A i (p i x) := by
    funext j
    change p j (single A i x j) = _
    by_cases hji : j = i
    · subst j; simp
    · simp [hji]
  have hq (f : (pi A).Hom (pi A)) (x) : f (q x) = q (f x) := by
    rw [← sum_single A x, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [qs]
    funext j
    exact hp i j ((proj A j).comp (f.comp (single A i))) (x i)
  obtain ⟨a, ha⟩ := (Semisimple.pi h).density q hq
  refine ⟨a, fun i => LinearMap.ext fun x => single_injective A i ?_⟩
  rw [(single A i).comm_alg, ha, qs]

variable {ι : Type*} [Finite ι] (A : ι → FRep k G)

theorem simultaneous_density (h : ∀ i, (A i).Semisimple) (p : ∀ i, Module.End k (A i))
    (hp : ∀ i j (f : (A i).Hom (A j)) x, f (p i x) = p j (f x)) :
    ∃ a : k[G], ∀ i, (A i).ρ.asAlgebraHom a = p i := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨a, ha⟩ := simultaneous_density_small (fun i => A (e.symm i))
    (fun i => h _) (fun i => p _) (fun i j => hp _ _)
  refine ⟨a, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := e.symm.surjective i
  exact ha j

variable (hs : ∀ i, (A i).Simple) (hn : Pairwise fun i j => ¬(A i).Iso (A j))

include hs hn

theorem density_simple (p : ∀ i, Module.End k (A i))
    (hp : ∀ i (f : (A i).Hom (A i)) x, f (p i x) = p i (f x)) :
    ∃ a : k[G], ∀ i, (A i).ρ.asAlgebraHom a = p i := by
  refine simultaneous_density A (fun i => (hs i).semisimple) p (fun i j f x => ?_)
  by_cases hij : i = j
  · subst j; exact hp ..
  · rw [(hs i).hom_eq_zero (hs j) (hn hij) f]; simp

variable [IsAlgClosed k]

theorem density_simple_algClosed (p : ∀ i, Module.End k (A i)) :
    ∃ a : k[G], ∀ i, (A i).ρ.asAlgebraHom a = p i :=
  density_simple A hs hn p (fun i => (hs i).centralizes _)

theorem span_range_simple :
    Submodule.span k (Set.range fun g i => (A i).ρ g) = ⊤ := by
  refine top_unique fun p _ => ?_
  obtain ⟨a, ha⟩ := density_simple_algClosed A hs hn p
  rw [← funext ha]
  clear ha
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    simp only [Representation.asAlgebraHom_of]
    exact Submodule.subset_span ⟨g, rfl⟩
  | add _ _ ha hb => simp only [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ ha => simp only [map_smul]; exact Submodule.smul_mem _ r ha

end OAI.NumberTheory.Langlands.FRep
