module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Weak

/-!
# Weak-ℓ continuity calculus

On a compact space, weakly continuous functions (for the algebraic vector space
structure on ℂ over ℚ_ℓ) have their range in a finite-dimensional subspace:
otherwise build an unbounded test functional on a basis chosen from the range.
Thus this is ordinary continuity for finite-dimensional subspaces, and for example
is preserved under multiplication. (It is not in general preserved under
inversion even for a nonvanishing function, as denominators involving
transcendental parameters could increase the span to infinite dimension.)
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open scoped Abelian
open Function Set Module Filter Topology

namespace Weak

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {f g : X → ℂ}

theorem const (c : ℂ) : Weak ℓ (fun _ : X => c) :=
  fun _ => continuous_const

theorem congr (hf : Weak ℓ f) (h : ∀ x, f x = g x) : Weak ℓ g :=
  funext h ▸ hf

theorem comp (hf : Weak ℓ f) {h : Y → X} (hh : Continuous h) :
    Weak ℓ (fun y => f (h y)) :=
  fun φ => (hf φ).comp hh

theorem of_comp {h : Y → X} (hh : IsQuotientMap h) (hf : Weak ℓ (fun y => f (h y))) :
    Weak ℓ f :=
  fun φ => hh.continuous_iff.mpr (hf φ)

theorem locally (h : ∀ x, ∃ g : X → ℂ, Weak ℓ g ∧ f =ᶠ[𝓝 x] g) :
    Weak ℓ f := by
  intro φ
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨g, hg, hfg⟩ := h x
  exact (hg φ).continuousAt.congr (hfg.mono fun _ hy => _root_.congrArg _ hy.symm)

theorem of_isLocallyConstant (hf : IsLocallyConstant f) : Weak ℓ f :=
  fun φ => (hf.comp φ).continuous

theorem linear (hf : Weak ℓ f) (L : ℂ →ₗ[ℚ_[ℓ]] ℂ) :
    Weak ℓ (fun x => L (f x)) :=
  fun φ => hf (φ.comp L)

theorem const_mul (hf : Weak ℓ f) (c : ℂ) : Weak ℓ (fun x => c * f x) :=
  hf.linear (LinearMap.mulLeft _ c)

theorem mul_const (hf : Weak ℓ f) (c : ℂ) : Weak ℓ (fun x => f x * c) :=
  hf.linear (LinearMap.mulRight _ c)

theorem neg (hf : Weak ℓ f) : Weak ℓ (fun x => -f x) :=
  hf.linear (-LinearMap.id)

theorem smul {a : X → ℚ_[ℓ]} (hf : Weak ℓ f) (ha : Continuous a) :
    Weak ℓ (fun x => a x • f x) :=
  fun φ => (ha.smul (hf φ)).congr fun _ => (φ.map_smul _ _).symm

theorem add (hf : Weak ℓ f) (hg : Weak ℓ g) : Weak ℓ (fun x => f x + g x) :=
  fun φ => ((hf φ).add (hg φ)).congr fun _ => (φ.map_add _ _).symm

theorem sub (hf : Weak ℓ f) (hg : Weak ℓ g) : Weak ℓ (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

variable {ι : Type*}

theorem sum {s : Finset ι} {u : ι → X → ℂ} (h : ∀ i ∈ s, Weak ℓ (u i)) :
    Weak ℓ (fun x => ∑ i ∈ s, u i x) := by
  intro φ
  simp only [map_sum]
  exact continuous_finsetSum s fun i hi => h i hi φ

theorem isClosed_mem (hf : Weak ℓ f) (S : Submodule ℚ_[ℓ] ℂ) :
    IsClosed {x | f x ∈ S} := by
  rw [isClosed_iff_frequently]
  intro x h
  change f x ∈ S
  by_contra h'
  obtain ⟨φ, hne, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h' inferInstance
  apply hne
  refine isClosed_iff_frequently.mp (isClosed_eq (hf φ) continuous_const) x ?_
  refine h.mono fun y hy => ?_
  have : φ (f y) ∈ S.map φ := ⟨_, hy, rfl⟩
  rwa [hφ] at this

theorem isClosed_eq (hf : Weak ℓ f) (hg : Weak ℓ g) :
    IsClosed {x | f x = g x} := by
  simpa only [Submodule.mem_bot, sub_eq_zero] using (hf.sub hg).isClosed_mem ⊥

variable {E : Type*} [AddCommGroup E] [Module ℚ_[ℓ] E]

/-- Continuous scalar coordinates after lifting along an injection. -/
theorem continuous_coordinate {u : X → E} (i : E →ₗ[ℚ_[ℓ]] ℂ) (hi : Injective i)
    (h : Weak ℓ (fun x => i (u x))) (L : E →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) :
    Continuous (fun x => L (u x)) := by
  obtain ⟨j, hj⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine (h (L.comp j)).congr fun x => ?_
  change L ((j.comp i) _) = _
  rw [hj]
  rfl

section
variable [Module.Finite ℚ_[ℓ] E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℚ_[ℓ] E] {u : X → E}

theorem continuous_lift (i : E →ₗ[ℚ_[ℓ]] ℂ) (hi : Injective i)
    (h : Weak ℓ (fun x => i (u x))) : Continuous u := by
  let b := Module.finBasis ℚ_[ℓ] E
  have : Continuous (fun x => ∑ j, b.coord j (u x) • b j) :=
    continuous_finsetSum _ (fun j _ => (h.continuous_coordinate i hi (b.coord j)).smul continuous_const)
  exact this.congr fun x => b.sum_repr (u x)

theorem of_continuous [T2Space E] (i : E →ₗ[ℚ_[ℓ]] ℂ) (h : Continuous u) :
    Weak ℓ (fun x => i (u x)) :=
  fun φ => (φ.comp i).continuous_of_finiteDimensional.comp h

end

variable [CompactSpace X]

omit [Algebra ℚ_[ℓ] ℂ] in
private theorem finite_of_span {u : X → E} (hs : ⊤ ≤ Submodule.span ℚ_[ℓ] (range u))
    (h : ∀ L : E →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Continuous (fun x => L (u x))) :
    Module.Finite ℚ_[ℓ] E := by
  obtain ⟨σ, b, hb⟩ : ∃ (σ : Set E) (b : Basis σ ℚ_[ℓ] E), range b ⊆ range u :=
    ⟨_, Basis.ofSpan hs, Basis.ofSpan_subset hs⟩
  cases finite_or_infinite σ
  · exact Module.Finite.of_basis b
  let e := Infinite.natEmbedding σ
  choose a ha using fun n : ℕ => NormedField.exists_lt_norm ℚ_[ℓ] (n : ℝ)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (h ((b.constr ℚ_[ℓ]) (extend e a 0))).continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt C
  obtain ⟨x, hx⟩ := hb (mem_range_self (f := b) (e n))
  specialize hC x (mem_univ _)
  rw [hx, Basis.constr_basis, e.injective.extend_apply] at hC
  exact (not_lt_of_ge hC (hn.trans (ha n))).elim

theorem finite_span (hf : Weak ℓ f) :
    Module.Finite ℚ_[ℓ] (Submodule.span ℚ_[ℓ] (range f)) := by
  let S := Submodule.span ℚ_[ℓ] (range f)
  let u (x : X) : S := ⟨f x, Submodule.subset_span (mem_range_self _)⟩
  apply finite_of_span (u := u) _ (continuous_coordinate S.subtype S.subtype_injective hf)
  apply ge_of_eq
  apply Submodule.map_injective_of_injective S.subtype_injective
  rw [Submodule.map_subtype_top, Submodule.map_span, ← range_comp]
  rfl

theorem expansion (hf : Weak ℓ f) :
    ∃ (n : ℕ) (b : Fin n → ℂ) (c : Fin n → X → ℚ_[ℓ]), (∀ i, Continuous (c i)) ∧
      (∀ x, ∑ i, c i x • b i = f x) := by
  let S := Submodule.span ℚ_[ℓ] (range f)
  have : Module.Finite ℚ_[ℓ] S := hf.finite_span
  let u (x : X) : S := ⟨f x, Submodule.subset_span (mem_range_self _)⟩
  let b := Module.finBasis ℚ_[ℓ] S
  refine ⟨_, fun i => S.subtype (b i), fun i x => b.coord i (u x),
    fun i => continuous_coordinate S.subtype S.subtype_injective hf (b.coord i), fun x => ?_⟩
  simpa only [map_sum, map_smul] using! congrArg S.subtype (b.sum_repr (u x))

theorem mul (hf : Weak ℓ f) (hg : Weak ℓ g) : Weak ℓ (fun x => f x * g x) := by
  obtain ⟨n, b, c, hc, hf'⟩ := hf.expansion
  have : Weak ℓ (fun x => ∑ i, c i x • (b i * g x)) :=
    sum fun i _ => (hg.const_mul _).smul (hc i)
  apply this.congr
  intro x
  rw [← hf', Finset.sum_mul]
  simp only [smul_mul_assoc]

theorem pow (hf : Weak ℓ f) (n : ℕ) : Weak ℓ (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const 1 : Weak ℓ (fun _ : X => 1))
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem prod {s : Finset ι} {u : ι → X → ℂ} (h : ∀ i ∈ s, Weak ℓ (u i)) :
    Weak ℓ (fun x => ∏ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Weak
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
