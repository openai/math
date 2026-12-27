module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic

/-!
# Certifying number fields and integral bases: mathematical criterion

For a positive-dimensional commutative ℚ-algebra with a basis and some
endomorphisms, `Pass` gives sufficient conditions to be a field and for
the basis to be integral (`Pass.field`, `Pass.maximal`). They are checkable
with the coordinate operations (in particular, `scan` is over a finite box).

Idea: summing over endomorphisms will recover traces. Before knowing we
have a Galois extension, certify dual vectors directly. This detects
nilpotents and passes from integral elements to integral *scaled*
coordinates. Integral elements modulo the proposed order therefore
have representatives in the scan. Likewise idempotents: their scaled
coordinates are bounded via complex characters. In the converse
(`IntegralBasis.complete`), the scans only have to succeed for *some*
choice of cutoff L, so a qualitative criterion for integrality from
all powers suffices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl

open Module
variable {n : ℕ} {B : Type} [CommRing B] [Algebra ℚ B]

/-- An integer rational. -/
def Whole (x : ℚ) : Prop := (⌊x⌋ : ℚ) = x

@[simp] theorem whole_cast (x : ℤ) : Whole x := by simp [Whole]
@[simp] theorem whole_zero : Whole 0 := by simp [Whole]
@[simp] theorem whole_one : Whole 1 := by simp [Whole]

def InLattice (b : Basis (Fin n) ℚ B) (x : B) : Prop :=
  ∀ i, Whole (b.repr x i)

def Scaled (b : Basis (Fin n) ℚ B) (D : ℕ) (x : B) : Prop :=
  ∀ i, Whole (D * b.repr x i)

variable {b : Basis (Fin n) ℚ B} {D : ℕ}

theorem whole_iff (x : ℚ) : Whole x ↔ x ∈ Set.range (algebraMap ℤ ℚ) := by
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨x, rfl⟩
    exact whole_cast _

theorem lattice_iff {x : B} :
    InLattice b x ↔ x ∈ Submodule.span ℤ (Set.range b) := by
  simp_rw [b.mem_span_iff_repr_mem ℤ, InLattice, whole_iff]

theorem basis_lattice (b : Basis (Fin n) ℚ B) (i) : InLattice b (b i) :=
  lattice_iff.mpr (Submodule.subset_span ⟨_, rfl⟩)

theorem integral_of_scaled (hD : 0 < D) {x : B}
    (h : ∀ k : ℕ, Scaled b D (x ^ k)) : IsIntegral ℤ x := by
  let s := Set.range fun i => (D : ℚ)⁻¹ • b i
  refine .of_mem_of_fg _ ((Submodule.fg_span (s := s) (Set.finite_range _)).of_le ?_)
    x (Algebra.self_mem_adjoin_singleton ℤ x)
  rw [Algebra.adjoin_toSubmodule_le]
  intro y hy
  obtain ⟨k, rfl⟩ := Submonoid.mem_closure_singleton.mp hy
  change x ^ k ∈ Submodule.span ℤ s
  rw [← b.sum_repr (x ^ k)]
  apply Submodule.sum_mem
  intro i _
  have hi := (Submodule.span ℤ s).smul_mem ⌊D * b.repr (x ^ k) i⌋
    (Submodule.subset_span (Set.mem_range_self i))
  rw [← Int.cast_smul_eq_zsmul ℚ, h k i, smul_smul, mul_right_comm,
    mul_inv_cancel₀ (by positivity), one_mul] at hi
  exact hi

/-- Does the proposed ℤ-lattice define an order? -/
def OrderTest (b : Basis (Fin n) ℚ B) : Prop :=
  InLattice b 1 ∧ ∀ i j, InLattice b (b i * b j)

/-- Integer-scaled box. -/
def InBox (b : Basis (Fin n) ℚ B) (D K : ℕ) (x : B) : Prop :=
  Scaled b D x ∧ ∀ i, |D * b.repr x i| ≤ K

/-- Extra dual vectors, size bound and finite scan. -/
@[mk_iff]
structure Pass (b : Basis (Fin n) ℚ B) (g : Fin n → B →ₐ[ℚ] B) (w : Fin n → B)
    (D K L : ℕ) : Prop where
  base : OrderTest b
  pos : 0 < D
  le : D ≤ K
  good (i) : InLattice b (w i)
  dual (i j) : ∑ k, g k (b i * w j) =
    algebraMap ℚ B (D * b.repr (b i) j)
  size (i j) : n * ∑ k, |b.repr (b i * w j) k| ≤ K
  scan (x) : InBox b D K x →
    (x * x = x → x = 0 ∨ x = 1) ∧
    ((∀ k < L, Scaled b D (x ^ k)) → InLattice b x)

theorem OrderTest.integral (h : OrderTest b) {x : B} (hx : InLattice b x) :
    IsIntegral ℤ x := by
  refine integral_of_scaled (D := 1) (b := b) (by decide) ?_
  simp only [Scaled, Nat.cast_one, one_mul]
  intro k
  apply lattice_iff.mpr
  rw [lattice_iff] at hx
  let M := Submodule.span ℤ (Set.range b)
  have hM : M * M ≤ M := by
    unfold M
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact lattice_iff.mp (h.2 i j)
  induction k with
  | zero => rw [pow_zero]; exact lattice_iff.mp h.1
  | succ k ih => rw [pow_succ]; exact hM (Submodule.mul_mem_mul ih hx)

namespace Pass

variable {g : Fin n → B →ₐ[ℚ] B} {w : Fin n → B} {K L : ℕ} (h : Pass b g w D K L)
include h

theorem dual_eq (x : B) (j) : ∑ k, g k (x * w j) =
    algebraMap ℚ B (D * b.repr x j) := by
  conv_lhs => rw [← b.sum_repr x, Finset.sum_mul]
  simp_rw [map_sum, smul_mul_assoc, map_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, h.dual, Basis.repr_self_apply]
  rw [Fintype.sum_eq_single j]
  · simp [Algebra.smul_def, mul_comm]
  · intros; simp [*]

variable [Nontrivial B]

theorem scaled {x} (hx : IsIntegral ℤ x) : Scaled b D x := by
  intro i
  rw [whole_iff]
  refine IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (A := ℚ) (B := B)).mp ?_)
  rw [← h.dual_eq]
  refine IsIntegral.sum _ fun k _ => ?_
  exact (hx.mul (h.base.integral (h.good i))).map ((g k).restrictScalars ℤ)

theorem maximal (x : B) : InLattice b x ↔ IsIntegral ℤ x := by
  refine ⟨h.base.integral, fun hx => ?_⟩
  let y := ∑ i, (⌊b.repr x i⌋ : ℚ) • b i
  have hy : InLattice b y := fun i => by rw [b.repr_sum_self]; simp
  have hz := hx.sub (h.base.integral hy)
  have hs : InBox b D K (x - y) := by
    refine ⟨h.scaled hz, fun i => ?_⟩
    rw [map_sub, Finsupp.sub_apply, b.repr_sum_self, ← Int.fract, abs_of_nonneg]
    · exact (mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le).trans
        (by exact_mod_cast h.le)
    · exact mul_nonneg (by positivity) (Int.fract_nonneg _)
  have := (h.scan _ hs).2 (fun k _ => h.scaled (hz.pow k))
  rw [← sub_add_cancel x y, lattice_iff]
  exact add_mem (lattice_iff.mp this) (lattice_iff.mp hy)

omit h in
private theorem exists_char (b : Basis (Fin n) ℚ B) : Nonempty (B →ₐ[ℚ] ℂ) := by
  have := Module.Finite.of_basis b
  obtain ⟨I, _⟩ := Ideal.exists_maximal B
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ ℚ I)⟩

theorem reduced : IsReduced B := by
  obtain ⟨τ⟩ := exists_char b
  constructor
  intro x hx
  apply b.repr.injective
  ext i
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  refine ((mul_eq_zero (a := (D : ℚ))).mp ?_).resolve_left (by have := h.pos; positivity)
  apply (algebraMap ℚ ℂ).injective
  rw [map_zero, ← τ.commutes, ← h.dual_eq, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [map_mul, map_mul, ((hx.map (g k)).map τ).eq_zero, zero_mul]

omit [Nontrivial B] in
private theorem weight_bound (τ : B →ₐ[ℚ] ℂ) (j) :
    ‖τ (w j)‖ ≤ K / (n : ℝ) := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun i => ‖τ (b i)‖) ⟨j, Finset.mem_univ j⟩
  have pos : 0 < ‖τ (b i)‖ := by
    by_contra! hc
    have hz (k) := norm_le_zero_iff.mp ((hi k (Finset.mem_univ k)).trans hc)
    simpa [-Basis.sum_repr, hz] using congrArg τ (b.sum_repr 1)
  apply le_of_mul_le_mul_right _ pos
  rw [mul_comm, ← norm_mul, ← map_mul]
  calc
    _ ≤ (∑ k, |(b.repr (b i * w j) k : ℝ)|) * ‖τ (b i)‖ := by
      conv_lhs => rw [← b.sum_repr (b i * w j), map_sum]
      rw [Finset.sum_mul]
      apply norm_sum_le_of_le
      intro k _
      rw [map_smul, norm_smul, show ∀ x : ℚ, ‖x‖ = |(x : ℝ)| from fun _ => rfl]
      gcongr
      exact hi _ (Finset.mem_univ _)
    _ ≤ _ := by
      gcongr
      rw [le_div_iff₀' (by exact_mod_cast Fin.pos j)]
      exact_mod_cast h.size i j

open Polynomial in
theorem connected (x : B) (hx : IsIdempotentElem x) : x = 0 ∨ x = 1 := by
  obtain ⟨τ⟩ := exists_char b
  have hi : IsIntegral ℤ x := by
    refine ⟨X ^ 2 - X, monic_X_pow_sub (by rw [degree_X]; norm_num), ?_⟩
    simpa [pow_two, sub_eq_zero]
  refine (h.scan x ⟨h.scaled hi, fun i => ?_⟩).1 hx
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  have : ‖algebraMap ℚ ℂ (D * b.repr x i)‖ ≤ K := by
    rw [← τ.commutes, ← h.dual_eq, map_sum]
    exact (norm_sum_le_of_le _ (n := fun _ => K / (n : ℝ)) (by
      intro k _
      rw [map_mul, map_mul]
      rcases IsIdempotentElem.iff_eq_zero_or_one.mp ((hx.map (g k)).map τ) with e | e
      · rw [e, zero_mul, norm_zero]; positivity
      · rw [e, one_mul]
        exact h.weight_bound (τ.comp (g k)) i)).trans (by simp [mul_div_cancel₀ _ hn])
  rw [eq_ratCast, Complex.norm_ratCast] at this
  exact_mod_cast this

theorem field : IsField B := by
  refine ⟨exists_pair_ne B, mul_comm, fun {x} hx => ?_⟩
  have := Module.Finite.of_basis b
  have := IsArtinianRing.of_finite ℚ B
  have := h.reduced
  obtain ⟨k, y, e⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : B)
  rw [smul_eq_mul, smul_eq_mul, pow_succ, mul_assoc] at e
  have ht : x * (x * y - 1) = 0 := by
    apply IsNilpotent.eq_zero
    refine ⟨k + 1, ?_⟩
    rw [mul_pow, pow_succ', pow_succ' (x * y - 1), mul_assoc, ← mul_assoc (x ^ k),
      mul_sub, e, sub_self, zero_mul, mul_zero]
  rw [mul_sub, mul_one, sub_eq_zero] at ht
  refine ⟨y, (h.connected _ ?_).resolve_left (fun he => ?_)⟩
  · unfold IsIdempotentElem
    rw [← mul_assoc, mul_comm (x * y), ht]
  · rw [he, mul_zero] at ht
    exact hx ht.symm

end Pass

theorem small_finite (b : Basis (Fin n) ℚ B) (hd : 0 < D) (K : ℕ) :
    {x | InBox b D K x}.Finite := by
  apply Set.Finite.of_finite_image (f := fun x i => D * b.repr x i)
  · refine (Set.Finite.pi (fun _ =>
      (Set.finite_Icc (-(K : ℤ)) K).image (Int.cast : ℤ → ℚ))).subset ?_
    rintro _ ⟨x, hx, rfl⟩ i _
    have h := hx.1 i
    have : |(⌊D * b.repr x i⌋ : ℚ)| ≤ K := by rw [h]; exact hx.2 i
    exact ⟨_, abs_le.mp (by exact_mod_cast this), h⟩
  · intro x _ y _ hxy
    apply b.repr.injective
    ext i
    exact mul_left_cancel₀ (by positivity : (D : ℚ) ≠ 0) (congrFun hxy i)

/-- The basis is an integral basis. -/
def IntegralBasis (b : Basis (Fin n) ℚ B) : Prop :=
  ∀ x, InLattice b x ↔ IsIntegral ℤ x

theorem IntegralBasis.order (h : IntegralBasis b) : OrderTest b :=
  ⟨(h _).mpr isIntegral_one,
    fun i j => (h _).mpr (((h _).mp (basis_lattice b i)).mul ((h _).mp (basis_lattice b j)))⟩

open NumberField Filter

theorem exists_maximal (F : Type) [Field F] [NumberField F] :
    ∃ n, ∃ b : Basis (Fin n) ℚ F, IntegralBasis b := by
  refine ⟨_, (integralBasis F).reindex (Fintype.equivFin _), fun x => ?_⟩
  rw [lattice_iff, Basis.range_reindex, mem_span_integralBasis]
  exact ⟨fun ⟨y, h⟩ => h ▸ y.property, fun h => ⟨⟨x, h⟩, rfl⟩⟩

private theorem clear_den (x : ℚ) :
    ∀ᶠ t : ℕ in atTop, Whole (t.factorial * x) := by
  filter_upwards [eventually_ge_atTop x.den] with t ht
  obtain ⟨d, e⟩ := Nat.dvd_factorial x.den_pos ht
  rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
  exact_mod_cast whole_cast (x.num * d)

theorem IntegralBasis.complete {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
    {b : Basis (Fin n) ℚ F} (h : IntegralBasis b) (e : Fin n ≃ Gal(F/ℚ)) :
    ∃ w D K L, Pass b (fun k => (e k).toAlgHom) w D K L := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, ∀ i j, Whole (t.factorial * b.repr (b.traceDual i) j) :=
    (eventually_all.mpr fun _ => eventually_all.mpr fun _ => clear_den _).exists
  let D := t.factorial
  have hd : 0 < D := Nat.factorial_pos _
  let w i := (D : ℚ) • b.traceDual i
  obtain ⟨K, hle, hsize⟩ :
      ∃ K, D ≤ K ∧ ∀ i j, n * ∑ k, |b.repr (b i * w j) k| ≤ K :=
    ((eventually_ge_atTop D).and (eventually_all.mpr fun _ =>
      eventually_all.mpr fun _ => tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop _))).exists
  have : ∀ᶠ L : ℕ in atTop, ∀ x, InBox b D K x →
      (∀ k < L, Scaled b D (x ^ k)) → InLattice b x := by
    refine (small_finite b hd K).eventually_all.mpr fun x _ => ?_
    by_cases hx : ∀ k : ℕ, Scaled b D (x ^ k)
    · exact Eventually.of_forall fun _ _ => (h _).mpr (integral_of_scaled hd hx)
    · obtain ⟨k, hk⟩ := not_forall.mp hx
      exact (eventually_gt_atTop k).mono fun _ hk' H => (hk (H k hk')).elim
  obtain ⟨L, hL⟩ := this.exists
  refine ⟨w, D, K, L, h.order, hd, hle, ?_, ?_, hsize,
    fun x hx => ⟨IsIdempotentElem.iff_eq_zero_or_one.mp, hL x hx⟩⟩
  · intro i j
    unfold w
    rw [map_smul, Finsupp.smul_apply]
    exact ht i j
  · intro i j
    refine (e.sum_comp (fun σ => σ (b i * w j))).trans ?_
    rw [← trace_eq_sum_automorphisms]
    dsimp [w]
    rw [mul_smul_comm, map_smul, Basis.trace_mul_traceDual, Basis.repr_self_apply]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl
