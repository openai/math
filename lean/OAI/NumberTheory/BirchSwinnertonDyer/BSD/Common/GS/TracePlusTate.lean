module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusMixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special

/-!
# (Co)homological inputs to trace cancellation

At good places the arithmetic spectrum on the Tate representation
is pure of weight one, with full compatibility. For a projected
Euler factor the spectrum to estimate is that of the contragredient
of the projected representation, Tate twisted to weight one (we use
geometric Frobenius in Euler factors).
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec.Trace CategoryTheory Filter
open scoped TensorProduct

variable {K : Type} [Field K]
  (A : GS K) [A.IsAV] (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

abbrev asAVBundle : AV K := ⟨A, inferInstance⟩

section
variable [CharZero K]

abbrev tateRep := Rho.of (A.ρVC ℓ)

abbrev projRep (e : ℂ ⊗[ℤ] End A) := Rho.of (A.projρVC ℓ e)

lemma dim_tateRep : (A.tateRep ℓ).dim = 2 * A.dim := A.finrank_VpC ℓ

/-! ## Weak continuity -/

private lemma soft_baseChange {G V : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℚ_[ℓ] V] [TopologicalSpace V] [IsModuleTopology ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] G V)
    (hρ : Continuous (fun p : G × V ↦ ρ p.1 p.2))
    (x : ℂ ⊗[ℚ_[ℓ]] V) (f : ℂ ⊗[ℚ_[ℓ]] V →ₗ[ℂ] ℂ) :
    Weak ℓ (fun g ↦ f (ρ.baseChange ℂ g x)) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ h h' => simpa using h.add h'
  | tmul z x =>
    intro t
    let s : V →ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
      t ∘ₗ f.restrictScalars ℚ_[ℓ] ∘ₗ TensorProduct.mk ℚ_[ℓ] ℂ V z
    change Continuous (fun g ↦ s (ρ g x))
    exact (IsModuleTopology.continuous_of_linearMap s).comp
      (hρ.comp (continuous_id.prodMk continuous_const))

open scoped BSD.ModuleTop in
lemma soft_tateRep (x : A.VpC ℓ) (f : A.VpC ℓ →ₗ[ℂ] ℂ) :
    Weak ℓ (fun g ↦ f ((A.tateRep ℓ).ρ g x)) :=
  soft_baseChange ℓ (A.ρV ℓ) (A.VpRep ℓ).cont x f

lemma soft_projRep (e : ℂ ⊗[ℤ] End A) (x : A.projRep ℓ e) (f : A.projRep ℓ e →ₗ[ℂ] ℂ) :
    Weak ℓ (fun g ↦ f ((A.projRep ℓ e).ρ g x)) := by
  change (LinearMap.range (A.actVpC ℓ e)) →ₗ[ℂ] ℂ at f
  obtain ⟨f', hf⟩ := f.exists_extend
  exact (A.soft_tateRep ℓ x.val f').congr fun g ↦
    DFunLike.congr_fun hf ((A.projRep ℓ e).ρ g x)

private lemma weak_aux {G : Type} [Group G] [TopologicalSpace G] (V : Rho G)
    (h : ∀ (x : V) (f : V →ₗ[ℂ] ℂ), Weak ℓ (fun g ↦ f (V.ρ g x))) :
    Weak ℓ V.char := by
  let b := Module.finBasis ℂ V
  refine (Weak.sum (s := Finset.univ) (fun i _ ↦ h (b i) (b.coord i))).congr fun g ↦ ?_
  change _ = LinearMap.trace ℂ V (V.ρ g)
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

lemma weak_tateRep : Weak ℓ (A.tateRep ℓ).char :=
  weak_aux ℓ _ (A.soft_tateRep ℓ)

lemma weak_projRep (e : ℂ ⊗[ℤ] End A) : Weak ℓ (A.projRep ℓ e).char :=
  weak_aux ℓ _ (A.soft_projRep ℓ e)

end

/-! ## Spectrum at good places -/

variable [NumberField K] [Places K]

lemma unram_tateRep (v : FPlace K) (hv : A.asAVBundle.GoodAt v) (h : ℓ ≠ v.p) :
    v.inertia ≤ (A.tateRep ℓ).ρ.ker :=
  A.asAVBundle.unram_ρVC v hv ℓ h

omit [Algebra ℚ_[ℓ] ℂ] in
private lemma ev_good :
    ∀ᶠ v in cofinite, A.asAVBundle.GoodAt v ∧ ℓ ≠ v.p :=
  A.asAVBundle.eventually_goodAt.and <|
    (FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ)).mono fun _ hv ↦ hv.symm

section
open Polynomial

variable (v : FPlace K)

private lemma map_roots (σ : ℂ →+* ℂ) : (A.euler v).roots.map σ = (A.euler v).roots := by
  obtain ⟨P, h⟩ := A.asAVBundle.eulerCompatible.rational v
  rw [← Splits.roots_map (IsAlgClosed.splits _), h, Polynomial.map_map,
    show σ.comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ from Subsingleton.elim _ _]

lemma pureAt_euler (hv : A.asAVBundle.GoodAt v) :
    PureAt ⊥ v.q 1 ((A.euler v).roots.map ((v.q : ℂ) * ·)) where
  moment := moments_iff.mpr fun σ _ ↦ by
    simpa using congrArg (Multiset.map ((v.q : ℂ) * ·)) (A.map_roots v σ.toRingHom)
  integral x hx := by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    exact A.asAVBundle.eulerCompatible.root_integral v hy
  norm x hx σ := by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    have hy' : σ y ∈ (A.euler v).roots := by
      rw [← A.map_roots v σ]
      exact Multiset.mem_map_of_mem _ hy
    have : 0 < (v.q : ℝ) := by exact_mod_cast v.q_pos
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast,
      A.asAVBundle.weight_good v hv hy', Nat.cast_one, ← Real.sqrt_eq_rpow,
      ← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.2 this).ne', Real.mul_self_sqrt this.le]

lemma roots_tateRep (hv : A.asAVBundle.GoodAt v) (h : ℓ ≠ v.p) :
    (A.tateRep ℓ).roots v.arithFrob = (A.euler v).roots.map ((v.q : ℂ) * ·) := by
  have he : (A.euler v).roots = (A.tateRep ℓ).roots (v.arithFrob)⁻¹ := by
    rw [A.asAVBundle.eulerCompatible.eq_frobPoly v ℓ h,
      frobPoly_unramified _ _ _ (A.unram_tateRep ℓ v hv h), FPlace.frob_true]
    rfl
  calc
    _ = (A.euler v).roots.map (·⁻¹) := by rw [he, ← Rho.roots_inv, inv_inv]
    _ = ((A.euler v).roots.map (starRingEnd ℂ)).map ((v.q : ℂ) * ·) := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro x hx
      dsimp only [Function.comp_apply]
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [mul_assoc, mul_comm ((starRingEnd ℂ) x), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        A.asAVBundle.weight_good v hv hx, inv_pow, Real.sq_sqrt (by positivity)]
      exact_mod_cast mul_inv_cancel₀ (show (v.q : ℝ) ≠ 0 by exact_mod_cast v.q_pos.ne')
    _ = _ := by rw [map_roots]

lemma pureAt_tateRep (hv : A.asAVBundle.GoodAt v) (h : ℓ ≠ v.p) :
    PureAt ⊥ v.q 1 ((A.tateRep ℓ).roots v.arithFrob) := by
  rw [roots_tateRep A ℓ v hv h]
  exact A.pureAt_euler v hv

end

lemma pure_tateRep : IsPure (standard K) ℓ ⊥ 1 (A.tateRep ℓ) where
  finite := inferInstance
  weak := A.weak_tateRep ℓ
  unram := (A.ev_good ℓ).mono fun v h ↦ A.unram_tateRep ℓ v h.1 h.2
  pureAt := (A.ev_good ℓ).mono fun v h ↦ A.pureAt_tateRep ℓ v h.1 h.2

lemma agreeRoots_tateRep (ℓ' : Nat.Primes) [Algebra ℚ_[ℓ'] ℂ] :
    AgreeRoots (standard K) (A.tateRep ℓ) (A.tateRep ℓ') := by
  change ∀ᶠ v : FPlace K in cofinite,
    (A.tateRep ℓ).roots v.arithFrob = (A.tateRep ℓ').roots v.arithFrob
  filter_upwards [A.ev_good ℓ, A.ev_good ℓ'] with v hv hv'
  rw [A.roots_tateRep ℓ v hv.1 hv.2, A.roots_tateRep ℓ' v hv'.1 hv'.2]

/-! ## Projectors -/

lemma unram_projRep (e : ℂ ⊗[ℤ] End A) (v : FPlace K)
    (hv : A.asAVBundle.GoodAt v) (h : ℓ ≠ v.p) :
    v.inertia ≤ (A.projRep ℓ e).ρ.ker := by
  intro g hg
  apply LinearMap.ext
  intro x
  exact Subtype.ext (DFunLike.congr_fun
    (MonoidHom.mem_ker.mp (A.unram_tateRep ℓ v hv h hg)) x.val)

lemma roots_adj_projRep {e : ℂ ⊗[ℤ] End A} (he : IsIdempotentElem e) (v : FPlace K)
    (hv : A.asAVBundle.GoodAt v) (h : ℓ ≠ v.p) :
    ((A.projRep ℓ e).adj ℓ 1).roots v.arithFrob =
      (A.projEuler e v).roots.map ((v.q : ℂ) * ·) := by
  rw [Rho.roots_adj _ _ v h.symm,
    A.asAVBundle.eulerCompatible.proj_eq_frobPoly he v ℓ h,
    frobPoly_unramified _ _ _ (A.unram_projRep ℓ e v hv h), FPlace.frob_true,
    ← Rho.roots_of, Rho.roots_inv, Multiset.map_map, pow_one]
  rfl

private lemma mixed_fg (e : ℂ ⊗[ℤ] End A) :
    ∃ P : Submodule ℚ ℂ, P.FG ∧ ∀ v n, A.mixedTrace v n e ∈ P := by
  induction e using _root_.TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨P, hP, h⟩ := hx
    obtain ⟨Q, hQ, h'⟩ := hy
    exact ⟨P ⊔ Q, hP.sup hQ, fun v n ↦ by
      rw [map_add]
      exact Submodule.add_mem_sup (h v n) (h' v n)⟩
  | tmul z x =>
    refine ⟨Submodule.span ℚ {z}, Submodule.fg_span_singleton _, fun v n ↦ ?_⟩
    obtain ⟨r, hr⟩ := A.asAVBundle.eulerCompatible.mixed_rat v n x
    rw [show z ⊗ₜ[ℤ] x = z • ((1 : ℂ) ⊗ₜ[ℤ] x) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul,
      hr, smul_eq_mul, mul_comm, ← Rat.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- Finite rationality field via the mixed-trace formula. -/
lemma pureAt_projEuler {e : ℂ ⊗[ℤ] End A} (he : IsIdempotentElem e) :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧
      ∀ v, A.asAVBundle.GoodAt v →
      PureAt E v.q 1 ((A.projEuler e v).roots.map ((v.q : ℂ) * ·)) := by
  obtain ⟨P, hP, hm⟩ := A.mixed_fg e
  obtain ⟨E, hE, h⟩ := exists_field_of_fg hP
  refine ⟨E, hE, fun v hv ↦ ?_⟩
  have c := A.asAVBundle.eulerCompatible
  have g := A.pureAt_euler v hv
  have le : (A.projEuler e v).roots.map ((v.q : ℂ) * ·) ≤
      (A.euler v).roots.map ((v.q : ℂ) * ·) :=
    Multiset.map_le_map <| Polynomial.roots.le_of_dvd ((c.good.monic v).ne_zero)
      (c.proj_dvd he v)
  apply g.of_le le
  intro n
  apply h
  · rw [Multiset.map_map]
    simp only [Function.comp_def, mul_pow, Multiset.sum_map_mul_left]
    rw [← Euler.tr, c.proj_tr he v n]
    simpa [Rat.smul_def] using P.smul_mem ((v.q : ℚ)^n) (hm v n)
  · apply IsIntegral.multiset_sum
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    exact ((g.integral y (Multiset.mem_of_le le hy)).pow _).tower_top

lemma pure_adj_projRep {e : ℂ ⊗[ℤ] End A} (he : IsIdempotentElem e) :
    ∃ E, IsPure (standard K) ℓ E 1 ((A.projRep ℓ e).adj ℓ 1) := by
  obtain ⟨E, hE, ha⟩ := A.pureAt_projEuler he
  refine ⟨E, hE, ?_, ?_, (A.ev_good ℓ).mono fun v hv ↦ ?_⟩
  · exact Rho.weak_adj (A.weak_projRep ℓ e) 1
  · exact (A.ev_good ℓ).mono fun v hv ↦
      Rho.unram_adj v (A.unram_projRep ℓ e v hv.1 hv.2) hv.2.symm 1
  · change PureAt E v.q 1 (((A.projRep ℓ e).adj ℓ 1).roots v.arithFrob)
    rw [A.roots_adj_projRep ℓ he v hv.1 hv.2]
    exact ha v hv.1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
