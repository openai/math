module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.FG.Criterion
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Length
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Flat.Localization

/-!
# Additive measurements of finite modules

Generic rank, torsion, embedding mod torsion into a free module,
and multiplicity at height-one primes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Invisible.FG

variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsDomain R]
variable {M N K : FGModuleCat.{0} R}

abbrev dim (M : FGModuleCat.{0} R) : ℕ := Module.finrank R M

lemma dim_ses {i : M ⟶ N} {p : N ⟶ K} (h : IsSES i p) :
    dim N = dim M + dim K := by
  unfold dim
  rw [add_comm, ← ((lin p).quotKerEquivOfSurjective ((epi_iff p).mp h.epi)).finrank_eq,
    (LinearEquiv.ofInjective (lin i) ((mono_iff i).mp h.mono)).finrank_eq,
    ← ((ex_iff _ _).mp h.toExactPair).linearMap_ker_eq, Submodule.finrank_quotient_add_finrank]

omit [IsNoetherianRing R] [IsDomain R] in
private lemma sub (h : IsZero M) : Subsingleton (M : Type) :=
  ⟨fun x y => by
    have z (t : M) : t = 0 := congrArg (fun f => lin f t) (h.eq_of_src (𝟙 M) 0)
    rw [z x, z y]⟩

omit [IsNoetherianRing R] in
lemma dim_zero (h : IsZero M) : dim M = 0 := by
  have := sub h
  exact Module.finrank_zero_of_subsingleton

omit [IsDomain R] in
private lemma zero_ideal : IsZero (ideal (⊥ : Ideal R)) :=
  (IsZero.iff_id_eq_zero _).mpr (ext (fun x => Subtype.ext x.property))

omit [IsDomain R] in
lemma bot_iso : IsIso (red (⊥ : Ideal R)) := (ses _).isIso_g_iff.mpr zero_ideal

lemma dim_bot : dim (quot (⊥ : Ideal R)) = 1 := by
  have h : dim (reg R) = 1 := Module.finrank_self R
  rwa [dim_ses (ses ⊥), dim_zero zero_ideal, zero_add] at h

omit [IsNoetherianRing R] in
lemma dim_torsion : dim M = 0 ↔ Module.IsTorsion R M := Module.finrank_eq_zero_iff_isTorsion

omit [IsNoetherianRing R] in
lemma dim_quot {P : Ideal R} (hne : P ≠ ⊥) : dim (quot P) = 0 := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [dim_torsion]
  intro y
  refine ⟨⟨x, mem_nonZeroDivisors_iff_ne_zero.mpr hx0⟩, ?_⟩
  change x • (y : R ⧸ P) = 0
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_mul]

abbrev tor (M : FGModuleCat.{0} R) := FGModuleCat.of R (Submodule.torsion R M)

abbrev torIn (M : FGModuleCat.{0} R) : tor M ⟶ M := arrow (Submodule.torsion R M).subtype

lemma dim_tor (M : FGModuleCat.{0} R) : dim (tor M) = 0 :=
  dim_torsion.mpr Submodule.torsion_isTorsion

omit [IsDomain R] in
lemma mono_tor (M : FGModuleCat.{0} R) : Mono (torIn M) :=
  (mono_iff _).mpr (Submodule.injective_subtype _)

lemma detect_tor (M : FGModuleCat.{0} R) :
    ∃ f : M ⟶ free R (dim M), ExactPair (torIn M) f := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (M := M) (R := R) le_rfl
  let i : free R (dim M) ⟶ M := arrow (Fintype.linearCombination R v)
  have : Mono i := (mono_iff i).mpr (injective_iff_map_eq_zero _ |>.mpr fun x hx =>
    funext (Fintype.linearIndependent_iff.mp hv x hx))
  have s := IsSES.cokernel i
  have eq : dim (free R (dim M)) = dim M := by
    change Module.finrank R (Fin (dim M) → R) = dim M
    simp
  have ht : Module.IsTorsion R (cokernel i : FGModuleCat R) := by
    rw [← dim_torsion]
    simpa [eq] using (dim_ses s).symm
  obtain ⟨r, ann, rn⟩ := Submodule.annihilator_top_inter_nonZeroDivisors ht
  let rM : M ⟶ M := arrow (r • LinearMap.id)
  have z : rM ≫ cokernel.π i = 0 := ext fun x => by
    change lin (cokernel.π i) (r • x) = 0
    rw [map_smul]
    exact Submodule.mem_annihilator.mp ann _ trivial
  let f := s.lift _ z
  refine ⟨f, (ex_iff _ _).mpr (fun x => ?_)⟩
  constructor
  · intro hx
    have z' : r • x = 0 :=
      calc r • x = lin i (lin f x) := congrArg (fun g => lin g x) (s.lift_f _ z).symm
           _ = 0 := by rw [hx, map_zero]
    exact ⟨⟨x, ⟨⟨r, rn⟩, z'⟩⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨u, hu⟩ := y.property
    have k : u.val • (lin f y.val : Fin (dim M) → R) = 0 := by
      rw [← map_smul, show u.val • y.val = 0 from hu, map_zero]
    exact (smul_eq_zero.mp k).resolve_left (nonZeroDivisors.ne_zero u.property)

/-- Height-one primes. -/
@[ext] structure Place (R : Type) [CommRing R] where
  I : Ideal R
  prime : I.IsPrime
  height : I.height = 1

attribute [instance] Place.prime

open scoped TensorProduct

/-- Composition length at a height-one prime. -/
def mult (M : FGModuleCat.{0} R) (v : Place R) : ℕ∞ :=
  Module.length (Localization.AtPrime v.I) ((Localization.AtPrime v.I) ⊗[R] M)

omit [IsDomain R] in
lemma mult_ses {i : M ⟶ N} {p : N ⟶ K} (h : IsSES i p) (v : Place R) :
    mult N v = mult M v + mult K v :=
  Module.length_eq_add_of_exact ((lin i).baseChange _) ((lin p).baseChange _)
    (Module.Flat.lTensor_preserves_injective_linearMap (lin i) ((mono_iff _).mp h.mono))
    (LinearMap.lTensor_surjective _ ((epi_iff _).mp h.epi))
    (Module.Flat.lTensor_exact _ ((ex_iff _ _).mp h.toExactPair))

omit [IsNoetherianRing R] [IsDomain R] in
private lemma mult_quot (v : Place R) (P : Ideal R) :
    mult (quot P) v = Module.length (Localization.AtPrime v.I)
      (Localization.AtPrime v.I ⧸ Ideal.map (algebraMap _ (Localization.AtPrime v.I)) P) :=
  (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (Localization.AtPrime v.I) P).symm.toLinearEquiv.length_eq

omit [IsNoetherianRing R] [IsDomain R] in
lemma mult_one (v : Place R) : mult (quot v.I) v = 1 := by
  rw [mult_quot, IsLocalization.AtPrime.map_eq_maximalIdeal]
  rw [Module.length_eq_one_iff, isSimpleModule_iff_isCoatom]
  exact Ideal.IsMaximal.out

omit [IsNoetherianRing R] [IsDomain R] in
lemma mult_zero (h : IsZero M) (v : Place R) : mult M v = 0 := by
  have := sub h
  exact Module.length_eq_zero

omit [IsNoetherianRing R] in
lemma mult_away {P : Ideal R} [P.IsPrime] (hn : P ≠ ⊥) (v : Place R) (h : P ≠ v.I) :
    mult (quot P) v = 0 := by
  have : v.I.FiniteHeight := ⟨.inr (by simp [v.height])⟩
  have nle : ¬P ≤ v.I := by
    intro le
    have ht := Ideal.height_strict_mono_of_isPrime_of_isPrime (lt_of_le_of_ne le h)
    rw [v.height, Order.lt_one_iff, Ideal.height_eq_zero_iff_eq_bot] at ht
    exact hn ht
  rw [mult_quot, IsLocalization.AtPrime.map_eq_top_of_not_le _ nle]
  exact Module.length_eq_zero

lemma torsion_filtration (A : FGModuleCat.{0} R → Prop)
    (zero : ∀ (M), IsZero M → A M)
    (prime : ∀ (P : Ideal R), P.IsPrime → P ≠ ⊥ → A (quot P))
    (step : ∀ {M N K} (i : M ⟶ N) (p : N ⟶ K), IsSES i p → A M → A K → A N)
    (M : FGModuleCat.{0} R) : Module.IsTorsion R M → A M := by
  rw [← dim_torsion]
  refine filtration (fun M => dim M = 0 → A M) (fun N z _ => zero N z) ?_ ?_ M
  · intro P hp h
    exact prime P hp (by rintro rfl; simp [dim_bot] at h)
  · intro _ _ _ i p s l r h
    rw [dim_ses s, add_eq_zero] at h
    exact step i p s (l h.1) (r h.2)

end BSD.P3.Invisible.FG

end OAI.NumberTheory.BirchSwinnertonDyer
