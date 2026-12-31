module

public import OAI.ArithmeticGeometry.Langlands.PlusSt.Poly
public import OAI.NumberTheory.Langlands.TensorBase

/-!
# Semistable tensors
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PlusSt

open NumberTheory.Langlands

open FF TensorBase
open scoped TensorProduct

abbrev over {k : Type} [Field k] (E : Type) [Field E] [Algebra k E]
    {A B' : Type} [CommRing A] [CommRing B'] [Algebra k A] [Algebra k B']
    (f : A →ₐ[k] B') :=
  Algebra.TensorProduct.map (.id E E) f

section
variable {k : Type} [Field k] {E : Type} [Field E] [Algebra k E]
    {A B' : Type} [CommRing A] [CommRing B'] [Algebra k A] [Algebra k B']

theorem over_tmul (f : A →ₐ[k] B') (e : E) (a : A) :
    over E f (e ⊗ₜ a) = e ⊗ₜ f a := rfl

theorem coeff_over (f : A →ₐ[k] B') (x : E ⊗[k] A) (L) :
    coeff L (over E f x) = f (coeff L x) :=
  coeff_naturality L f.toLinearMap x

theorem over_inj {f : A →ₐ[k] B'} (h : Function.Injective f) :
    Function.Injective (over E f) := by
  intro x y he
  refine coeff_ext fun L => h ?_
  rw [← coeff_over, ← coeff_over, he]

theorem over_lifts (f : A →ₐ[k] B') {x : E ⊗[k] B'} (h : ∀ L, ∃ a, f a = coeff L x) :
    ∃ y, over E f y = x := by
  let b := Module.Free.chooseBasis k E
  obtain ⟨s, e⟩ := (eventually_sum_coeff b x).exists
  choose a ha using h
  exact ⟨∑ i ∈ s, b i ⊗ₜ a (b.coord i), by simp_rw [map_sum, over_tmul, ha]; exact e⟩

end

variable [PeriodRings] (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [Algebra ℚ_[p] E]

abbrev St := E ⊗[ℚ_[p]] BSt p
abbrev Dr := E ⊗[ℚ_[p]] BdR p
abbrev plus := over E (IsScalarTower.toAlgHom ℚ_[p] (BdRPlus p) (BdR p))
abbrev bar := over E (IsScalarTower.toAlgHom ℚ_[p] (QpBar p) (BdR p))
abbrev fil (n : ℤ) : Submodule E (Dr p E) := (BdR.fil p n).baseChange E
abbrev st := over E (IsScalarTower.toAlgHom ℚ_[p] (BSt p) (BdR p))

abbrev φ (i : ℤ) := over E (BSt.phi p ^ i).toAlgHom
abbrev N := (BSt.N p).baseChange E
abbrev gal (g : Gp p) := over E (MulSemiringAction.toAlgHom ℚ_[p] (BSt p) g)
abbrev galDr (g : Gp p) := over E (MulSemiringAction.toAlgHom ℚ_[p] (BdR p) g)

def ts : St p E := (1 : E) ⊗ₜ BSt.t p
def td : Dr p E := (1 : E) ⊗ₜ BdR.t p

variable {p E}

theorem fil_pow (w : ℕ) :
    td p E ^ w ∈ fil p E w := by
  rw [td, Algebra.TensorProduct.tmul_pow, ← zpow_natCast (BdR.t p)]
  exact tmul_mem_baseChange _ (BdR.t_zpow_mem_fil _)

theorem fil_one : (1 : Dr p E) ∈ fil p E 0 := tmul_mem_baseChange _ BdR.one_mem_fil

theorem plus_const (x : E ⊗[ℚ_[p]] QpBar p) :
    plus p E (constDRPlusL p E x) = bar p E x := by
  refine coeff_ext fun L => ?_
  rw [coeff_over, coeff_over, coeff_over]
  exact (IsScalarTower.algebraMap_apply ..).symm

variable [PeriodRingFacts]

theorem dvd_of_fil {x : E ⊗[ℚ_[p]] BdRPlus p} {n : ℕ} (hx : plus p E x ∈ fil p E n) :
    tDRPlusL p E ^ n ∣ x := by
  obtain ⟨s, e⟩ := (eventually_sum_coeff (Module.Free.chooseBasis ℚ_[p] E) x).exists
  rw [← e]
  refine Finset.dvd_sum (fun i _ => ?_)
  generalize (Module.Free.chooseBasis ℚ_[p] E).coord i = L
  have h := mem_baseChange.mp hx L
  rw [coeff_over] at h
  obtain ⟨a, ha⟩ := BdR.mem_fil.mp h
  have he : BdRPlus.t p ^ n * a = coeff L x := BdRPlus.injective p (by
    rw [map_mul, map_pow, ← zpow_natCast]; exact ha)
  exact ⟨_ ⊗ₜ a, by rw [tDRPlusL, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_mul, he]⟩

theorem fil_mul {x y : Dr p E} {m n : ℤ}
    (hx : x ∈ fil p E m) (hy : y ∈ fil p E n) :
    x * y ∈ fil p E (m + n) := by
  obtain ⟨s, ex⟩ := (eventually_sum_coeff (Module.Free.chooseBasis ℚ_[p] E) x).exists
  obtain ⟨t, ey⟩ := (eventually_sum_coeff (Module.Free.chooseBasis ℚ_[p] E) y).exists
  rw [← ex, ← ey, Finset.sum_mul]
  refine Submodule.sum_mem _ fun _ _ => ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun _ _ => ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  exact tmul_mem_baseChange _ (BdR.mul_mem_fil (mem_baseChange.mp hx _) (mem_baseChange.mp hy _))

theorem st_gal (g : Gp p) (x : St p E) :
    st p E (gal p E g x) = galDr p E g (st p E x) := by
  refine coeff_ext fun L => ?_
  rw [coeff_over, coeff_over, coeff_over, coeff_over]
  exact (BdR.smul_st g _).symm

theorem fil_anti {m n : ℤ} (h : m ≤ n) : fil p E n ≤ fil p E m :=
  fun _ hx => mem_baseChange.mpr fun L => BdR.fil_anti _ h (mem_baseChange.mp hx L)

theorem gal_phi (g : Gp p) (i : ℤ) (x : St p E) :
    gal p E g (φ p E i x) = φ p E i (gal p E g x) := by
  refine coeff_ext fun L => ?_
  rw [coeff_over, coeff_over, coeff_over, coeff_over]
  exact BSt.smul_phi_zpow ..

theorem gal_N (g : Gp p) (x : St p E) :
    gal p E g (N p E x) = N p E (gal p E g x) := by
  refine coeff_ext fun L => ?_
  rw [coeff_over, coeff_naturality, coeff_naturality, coeff_over]
  exact BSt.smul_N ..

theorem phi_ts (i : ℤ) :
    φ p E i (ts p E) = (p : ℚ_[p]) ^ i • ts p E := by
  change (1 : E) ⊗ₜ (BSt.phi p ^ i) (BSt.t p) = _
  rw [BSt.phi_zpow_t, TensorProduct.tmul_smul]
  rfl

theorem st_ts : st p E (ts p E) = td p E := congrArg ((1 : E) ⊗ₜ ·) (BSt.map_t p)

theorem isUnit_ts : IsUnit (ts p E) :=
  (BSt.isUnit_t p).map Algebra.TensorProduct.includeRight

theorem N_ts (w : ℕ) (x : St p E) :
    N p E (ts p E ^ w * x) = ts p E ^ w * N p E x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => rw [mul_add, map_add, h, k, map_add, mul_add]
  | tmul =>
    rw [ts, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul,
      LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, BSt.t, ← map_pow,
      BSt.N_mul, BSt.N_cris, zero_mul, zero_add]

variable [Theory] [Theta] [PeriodRealization]
variable (p E)

abbrev inclL := over E (incl p)

theorem inclL_injective [TLaws] : Function.Injective (inclL p E) :=
  over_inj (incl_injective p)

variable {p E}

theorem inclL_t : inclL p E (tL p E) = ts p E := congrArg ((1 : E) ⊗ₜ ·) (incl_t p)

variable (x : E ⊗[ℚ_[p]] Poly p)

theorem inclL_diff :
    inclL p E (diffL p E x) = -(N p E (inclL p E x)) := by
  refine coeff_ext fun L => ?_
  rw [coeff_over, coeff_naturality, map_neg, coeff_naturality, coeff_over, incl_diff]

theorem inclL_phi :
    inclL p E (phiL p E x) = φ p E 1 (inclL p E x) := by
  refine coeff_ext fun L => ?_
  rw [coeff_over, coeff_over, coeff_over, coeff_over, incl_phi, zpow_one]
  rfl

theorem inclL_galois (g : Gp p) :
    inclL p E (galoisL p E g x) = gal p E g (inclL p E x) := by
  refine coeff_ext fun L => ?_
  rw [coeff_over, coeff_over, coeff_over, coeff_over]
  exact incl_galois ..

theorem liftsL [TLaws] [Divisors] (z : St p E)
    (h : ∀ (i : ℤ) (j : ℕ), st p E (φ p E i ((N p E)^[j] z)) ∈ fil p E 0) :
    ∃ f, inclL p E f = z := by
  refine over_lifts _ fun L => lifts _ fun i j => ?_
  have h' := mem_baseChange.mp (h i j) L
  have he : coeff L ((N p E)^[j] z) = (BSt.N p)^[j] (coeff L z) := by
    clear h'
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', coeff_naturality,
        ih, Function.iterate_succ_apply']
  rw [coeff_over, coeff_over, he] at h'
  exact h'

theorem plus_toDR (f : E ⊗[ℚ_[p]] Poly p) :
    plus p E (toDRPlusL p E f) = st p E (inclL p E f) := by
  refine coeff_ext fun L => ?_
  rw [coeff_over, coeff_over, coeff_over, coeff_over]
  exact (map_incl _).symm

end OAI.ArithmeticGeometry.Langlands.PlusSt
