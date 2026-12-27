module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric.Num
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric

namespace Cartan

open ExteriorAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} {x : ExteriorAlgebra K V}

public theorem cup {n : ℕ} {y : ExteriorAlgebra K V} (hx : x ∈ ⋀[K]^m V) (hy : y ∈ ⋀[K]^n V) :
    x * y ∈ ⋀[K]^(m + n) V := by
  rw [exteriorPower, pow_add]
  exact Submodule.mul_mem_mul hx hy

public theorem scalars : x ∈ ⋀[K]^0 V ↔ ∃ a, algebraMap K (ExteriorAlgebra K V) a = x := by
  rw [exteriorPower, pow_zero, Submodule.mem_one]

public theorem unit : (1 : ExteriorAlgebra K V) ∈ ⋀[K]^0 V :=
  scalars.mpr ⟨1, map_one (algebraMap K _)⟩

public theorem gen (v : V) : ι K v ∈ ⋀[K]^1 V := by
  rw [exteriorPower, pow_one]
  exact ⟨_, rfl⟩

public theorem swap (v w : V) : ι K v * ι K w = -(ι K w * ι K v) :=
  eq_neg_of_add_eq_zero_left (ι_add_mul_swap ..)

public theorem flip (v : V) (hx : x ∈ ⋀[K]^m V) :
    ι K v * x = (-1 : K) ^ m • (x * ι K v) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap => rw [pow_zero, one_smul, Algebra.commutes]
  | add _ _ _ _ _ hx hy => rw [mul_add, hx, hy, add_mul, smul_add]
  | mem_mul _ hw _ _ _ ih =>
    obtain ⟨w, rfl⟩ := hw
    rw [← mul_assoc, swap, neg_mul, mul_assoc, ih, mul_smul_comm,
      ← mul_assoc, pow_succ, mul_neg_one, neg_smul]

variable (q : Module.Dual K V)

/-- Contraction by a linear form. -/
@[expose] public def c : ExteriorAlgebra K V →ₗ[K] ExteriorAlgebra K V :=
  CliffordAlgebra.contractLeft (Q := 0) q

public theorem rule (v : V) (x : ExteriorAlgebra K V) :
    c q (ι K v * x) = q v • x - ι K v * c q x :=
  CliffordAlgebra.contractLeft_ι_mul (Q := 0) q v x

public theorem const (a : K) : c q (algebraMap K (ExteriorAlgebra K V) a) = 0 :=
  CliffordAlgebra.contractLeft_algebraMap 0 q a

public theorem lower (hx : x ∈ ⋀[K]^m V) : c q x ∈ ⋀[K]^(m - 1) V := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap => rw [const]; exact Submodule.zero_mem _
  | add _ _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | mem_mul _ hw n _ hy ih =>
    obtain ⟨w, rfl⟩ := hw
    rw [rule, Nat.succ_sub_one]
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ hy) ?_
    cases n with
    | zero =>
      obtain ⟨_, rfl⟩ := scalars.mp hy
      rw [const, mul_zero]
      exact Submodule.zero_mem _
    | succ n => simpa [add_comm] using cup (gen w) ih

public theorem leibniz (hx : x ∈ ⋀[K]^m V) (y : ExteriorAlgebra K V) :
    c q (x * y) = c q x * y + (-1 : K) ^ m • (x * c q y) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap =>
    rw [const, zero_mul, pow_zero, one_smul, zero_add, ← Algebra.smul_def, map_smul,
      Algebra.smul_def]
  | add _ _ _ _ _ hx hy =>
    rw [add_mul, map_add, hx, hy, map_add, add_mul, add_mul, smul_add, add_add_add_comm]
  | mem_mul _ hw _ _ _ ih =>
    obtain ⟨w, rfl⟩ := hw
    rw [mul_assoc, rule, ih, rule, pow_succ, mul_neg_one, neg_smul, mul_add, mul_smul_comm,
      ← mul_assoc, ← mul_assoc, sub_mul, smul_mul_assoc, sub_add_eq_sub_sub, sub_eq_add_neg]

variable {I : Type*} [Fintype I] (b : Module.Basis I K V)

/-- The Euler sum. -/
public theorem euler (hx : x ∈ ⋀[K]^m V) :
    ∑ i, ι K (b i) * c (b.coord i) x = (m : K) • x := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap => simp [const]
  | add _ _ _ _ _ hx hy => simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy, smul_add]
  | mem_mul _ hw _ y _ ih =>
    obtain ⟨w, rfl⟩ := hw
    have step (i : I) :
        ι K (b i) * c (b.coord i) (ι K w * y) =
          ι K (b.repr w i • b i) * y + ι K w * (ι K (b i) * c (b.coord i) y) := by
      rw [rule, mul_sub, ← mul_assoc, swap, neg_mul, sub_neg_eq_add, mul_assoc, map_smul,
        smul_mul_assoc, mul_smul_comm, Module.Basis.coord_apply]
    simp_rw [step]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, b.sum_repr w,
      ← Finset.mul_sum, ih, mul_smul_comm, Nat.cast_succ, add_smul, one_smul, add_comm]

public theorem reverse_euler (hx : x ∈ ⋀[K]^m V) :
    ∑ i, c (b.coord i) (ι K (b i) * x) = ((Fintype.card I : K) - m) • x := by
  classical
  simp_rw [rule]
  rw [Finset.sum_sub_distrib, euler b hx, sub_smul]
  simp [Module.Basis.coord_apply, Algebra.smul_def]

section
variable [CharZero K]
include b

/-- Poincaré pairing nondegenerate (side needed). -/
public theorem pair (r : ℕ) (e : m + r = Fintype.card I)
    (hx : x ∈ ⋀[K]^m V) (hz : ∀ y ∈ ⋀[K]^r V, x * y = 0) : x = 0 := by
  induction r generalizing m x with
  | zero => exact (mul_one x).symm.trans (hz _ unit)
  | succ r ih =>
    have h (v : V) : ι K v * x = 0 := by
      refine ih (by omega : 1 + m + r = Fintype.card I) (cup (gen v) hx) ?_
      intro y hy
      have hm : ι K v * y ∈ ⋀[K]^(r + 1) V := add_comm 1 r ▸ cup (gen v) hy
      rw [flip v hx, smul_mul_assoc, mul_assoc, hz _ hm, smul_zero]
    have hn : (Fintype.card I : K) - m ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast show Fintype.card I ≠ m by omega)
    apply (smul_eq_zero.mp _).resolve_left hn
    rw [← reverse_euler b hx]
    simp [h]

end

variable {h : ExteriorAlgebra K V} {k d : ℕ}

/-- If a power kills a class, the next power kills its contraction. -/
theorem step (hh : h ∈ ⋀[K]^2 V) (hz : h ^ k * x = 0) :
    h ^ (k + 1) * c q x = 0 := by
  have hc : Commute h (c q h) := by
    have e : c q h ∈ ⋀[K]^1 V := lower q hh
    rw [exteriorPower, pow_one] at e
    obtain ⟨v, hv⟩ := e
    change ι K v = _ at hv
    rw [← hv]
    exact (by simpa using flip v hh : ι K v * h = h * ι K v).symm
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hz
    rw [this, map_zero, mul_zero]
  | succ k ih =>
    have eq := ih (by rwa [← mul_assoc, ← pow_succ] : h ^ k * (h * x) = 0)
    rw [leibniz q hh, neg_one_sq, one_smul, mul_add,
      ← mul_assoc, (hc.pow_left _).eq, mul_assoc, hz, mul_zero, zero_add,
      ← mul_assoc, ← pow_succ] at eq
    exact eq

section
variable [CharZero K]
include b in
theorem inject (hh : h ∈ ⋀[K]^2 V) (hne : h ^ d ≠ 0) (hm : m + k = d)
    (hx : x ∈ ⋀[K]^m V) (hz : h ^ k * x = 0) : x = 0 := by
  induction m generalizing x k with
  | zero =>
    obtain ⟨a, rfl⟩ := scalars.mp hx
    rw [show k = d by omega, ← Algebra.commutes, ← Algebra.smul_def] at hz
    rw [(smul_eq_zero.mp hz).resolve_right hne, map_zero]
  | succ m ih =>
    have z (q : Module.Dual K V) : c q x = 0 :=
      ih (by omega : m + (k + 1) = d) (lower q hx) (step q hh hz)
    have hne : (m.succ : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    apply (smul_eq_zero.mp _).resolve_left hne
    rw [← euler b hx]
    simp [z]

end

variable {l : ℕ}

def raise (hl : m + 2 * k = l) (hh : h ∈ ⋀[K]^2 V) :
    (⋀[K]^m V) →ₗ[K] (⋀[K]^l V) where
  toFun x := ⟨h ^ k * x.val, by
    have p : h ^ k ∈ ⋀[K]^(2 * k) V := by
      clear hl
      induction k with
      | zero => rw [pow_zero, mul_zero]; exact unit
      | succ k ih => rw [pow_succ, Nat.mul_succ]; exact cup ih hh
    simpa [← hl, add_comm] using cup p x.property⟩
  map_add' _ _ := Subtype.ext (mul_add ..)
  map_smul' _ _ := Subtype.ext (mul_smul_comm ..)

include b in
theorem bijective [CharZero K] [FiniteDimensional K V]
    (e : Fintype.card I = 2 * d) (hm : m + k = d) (hl : m + 2 * k = l)
    (hh : h ∈ ⋀[K]^2 V) (hne : h ^ d ≠ 0) :
    Function.Bijective (raise hl hh) := by
  have inj : Function.Injective (raise hl hh) := by
    intro x y hxy
    let z := x - y
    have hz : raise hl hh z = 0 := by rw [show z = x - y from rfl, map_sub, hxy, sub_self]
    have hx := inject b hh hne hm z.property (congrArg Subtype.val hz)
    exact sub_eq_zero.mp (Subtype.ext hx)
  refine ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj⟩
  rw [exteriorPower.finrank_eq, exteriorPower.finrank_eq, Module.finrank_eq_card_basis b]
  exact Nat.choose_symm_of_eq_add (by omega)

end Cartan

namespace Betti

/-! Rational classes are images of rational exterior powers. -/

open ExteriorAlgebra

variable {n m : ℕ}

abbrev Over (K : Type) [Field K] (n : ℕ) := ExteriorAlgebra K (Fin n → K)
abbrev Q (n m : ℕ) := ⋀[ℚ]^m (Fin n → ℚ)

def vec : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℂ) :=
  (Pi.basisFun ℚ (Fin n)).constr ℚ (fun i => Pi.single i 1)

/-- Transfer rational to complex exterior algebra. -/
def push : Over ℚ n →ₐ[ℚ] Over ℂ n :=
  lift ℚ ⟨((ι ℂ).restrictScalars ℚ).comp vec, fun _ => ι_sq_zero _⟩

theorem push_gen (x : Fin n → ℚ) : push (ι ℚ x) = ι ℂ (vec x) :=
  lift_ι_apply ..

def simple (J : Fin m → Fin n) : Q n m :=
  exteriorPower.ιMulti ℚ m (fun i => Pi.basisFun ℚ _ (J i))

theorem push_simple (J : Fin m → Fin n) : push (simple J).val = (wedge J).val := by
  simp only [simple, wedge, exteriorPower.ιMulti_apply_coe]
  rw [ιMulti_apply, ιMulti_apply, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, push_gen, vec, Module.Basis.constr_basis]

theorem span : Submodule.span ℚ (Set.range (simple (n := n) (m := m))) = ⊤ := by
  apply top_unique
  rw [← exteriorPower.ιMulti_family_span_of_span ℚ (Pi.basisFun ℚ (Fin n)).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨s, rfl⟩
  exact ⟨Set.powersetCard.ofFinEmbEquiv.symm s, rfl⟩

def realize : Q n m →ₗ[ℚ] Over ℂ n :=
  push.toLinearMap.comp (Q n m).subtype

def forget : Coh n m →ₗ[ℚ] Over ℂ n :=
  (⋀[ℂ]^m (Fin n → ℂ)).subtype.restrictScalars ℚ

theorem image : (realize (n := n) (m := m)).range = (rat n m).map forget := by
  rw [LinearMap.range_eq_map, ← span, rat, Submodule.map_span, Submodule.map_span,
    ← Set.range_comp, ← Set.range_comp]
  have e : (realize (n := n) (m := m)) ∘ simple = forget ∘ wedge :=
    funext push_simple
  rw [e]

theorem lift_rat {y : Coh n m} (hy : y ∈ rat n m) : ∃ x : Q n m, push x.val = y.val := by
  change y.val ∈ (realize (m := m)).range
  rw [image]
  exact ⟨y, hy, rfl⟩

theorem push_rat (x : Q n m) : ∃ y ∈ rat n m, y.val = push x.val := by
  change realize x ∈ (rat n m).map forget
  rw [← image]
  exact ⟨x, rfl⟩

end Betti

/-- Nondegeneracy of the exterior pairing (side needed). -/
public theorem poincare {n m k : ℕ} (e : m + k = n) (x : Coh n m)
    (hx : ∀ y : Coh n k, x.val * y.val = 0) : x = 0 :=
  Subtype.ext <| Cartan.pair (Pi.basisFun ℂ (Fin n)) k (by simpa) x.property
    (fun y hy => hx ⟨y, hy⟩)

open Betti

/-- Hard Lefschetz: a high-degree rational class has a rational preimage
under multiplication by the appropriate power, unique even among complex classes. -/
public theorem hard_lefschetz {n d m k l : ℕ} (e : n = 2 * d) (hm : m + k = d) (hl : m + 2 * k = l)
    (h : Coh n 2) (hh : h.val ^ d ≠ 0) (hr : h ∈ rat n 2) (y : Coh n l) (hy : y ∈ rat n l) :
    ∃ x ∈ rat n m, h.val ^ k * x.val = y.val ∧
      ∀ z : Coh n m, h.val ^ k * z.val = y.val → z = x := by
  obtain ⟨g, hg⟩ := lift_rat hr
  obtain ⟨v, hv⟩ := lift_rat hy
  have hn : g.val ^ d ≠ 0 := by
    intro hz
    apply hh
    rw [← hg, ← map_pow, hz, map_zero]
  have ed : Fintype.card (Fin n) = 2 * d := (Fintype.card_fin n).trans e
  obtain ⟨u, hu⟩ := (Cartan.bijective (Pi.basisFun ℚ _) ed hm hl g.property hn).2 v
  have hu' : g.val ^ k * u.val = v.val := congrArg Subtype.val hu
  obtain ⟨x, hx, hxu⟩ := push_rat u
  have hxy : h.val ^ k * x.val = y.val := by
    rw [hxu, ← hg, ← map_pow, ← map_mul, hu', hv]
  exact ⟨x, hx, hxy, fun _ hz =>
    (Cartan.bijective (Pi.basisFun ℂ _) ed hm hl h.property hh).1
      (Subtype.ext (hz.trans hxy.symm))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric
