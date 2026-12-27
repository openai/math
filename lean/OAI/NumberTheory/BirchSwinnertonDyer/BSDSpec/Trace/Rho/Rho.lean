module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.RepBasic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Analysis.Complex.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv
import OAI.NumberTheory.BirchSwinnertonDyer.Decomposition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace

/-!
# Operations on the representation bundle
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

variable {G H : Type} [Group G] [Group H]
  (V W U : Rho G) (χ : G →* ℂ) (f : H →* G) (g : G)

section

variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  (ρ : Representation ℂ G E)

lemma dim_of : (of ρ).dim = Module.finrank ℂ E := rfl

lemma char_of : (of ρ).char = ρ.character := rfl

lemma roots_of : (of ρ).roots g = (ρ g).charpoly.roots := rfl

end

/-! ## Characters -/

@[simp] lemma char_one : V.char 1 = V.dim := V.ρ.char_one

lemma dim_eq_of_char {V W : Rho G} (h : V.char = W.char) : V.dim = W.dim := by
  simpa using congrFun h 1

lemma char_mul_comm (g h : G) : V.char (g * h) = V.char (h * g) :=
  V.ρ.char_mul_comm h g

lemma char_conj (g h : G) : V.char (g * h * g⁻¹) = V.char h :=
  V.ρ.char_conj h g

@[simp] lemma dim_zero : (zero G).dim = 0 := by
  rw [zero, dim_of]
  simp

@[simp] lemma dim_triv : (triv G).dim = 1 := by
  rw [triv, dim_of]
  simp

@[simp] lemma char_zero : (zero G).char g = 0 := by
  change (zero G).char 1 = 0
  simp

@[simp] lemma char_triv : (triv G).char g = 1 := by
  change (triv G).char 1 = 1
  simp

@[simp] lemma char_dual : V.dual.char g = V.char g⁻¹ := V.ρ.char_dual g

@[simp] lemma char_pull (h : H) : (V.pull f).char h = V.char (f h) := rfl

@[simp] lemma char_twist : (V.twist χ).char g = χ g * V.char g := by
  change LinearMap.trace ℂ V (χ g • V.ρ g) = _
  rw [map_smul]
  rfl

@[simp] lemma char_line : (line χ).char g = χ g := by simp [line]

@[simp] lemma char_prod : (V.prod W).char g = V.char g + W.char g :=
  congrFun (V.ρ.character_prod W.ρ) g

@[simp] lemma char_tprod : (V.tprod W).char g = V.char g * W.char g :=
  congrFun (V.ρ.char_tensor W.ρ) g

@[simp] lemma dim_pull : (V.pull f).dim = V.dim := rfl

@[simp] lemma dim_twist : (V.twist χ).dim = V.dim := rfl

@[simp] lemma dim_line : (line χ).dim = 1 := by rw [line, dim_twist, dim_triv]

@[simp] lemma dim_dual : V.dual.dim = V.dim := by
  simpa only [inv_one, char_one, Nat.cast_inj] using V.char_dual 1

@[simp] lemma dim_prod : (V.prod W).dim = V.dim + W.dim := by
  simpa only [char_one, ← Nat.cast_add, Nat.cast_inj] using V.char_prod W 1

@[simp] lemma dim_tprod : (V.tprod W).dim = V.dim * W.dim := by
  simpa only [char_one, ← Nat.cast_mul, Nat.cast_inj] using V.char_tprod W 1

/-! ## Eigenvalues -/

@[simp] lemma card_roots : (V.roots g).card = V.dim := by
  rw [roots, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
  rfl

lemma roots_pow (n : ℕ) : V.roots (g ^ n) = (V.roots g).map (· ^ n) := by
  simp only [roots, map_pow, BSD.Common.roots_charpoly_pow]

lemma sum_roots : (V.roots g).sum = V.char g :=
  (Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)).symm

lemma sum_roots_pow (n : ℕ) : ((V.roots g).map (· ^ n)).sum = V.char (g ^ n) := by
  rw [← roots_pow, sum_roots]

lemma roots_eq_of_char {V W : Rho G} (h : V.char = W.char) : V.roots = W.roots := by
  funext g
  apply BSD.Common.eq_of_power_sums
  simp only [sum_roots_pow, h, implies_true]

lemma roots_conj (g h : G) : V.roots (g * h * g⁻¹) = V.roots h := by
  apply BSD.Common.eq_of_power_sums
  intro n
  rw [sum_roots_pow, sum_roots_pow, conj_pow, char_conj]

lemma roots_one : V.roots 1 = Multiset.replicate V.dim 1 := by
  apply BSD.Common.eq_of_power_sums
  simp [sum_roots_pow]

lemma roots_pull (h : H) : (V.pull f).roots h = V.roots (f h) := rfl

lemma roots_twist : (V.twist χ).roots g = (V.roots g).map (χ g * ·) := by
  apply BSD.Common.eq_of_power_sums
  simp [sum_roots_pow, mul_pow, Multiset.sum_map_mul_left]

lemma roots_prod : (V.prod W).roots g = V.roots g + W.roots g := by
  apply BSD.Common.eq_of_power_sums
  simp [sum_roots_pow]

lemma roots_tprod : (V.tprod W).roots g =
    (V.roots g).bind (fun x ↦ (W.roots g).map (x * ·)) := by
  apply BSD.Common.eq_of_power_sums
  simp [sum_roots_pow, Multiset.map_bind, Multiset.sum_bind,
    mul_pow, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

lemma roots_zero : (zero G).roots g = 0 := by
  apply BSD.Common.eq_of_power_sums
  simp [sum_roots_pow]

lemma roots_triv : (triv G).roots g = {1} := by
  apply BSD.Common.eq_of_power_sums
  simp [sum_roots_pow]

lemma roots_line : (line χ).roots g = {χ g} := by
  simp [line, roots_twist, roots_triv]

section
open Polynomial

private lemma eval_ne_zero : (V.ρ g).charpoly.eval 0 ≠ 0 := by
  rw [LinearMap.eval_charpoly, map_zero, zero_sub]
  exact (LinearMap.isUnit_det _ (((Group.isUnit g).map V.ρ).neg)).ne_zero

@[simp] lemma zero_notMem_roots : 0 ∉ V.roots g :=
  fun h ↦ eval_ne_zero V g (isRoot_of_mem_roots h)

lemma roots_inv : V.roots g⁻¹ = (V.roots g).map (·⁻¹) := by
  have hc : IsCoprime X (V.ρ g).charpoly := by
    rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff, coeff_zero_eq_eval_zero]
    exact eval_ne_zero V g
  obtain ⟨P, Q, h⟩ := hc
  have he : aeval (V.ρ g) P * V.ρ g = 1 := by
    simpa [LinearMap.aeval_self_charpoly] using congrArg (aeval (V.ρ g)) h
  rw [roots, ← left_inv_eq_right_inv he (show V.ρ g * V.ρ g⁻¹ = 1 by rw [← map_mul]; simp),
    BSD.Common.roots_charpoly_aeval]
  apply Multiset.map_congr rfl
  intro x hx
  have hz : (V.ρ g).charpoly.eval x = 0 := isRoot_of_mem_roots hx
  apply eq_inv_of_mul_eq_one_left
  simpa [hz] using congrArg (eval x) h

end

lemma roots_dual : V.dual.roots g = (V.roots g).map (·⁻¹) := by
  rw [← roots_inv]
  apply BSD.Common.eq_of_power_sums
  simp [sum_roots_pow]

/-! ## Isomorphisms -/

section
variable {V W U} {V' W' : Rho G}

lemma Iso.refl (V : Rho G) : V.Iso V := ⟨.refl _⟩

lemma Iso.symm : V.Iso W → W.Iso V := Nonempty.map Representation.Equiv.symm

lemma Iso.trans : V.Iso W → W.Iso U → V.Iso U := Nonempty.map2 Representation.Equiv.trans

lemma Iso.char_eq : V.Iso W → V.char = W.char := fun ⟨e⟩ ↦ Representation.char_iso e

lemma Iso.dim_eq (h : V.Iso W) : V.dim = W.dim := dim_eq_of_char h.char_eq

lemma Iso.roots_eq (h : V.Iso W) : V.roots = W.roots := roots_eq_of_char h.char_eq

lemma Iso.ker_eq : V.Iso W → V.ρ.ker = W.ρ.ker := fun ⟨e⟩ ↦ e.ker_eq

lemma Iso.prod : V.Iso V' → W.Iso W' → (V.prod W).Iso (V'.prod W') :=
  Nonempty.map2 (·.prodEquiv ·)

lemma Iso.tprod : V.Iso V' → W.Iso W' → (V.tprod W).Iso (V'.tprod W') :=
  Nonempty.map2 (·.tensorEquiv ·)

lemma Iso.pull : V.Iso W → (V.pull f).Iso (W.pull f) :=
  Nonempty.map (Representation.Equiv.pullEquiv · f)

lemma Iso.twist : V.Iso W → (V.twist χ).Iso (W.twist χ) :=
  Nonempty.map (Representation.Equiv.twistEquiv · χ)

lemma Iso.dual : V.Iso W → V.dual.Iso W.dual :=
  fun ⟨e⟩ ↦ ⟨e.symm.dualEquiv⟩

end

lemma tprod_comm : (V.tprod W).Iso (W.tprod V) :=
  ⟨Representation.TensorProduct.comm V.ρ W.ρ⟩

lemma tprod_assoc : ((V.tprod W).tprod U).Iso (V.tprod (W.tprod U)) :=
  ⟨Representation.TensorProduct.assoc V.ρ W.ρ U.ρ⟩

lemma tprod_line : (V.tprod (line χ)).Iso (V.twist χ) :=
  ⟨V.ρ.tprodLine χ⟩

lemma pull_twist : (V.twist χ).pull f = (V.pull f).twist (χ.comp f) := rfl

lemma pull_tprod : (V.tprod W).pull f = (V.pull f).tprod (W.pull f) := rfl

lemma pull_prod : (V.prod W).pull f = (V.pull f).prod (W.pull f) := rfl

lemma pull_dual : V.dual.pull f = (V.pull f).dual := by
  refine congrArg of ?_
  apply MonoidHom.ext
  intro y
  change Module.Dual.transpose (V.ρ (f y)⁻¹) = Module.Dual.transpose (V.ρ (f (y⁻¹)))
  rw [map_inv f]

lemma rho_twist : (V.twist χ).ρ g = χ g • V.ρ g := rfl

lemma twist_one : V.twist 1 = V := by
  refine congrArg of ?_
  apply MonoidHom.ext
  intro x
  change (1 : ℂ) • V.ρ x = _
  rw [one_smul]

lemma twist_twist (χ' : G →* ℂ) : (V.twist χ).twist χ' = V.twist (χ * χ') := by
  refine congrArg of ?_
  apply MonoidHom.ext
  intro x
  change χ' x • χ x • V.ρ x = (χ x * χ' x) • V.ρ x
  rw [smul_smul, mul_comm]

lemma twist_twist_cancel : (V.twist χ).twist (invMonoidHom.comp χ) = V := by
  rw [twist_twist, show χ * invMonoidHom.comp χ = 1 from MonoidHom.ext
    fun x ↦ mul_inv_cancel₀ ((Group.isUnit x).map χ).ne_zero, twist_one]

lemma twist_twist_cancel' : (V.twist (invMonoidHom.comp χ)).twist χ = V := by
  rw [twist_twist, mul_comm, ← twist_twist, twist_twist_cancel]

lemma twist_tprod : (V.twist χ).tprod W = (V.tprod W).twist χ := by
  refine congrArg of ?_
  exact MonoidHom.ext fun x ↦ TensorProduct.map_smul_left (χ x) (V.ρ x) (W.ρ x)

lemma tprod_twist : V.tprod (W.twist χ) = (V.tprod W).twist χ := by
  refine congrArg of ?_
  exact MonoidHom.ext fun x ↦ TensorProduct.map_smul_right (χ x) (V.ρ x) (W.ρ x)

lemma prod_twist : (V.prod W).twist χ = (V.twist χ).prod (W.twist χ) := rfl

lemma dual_twist :
    (V.twist χ).dual = V.dual.twist (invMonoidHom.comp χ) := by
  refine congrArg of ?_
  apply MonoidHom.ext
  intro x
  change Module.Dual.transpose (χ x⁻¹ • V.ρ x⁻¹) =
    (χ x)⁻¹ • Module.Dual.transpose (V.ρ x⁻¹)
  rw [map_smul, map_inv]

lemma dual_dual : V.dual.dual.Iso V := by
  apply Iso.symm
  refine ⟨.ofLinearEquiv (Module.evalEquiv ℂ V) ?_⟩
  intro x v
  apply LinearMap.ext
  intro l
  change l (V.ρ x v) = l (V.ρ x⁻¹⁻¹ v)
  rw [inv_inv]

lemma line_one : line (1 : G →* ℂ) = triv G := (triv G).twist_one

lemma tprod_triv : (V.tprod (triv G)).Iso V := by
  simpa only [line_one, twist_one] using V.tprod_line 1

/-! ## Kernels and open kernel -/

lemma ker_triv : (triv G).ρ.ker = ⊤ := SetLike.ext fun _ ↦ iff_of_true rfl trivial

lemma ker_zero : (zero G).ρ.ker = ⊤ := SetLike.ext fun _ ↦ iff_of_true rfl trivial

lemma ker_pull : (V.pull f).ρ.ker = V.ρ.ker.comap f := rfl

lemma ker_line : (line χ).ρ.ker = χ.ker := by
  ext x
  constructor
  · intro h
    have := DFunLike.congr_fun (MonoidHom.mem_ker.mp h) (1 : ℂ)
    change χ x * 1 = 1 at this
    rwa [mul_one] at this
  · intro h
    rw [MonoidHom.mem_ker, line, rho_twist, MonoidHom.mem_ker.mp h, one_smul]
    rfl

lemma ker_dual : V.dual.ρ.ker = V.ρ.ker := by
  have le (W : Rho G) : W.ρ.ker ≤ W.dual.ρ.ker := by
    intro x hx
    change Module.Dual.transpose (W.ρ x⁻¹) = _
    rw [MonoidHom.mem_ker.mp (W.ρ.ker.inv_mem hx)]
    rfl
  apply le_antisymm _ (le V)
  exact (le _).trans_eq V.dual_dual.ker_eq

lemma le_ker_twist : V.ρ.ker ⊓ χ.ker ≤ (V.twist χ).ρ.ker := by
  rintro x ⟨hx, hx'⟩
  rw [MonoidHom.mem_ker, rho_twist, MonoidHom.mem_ker.mp hx', one_smul]
  exact hx

lemma le_ker_tprod : V.ρ.ker ⊓ W.ρ.ker ≤ (V.tprod W).ρ.ker := by
  rintro x ⟨hx, hx'⟩
  change TensorProduct.map (V.ρ x) (W.ρ x) = 1
  rw [MonoidHom.mem_ker.mp hx, MonoidHom.mem_ker.mp hx', TensorProduct.map_one]

lemma ker_prod : (V.prod W).ρ.ker = V.ρ.ker ⊓ W.ρ.ker := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker]
  change LinearMap.prodMap (V.ρ x) (W.ρ x) = 1 ↔ _
  constructor
  · intro h
    exact ⟨LinearMap.ext fun v ↦ congrArg Prod.fst (DFunLike.congr_fun h (v,0)),
      LinearMap.ext fun w ↦ congrArg Prod.snd (DFunLike.congr_fun h (0,w))⟩
  · rintro ⟨hv, hw⟩; rw [hv, hw]; rfl

section
variable [TopologicalSpace G] {V W}

lemma artin_zero : (zero G).Artin := by rw [Artin, ker_zero]; exact isOpen_univ

lemma artin_triv : (triv G).Artin := by rw [Artin, ker_triv]; exact isOpen_univ

lemma artin_line (h : IsOpen (χ.ker : Set G)) : (line χ).Artin := by
  rwa [Artin, ker_line]

lemma Artin.pull [TopologicalSpace H] (h : V.Artin) (hf : Continuous f) :
    (V.pull f).Artin :=
  IsOpen.preimage hf h

lemma Artin.dual (h : V.Artin) : V.dual.Artin := by rwa [Artin, ker_dual]

lemma Artin.prod (hV : V.Artin) (hW : W.Artin) : (V.prod W).Artin := by
  rw [Artin, ker_prod]
  exact IsOpen.inter hV hW

variable [SeparatelyContinuousMul G]

lemma Artin.tprod (hV : V.Artin) (hW : W.Artin) : (V.tprod W).Artin :=
  Subgroup.isOpen_mono (V.le_ker_tprod W) (IsOpen.inter hV hW)

lemma Artin.twist (hV : V.Artin) (h : IsOpen (χ.ker : Set G)) : (V.twist χ).Artin :=
  Subgroup.isOpen_mono (V.le_ker_twist χ) (IsOpen.inter hV h)

variable [CompactSpace G]

lemma Artin.finite_quotient (h : V.Artin) : Finite (G ⧸ V.ρ.ker) :=
  Subgroup.quotient_finite_of_isOpen _ h

end

section
variable [Finite (G ⧸ V.ρ.ker)]

lemma finite_range : (Set.range V.ρ).Finite := by
  exact (Set.finite_range (QuotientGroup.lift _ V.ρ le_rfl)).subset
    (Set.range_subset_iff.mpr fun x ↦ ⟨QuotientGroup.mk x, rfl⟩)

lemma finite_range_char : (Set.range V.char).Finite := by
  change (Set.range (LinearMap.trace ℂ V ∘ V.ρ)).Finite
  rw [Set.range_comp]
  exact V.finite_range.image _

end

section

lemma pow_index_root {x : ℂ} (hx : x ∈ V.roots g) : x ^ V.ρ.ker.index = 1 := by
  have h : x ^ V.ρ.ker.index ∈ V.roots (g ^ V.ρ.ker.index) := by
    rw [roots_pow]
    exact Multiset.mem_map_of_mem _ hx
  rw [roots, MonoidHom.mem_ker.mp (V.ρ.ker.pow_index_mem g), ← map_one V.ρ,
    ← roots, roots_one] at h
  exact (Multiset.mem_replicate.mp h).2

variable [Finite (G ⧸ V.ρ.ker)]

lemma isOfFinOrder_root {x : ℂ} (hx : x ∈ V.roots g) : IsOfFinOrder x :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.card_pos, V.pow_index_root g hx⟩

lemma norm_root {x : ℂ} (hx : x ∈ V.roots g) : ‖x‖ = 1 :=
  (V.isOfFinOrder_root g hx).norm_eq_one

end

lemma norm_map_char_le_mul (σ : ℂ →+* ℂ) {C : ℝ}
    (h : ∀ x ∈ V.roots g, ‖σ x‖ ≤ C) : ‖σ (V.char g)‖ ≤ V.dim * C := by
  rw [← sum_roots, map_multiset_sum]
  apply (norm_multiset_sum_le _).trans
  rw [Multiset.map_map]
  apply (Multiset.sum_map_le_sum_map _ (fun _ ↦ C) h).trans
  simp

lemma norm_char_le_mul {C : ℝ} (h : ∀ x ∈ V.roots g, ‖x‖ ≤ C) : ‖V.char g‖ ≤ V.dim * C :=
  V.norm_map_char_le_mul g (.id ℂ) h

section

variable [Finite (G ⧸ V.ρ.ker)]

lemma norm_map_root (σ : ℂ →+* ℂ) {x : ℂ} (hx : x ∈ V.roots g) : ‖σ x‖ = 1 :=
  IsOfFinOrder.norm_eq_one <| isOfFinOrder_iff_pow_eq_one.mpr
    ⟨Nat.card (G ⧸ V.ρ.ker), Nat.card_pos, by
      change σ x ^ V.ρ.ker.index = 1
      rw [← map_pow, V.pow_index_root g hx, map_one]⟩

lemma norm_map_char_le (σ : ℂ →+* ℂ) : ‖σ (V.char g)‖ ≤ V.dim := by
  rw [← mul_one (V.dim : ℝ)]
  exact V.norm_map_char_le_mul g σ fun x hx ↦
    (V.norm_map_root g σ hx).le

lemma norm_char_le : ‖V.char g‖ ≤ V.dim :=
  V.norm_map_char_le g (.id ℂ)

end

section
open Polynomial
variable [Finite (G ⧸ V.ρ.ker)]

lemma isIntegral_root {x : ℂ} (hx : x ∈ V.roots g) : IsIntegral ℤ x := by
  obtain ⟨n, hn, hx'⟩ := isOfFinOrder_iff_pow_eq_one.mp (V.isOfFinOrder_root g hx)
  refine ⟨X ^ n - C 1, monic_X_pow_sub_C _ hn.ne', ?_⟩
  change aeval x (X ^ n - C (1 : ℤ)) = 0
  simp [hx']

lemma isIntegral_char : IsIntegral ℤ (V.char g) := by
  rw [← sum_roots]
  exact IsIntegral.multiset_sum fun _ ↦ V.isIntegral_root g

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
