module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# ℚ_p/ℤ_p
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto

variable (p : Nat.Primes)

/-- Additive quotient ℚ_p/ℤ_p, as ℤ_p-module. -/
def PMod : Type := ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])

namespace PMod

instance : AddCommGroup (PMod p) := by unfold PMod; infer_instance
instance : Module ℤ_[p] (PMod p) :=
  inferInstanceAs (Module ℤ_[p] (ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])))
instance : Inhabited (PMod p) := ⟨0⟩

/-- Quotient map. -/
def proj : ℚ_[p] →ₗ[ℤ_[p]] PMod p := (1 : Submodule ℤ_[p] ℚ_[p]).mkQ

variable {p}


lemma proj_surjective : Function.Surjective (proj p) :=
  Submodule.mkQ_surjective _

lemma proj_eq_zero {x : ℚ_[p]} :
    proj p x = 0 ↔ ‖x‖ ≤ 1 := by
  rw [show proj p x = 0 ↔ x ∈ (1 : Submodule ℤ_[p] ℚ_[p]) from Submodule.Quotient.mk_eq_zero _,
      Submodule.mem_one]
  constructor
  · rintro ⟨a, rfl⟩; exact a.2
  · intro h; exact ⟨⟨x, h⟩, rfl⟩

lemma proj_coe (a : ℤ_[p]) : proj p (a : ℚ_[p]) = 0 :=
  proj_eq_zero.mpr a.2

/-- Compatible torsion generators. -/
def gen (n : ℕ) : PMod p :=
  proj p ((((p : ℕ) : ℚ_[p])^n)⁻¹)

@[simp] lemma gen_zero : (gen 0 : PMod p) = 0 := by
  simp [gen, proj_eq_zero]

lemma gen_succ (n : ℕ) : (p : ℕ) • gen (n+1) = (gen n : PMod p) := by
  simp only [gen]
  rw [← map_nsmul, nsmul_eq_mul, pow_succ, mul_inv_rev, mul_inv_cancel_left₀]
  exact_mod_cast p.property.ne_zero

lemma pow_gen (n : ℕ) :
    ((p : ℕ)^n) • (gen n : PMod p) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, gen_succ, ih]


lemma smul_gen (a : ℤ_[p]) (n) :
    a • (gen n : PMod p) = proj p ((a : ℚ_[p]) / ((p : ℕ) : ℚ_[p])^n) := by
  rw [gen, ← map_smul, Algebra.smul_def, div_eq_mul_inv]
  rfl

lemma smul_gen_eq_zero (a : ℤ_[p]) (n) :
    a • (gen n : PMod p) = 0 ↔ PadicInt.toZModPow n a = 0 := by
  rw [smul_gen, proj_eq_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow]
  have hp : 0 < ((p : ℕ) : ℝ) := by exact_mod_cast p.property.pos
  rw [norm_div, norm_pow, Padic.norm_p, div_le_one (by positivity), zpow_neg, zpow_natCast,
    ← inv_pow]
  rfl

/-- Mod pⁿ coefficients embedded into our divisible coefficient module. -/
def ι (p : Nat.Primes) (n : ℕ) : ZMod ((p : ℕ)^n) →+ PMod p :=
  (PadicInt.toZModPow n).toAddMonoidHom.liftOfSurjective
    (ZMod.ringHom_surjective _)
    ⟨AddMonoidHom.mk' (fun a : ℤ_[p] => a • gen n) (fun _ _ => add_smul ..),
      fun _ h => (smul_gen_eq_zero ..).mpr h⟩

@[simp] lemma ι_apply (a : ℤ_[p]) (n : ℕ) :
    ι p n (PadicInt.toZModPow n a) = a • gen n := by
  change ι p n ((PadicInt.toZModPow n).toAddMonoidHom a) = _
  rw [ι, AddMonoidHom.liftOfSurjective, AddMonoidHom.liftOfRightInverse_comp_apply]
  rfl

lemma ι_injective (n : ℕ) : Function.Injective (ι p n) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  intro x
  obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow n) x
  rw [ι_apply, smul_gen_eq_zero]
  exact id


@[simp] lemma ι_one (n : ℕ) : ι p n 1 = gen n := by
  simpa using ι_apply (p := p) 1 n

lemma killed_iff (n : ℕ) (x : PMod p) :
    ((p : ℕ)^n) • x = 0 ↔ ∃ a : ℤ_[p], a • gen n = x := by
  constructor
  · obtain ⟨x, rfl⟩ := proj_surjective x
    rw [← map_nsmul, proj_eq_zero]
    intro h
    refine ⟨⟨_, h⟩, ?_⟩
    have hp : ((p : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast p.property.ne_zero
    rw [smul_gen]
    congr 1
    change _ • x / _ = _
    simp [nsmul_eq_mul, hp]
  · rintro ⟨a, rfl⟩
    rw [smul_comm _ a, pow_gen, smul_zero]

lemma exists_killed (x : PMod p) : ∃ n : ℕ, ((p : ℕ)^n) • x = 0 := by
  obtain ⟨x, rfl⟩ := proj_surjective x
  have hp : 1 < ((p : ℕ) : ℝ) := by exact_mod_cast p.property.one_lt
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt ‖x‖ hp
  refine ⟨n, ?_⟩
  rw [← map_nsmul, proj_eq_zero, nsmul_eq_mul, norm_mul, Nat.cast_pow,
    norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (pow_pos (by linarith) _)]
  simpa using h.le

lemma killed_iff_range (n : ℕ) (x : PMod p) :
    ((p : ℕ)^n) • x = 0 ↔ x ∈ Set.range (ι p n) := by
  rw [killed_iff]
  constructor
  · rintro ⟨a,rfl⟩; exact ⟨_, ι_apply a n⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨a,rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow n) t
    exact ⟨a, (ι_apply ..).symm⟩

lemma finite_killed (n : ℕ) :
    Set.Finite {x : PMod p | ((p : ℕ)^n) • x = 0} := by
  exact (Set.finite_range (ι p n)).subset fun x => (killed_iff_range _ x).mp

lemma nsmul_surjective (n : ℕ) (hn : n ≠ 0) :
    Function.Surjective (fun x : PMod p => n • x) := by
  intro x
  obtain ⟨x,rfl⟩ := proj_surjective x
  refine ⟨proj p (x / n), ?_⟩
  change _ • _ = _
  rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn)]


end PMod

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto
