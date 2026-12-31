module

public import OAI.NumberTheory.Langlands.ArchUnitary

/-!
# Archimedean shifts and epsilon
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped ComplexConjugate

namespace ArchBlock

theorem Unitary.shifts_dual {b : ArchBlock} (h : b.Unitary) :
    b.dual.shifts = b.shifts.map conj := by
  have he : conj b.exponent = -b.exponent := by
    apply Complex.ext <;> simp [show b.exponent.re = 0 from h]
  cases b <;> simp only [exponent] at he <;> simp [map_ofNat, dual, shifts, he]

theorem exponent_le_shift (b : ArchBlock) {z} (h : z ∈ b.shifts) : b.exponent.re ≤ z.re := by
  cases b <;> simp [shifts] at h
  · subst z
    simp [exponent]
  all_goals
    rcases h with rfl | rfl <;> simp [exponent, add_assoc] <;> positivity

@[simp] theorem norm_eps (b : ArchBlock) : ‖(b.eps : ℂ)‖ = 1 := by simp [eps]

end ArchBlock

namespace Param

open ArchBlock

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] (P Q : Param (LocalWeil K))

@[simp] theorem shifts_zero : (0 : Param (LocalWeil K)).shifts = 0 := by simp [shifts]

@[simp] theorem shifts_add : (P + Q).shifts = P.shifts + Q.shifts := by simp [shifts]

/-- The additive map for `shifts`. -/
def shiftsHom : Param (LocalWeil K) →+ Multiset ℂ where
  toFun x := x.shifts
  map_zero' := shifts_zero ..
  map_add' _ _ := shifts_add ..

@[simp] theorem shiftsHom_apply (x : Param (LocalWeil K)) : shiftsHom x = x.shifts := rfl

@[simp] theorem shifts_sum {ι : Type*} (s : Finset ι) (p : ι → Param (LocalWeil K)) :
    (∑ i ∈ s, p i).shifts = ∑ i ∈ s, (p i).shifts :=
  map_sum shiftsHom p s

@[simp] theorem shifts_multiset_sum (s : Multiset (Param (LocalWeil K))) :
    s.sum.shifts = (s.map (·.shifts)).sum :=
  map_multiset_sum shiftsHom s

@[simp] theorem shifts_nsmul (n : ℕ) (x : Param (LocalWeil K)) :
    (n • x).shifts = n • x.shifts :=
  map_nsmul shiftsHom n x

@[simp] theorem archEps_zero : (0 : Param (LocalWeil K)).archEps = 1 := by simp [archEps]

@[simp] theorem archEps_add : (P + Q).archEps = P.archEps * Q.archEps := by simp [archEps]

@[simp] theorem archEps_multiset_sum (s : Multiset (Param (LocalWeil K))) :
    s.sum.archEps = (s.map (·.archEps)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => simp [ih]

@[simp] theorem archEps_sum {ι : Type*} (s : Finset ι) (p : ι → Param (LocalWeil K)) :
    (∑ i ∈ s, p i).archEps = ∏ i ∈ s, (p i).archEps := by
  change (s.val.map p).sum.archEps = (s.val.map (fun i => (p i).archEps)).prod
  rw [archEps_multiset_sum, Multiset.map_map]
  rfl

@[simp] theorem archEps_nsmul (n : ℕ) (x : Param (LocalWeil K)) :
    (n • x).archEps = x.archEps ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, archEps_add, ih, pow_succ]

theorem shifts_param {b : ArchBlock} (hd : b.degree = absDegree K) :
    (b.param K).shifts = b.shifts := by
  simp [shifts, archBlocks_param hd]

theorem archEps_param {b : ArchBlock} (hd : b.degree = absDegree K) :
    (b.param K).archEps = b.eps := by
  simp [archEps, archBlocks_param hd]

theorem shifts_one_real (hr : absDegree K = 1) :
    (1 : Param (LocalWeil K)).shifts = {0} := by
  simp [shifts, archBlocks_one_real hr, ArchBlock.shifts]

theorem shifts_one_complex (hc : absDegree K = 2) :
    (1 : Param (LocalWeil K)).shifts = {0, 1} := by
  simp [shifts, archBlocks_one_complex hc, ArchBlock.shifts]

@[simp] theorem archEps_one : (1 : Param (LocalWeil K)).archEps = 1 := by
  rcases absDegree_arch K with hr | hc
  · simp [archEps, archBlocks_one_real hr, eps, iPow]
  · simp [archEps, archBlocks_one_complex hc, eps, iPow]

@[simp] theorem card_shifts : P.shifts.card = absDegree K * P.dim := by
  induction P using arch_induction with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂, mul_add]
  | block b hd => rw [shifts_param hd, ArchBlock.card_shifts, hd, dim_param hd]

@[simp] theorem norm_archEps : ‖(P.archEps : ℂ)‖ = 1 := by
  induction P using arch_induction with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | block b hd => rw [archEps_param hd, norm_eps]

@[simp] theorem shifts_twist (s : ℂ) : (P.twist s).shifts = P.shifts.map (· + s) := by
  simp [shifts, Multiset.map_bind, Multiset.bind_map]

@[simp] theorem archEps_twist (s : ℂ) : (P.twist s).archEps = P.archEps := by simp [archEps]

@[simp] theorem archEps_dual : P.dual.archEps = P.archEps := by simp [archEps]

theorem mem_shifts {z} : z ∈ P.shifts ↔ ∃ b ∈ P.archBlocks, z ∈ b.shifts := Multiset.mem_bind

variable {P}

theorem Unitary.shifts_dual (h : P.Unitary) : P.dual.shifts = P.shifts.map conj := by
  rw [shifts, shifts, archBlocks_dual, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr (fun b hb => (h.of_mem_archBlocks hb).shifts_dual)

theorem Unitary.shifts_re_nonneg (h : P.Unitary) {z} (hz : z ∈ P.shifts) : 0 ≤ z.re := by
  obtain ⟨b, hb, hz⟩ := (P.mem_shifts).mp hz
  have he : b.exponent.re = 0 := h.of_mem_archBlocks hb
  exact he ▸ b.exponent_le_shift hz

end Param
end OAI.NumberTheory.Langlands
