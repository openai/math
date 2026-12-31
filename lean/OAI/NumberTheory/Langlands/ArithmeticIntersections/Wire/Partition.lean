module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Plane

/-!
# Mass inequality with layers

Partition into pieces, but with some selected labels joined into one special piece.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.Langlands.Tensor
open scoped Classical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire

open Real

lemma mass_real (w c : ℝ) : mass w ↑c = exp (c/w) := by
  rw [mass, div_eq_inv_mul, ← WithBot.coe_mul, wexp_coe]

namespace Fare

variable {K α β ι : Type} [Field K] (p : Fare K)

lemma piece_pi [Finite α] [Fintype ι]
    (T : ι → Tape ℂ α) (s : ι → Set α) :
    p.piece (.pi T) {a | ∀ i, a i ∈ s i} = ∑ i, p.piece (T i) (s i) := by
  have e : {a : ι → α | ∀ i, a i ∈ s i}.indicator (fun _ => (1:K)) =
      fun a => ∏ᶠ i, (s i).indicator (fun _ => (1:K)) (a i) := by
    funext a
    simp only [finprod_eq_prod_of_fintype, Set.indicator, Set.mem_ofPred_eq]
    split
    · next h => simp [h]
    · next h =>
      obtain ⟨i,hi⟩ := not_forall.mp h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  unfold piece
  rw [e]
  simpa only [Tape.pi, finsum_eq_sum_of_fintype] using
    p.sc.pi _ (fun i => (s i).indicator fun _ => 1) _ (fun i => (T i).valid)

lemma part_join [Finite α] [Nonempty α] [Fintype β] [Fintype ι]
    (T : Tape ℂ α) (label : α → β) {f : ι → β} (hf : Function.Injective f)
    {J : ℝ} (hJ : 0 ≤ J) (hs : T.fmt.On (sites J)) :
    exp (p.cost T / (J+1)) +
        ∑ i, mass (J+1) (p.piece T {a | label a = f i}) ≤
      mass (J+1) (p.piece T {a | label a ∈ Set.range f}) +
        ∑ b, mass (J+1) (p.piece T {a | label a = b}) := by
  let g (a : α) : Option {b // b ∉ Set.range f} :=
    if h : label a ∈ Set.range f then none else some ⟨_, h⟩
  have e₀ : {a | g a = none} = {a | label a ∈ Set.range f} := by ext; simp [g]
  have e (b) : {a | g a = some b} = {a | label a = b.val} := by
    ext a
    simp only [Set.mem_ofPred_eq, g]
    split
    · next h =>
      exact iff_of_false (by simp) (fun e' => b.2 (e' ▸ h))
    · simp [Subtype.ext_iff]
  have hw : 0 < J+1 := by linarith
  have h := (strictMono_mass hw).monotone (p.part T g hJ hs)
  rw [mass_real, mass_soft hw, finsum_eq_sum_of_fintype,
    Fintype.sum_option, e₀] at h
  simp_rw [e] at h
  refine (add_le_add h le_rfl).trans ?_
  let M b := mass (J+1) (p.piece T {a | label a = b})
  let : Fintype {b // b ∈ Set.range f} := Subtype.fintype _
  let E : ι ≃ {b // b ∈ Set.range f} := Equiv.ofInjective f hf
  have e₁ : ∑ i, M (f i) = ∑ b : {b // b ∈ Set.range f}, M b.val :=
    E.sum_comp (fun b => M b.val)
  have e₂ := Fintype.sum_subtype_add_sum_subtype (fun b => b ∈ Set.range f) M
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  change _ + ∑ i, M (f i) ≤ ∑ b, M b
  rw [e₁, add_comm]
  exact e₂.le

end Fare
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire
