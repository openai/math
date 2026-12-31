module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Projection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Packet

/-!
# Filtered polynomial space and reduction

A controlled multiplier shifts normal form degree by a bounded amount.
The three coordinates are controlled by reduction at the two monic equations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

open Polynomial Study

namespace Projection

variable {p : ℕ} [Fact p.Prime]
variable {S : Study (Tilt p (Cp p))} {A : S.Star} {L : Sheet A}
variable (π : Projection L)
variable {n m : ℕ} {f g : SheetDom A → Cp p}

abbrev Index := Fin π.P.natDegree × Fin L.F.natDegree

def term (b : π.Index) (x : SheetDom A) :=
  L.z x ^ b.1.val * L.u x ^ b.2.val

def synth (Q : π.Index → (Cp p)[X]) (x : SheetDom A) :=
  ∑ b, π.term b x * (Q b).eval (π.t x)

/-- Normal form of degree at most n in t. -/
def Form (n : ℕ) (f : SheetDom A → Cp p) :=
  ∃ Q, (∀ b, (Q b).natDegree ≤ n) ∧ f = π.synth Q

def Control (n : ℕ) (g : SheetDom A → Cp p) :=
  ∀ ⦃m f⦄, π.Form m f → π.Form (m+n) (fun x => f x * g x)

variable {π}

namespace Form

lemma mono (h : π.Form n f) (hle : n ≤ m) : π.Form m f := by
  obtain ⟨Q,hQ,rfl⟩ := h
  exact ⟨Q,fun b => (hQ b).trans hle,rfl⟩

lemma zero : π.Form n (fun _ => 0) :=
  ⟨fun _ => 0, by simp, by ext; simp [synth]⟩

lemma add (hf : π.Form n f) (hg : π.Form n g) : π.Form n (fun x => f x + g x) := by
  obtain ⟨Q,hQ,rfl⟩ := hf
  obtain ⟨R,hR,rfl⟩ := hg
  exact ⟨fun b => Q b + R b,
    fun b => (natDegree_add_le ..).trans (max_le (hQ b) (hR b)),
    by ext; simp [synth, mul_add, Finset.sum_add_distrib]⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → SheetDom A → Cp p}
    (h : ∀ i ∈ s, π.Form n (f i)) : π.Form n (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h _ (by simp)) (ih (fun j hj => h j (by simp [hj])))

end Form

lemma form_term (b : π.Index) : π.Form 0 (π.term b) := by
  refine ⟨fun a => if b = a then 1 else 0, fun a => by dsimp only; split <;> simp, ?_⟩
  ext
  rw [synth, Finset.sum_eq_single b]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

namespace Control

lemma mono (h : π.Control n f) (hle : n ≤ m) : π.Control m f :=
  fun _ _ hg => (h hg).mono (by omega)

lemma poly_t {Q : (Cp p)[X]} (h : Q.natDegree ≤ n) :
    π.Control n (fun x => Q.eval (π.t x)) := by
  rintro m _ ⟨P,hP,rfl⟩
  exact ⟨fun b => P b * Q, fun b => natDegree_mul_le.trans (Nat.add_le_add (hP b) h),
    by ext; simp [synth, Finset.sum_mul, mul_assoc]⟩

lemma const (c : Cp p) : π.Control n (fun _ => c) := by
  simpa using (poly_t (π := π) (Q := C c) (n := n) (by simp))

lemma add (hf : π.Control n f) (hg : π.Control n g) :
    π.Control n (fun x => f x + g x) := by
  intro _ _ h
  simpa only [mul_add] using (hf h).add (hg h)

lemma mul (hf : π.Control n f) (hg : π.Control m g) :
    π.Control (n+m) (fun x => f x * g x) := by
  intro _ _ h
  simpa only [Nat.add_assoc, mul_assoc] using hg (hf h)

lemma pow (hf : π.Control n f) (k : ℕ) :
    π.Control (k*n) (fun x => f x ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const _
  | succ k ih => simpa only [Nat.succ_mul, pow_succ] using ih.mul hf

lemma sum {ι : Type*} {s : Finset ι} {f : ι → SheetDom A → Cp p}
    (h : ∀ i ∈ s, π.Control n (f i)) : π.Control n (fun x => ∑ i ∈ s, f i x) := by
  intro _ _ hg
  simp only [Finset.mul_sum]
  exact Form.sum (fun i hi => h i hi hg)

lemma poly (hf : π.Control n f) {Q : (Cp p)[X]} (h : Q.natDegree ≤ m) :
    π.Control (m*n) (fun x => Q.eval (f x)) := by
  simp only [eval_eq_sum_range]
  apply sum
  intro i hi
  exact ((const (n := 0) _).mul (hf.pow i)).mono
    (by
      rw [zero_add]
      exact Nat.mul_le_mul_right _
        ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans h))

lemma of_terms (h : ∀ b, π.Form n (fun x => π.term b x * g x)) : π.Control n g := by
  rintro m _ ⟨Q,hQ,rfl⟩
  simp only [synth, Finset.sum_mul]
  apply Form.sum
  intro b _
  rw [add_comm]
  simp only [mul_right_comm _ _ (g _)]
  exact poly_t (hQ b) (h b)

lemma form (h : π.Control n f) : π.Form n f := by
  simpa [term] using h (form_term (π := π) (⟨0,π.degree_pos⟩,⟨0,L.degree_pos⟩))

end Control

variable (π)

lemma control_t : π.Control 1 π.t := by
  simpa using (Control.poly_t (π := π) (Q := X) (n := 1) (by simp))

def width (F : Polynomial (Cp p)[X]) :=
  ∑ i ∈ F.support, (F.coeff i).natDegree

lemma width_le (F : Polynomial (Cp p)[X]) (i) : (-(F.coeff i)).natDegree ≤ width F := by
  rw [natDegree_neg]
  by_cases hi : F.coeff i = 0
  · simp [hi]
  exact Finset.single_le_sum (f := fun j => (F.coeff j).natDegree)
    (fun _ _ => Nat.zero_le _) (mem_support_iff.mpr hi)

private lemma reduce {F : Polynomial (Cp p)[X]} (hm : F.Monic)
    {a b : Cp p} (he : (baseEval F a).eval b = 0) :
    b ^ F.natDegree = ∑ i ∈ Finset.range F.natDegree, b ^ i * (-(F.coeff i)).eval a := by
  rw [baseEval, eval_eq_sum_range, hm.natDegree_map, Finset.sum_range_succ,
    coeff_map, hm.coeff_natDegree, map_one, one_mul] at he
  rw [add_comm, add_eq_zero_iff_eq_neg] at he
  simpa [mul_comm] using he

private lemma step {F : Polynomial (Cp p)[X]} (hm : F.Monic)
    {a b f : SheetDom A → Cp p} (ha : π.Control n a)
    (he : ∀ x, (baseEval F (a x)).eval (b x) = 0)
    (h : ∀ i < F.natDegree, π.Form 0 (fun x => f x * b x ^ i))
    {j : ℕ} (hj : j < F.natDegree) :
    π.Form (width F * n) (fun x => f x * b x ^ j * b x) := by
  simp only [mul_assoc, ← pow_succ]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hlt|heq
  · exact (h _ hlt).mono (Nat.zero_le _)
  simp only [show j+1 = _ from heq, reduce hm (he _), Finset.mul_sum, ← mul_assoc]
  apply Form.sum
  intro i hi
  simpa using ha.poly (width_le F i) (h i (Finset.mem_range.mp hi))

lemma control_z : π.Control (width π.P) L.z := by
  refine Control.of_terms (fun b => ?_)
  have h i (hi : i < π.P.natDegree) : π.Form 0 (fun x => L.u x ^ b.2.val * L.z x ^ i) := by
    convert form_term (π := π) (⟨i,hi⟩,b.2) using 1
    ext; exact mul_comm ..
  simpa [term,mul_comm] using π.step π.monic π.control_t π.equation h b.1.isLt

lemma control_u : π.Control (width L.F * width π.P) L.u :=
  Control.of_terms (fun b =>
    π.step L.monic π.control_z L.equation (fun i hi => form_term (b.1,⟨i,hi⟩)) b.2.isLt)

/-- Common degree scale for the three coordinates. -/
def speed := 1 + width π.P + width L.F * width π.P

def core : L.Core where
  region := π.region
  space n :=
    { carrier := {f | π.Control (n * π.speed) f}
      zero_mem' := Control.const 0
      add_mem' := Control.add
      smul_mem' := fun a _ h =>
        ((Control.const (n := 0) a).mul h).mono (by rw [zero_add]) }
  mono _ _ h _ hf := Control.mono hf (Nat.mul_le_mul_right _ h)
  const _ := Control.const
  mul hf hg := Control.mono (Control.mul hf hg) (by rw [add_mul])

lemma mem_iff : f ∈ π.core.space n ↔ π.Control (n * π.speed) f := Iff.rfl

lemma z_poly_mem {Q : (Cp p)[X]} (h : Q.natDegree ≤ n) :
    (fun x => Q.eval (L.z x)) ∈ π.core.space n :=
  (π.control_z.poly h).mono (Nat.mul_le_mul_left _ (by unfold speed; omega))

def overhead := π.P.natDegree + L.F.natDegree

lemma term_mem (b : π.Index) : π.term b ∈ π.core.space π.overhead := by
  apply π.core.mul (m := π.P.natDegree) (n := L.F.natDegree)
    (f := fun x => L.z x ^ b.1.val) (g := fun x => L.u x ^ b.2.val)
  · exact (π.control_z.pow _).mono (Nat.mul_le_mul b.1.isLt.le (by unfold speed; omega))
  · exact (π.control_u.pow _).mono (Nat.mul_le_mul b.2.isLt.le (by unfold speed; omega))

lemma mem_of_form (h : π.Form n f) : f ∈ π.core.space (π.overhead + n) := by
  obtain ⟨Q,hQ,rfl⟩ := h
  rw [π.mem_iff]
  refine Control.sum (fun b _ => ?_)
  exact π.core.mul (π.term_mem b) ((π.control_t.poly (hQ b)).mono
    (Nat.mul_le_mul_left _ (by unfold speed; omega)))

lemma term_bound (b : π.Index) (x) : ‖π.term b x‖ ≤ 1 := by
  unfold term
  apply Ultra.left
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (L.norm_z x)
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (L.norm_u x)

lemma term_over (b : π.Index) (E) : L.Over E (π.term b) :=
  fun _ hx => E.mul_mem (E.pow_mem hx.1 _) (E.pow_mem hx.2 _)

end Projection

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
