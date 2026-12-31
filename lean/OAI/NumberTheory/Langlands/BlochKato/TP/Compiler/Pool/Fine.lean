module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Symbol

import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# Code bounds
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Pool

open Spec AddMonoidAlgebra

variable {ι R : Type} (p : Pool R) (N : ℕ)

/-- Formal support, degree, and passenger degree. -/
def Fine (f : p.Code ι) (b : Box ι) (d : ℝ) (m : ℕ) : Prop :=
  ∀ x ∈ f.coeff.support, post N x.1 ≤ b ∧
    x.2.toMul.toList.length ≤ d ∧
    (x.2.toMul.toList.filter p.passenger).length ≤ m

lemma fine_zero (b : Box ι) (d : ℝ) (m : ℕ) :
    p.Fine N 0 b d m := by simp [Fine]

lemma fine_zp (z : ι → ℤ) : p.Fine N (p.zp z) (post N z) 0 0 := by
  intro _ hx
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
  simp

lemma fine_one : p.Fine (ι := ι) N 1 0 0 0 := by
  rw [← zp_zero,← post_zero N]
  exact p.fine_zp _ _

section
variable [CommRing R]

lemma fine_symbol (x : R) : p.Fine (ι := ι) N (p.symbol x) 0 1 1 := by
  rw [symbol]
  split
  · intro _ hx
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
    exact ⟨(post_zero _).le,by simp,List.length_filter_le ..⟩
  · exact p.fine_zero _ _ _ _

lemma fine_driver {x : R} (hx : x ∈ p.1) :
    p.Fine (ι := ι) N (p.symbol x) 0 1 0 := by
  rw [symbol]
  split
  · intro _ hy
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hy)
    simp [post_zero,passenger,hx]
  · exact p.fine_zero _ _ _ _

end

variable {p N} {f g : p.Code ι} {b c : Box ι} {d e : ℝ} {m n : ℕ}

lemma Fine.mono (h : p.Fine N f b d m) (hb : b ≤ c) (hd : d ≤ e) (hm : m ≤ n) :
    p.Fine N f c e n := by
  intro x hx
  obtain ⟨hb',hd',hm'⟩ := h x hx
  exact ⟨hb'.trans hb,hd'.trans hd,hm'.trans hm⟩

lemma Fine.add (h : p.Fine N f b d m) (k : p.Fine N g b d m) :
    p.Fine N (f+g) b d m := by
  classical
  intro x hx
  exact (Finset.mem_union.mp (Finsupp.support_add hx)).elim (h x) (k x)

lemma Fine.neg (h : p.Fine N f b d m) : p.Fine N (-f) b d m := by
  intro x hx
  exact h x (by simpa using hx)

lemma Fine.sub (h : p.Fine N f b d m) (k : p.Fine N g b d m) :
    p.Fine N (f-g) b d m := by rw [sub_eq_add_neg]; exact h.add k.neg

lemma Fine.mul (h : p.Fine N f b d m) (k : p.Fine N g c e n) :
    p.Fine N (f*g) (b+c) (d+e) (m+n) := by
  classical
  intro _ hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g hz)
  obtain ⟨hb,hd,hm⟩ := h x hx
  obtain ⟨hc,he,hn⟩ := k y hy
  simpa [post_add] using And.intro (add_le_add hb hc)
    (And.intro (add_le_add hd he) (add_le_add hm hn))

lemma fine_sum {J : Type*} {s : Finset J} {L : J → p.Code ι}
    (h : ∀ j ∈ s, p.Fine N (L j) b d m) :
    p.Fine N (∑ j ∈ s, L j) b d m :=
  Finset.sum_induction L (fun x => p.Fine N x b d m) (fun _ _ => Fine.add) (p.fine_zero _ _ _ _) h

lemma Fine.drivers (h : p.Fine N f b d 0) :
    ∀ x ∈ f.coeff.support, ∀ a ∈ x.2.toMul.toList, p.passenger a = false := by
  intro x hx a ha
  have h' := (h x hx).2.2
  simp only [Nat.le_zero,List.length_eq_zero_iff,List.filter_eq_nil_iff] at h'
  simpa using h' a ha

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Pool
