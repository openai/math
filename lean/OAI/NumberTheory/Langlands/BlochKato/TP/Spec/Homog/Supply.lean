module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Source
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Cert
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog.Stage.Certify
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Realizability supplies homogeneous certificates
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog

variable {ι T : Type} [Fintype ι] {B : T → ι → ℝ × ℝ} {eqs E : Set (Word T)}
    {Good : (A : Type) → [Ring A] → Prop}

private theorem small {d r C L : ℕ} (hL : 1 ≤ L) (hr : r^8 ≤ L)
    (h : (d * (1+d+d) * (C+1))^2 ≤ L) :
    r ≤ L ∧ d * (1+d*r+d) * (C+1) ≤ L := by
  let s := max r 1
  have hs : 1 ≤ s := le_max_right _ _
  have hs8 : s^8 ≤ L := by
    unfold s; rcases le_total r 1 with he|he
    · rwa [max_eq_right he, one_pow]
    · rwa [max_eq_left he]
  have hs2 : s^2 ≤ L := (Nat.pow_le_pow_right hs (by decide : 2 ≤ 8)).trans hs8
  have hrs : r ≤ s := le_max_left _ _
  constructor
  · exact hrs.trans ((by rw [sq]; exact Nat.le_mul_of_pos_left _ hs : s ≤ s^2).trans hs2)
  · calc
      _ ≤ d * (s + d*s + d*s) * (C+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add
          (Nat.add_le_add hs (Nat.mul_le_mul_left _ hrs)) (Nat.le_mul_of_pos_right _ hs)))
      _ = (d * (1+d+d) * (C+1)) * s := by ring
      _ ≤ L := by
        apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
        rw [mul_pow,sq L]
        exact Nat.mul_le_mul h hs2

private theorem error {L N : ℕ} (hL : 1 ≤ L) (hN : L^100 ≤ N) {u : ℝ}
    (hu : 0 < u) (h : 1/u ≤ L) : (L:ℝ)^2 ≤ N * u := by
  have : (L:ℝ)^3 ≤ N := by
    exact_mod_cast (Nat.pow_le_pow_right hL (by decide : 3 ≤ 100)).trans hN
  calc
    _ ≤ (L:ℝ)^2 * (L * u) := le_mul_of_one_le_right (sq_nonneg _) ((div_le_iff₀ hu).mp h)
    _ ≤ _ := by
      rw [← mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_right this hu.le

private theorem powers (p : Params ι) {A Atom : Type} [Ring A]
    {s : Script ι T Atom A} {extra : Set T}
    (v : s.Valid B E extra p.C p.L p.r p.N (p.δ/2)) (t : T) :
    ∃ k, 0 < k ∧ k ≤ p.L ^ p.C ∧ (t ∉ extra → k=1) ∧
      s.FormulaValid B p.C p.L p.N (p.δ/2) t k := by
  have mono {b k} (h : s.FormulaValid B p.C b p.N (p.δ/2) t k) (hb : b ≤ p.L) :
      s.FormulaValid B p.C p.L p.N (p.δ/2) t k :=
    ⟨fun x hx => ⟨(h.small x hx).1, (h.small x hx).2.trans (Nat.mul_le_mul_left _ hb)⟩,
      h.shift,h.eval⟩
  by_cases ht : t ∈ extra
  · obtain ⟨k,pos,hk,g⟩ := (v.extra_power t ht).2
    exact ⟨k,pos,hk,fun hn => (hn ht).elim,mono g p.r_le⟩
  · exact ⟨1,Nat.zero_lt_one,Nat.one_le_pow _ _ p.L_pos, fun _ => rfl,
      mono (v.direct t ht) p.C_le⟩

theorem supply (h : Realizable Good B eqs) (he : E ⊆ eqs) (hf : E.Finite) :
    ∃ (extra : Set T) (K C : ℕ), extra.Finite ∧
      ∀ δ : ℝ, 0 < δ → ∀ L₀ : ℕ, ∃ L N, L₀ ≤ L ∧ L^100 ≤ N ∧
        ∃ (A Atom : Type) (_ : Ring A), Finite Atom ∧ Good A ∧
        ∃ c : SE.Cert B extra K C L N δ A Atom, ∀ q ∈ E,
          let f := q.numer (SE.denom K N) c.letter
          f ∈ c.certified ∨ (SE.Poly.expand c.g f = 0 ∧ ∀ t ∈ q.vars, c.safe t) := by
  obtain ⟨extra,C,fin,w⟩ := h E he hf
  refine ⟨extra,K ι C,bound ι C,fin,?_⟩
  intro δ pos L₀
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(δ/2))
  obtain ⟨L,big,r,N,r8,hN,_,Atom,A,_,s,fa,g,v⟩ :=
    w (δ/2) (half_pos pos)
      (max (max 1 C) (max ((d ι * (1+d ι+d ι)*(C+1))^2) (max L₀ m)))
  simp only [max_le_iff] at big
  obtain ⟨⟨hL,hC⟩,hb,hl,hm'⟩ := big
  obtain ⟨hr,short⟩ := small hL r8 hb
  let p : Params ι := {
    C := C
    L := L
    r := r
    N := N
    δ := δ
    L_pos := hL
    δ_pos := pos
    big := (Nat.pow_le_pow_right hL (by decide : 2 ≤ 100)).trans hN
    C_le := hC
    r_le := hr
    short := short
    error := error hL hN (half_pos pos) (hm.le.trans (by exact_mod_cast hm')) }
  choose k kp kb ko kf using powers p v
  let V : Stage ι T Atom A := ⟨p,s,B,E,extra,v,k,kp,kb,ko,kf⟩
  exact ⟨L,N,hl,hN,A,Atom,_,fa,g,V.make,V.works⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog
