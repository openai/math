module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Radius
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force
import Mathlib.Data.Nat.Factors

/-!
# Composite moduli in the cap-radius covering axiom
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Point

private lemma list_lb (l : List ℕ) (h : ∀ p ∈ l, p.Prime) : 2 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
      rw [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (h _ List.mem_cons_self).two_le
        (ih fun _ hx => h _ (List.mem_cons_of_mem _ hx))

variable {E : Point} {V : Type} [AddCommGroup V] [Module E.R V]
variable {M : ℕ} {v C : ℝ} {P : ℝ → Set V}

private def coverAt (E : Point) {V : Type} [AddCommGroup V] [Module E.R V]
    (P : ℝ → Set V) (a : ℕ) (t c : ℝ) : Prop :=
  0 < a ∧ ∀ x : V, E.Force c (fun m => ∃ y : V, m • x - a • y ∈ P (t*a))

private lemma cover_mul (h : Radius E M v C P) {a b : ℕ} {t c : ℝ}
    (ht : 1 ≤ t) (ha : coverAt E P a t c) (hb : coverAt E P b t c) :
    coverAt E P (a*b) (C^2*t) (2*c) := by
  have ca : (1:ℝ) ≤ a := by exact_mod_cast ha.1
  have cb : (1:ℝ) ≤ b := by exact_mod_cast hb.1
  have hta := one_le_mul_of_one_le_of_one_le ht ca
  have htb := one_le_mul_of_one_le_of_one_le ht cb
  have le : t*a ≤ C*a*(t*b) := by
    calc
      _ = 1*a*(t*1) := by ring
      _ ≤ _ := by have := h.one_le; gcongr
  refine ⟨mul_pos ha.1 hb.1, fun x => ?_⟩
  rw [two_mul]
  refine (ha.2 x).bind ?_
  rintro m ⟨y, hy⟩
  refine (hb.2 y).imp ?_
  rintro n ⟨z, hz⟩
  have hz' := h.zsmul htb (a : ℤ) (by exact_mod_cast ha.1.ne') hz
  simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ a), natCast_zsmul] at hz'
  have hs := h.add (hta.trans le) (h.mono hta le (h.stable hta n hy)) hz'
  refine ⟨z, ?_⟩
  rw [mul_smul, mul_smul, Nat.cast_mul]
  rw [smul_sub, smul_sub, smul_comm n a, sub_add_sub_cancel] at hs
  rwa [show C^2*t*(a*b) = C*(C*a*(t*b)) by ring]

theorem Radius.cover_divisor (h : Radius E M v C P) (hm : 0 < M) {a k : ℕ}
    (ha : a ∣ M) {H B : ℝ} (hH : 2 ≤ H) (hB : 1 ≤ B)
    (hb : ∀ p : ℕ, p.Prime → p ∣ M → (p : ℝ) ≤ B)
    (hk : Real.log M / Real.log 2 ≤ 2 ^ k) :
    E.h Set.univ
      {x | ∃ y : V, x - a • y ∈ P ((C^2)^k * (H * B)^C * a)} ≤
      ENNReal.ofReal (2^k * (C * v * (1 + Real.log M)/H)) := by
  have ha' := Nat.pos_of_dvd_of_pos ha hm
  have hc := h.one_le
  have hH' : 1 ≤ H := by linarith
  set c := C * v * (1 + Real.log M)/H
  have hc' : 0 ≤ c := by
    have := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast hm)
    have := h.nonneg
    unfold c; positivity
  have base : 1 ≤ (H * B)^C :=
    Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hH' hB) (by positivity)
  have aux (d : ℕ) (l : List ℕ) (hl : ∀ p ∈ l, p.Prime ∧ p ∣ M)
      (hd : l.length ≤ 2 ^ d) :
      coverAt E P l.prod ((C^2)^d * (H * B)^C) (2^d*c) := by
    induction d generalizing l with
    | zero =>
        rw [pow_zero, pow_zero, one_mul, one_mul]
        match l with
        | [] =>
            rw [List.prod_nil]
            refine ⟨one_pos, fun x => Force.mono (Force.zero ?_) hc'⟩
            refine fun m => ⟨m • x, ?_⟩
            simpa using h.mono le_rfl base h.zero
        | [p] =>
            obtain ⟨hp, hdvd⟩ := hl p List.mem_cons_self
            have cp : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
            rw [List.prod_singleton]
            refine ⟨hp.pos, fun x =>
              (Force.of_h hc' (h.cover hp hdvd hH) (Set.mem_univ x)).imp ?_⟩
            rintro m ⟨y, hy⟩
            refine ⟨y, h.mono ?_ ?_ hy⟩
            · exact Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hH' cp) (by positivity)
            · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) cp)
              have := hb p hp hdvd
              gcongr
        | _ :: _ :: _ => simp at hd
    | succ d ih =>
        have ha := ih (l.take (2^d)) (fun _ hx => hl _ (List.mem_of_mem_take hx)) (by simp)
        have hb := ih (l.drop (2^d)) (fun _ hx => hl _ (List.mem_of_mem_drop hx)) (by
          rw [pow_succ] at hd
          rw [List.length_drop]
          omega)
        rw [← List.take_append_drop (2^d) l, List.prod_append, pow_succ', pow_succ' (2:ℝ),
          mul_assoc, mul_assoc (2:ℝ)]
        exact cover_mul h (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (one_le_pow₀ hc)) base) ha hb
  let l := a.primeFactorsList
  have hl : ∀ p ∈ l, p.Prime ∧ p ∣ M := by
    intro p hp
    obtain ⟨hp, hpa⟩ := (Nat.mem_primeFactorsList ha'.ne').mp hp
    exact ⟨hp, hpa.trans ha⟩
  have prod : l.prod = a := Nat.prod_primeFactorsList ha'.ne'
  have hlk : l.length ≤ 2 ^ k := by
    have hle := list_lb l (fun p hp => (hl p hp).1)
    rw [prod] at hle
    have hle := Real.log_le_log (by positivity : (0:ℝ) < 2 ^ l.length)
      (by exact_mod_cast hle.trans (Nat.le_of_dvd hm ha) : (2:ℝ) ^ l.length ≤ M)
    rw [Real.log_pow, ← le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))] at hle
    exact_mod_cast hle.trans hk
  have hlast := aux k l hl hlk
  rw [prod] at hlast
  exact Force.h_le fun x _ => hlast.2 x

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
