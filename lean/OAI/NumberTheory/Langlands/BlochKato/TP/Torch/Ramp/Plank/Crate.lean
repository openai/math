module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Factor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Regular
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Covering a block jet by a shorter book
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MvPolynomial MPoly Filter

variable {μ : Type} {u : Ultrafilter ℕ} {F : GField} {p q : Pin} {a : μ → ℝ}

namespace Plank

variable {P : Plank a} {x : K} {s : ℝ}

def chip (P : Plank a) (x : K) (s : ℝ) (n : ℕ) :=
  factor P.i P.m x (ticks n s)

theorem chip_regular [Finite μ] [RegularAPI]
    (hu : (u : Filter ℕ) ≤ atTop) (hs : 0 ≤ s) :
    Regular (↑(P.chip x s) : Raw μ u) := by
  have h : X P.i ^ P.m - C x ≠ 0 := by
    simpa [factor] using factor_ne P.i (x:=x) (k:=1) P.many
  exact regular_pow hu _ h _ ⟨s,Eventually.of_forall fun n => (ticks_le n hs).trans_eq (mul_comm ..)⟩

theorem chip_over (hx : x ∈ F.subfield) : (↑(P.chip x s) : Raw μ u) ∈ over u F := by
  have h : overAt F (X P.i) := overAt_monomial _ F.subfield.one_mem
  refine mem_over.mpr (Eventually.of_forall fun n => overAt.pow ?_ _)
  rw [sub_eq_add_neg]
  exact (h.pow _).add (overAt_C hx).neg

def smaller (P : Plank a) (s : ℝ) := shorten a P.i (s*P.m)

theorem smaller_pos (lt : s < P.η) (j) : 0 < P.smaller s j := by
  unfold smaller
  rcases eq_or_ne j P.i with rfl|ne
  · rw [shorten_here]
    exact sub_pos.mpr ((lt_div_iff₀ (Nat.cast_pos.mpr P.many)).mp lt)
  · rw [shorten_other ne]; exact P.pos _

theorem smaller_breadth [Finite μ] (lt : s < P.η) :
    breadth 0 (P.smaller s) = breadth 0 a * (1-s/P.η) := by
  classical
  let := Fintype.ofFinite μ
  simp only [breadth,finprod_eq_prod_of_fintype,Pi.zero_apply,max_self,sub_zero]
  nth_rw 1 [show 1-s/P.η = ∏ j : μ, if j = P.i then 1-s/P.η else 1 by simp]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [max_eq_left (smaller_pos lt j).le,max_eq_left (P.pos j).le]
  unfold smaller
  rcases eq_or_ne j P.i with rfl|ne
  · rw [shorten_here, ite_eq_left rfl, ← P.thick]
    field_simp [P.thin.ne']
  · rw [shorten_other ne, ite_eq_right ne, mul_one]

private theorem smaller_rect {n : ℕ} {f : Poly μ}
    (lt : s < P.η) (hs : ticks n s = n.factorial * s)
    (hr : rectAt n 0 a (P.chip x s n * f)) : rectAt n 0 (P.smaller s) f := by
  classical
  by_cases e : f = 0
  · exact e ▸ rectAt_zero
  refine (degree_iff_rect (smaller_pos lt)).mp (fun j => ?_)
  have h := (degree_iff_rect P.pos).mpr hr j
  rw [chip, degreeOf_mul_eq (factor_ne _ P.many) e, degree_factor _ P.many] at h
  unfold smaller
  rcases eq_or_ne j P.i with rfl|ne
  · rw [ite_eq_left rfl,Nat.cast_add,Nat.cast_mul,hs] at h
    rw [shorten_here]
    linarith
  · rw [shorten_other ne]
    rwa [ite_eq_right ne,zero_add] at h

theorem crate (hu : (u : Filter ℕ) ≤ atTop) (hs : 0 ≤ s) (rs : Ruler s)
    (lt : s < P.η) (hx : x ∈ F.subfield)
    (cost : ∀ v : PinPoint, ∃ b : ℝ, 0 ≤ b ∧ v.abv x ≤ Real.exp b ∧
      p v + P.η*(2*b+2*Pin.H v) ≤ q v) :
    deck u F p a ⊓ P.wood u x s ≤ times (↑(P.chip x s)) (deck u F q (P.smaller s)) := by
  classical
  rintro z ⟨hd,hx'⟩
  rw [← film_ok z] at hx'
  let f (n : ℕ) := if h : P.chip x s n ∣ film z n then h.choose else 0
  have eq : z = ↑(fun n => P.chip x s n * f n) := by
    nth_rw 1 [← film_ok z]
    refine Germ.coe_eq.mpr ((mem_wood.mp hx').mono fun n h => ?_)
    change film z n = P.chip x s n * f n
    rw [show f n = _ from dite_eq_left h]
    exact h.choose_spec
  rw [eq] at hd
  obtain ⟨ho,hb,hr⟩ := mem_deck.mp hd
  refine mem_times.mpr ⟨↑f, mem_deck.mpr ⟨mem_over.mpr ?_,(mem_bound hu).mpr ?_,mem_rect.mpr ?_⟩,
    eq.symm⟩
  · filter_upwards [mem_over.mp ho,mem_rect.mp hr,P.eventually_late.filter_mono hu]
      with n ho hr hn
    change (desk F).MBound (factor _ _ _ _ * _) 0 at ho
    exact ho.unfactor P.i P.many (hn.deg hr) hx le_rfl
  · intro ε he
    filter_upwards [(mem_bound hu).mp hb ε he,mem_rect.mp hr,P.eventually_late.filter_mono hu]
      with n hb hr hn
    refine bound_iff.mpr fun v => ?_
    obtain ⟨b,hb',hxv,le⟩ := cost v
    refine (Cost.MBound.unfactor _ (bound_iff.mp hb v) P.many (hn.deg hr) hxv hb').mono ?_
    rw [ink_w,hn.eq]
    linarith only [mul_le_mul_of_nonneg_left le (fac_pos n).le]
  · filter_upwards [mem_rect.mp hr,(rs.ticks hs).filter_mono hu]
      with n hr he using smaller_rect lt he hr

end Plank

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
