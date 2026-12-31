module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Register.Seat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Register.Mark
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Bins

/-!
# From tickets to all transfers by fine row palettes

Color all rows
simultaneously for each arch and measured budget to approximate
their scores. On measured payments and arch ticket expenses use
the appropriate side of these approximations. On the support seat
use instead *exact* balance (for every marked label, even if not
corresponding to an actual nonzero); for comparing original read via
erasure we need approximations only on nonzeros.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Register

open Filter Topology

open OC Literal _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac
open Tensor (Format)
open Meters (favg)

variable {s : Scale} {f : Oscillator.Frame s}
variable {N I L S : Type} {F : Format S I} {r : Account}
variable {p₀ : Nat.Primes} {K : GField}
variable {A B : Bundle s}
variable {x : L → I → Block K A B} {w : (K →+* ℂ) → Bill A B F}
variable {P : Placement A B F} {Q : Nat.Primes → Placement A B F}
open Classical

theorem localSum_sum {ι : Type} (t : Finset ι) (v : ι → I → ℝ) (h : ∀ j, F.LocalSum (v j)) :
    F.LocalSum (fun i => ∑ j ∈ t, v j i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (show F.LocalSum _ from .const 0)
  | insert j t hj ih => simpa [hj] using (h j).add ih

theorem localSum_avg {ι : Type} [Finite ι] (v : ι → I → ℝ) (h : ∀ j, F.LocalSum (v j)) :
    F.LocalSum (fun i => favg fun j => v j i) := by
  simpa only [favg, div_eq_inv_mul] using (Tags.sum_local F v h).mul (Nat.card ι : ℝ)⁻¹

abbrev bill (r : Account) (K : GField) (w : (K →+* ℂ) → Bill A B F)
    (Q : Nat.Primes → Placement A B F) : (r.E ⊕ (K →+* ℂ)) → Bill A B F :=
  Sum.elim (fun p => (Q p).toBill) w

set_option backward.isDefEq.respectTransparency.types false in
structure Palette (r : Account) (K : GField) (w : (K →+* ℂ) → Bill A B F)
    (Q : Nat.Primes → Placement A B F) (δ : ℝ) where
  j : Bins (X := A.joint) (fun i => (A.rescore (bill r K w Q i).inp).jointScores) δ
  t : Bins (X := B.joint) (fun i => (B.rescore (bill r K w Q i).outp).jointScores) δ

namespace Palette

variable {δ : ℝ} (m : Palette r K w Q δ)

lemma exists_palette (w : (K →+* ℂ) → Bill A B F) (h : 0 < δ) :
    Nonempty (Palette r K w Q δ) :=
  ⟨⟨(exists_bins _ h).some, (exists_bins _ h).some⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
abbrev mark : Mark A B where
  J := m.j.Color
  T := m.t.Color
  j := m.j.color
  t := m.t.color

def u (p : Nat.Primes) := if h : p ∈ r.E then m.j.lo (.inl ⟨p,h⟩) else 0
def v (p : Nat.Primes) := if h : p ∈ r.E then m.t.lo (.inl ⟨p,h⟩) else 0

abbrev meas (p) := m.mark.paid (Q p) (m.u p) (m.v p)
def arch (σ) := m.mark.fee
  (fun j => m.j.lo (.inr σ) j + δ)
  (fun t => m.t.lo (.inr σ) t + δ) (w σ)

lemma arch_ok (σ) : (m.mark.fmt F).LocalSum (m.arch σ) := m.mark.ok ..

def score (i) :=
  r.rate⁻¹ * ((∑ p ∈ r.E, (m.meas p).score i) + -favg (fun σ => m.arch σ i))

lemma score_ok : (m.mark.fmt F).LocalSum m.score :=
  ((localSum_sum _ _ (fun p => (m.meas p).ok)).add
    (localSum_avg _ (m.arch_ok)).neg).mul _

abbrev supSeat (P) := m.mark.seat P m.score m.score_ok

lemma input (p) (hp : p ∈ r.E) : ∀ᶠ k in s.U, ∀ a, let y := m.u p (m.j.color k a)
    (Q p).inputScore k a ∈ Set.Icc y (y + δ) := by
  simp only [u, dite_eq_left hp]
  exact m.j.good (.inl ⟨p,hp⟩)

lemma output (p) (hp : p ∈ r.E) : ∀ᶠ k in s.U, ∀ b, let y := m.v p (m.t.color k b)
    (Q p).outputScore k b ∈ Set.Icc y (y + δ) := by
  simp only [v, dite_eq_left hp]
  exact m.t.good (.inl ⟨p,hp⟩)

abbrev code (k) (b : B.Row k) (a : A.Row k) (i : I) : m.mark.Index I :=
  ((m.j.color k a, i), m.t.color k b)

lemma measured (p) (hp : p ∈ r.E) :
    ∀ᶠ k in s.U, ∀ i b a,
      (Q p).total i k b a ≤ (m.meas p).score (m.code k b a i) + 2*δ := by
  filter_upwards [m.input p hp, m.output p hp] with k g h i b a
  change (Q p).inputScore k a + (Q p).outputScore k b + (Q p).score i ≤
    m.u p (m.j.color k a) + (Q p).score i + m.v p (m.t.color k b) + 2 * δ
  linarith only [(g a).2, (h b).2]

lemma infinite_place (σ) :
    ∀ᶠ k in s.U, ∀ i b a, let y := (w σ).total i k b a
      m.arch σ (m.code k b a i) ∈ Set.Icc y (y + 2*δ) := by
  filter_upwards [m.j.good (.inr σ), m.t.good (.inr σ)] with k g h i b a
  let u := m.j.lo (.inr σ) (m.j.color k a)
  let v := m.t.lo (.inr σ) (m.t.color k b)
  have t : (w σ).inputScore k a ∈ Set.Icc u (u+δ) := g a
  have t' : (w σ).outputScore k b ∈ Set.Icc v (v+δ) := h b
  dsimp only [Bill.total]
  change u+δ+(w σ).score i+(v+δ) ∈ Set.Icc _ _
  constructor <;> linarith only [t.1,t.2,t'.1,t'.2]

lemma fee (i) : r.rate * m.score i + favg (fun σ => m.arch σ i) =
    ∑ p ∈ r.E, (m.meas p).score i := by
  rw [score, mul_inv_cancel_left₀ r.rate_pos.ne', add_assoc, neg_add_cancel, add_zero]

variable (e : Balance r K x w P Q)
include e

lemma lower (ε : ℝ) (h : (r.E.card + 1 : ℝ) * (2*δ) ≤ r.rate * ε) :
    ∀ᶠ k in s.U, ∀ l i b a, x l i k b a ≠ 0 →
      P.total i k b a ≤ m.score (m.code k b a i) + ε := by
  filter_upwards [e.total,
    (eventually_all.mpr (fun p : r.E => m.measured p p.2)),
    (eventually_all.mpr m.infinite_place)] with k e g t l i b a hn
  have arch := Meters.favg_mono (fun σ => (t σ i b a).2)
  have ms : (∑ p ∈ r.E, (Q p).total i k b a) ≤
      ∑ p ∈ r.E, ((m.meas p).score (m.code k b a i) + 2*δ) :=
    Finset.sum_le_sum (s := r.E) (fun p hp => g ⟨p,hp⟩ i b a)
  rw [Meters.favg_add, Meters.favg_const] at arch
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at ms
  apply le_of_mul_le_mul_left _ r.rate_pos
  linarith only [arch, ms, m.fee (m.code k b a i), e l i b a hn, h]

lemma ticket (c : Credits f r.E p₀ K x w) :
    Ticket f r p₀ K (m.mark.fill x) m.arch (m.supSeat P) m.meas where
  grade := c.grade
  integral p hp σ l i k b a := by
    rw [Mark.fill]
    split
    · exact c.integral p hp σ ..
    · simp
  growth p σ := by
    obtain ⟨C,h⟩ := c.growth p σ
    refine ⟨C, h.mono fun k h l i b a => ?_⟩
    rw [Mark.fill]
    split
    · exact h ..
    · rw [map_zero, norm_zero]
      exact (Real.exp_pos _).le
  arch σ := by
    filter_upwards [c.arch σ, m.infinite_place σ] with k g h l i b a
    rw [Mark.fill]
    split
    · rename_i he
      have t := (h i.1.2 b a).1
      have eq : m.code k b a i.1.2 = i := Prod.ext (Prod.ext he.1.symm rfl) he.2.symm
      rw [eq] at t
      exact (g ..).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right t (Nat.cast_nonneg _)))
    · rw [map_zero, norm_zero]
      exact (Real.exp_pos _).le
  ok := m.arch_ok
  forward := e.forward
  measured := e.measured
  layout := m.mark.layout e _ _ _ _
  fee i := (m.fee i).le

end Palette

set_option backward.isDefEq.respectTransparency.types false in
public theorem all_transfer {X : Framed f N} {R : Regulator X.samples} [R.Law]
    (t : TicketTransfer X R) : Transfer X R where
  draw {I L S} _ _ {A B F} {r p₀} i a {K x w P Q} c e := by
    apply Probe.le_of_le_shift
    intro ε hε
    let n : ℝ := r.E.card + 1
    have hn : 0 < n := add_pos r.card_pos zero_lt_one
    let δ := r.rate * ε / n / 2
    have hd : 0 < δ := div_pos (div_pos (mul_pos r.rate_pos hε) hn) (by norm_num)
    have hd' : n * (2 * δ) ≤ r.rate * ε := by
      rw [show 2 * δ = r.rate * ε / n from mul_div_cancel₀ _ (by norm_num),
        mul_div_cancel₀ _ hn.ne']
    obtain ⟨m⟩ : Nonempty (Palette r K w Q δ) := Palette.exists_palette _ hd
    refine (m.mark.seat_lower c X a e.forward m.score m.score_ok ε (m.lower e ε hd') p₀ i).trans ?_
    refine Probe.shift_mono ((t.draw i a (m.ticket e c)).trans (R.draw_mono r ?_ p₀ i)) le_rfl
    exact fun p hp j => (m.mark.paid_upper c X a (e.measured p hp) _ _
      ((m.input p hp).mono fun _ h a => (h a).1)
      ((m.output p hp).mono fun _ h b => (h b).1) p j).2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Register
