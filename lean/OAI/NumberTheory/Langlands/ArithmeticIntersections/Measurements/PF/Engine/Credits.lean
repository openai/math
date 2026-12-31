module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Inputs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan.Cauchy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan.Valid.Staging
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Gauss

/-!
# Finite-place bills
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine

open Mask Filter

variable {I J W L : Type} {K : GField}
variable [Fintype I] [Fintype J]
variable {q : Nat.Primes}

variable [Fintype W]

private def Capped (t : Tape I L (QpBar q)) (C : ℝ) :=
  ∀ i z, ‖(t.gauge i).coeff z‖ ≤ Real.exp C

open Oscillator in
private lemma gauss {t : Tape I L (QpBar q)} {C} (hc : Capped t C)
    (hy : ∀ i l, ‖t.y i l‖ ≤ 1) (l : L) (z : Powers I J W) :
    ‖t.coeff l z‖ ≤ Real.exp (∑ i, C * z.ask (.inl i)) := by
  have hx w : Gauss 0 (MvPolynomial.X w : Poly q (Wire I J)) 0 := gauss_X w
  have hi i : Gauss 0 (MvPolynomial.C (t.y i l) : Poly q (Wire I J)) 0 :=
    gauss_C (by simpa [Grade] using hy i l)
  have v i : Gauss 0 (t.V J l i) 0 :=
    (((hx _).add (hi i)).add (hx _)).sub (gauss_sum fun _ _ => gauss_sum fun _ _ => hx _)
  have p (w : Wire I J) : Gauss 0 (t.power l w) 0 := by
    rcases w with ⟨i,s,_|j⟩
    · exact (hx _).add (hi i)
    · exact hx _
  let u : Request I J W → ℝ := Sum.elim (fun _ => -C) (fun _ => 0)
  have s (x) : Gauss 0 (t.signal l x) (u x) := by
    rcases x with i|⟨i,t,j,w⟩
    · have h : Gauss 0 (t.gauge i) (-C) :=
        zero_gauss_iff.mpr fun z => by simpa [Grade] using hc i z
      exact h.bind v
    · exact hx _
  have g := (gauss_prod (fun x (_ : x ∈ Finset.univ) => (s x).pow (z.ask x))).mul
    (gauss_prod (fun w (_ : w ∈ Finset.univ) => (p w).pow (z.pow w)))
  simp only [mul_zero,Finset.sum_const_zero,add_zero,Fintype.sum_sum_type,
    u,Sum.elim_inl,Sum.elim_inr,mul_neg,Finset.sum_neg_distrib] at g
  simpa [Grade,Tape.coeff,Tape.poly,mul_comm] using g.zero_grade (Finsupp.equivFunOnFinite.symm z.row)

namespace Plan.Valid
variable {p : Plan I J W L K} (hp : p.Valid) (σ : K →+* QpBar q)
include hp

variable {s : OC.Scale} (f : Oscillator.Frame s) (d : Layout I J W) (k : ℕ)

private lemma estimate {C} (hc : Capped (p.tape.map σ) C) (l i z b a) :
    ‖σ (d.matrix f (step k) p.tape l i z b a)‖ ≤
    Real.exp (∑ j, C * (f.len (step k) z * (i.2.2 (.inl j)).val : ℕ)) := by
  rw [Layout.map_matrix, Layout.matrix]
  split
  · exact gauss hc (hp.y_norm σ) _ _
  · rw [norm_zero]; exact (Real.exp_pos _).le

private lemma growth :
    ∃ M : ℝ, ∀ᶠ z in s.U, ∀ l i b a,
      ‖σ (d.matrix f (step k) p.tape l i z b a)‖ ≤ Real.exp (M * s.K z) := by
  let g := (p.tape.map σ).gauge
  obtain ⟨C,c0,hc⟩ : ∃ C : ℝ, 0 ≤ C ∧ Capped (p.tape.map σ) C := by
    obtain ⟨B,hB⟩ := (Finite.bddAbove_range (fun x : Σ i, (g i).support =>
      ‖(g x.1).coeff x.2‖))
    refine ⟨B⁺, by positivity, fun i z => ?_⟩
    by_cases h : (g i).coeff z = 0
    · rw [h,norm_zero]; exact (Real.exp_pos _).le
    refine le_trans (hB (Set.mem_range_self
      (⟨i,z,MvPolynomial.mem_support_iff.mpr h⟩ : Σ i, (g i).support))) ?_
    exact (le_posPart B).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  refine ⟨∑ j, C * (step k) * d.cap (.inl j), ?_⟩
  filter_upwards [f.cast_len (step k)] with z hz
  intro l i b a
  refine (hp.estimate σ f d k hc l i z b a).trans (Real.exp_le_exp.mpr ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Nat.cast_mul, hz]
  have dd := Nat.le_of_lt_succ (i.2.2 (.inl j)).isLt
  calc
    _ ≤ C * ((step k : ℝ) * s.K z * d.cap (.inl j)) := by
      have := f.k_le z
      gcongr
    _ = _ := by ring

private lemma integralMatrix (hq : q ∈ p.o.good) (l i z b a) :
    ‖σ (d.matrix f (step k) p.tape l i z b a)‖ ≤ 1 := by
  have hc : Capped (p.tape.map σ) 0 := by
    intro i z
    rw [Tape.map_gauge,MvPolynomial.coeff_map,Real.exp_zero]
    exact hq σ i z
  simpa using hp.estimate σ f d k hc l i z b a

end Plan.Valid

theorem creditsLemma : CreditsLemma where
  credits hp q hq s f B k n d := {
    grade := rfl
    integral q' h σ := hp.integralMatrix σ f d k (by
      rcases h with h|rfl
      · exact hp.good (.inl h)
      · exact hq)
    growth _ σ := hp.growth σ f d k
    arch σ := hp.arch (σ := σ) f B k n d
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine
