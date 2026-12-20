module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Sizing
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Greedy

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.AEP
open Equiv
open scoped Classical
open Leaf

open Real

variable {S I A : Type} [Finite S] [Nonempty S] {B : ℕ} {q : ℝ}

lemma prob_pos (X : S → A) (s) : 0 < (law X).mass (X s) := by
  refine lt_of_lt_of_le ?_ ((unif S).mass_map_ge X s)
  rw [mass_unif]
  exact inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)

lemma H_max (X : S → A) : H X ≤ log (Nat.card S) :=
  (show Factors X id from fun _ _ => congrArg X).H_le.trans (H_le_log_card _)

lemma log_rep [Finite A] (X : S → A) (x : Fin B → S) :
    log ((law (rep B X)).mass (rep B X x)) =
      ∑ i, log ((law X).mass (X (x i))) := by
  have eq : law (rep B X) = Prob.pi (fun _ => law X) := by
    rw [law,← Prob.pi_unif]
    exact Prob.map_pi _ (fun _ => X)
  rw [eq,Prob.mass_pi]
  exact log_prod (fun i _ => (prob_pos X (x i)).ne')

namespace Ready
variable (r : Ready S I B q)
include r

/-- One-sided tail used with centered log probabilities. -/
lemma tail (f : S → ℝ) (mean : (unif S).avg f = 0) (b : ∀ s, |f s| ≤ q) :
    (unif (Fin B → S)).event (fun x => slack B q ≤ ∑ i, f (x i)) ≤ eps q := by
  let d := (q^2)⁻¹
  let t := (q^5)⁻¹
  let g s := t * (f s - d)
  have qp := r.pos
  have small s : |g s| ≤ 2/(q^4) := by
    unfold g t d
    rw [abs_le]
    constructor <;> field_simp <;> cash only [r.big,b s]
  have e s : exp (g s) ≤ 1 + t*f s - (t*d/2) := by
    have u : |g s| ≤ 1 := (small s).trans (by
      field_simp
      exact le_trans (by linarith [r.big]) (le_self_pow₀ (show 1 ≤ q by linarith [r.big]) (by decide)))
    have c : (g s)^2 ≤ (2/q^4)^2 := sq_le_sq.mpr ((small s).trans (le_abs_self _))
    have v : (2/q^4)^2 ≤ t*d/2 := by unfold t d; field_simp; cash only [r.big]
    have a := (abs_le.mp (abs_exp_sub_one_sub_id_le u)).2.trans (c.trans v)
    unfold g at a ⊢
    linarith
  have m : (unif S).avg (fun s => exp (g s)) ≤ exp (-(t*d/2)) := by
    refine ((unif S).avg_mono e).trans ?_
    rw [Prob.avg_sub,Prob.avg_add,Prob.avg_const,← Prob.mul_avg,mean,Prob.avg_const]
    linarith [add_one_le_exp (-(t*d/2))]

  calc
    _ ≤ (unif (Fin B → S)).avg (fun x => ∏ i, exp (g (x i))) := by
      unfold Prob.event
      apply Prob.avg_mono; intro x
      rw [← exp_sum]
      split
      · rename_i h
        apply one_le_exp
        unfold g
        rw [← Finset.mul_sum, Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul]
        refine mul_nonneg (by have := r.pos; unfold t; positivity) (sub_nonneg.mpr ?_)
        simpa only [slack,d,div_eq_mul_inv] using h
      · exact (exp_pos _).le
    _ ≤ exp (B * -(t*d/2)) := by
      rw [← Prob.pi_unif,Prob.avg_pi _ (fun _ s => exp (g s)),
        Finset.prod_const,Finset.card_univ,Fintype.card_fin,exp_nat_mul]
      exact pow_le_pow_left₀ ((unif S).le_avg fun _ => (exp_pos _).le) m _
    _ ≤ _ := by
      rw [eps,exp_le_exp]
      unfold t d
      have f9 : 2*q^9 ≤ (B:ℝ) := by
        calc
          _ ≤ q*q^9 := by gcongr; linarith [r.big]
          _ = q^10 := by ring
          _ ≤ _ := (pow_le_pow_right₀ (by linarith [r.big]) (by decide)).trans r.many
      field_simp; linarith

/-- Bad event small if self-information deviates on it, on a given side. -/
lemma atypical [Finite A] (X : S → A) (bad : (Fin B → A) → Prop)
    (z : ℝ) (hz : |z| ≤ 1)
    (h : ∀ a, 0 < (law (rep B X)).mass a → bad a →
      slack B q ≤ z * (-log ((law (rep B X)).mass a) - B * H X)) :
    (law (rep B X)).event bad ≤ eps q := by
  let f s := z * (-log ((law X).mass (X s)) - H X)
  have m : (unif S).avg f = 0 := by
    unfold f
    rw [← Prob.mul_avg,Prob.avg_sub,Prob.avg_const]
    change z * (H X - H X) = 0
    ring
  have b s : |f s| ≤ q := by
    have low := (unif S).mass_map_ge X s
    rw [mass_unif] at low
    have l := log_le_log (inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)) low
    rw [log_inv] at l
    change _ ≤ log ((law X).mass (X s)) at l
    have u := log_nonpos (prob_pos X s).le ((law X).mass_le_one _)
    unfold f
    rw [abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_right hz (abs_nonneg _))
    rw [one_mul,abs_le]
    constructor <;> linarith [r.range,H_max X,H_nonneg X]
  rw [law,Prob.event_map]
  refine le_trans ((unif _).event_mono ?_) (r.tail f m b)
  intro x bad'
  unfold f
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← log_rep X x]
  exact h _ (prob_pos _ _) bad'

variable {L : Type} [Finite L] [Nonempty L]

/-- Above entropy rate: can sample with small TV error. -/
lemma sample_rep [Finite A] (X : S → A)
    (rate : B * H X + 2*slack B q ≤ log (Nat.card L)) :
    ∃ g : L → Fin B → A, (law (rep B X)).tv (law g) ≤ 2*eps q := by
  let p := law (rep B X)
  let bad a := eps q * p.mass a * Nat.card L < 1
  obtain ⟨g,h⟩ := sampler (B := L) p bad (eps_pos q).le (fun _ e => le_of_not_gt e)
  have u : p.event bad ≤ eps q := by
    apply r.atypical X bad 1 (by simp)
    intro a pos e
    change slack B q ≤ 1 * (-log (p.mass a) - _)
    have n : 0 < (Nat.card L : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have m : 0 < eps q * p.mass a := mul_pos (eps_pos q) pos
    have l := log_neg (mul_pos m n) e
    rw [log_mul m.ne' n.ne', log_mul (eps_pos q).ne' pos.ne', eps, log_exp] at l
    linarith [r.qs]
  exact ⟨g,h.trans (by linarith)⟩

/-- Below entropy rate: extract with small TV error. -/
lemma extract_rep [Finite A] (X : S → A)
    (rate : Subsingleton L ∨ log (Nat.card L) + 2*slack B q ≤ B * H X) :
    ∃ f : Option (Fin B → A) → L,
      (law fun x => f (some (rep B X x))).tv (unif L) ≤ 2*eps q := by
  rcases rate with sm | rate
  · refine ⟨fun _ => Classical.arbitrary _,?_⟩
    have e (p : Prob L) : p = unif L := by
      apply Prob.ext; intro g
      rw [show g = fun _ => g (Classical.arbitrary L) from
        funext fun _ => congrArg g (Subsingleton.elim ..)]
      simp
    rw [e (law _), Prob.tv_self]
    linarith [eps_pos q]
  let p := law (rep B X)
  let bad a := eps q < p.mass a * Nat.card L
  obtain ⟨f,h⟩ := extract (B := L) p bad (eps_pos q).le (fun _ e => le_of_not_gt e)
  have u : p.event bad ≤ eps q := by
    apply r.atypical X bad (-1) (by simp)
    intro a pos e
    have n : 0 < (Nat.card L : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have l := log_le_log (eps_pos q) (le_of_lt e)
    rw [eps, log_exp, log_mul pos.ne' n.ne'] at l
    linarith [r.qs]
  exact ⟨fun o => o.elim (Classical.arbitrary L) f, h.trans (by linarith)⟩
