module

public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Photo
public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Relabel
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Law
open Energy Filter Topology

variable {n : ℕ}

theorem eval_pull {v : Dims kindBlocks} (Z : Subst v (jointDims n))
    (A : Form v) (x : Test n) :
    eval (Z.pull A) x = (Z.probe x).sq.dot A := by
  rw [eval, Probe.sq, Probe.sq, Form.sq_dot, Form.sq_dot]
  exact SymMat.ev_pull (Z.mat x.idx) (A x.idx) _ _

namespace Photo
variable {v : Dims kindBlocks} {O : Orchard v} (p : Photo O n)

def gray (e : p.chain.ι) : Palette n :=
  p.Z.pull (O.slope p.stage (p.chain.lo e) (p.chain.hi e))

def spread (e : p.chain.ι) (x : Test n) : ℝ :=
  O.spread p.stage (p.chain.lo e) (p.chain.hi e) (p.Z.probe x)

private def slice (e : p.chain.ι) (S : Finset O.Lane) : O.Term :=
  p.chain.lo e ⊔ p.chain.hi e ⊓ O.piece S

private theorem slice_empty (e) : p.slice e ∅ = p.chain.lo e := by
  rw [slice, Finset.coe_empty, p.basic.piece_empty, inf_bot_eq, sup_bot_eq]

private theorem slice_univ (e) : p.slice e Finset.univ = p.chain.hi e := by
  rw [slice, Finset.coe_univ, p.basic.piece_univ, inf_top_eq, sup_eq_right.mpr (p.ok e).le]

private theorem sum_slice (m : O.Term → ℝ) (bot : m ⊥ = 0)
    (val : ∀ a b, O.Fresh p.stage a → O.Fresh p.stage b →
      m (a ⊓ b) + m (a ⊔ b) = m a + m b) (S : Finset O.Lane) :
    ∑ e, (m (p.slice e S) - m (p.chain.lo e)) = m (O.piece S) := by
  calc
    _ = ∑ e, (m (p.chain.hi e ⊓ O.piece S) - m (p.chain.lo e ⊓ O.piece S)) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      have h := val _ _ (p.ok e).lower (p.basic.fresh_inf (p.ok e).upper
        (p.basic.fresh_piece p.stage (S : Set O.Lane)))
      rw [← inf_assoc, inf_eq_left.mpr (p.ok e).le] at h
      unfold slice
      linarith only [h]
    _ = _ := by
      simpa only [top_inf_eq, bot_inf_eq, bot, sub_zero] using
        p.chain.telesc (fun a => m (a ⊓ O.piece S))

private def alloc : Deck.Allocation p.lane p.step where
  w S e := O.r p.stage (p.slice e S) - O.r p.stage (p.chain.lo e)
  mono := by
    intro S T h e
    exact sub_le_sub (p.basic.r_mono p.stage (sup_le_sup le_rfl
      (inf_le_inf le_rfl (p.basic.piece_mono (Finset.coe_subset.mpr h))))) le_rfl
  empty e := by rw [slice_empty, sub_self]
  univ e := by rw [slice_univ]
  sum S := (p.sum_slice (O.r p.stage) (p.basic.r_bot _) (fun a b _ _ => p.basic.r_val ..) S).trans
    (p.basic.r_piece_sum p.basic.toSetup ..)

private theorem alloc_bound (c : O.Calls) (x : Test n) :
    p.alloc.Bound (fun s => eval (p.color s) x) (fun e => eval (p.gray e) x)
      (∑ e, p.spread e x) := by
  let m (a) := (p.Z.probe x).sq.dot (O.d p.stage a)
  have sum (S : Finset O.Lane) :
      ∑ s ∈ S, p.lane.w s * eval (p.color s) x =
        ∑ e, (m (p.slice e S) - m (p.chain.lo e)) := by
    rw [p.sum_slice m (by simp [m, p.basic.d_bot]) ?_ S]
    · simp only [m, color, eval_pull, p.basic.d_piece_sum, map_sum, map_smul, smul_eq_mul]
    intro a b ha hb
    dsimp only [m]
    rw [← map_add, p.basic.d_val ha hb, map_add]

  constructor
  · refine (sum Finset.univ).trans ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [m, slice_univ, gray, eval_pull]
    rw [Orchard.slope, map_smul, smul_eq_mul, mul_inv_cancel_left₀ (p.pos e).ne', map_sub]
  intro S
  rw [sum S, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  simp only [m, gray, eval_pull, spread, Orchard.spread]
  have fresh := p.basic.fresh_sup (p.ok e).lower (p.basic.fresh_inf (p.ok e).upper
    (p.basic.fresh_piece p.stage (S : Set O.Lane)))
  apply le_trans _ (c.pay_le (U := p.slice e S) (p.ok e) le_rfl fresh le_sup_left
    (sup_le (p.ok e).le inf_le_left))
  rw [Orchard.pay, map_sub, neg_mul, mul_comm (p.alloc.w S e), ← sub_eq_add_neg]
  exact le_rfl

private theorem error (c : O.Calls) (x : Test n) (t : ℝ) (z : p.chain.ι → ℝ) :
    ∑ e, |p.call e x t - p.step.w e * max (t + z e) 0| ≤
      (∑ e, p.spread e x) + p.step.avg (fun e => |z e - eval (p.gray e) x|) := by
  rw [Deck.avg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  let a := eval (p.gray e) x
  apply (abs_sub_le _ (p.step.w e * max (t + a) 0) _).trans
  apply add_le_add
  · dsimp only [a, gray]
    rw [eval_pull]
    exact c.call_error p.basic (p.ok e) (p.pos e)
  rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_nonneg (p.step.nonneg e)]
  apply mul_le_mul_of_nonneg_left _ (p.step.nonneg e)
  exact (abs_max_sub_max_le_abs _ _ _).trans_eq (by rw [add_sub_add_left_eq_sub])

end Photo

namespace Album

variable {v : ℕ → Dims kindBlocks} {O : ∀ i, Orchard (v i)}
  (P : Album O n)

def gray : Labels n P.E := fun i => (P i).gray

/-- Criterion for the numerical conclusions, using mixed moments and spread. -/
structure Ready (l : Filter ℕ) (β : ℝ) (M : ℕ → ℝ) : Prop where
  bounded : Bounded l M P.G
  covary : Covary l β P.G P.gray
  spread (x : Test n) : Tendsto (fun i => ∑ e, (P i).spread e x) l (𝓝 0)

theorem Ready.finish {P : Album O n} {l : Filter ℕ} {β : ℝ} {M : ℕ → ℝ}
    (h : P.Ready l β M) (c : ∀ i, (O i).Calls) :
    ∃ H, P.Success l β (inflate M) H := by
  have alloc : Allocated l P.G P.gray :=
    ⟨fun i => (P i).alloc, fun x => ⟨_, h.spread x, fun i => (P i).alloc_bound (c i) x⟩⟩
  obtain ⟨H, m, t⟩ := relabel (fun i => (P i).pos) h.bounded h.covary alloc
  refine ⟨H, m, fun x u => ?_⟩
  have lim := (h.spread x).add (t x).avg_abs_zero
  rw [add_zero] at lim
  exact squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (fun i => (P i).error (c i) x u (fun e => eval (H i e) x)) lim

end Album
end OAI.NumberTheory.BSD.RADCOM.C05.Law
