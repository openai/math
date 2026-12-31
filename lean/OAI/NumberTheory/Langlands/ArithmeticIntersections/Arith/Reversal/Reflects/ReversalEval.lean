module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalMatches
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalWindow

/-!
# Reversal homeomorphism on evaluations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects

open scoped Ac

variable {R : Arith} {S : Arith} {r : Reversal R S} {v : R.Place} {w : S.Place}
  (h : r.Reflects v w)

open _root_.MeasureTheory

variable {e : v.Eval} {f : w.Eval}

theorem Matches.symm {h : r.Reflects v w} (m : h.Matches e f) : h.symm.Matches f e :=
  ⟨fun Y _ => (m.len _).symm.trans (f.isState.iso (r.symm.torBounce Y).symm)⟩

theorem Matches.unique {h : r.Reflects v w} {g : w.Eval}
    (m : h.Matches e f) (n : h.Matches e g) : f = g := by
  apply Place.Eval.ext
  intro Y hy
  have := hy.isTorsion
  rw [← m.symm.len Y, ← n.symm.len Y]

theorem Matches.eval_eq {h : r.Reflects v w} (m : h.Matches e f) : h.eval e = f :=
  (h.matches_eval_of ⟨_, m⟩).unique m

/-! ## Transport of decompositions -/

include h

private def pull (_ : r.Reflects v w) (y : S.C → ℝ) (X : R.C) : ℝ :=
  open Classical in if _ : IsTorsion X then y (r.tor X) else 0

variable {y : S.C → ℝ}

private theorem pull_apply (X : R.C) [hx : IsTorsion X] :
    h.pull y X = y (r.tor X) := by rw [pull, dite_eq_left hx]

private theorem pull_state (hy : w.IsState y) : v.IsState (h.pull y) where
  nonneg X := by
    unfold pull
    split
    · exact hy.nonneg _
    · exact le_rfl
  off {X} hn := by
    unfold pull
    split
    · exact hy.off ((h.local_tor X).not.mpr hn)
    · rfl
  exact {X Y Z i p} hY hs := by
    have := hY.isTorsion
    have := (hY.of_monic hs.monic).isTorsion
    have := (hY.of_epic hs.epic).isTorsion
    rw [h.pull_apply, h.pull_apply, h.pull_apply, add_comm]
    exact hy.exact ((h.local_tor Y).mpr hY) (r.short_tmap.mpr hs)
  tensor A {X} hx := by
    have := hx.isTorsion
    rw [h.pull_apply, h.pull_apply, ← hy.iso (r.torMul A X),
      hy.tensor _ ((h.local_tor X).mpr hx), r.rank_bundle]
  window a b := by
    rw [h.pull_apply, ← hy.iso (h.windowIso (add_neg_cancel a) (add_neg_cancel b)),
      hy.window, width, width, neg_sub_neg]

private theorem pull_pull (hy : w.IsState y) : h.symm.pull (h.pull y) = y := by
  funext Y
  by_cases k : w.IsLocal Y
  · have := k.isTorsion
    rw [h.symm.pull_apply, h.pull_apply]
    exact (hy.iso (r.symm.torBounce Y)).symm
  rw [(h.symm.pull_state (h.pull_state hy)).off k, hy.off k]

private theorem pull_seg {a b : S.C → ℝ} (k : y ∈ openSegment ℝ a b) :
    h.pull y ∈ openSegment ℝ (h.pull a) (h.pull b) := by
  obtain ⟨t, u, ht, hu, e, rfl⟩ := k
  refine ⟨t, u, ht, hu, e, ?_⟩
  funext X
  simp only [Pi.add_apply, Pi.smul_apply, pull]
  split <;> simp

private theorem pull_extreme (hy : w.IsExtremeState y) :
    v.IsExtremeState (h.pull y) := by
  refine ⟨h.pull_state hy.1, ?_⟩
  intro a ha b hb hs
  have t := h.symm.pull_seg hs
  rw [h.pull_pull hy.1] at t
  have e := hy.2 (h.symm.pull_state ha) (h.symm.pull_state hb) t
  exact (h.symm.pull_pull ha).symm.trans (congrArg h.pull e)

variable [EvalSimplex]

private theorem eval_spec :
    Continuous h.eval ∧ MeasurePreserving h.eval v.law w.law ∧
      ∀ e, h.Matches e (h.eval e) := by
  have hc : Continuous (fun e : v.Eval => h.symm.pull e.len) := by
    rw [continuous_pi_iff]
    intro Y
    unfold pull
    by_cases k : IsTorsion Y
    · simp only [dite_eq_left k]
      exact Place.Eval.continuous_len ..
    · simp only [dite_eq_right k]
      exact continuous_const
  have hb : ∀ Y, w.IsLocal Y → (∫ e, h.symm.pull e.len Y ∂v.law) = w.len Y := by
    intro Y k
    have := k.isTorsion
    simp only [h.symm.pull_apply]
    rw [v.integral_len ((h.symm.local_tor Y).mpr k), h.symm.len_tor]
  obtain ⟨g, gcont, gm, ge⟩ := EvalSimplex.unique w v.law _ hc
    (fun e => h.symm.pull_extreme (EvalExtreme.isExtreme e)) hb
  have hg (e) : h.Matches e (g e) := by
    constructor
    intro X _
    rw [ge, h.symm.pull_apply]
    exact (e.isState.iso (r.torBounce X)).symm
  rw [show h.eval = g from funext fun e => (hg e).eval_eq]
  exact ⟨gcont, gm, hg⟩

theorem continuous_eval : Continuous h.eval := h.eval_spec.1

theorem measurePreserving_eval : MeasurePreserving h.eval v.law w.law := h.eval_spec.2.1

theorem matches_eval (e) : h.Matches e (h.eval e) := h.eval_spec.2.2 _

theorem matches_iff : h.Matches e f ↔ h.eval e = f :=
  ⟨Matches.eval_eq, fun q => q ▸ h.matches_eval e⟩

@[simp] theorem symm_eval_eval (e) : h.symm.eval (h.eval e) = e :=
  (h.matches_eval e).symm.eval_eq

@[simp] theorem eval_symm_eval (f) : h.eval (h.symm.eval f) = f :=
  h.symm.symm_eval_eval f

theorem eval_len (e) (X : R.C) [IsTorsion X] : (h.eval e).len (r.tor X) = e.len X :=
  (h.matches_eval e).len X

theorem len_eval (e) (Y : S.C) [IsTorsion Y] :
    (h.eval e).len Y = e.len (r.symm.tor Y) :=
  ((h.matches_eval e).symm.len Y).symm

def evalHomeo : v.Eval ≃ₜ w.Eval where
  toFun := h.eval
  invFun := h.symm.eval
  left_inv := h.symm_eval_eval
  right_inv := h.eval_symm_eval
  continuous_toFun := h.continuous_eval
  continuous_invFun := h.symm.continuous_eval

@[simp] theorem evalHomeo_apply (e) : h.evalHomeo e = h.eval e := rfl
@[simp] theorem evalHomeo_symm_apply (f) : h.evalHomeo.symm f = h.symm.eval f := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects
