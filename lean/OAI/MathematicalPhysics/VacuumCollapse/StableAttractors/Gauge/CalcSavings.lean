module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHTape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes

-- internal

/-!
# Taylor gains along segments

Each spare derivative buys a power of distance. We state it in terms
of an invariant estimate `Savings`, so one can chain several short
segments. No division by the distance scale. A typical application
starts with vanishing jets (e.g. of a Taylor remainder).

Compare `Sym.move` in `Calc.Interpolate`, for moving with the
cost already set including the inverse distance, and `sym_taylor`
in `Calc.TaylorSym` for Taylor with external parameters.

Also a companion bound to use on the polynomial part: `Dom.sym_eval`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section

open scoped EO

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One gain r for each derivative we forgo. -/
@[expose] def Savings (G : Gauge) (k : ℕ∞) (f : ℋ (E → F)) (x : ℋ E)
    (s r : ℋ ℝ) (c : ℋ (ι → ℝ) := 1) : Prop :=
  ∀ (j : ℕ) (l : ℕ∞), l+j ≤ k → G.Sym l f x c (s * r^j)

variable {G : Gauge} {k : ℕ∞} {f : ℋ (E → F)} {x y : ℋ E}
  {s r : ℋ ℝ} {c : ℋ (ι → ℝ)}

theorem Savings.zero (uc : UCAt k f x)
    (hz : ∀ w : List ι, w.length ≤ k → Ev (pds w f x = 0)) :
    G.Savings k f x s r c := /-impl-/
  fun _ _ hj => ⟨uc.lower (by enat_omega), fun w hw _ =>
    Dom.zero.congr ((hz w (by enat_omega)).mono Eq.symm)⟩

theorem Savings.tape_zero {n : ℕ} (h : Ev (CAt n f x ∧ tape n f x = 0)) :
    G.Savings n f x s r c := /-impl-/
  .zero (.of_ev (h.mono And.left)) fun w hw =>
    h.mono fun a => congrFun a.2 ⟨w, by exact_mod_cast hw⟩

variable [Fintype ι]

/-- Move estimates a distance of order d, where one derivative costs c
and the resulting displacement cost is at most r. Flexible sequence
of gains for the spare derivatives. -/
theorem move_steps {d : ℋ ℝ} {b : ℕ → ℋ ℝ}
    (h : ∀ (j : ℕ) (l : ℕ∞), l+j ≤ k → G.Sym l f x c (b j))
    (hd : G.Dom (y-x) d)
    (hr : ∀ i, G.Dom (c i * d) r) (hb : ∀ j, G.Dom (b j * r) (b (j+1)))
    (hf : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) → G.Sym k f z c (b 0)) :
    ∀ (j : ℕ) (l : ℕ∞), l+j ≤ k → G.Sym l f y c (b j) := /-impl-/ by
  intro j
  induction j generalizing y with
  | zero => exact fun _ hl => (hf y (Ev.all (right_mem_segment ..))).lower (by enat_omega)
  | succ j ih =>
    intro l hl
    refine ⟨(hf y (Ev.all (right_mem_segment ..))).uc.lower (by enat_omega),
      fun w hw _ => ?_⟩
    have step (z : ℋ E) (hz : Ev (z ∈ segment ℝ x y)) :
        G.Drift 1 (pds w f) z c (b j * (w.map c).prod) := by
      have m : G.Sym (1 + w.length) f z c (b j) := by
        refine ih (hd.mono_left (hz.mono norm_sub_le_of_mem_segment))
          (fun t ht => hf t ?_) _ (by enat_omega)
        evt [hz, ht]
        exact (convex_segment (𝕜 := ℝ) x y).segment_subset (left_mem_segment ℝ x y) hz ht
      exact (m.pds w le_rfl).drift
    have inc := drift_segment step fun i =>
      ((hd.clm (Axes.coord i)).mul_left _).trans (hr i)
    have inc := inc.congr_right (Ev.all (mul_right_comm _ _ r))
    simpa using (inc.trans ((hb j).mul_right _)).add ((h _ l hl).bound w hw)

/-- Gains at y, given gains at x and the full symbol estimate along
the segment. -/
theorem Savings.move_cost {d : ℋ ℝ} (h : G.Savings k f x s r c)
    (hd : G.Dom (y-x) d) (hr : ∀ i, G.Dom (c i * d) r)
    (hf : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) → G.Sym k f z c s) :
    G.Savings k f y s r c := /-impl-/
  move_steps h hd hr (fun j => by simp only [pow_succ, ← mul_assoc]; exact Dom.refl)
    (fun z e => by simpa using hf z e)

theorem Savings.move (h : G.Savings k f x s r)
    (hd : G.Dom (y-x) r)
    (hf : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) → G.Sym k f z 1 s) :
    G.Savings k f y s r := /-impl-/
  h.move_cost hd (fun _ => by simp only [Pi.one_apply, one_mul]; exact Dom.refl) hf

variable [DecidableEq ι] {u : ℋ (ι → ℝ)} {N : ℕ}

-- begin internal

private lemma eval_htape {T : ℋ (HTape ι F N)}
    (h : ∀ i, G.Dom (T i) s) (hx : G.Dom u 1) :
    G.Sym k T.eval u 1 s := by
  have b (i : ι) : G.Sym k (fun y => y i) u 1 1 :=
    (Drift.id.sym hx).clm (ContinuousLinearMap.proj i)
  unfold HTape.eval
  apply Sym.clm _ ((N.factorial : ℝ)⁻¹ • ContinuousLinearMap.id ℝ F)
  apply Sym.sum Finset.univ
    (f := fun (a : Fin N → ι) (y : ι → ℝ) => (∏ j, y (a j)) • T a)
  intro a _
  have ha : G.Sym k (fun y => ∏ j, y (a j)) u 1 1 := by
    simpa using Sym.prod Finset.univ (f := fun (j : Fin N) (y : ι → ℝ) => y (a j))
      (s := fun _ => 1) (fun j _ => b (a j))
  simpa only [one_mul] using ha.smul (Sym.const (h a))

-- end internal

/-- Evaluating the Taylor polynomial where the input is bounded. -/
theorem Dom.sym_eval {T : ℋ (Tape ι F N)} (h : G.Dom T s) (hx : G.Dom u 1) :
    G.Sym k T.eval u 1 s := /-impl-/
  Sym.sum Finset.univ
    (f := fun i : Fin (N+1) => (T.part (Nat.le_of_lt_succ i.isLt)).eval)
    (fun _ _ => eval_htape (fun _ => h.clm (ContinuousLinearMap.proj _)) hx)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
