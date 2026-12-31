module

public import OAI.NumberTheory.Langlands.EN.EvalGood
public import OAI.NumberTheory.Langlands.EN.Batch
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Batch of evaluation states

Regularity and evaluation compatibility together form a batch.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.EN.EvalGood

open MeasureTheory

variable {K : LabelKit} {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
  {G : Geo K} {μ : Measure Ω} {fiber : Ω → Geo K}
  {reg : ∀ {A}, State G A → Prop}
  {eval : ∀ ω {A}, State G A → State (fiber ω) A}

abbrev family (G : Geo K) (fiber : Ω → Geo K) : Option Ω → Geo K
  | none => G
  | some ω => fiber ω

variable (e : EvalGood G μ fiber (@reg) (@eval)) {A : Lab K} [CompactSpace Ω]
include e

lemma exists_eval_bound {x : State G A} (hx : reg x) :
    ∃ M, ∀ ω, dist (eval ω x) 0 ≤ M := by
  have h := e.dist_continuous hx (e.reg_zero A)
  simp_rw [e.eval_zero] at h
  exact (isCompact_range h).bddAbove.imp fun _ b ω => b ⟨ω,rfl⟩

variable [BorelSpace Ω] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

lemma closed_tube {y : State G A} (hy : reg y) (R : ℝ) :
    IsClosed {x | reg x ∧ ∀ ω, dist (eval ω x) (eval ω y) ≤ R} := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨M,b⟩ := e.exists_eval_bound hy
  have rx : reg x := by
    refine (closure_minimal ?_ (e.closed_box A (R + M)) hx).1
    exact fun z hz => ⟨hz.1, fun ω => (dist_triangle _ _ _).trans
      (add_le_add (hz.2 ω) (b ω))⟩
  refine ⟨rx, fun ω => ?_⟩
  by_contra! h
  let f := fun v => (max 0 (dist (eval v x) (eval v y) - R)) ^ 2
  have hf : Continuous f :=
    (continuous_const.max ((e.dist_continuous rx hy).sub continuous_const)).pow _
  have hi : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hω : 0 < f ω :=
    pow_pos (lt_max_of_lt_right (sub_pos.mpr h)) _
  have hp := integral_pos_of_integrable_nonneg_nonzero hf hi (fun _ => sq_nonneg _) hω.ne'
  obtain ⟨z,⟨rz,hz⟩,hlt⟩ := Metric.mem_closure_iff.mp hx _ (Real.sqrt_pos.mpr hp)
  apply not_le_of_gt ((Real.lt_sqrt dist_nonneg).mp hlt)
  rw [← e.integral_dist_sq rx rz]
  refine integral_mono hi (((e.dist_continuous rx rz).pow
    2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun v => ?_
  exact pow_le_pow_left₀ (le_max_left ..) (max_le dist_nonneg (sub_le_iff_le_add.mpr
    ((dist_triangle _ _ _).trans (add_le_add le_rfl (hz v))))) _

def batch : Batch (family G fiber) where
  mark x := reg (x none) ∧ ∀ ω, eval ω (x none) = x (some ω)
  bound {A x} hx := by
    obtain ⟨M,h⟩ := e.exists_eval_bound hx.1
    refine ⟨max (dist (x none) 0) M, ?_⟩
    rintro (_ | ω)
    · exact le_max_left ..
    · apply le_trans _ (le_max_right ..)
      rw [← hx.2]
      exact h ω
  closed {A x} h := by
    have tube (ε : ℝ) (he : 0 < ε) :
        reg (x none) ∧ ∀ ω, dist (eval ω (x none)) (x (some ω)) ≤ ε := by
      obtain ⟨y,⟨ry,ey⟩,hy⟩ := h (ε / 4) (by positivity)
      have close : x none ∈ closure
          {z | reg z ∧ ∀ ω, dist (eval ω z) (eval ω (y none)) ≤ ε / 2} := by
        rw [Metric.mem_closure_iff]
        intro δ hd
        obtain ⟨z,⟨rz,ez⟩,hz⟩ := h (min (δ/2) (ε/4)) (by positivity)
        refine ⟨z none, ⟨rz, fun ω => ?_⟩, lt_of_le_of_lt
          ((hz none).trans (min_le_left ..)) (by linarith)⟩
        rw [ez, ey]
        exact (dist_triangle_left _ _ _).trans ((add_le_add
          ((hz (some ω)).trans (min_le_right ..)) (hy (some ω))).trans (by linarith))
      rw [(e.closed_tube ry _).closure_eq] at close
      refine ⟨close.1,fun ω => ?_⟩
      exact (dist_triangle_right _ _ _).trans ((add_le_add
        (show dist (eval ω (x none)) (y (some ω)) ≤ ε / 2 by rw [← ey]; exact close.2 ω)
        (hy (some ω))).trans (by linarith))
    refine ⟨(tube 1 one_pos).1, fun ω => dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)⟩
    exact le_of_forall_pos_le_add fun ε he => by rw [zero_add]; exact (tube ε he).2 ω
  zero A := ⟨e.reg_zero A, fun ω => e.eval_zero ω A⟩
  push g _ hx := ⟨e.reg_push g hx.1,
    fun ω => (e.eval_push ω g hx.1).trans (congrArg _ (hx.2 _))⟩
  tens hx hy := ⟨e.reg_tens hx.1 hy.1,
    fun ω => (e.eval_tens ω hx.1 hy.1).trans (congrArg₂ _ (hx.2 _) (hy.2 _))⟩
  interp t _ _ hx hy := ⟨e.reg_interp t hx.1 hy.1,
    fun ω => (e.eval_interp ω t hx.1 hy.1).trans
      (congrArg₂ (fun a b => interp a b t) (hx.2 _) (hy.2 _))⟩
  warm t _ hx := ⟨e.reg_warm t hx.1,
    fun ω => (e.eval_warm ω t hx.1).trans (congrArg (warm · t) (hx.2 _))⟩
  split hx := by
    constructor
    · exact ⟨(e.reg_split hx.1).1, fun ω => by dsimp only; rw [← hx.2, e.eval_split ω hx.1]⟩
    · exact ⟨(e.reg_split hx.1).2, fun ω => by dsimp only; rw [← hx.2, e.eval_split ω hx.1]⟩

omit e [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
def orbit (eval : ∀ ω {A}, State G A → State (fiber ω) A) (x : State G A)
    (i) : State (family G fiber i) A :=
  match i with
  | none => x
  | some ω => eval ω x

lemma mark_orbit {x : State G A} (hx : reg x) :
    e.batch.mark (orbit (@eval) x) :=
  ⟨hx, fun _ => rfl⟩

end OAI.NumberTheory.Langlands.EN.EvalGood
