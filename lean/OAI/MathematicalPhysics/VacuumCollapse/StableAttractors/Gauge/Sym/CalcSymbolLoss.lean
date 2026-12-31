module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice

-- internal

/-!
# Spending losses in symbol estimates

See also `Calc.Dominance`
(`dominance` tactic for size comparisons).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym

set_option autoImplicit false

public section
open scoped Dominance

variable {K : Scale}
variable {E I F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : ℋ (E → F)} {x : ℋ E} {r s : ℋ ℝ} {b : ℋ (I → ℝ)}
  {P : Mask I} {k : ℕ∞} {G : Gauge}

/-- Bank an estimate of size r in the form of ordinary estimates
of any strictly larger gauge size s. Costs unchanged. -/
theorem bank (hf : G.Sym k f x b r P) (hs : ¬ G.Dom s r) :
    ordinary.Sym k f x b s P := /-impl-/ by
  refine ⟨hf.uc, fun w hw hm => ?_⟩
  dominance only [hs, hf.bound w hw hm]

/-- If the size allows arbitrary powers, absorb moderate factors in the costs. -/
theorem absorb
    (hf : ∀ a : ℝ, K.g.Sym k f x b (K.val ^ a * s) P)
    {b' : ℋ (I → ℝ)}
    (hb : ∀ i, ∃ a : ℝ, K.g.Dom (b i) (K.val ^ a * b' i))
    (a : ℝ) :
    K.g.Sym k f x b' (K.val ^ a * s) P := /-impl-/ by
  refine ⟨(hf 0).uc, fun w hw hm => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ,
      K.g.Dom (w.map b).prod (K.val ^ p * (w.map b').prod) := by
    clear hw hm
    induction w with
    | nil => exact ⟨0, by simp [Dom.refl]⟩
    | cons i w ih =>
      obtain ⟨q, hq⟩ := hb i
      obtain ⟨p, hp⟩ := ih
      simp only [List.map_cons, List.prod_cons]
      exact ⟨p+q, (hq.mul hp).trans (by dominance only)⟩
  exact ((hf (a-p)).bound w hw hm).trans (by dominance only [hp])

theorem absorb_one
    (hf : ∀ a : ℝ, K.g.Sym k f x b (K.val ^ a) P)
    (hb : ∀ i, K.Modt (b i))
    (a : ℝ) :
    K.g.Sym k f x 1 (K.val ^ a) P := /-impl-/ by
  simpa using absorb (fun p => by simpa using hf p) (b := b) (s := 1)
    (fun i => by obtain ⟨q, hq⟩ := hb i; exact ⟨q, by simpa using hq.dom⟩)
    (x := x) (f := f) (k := k) (P := P) (b' := 1) a

/-- Remove uniform derivative cost `r` on a finite order by paying
for the largest power up front. -/
theorem cash_out {n : ℕ} (h : G.Sym n f x (fun _ => r) s P)
    (hr : G.Dom (1 : ℋ ℝ) r) :
    G.Sym n f x 1 (s * r ^ n) P := /-impl-/ by
  refine h.decost le_rfl fun j hj => ?_
  dominance only [hr, hj]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym
