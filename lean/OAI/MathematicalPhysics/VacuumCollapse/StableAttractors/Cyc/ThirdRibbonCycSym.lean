module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCyc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes

-- internal

/-!
# Phase circle symbol estimates

Uniform bounds transport across phase averaging.
For the convolution bound (`prim`), periodicity isn't necessary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc

set_option autoImplicit false

public noncomputable section

variable {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [fi : Finite ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [cf : CompleteSpace F]
  {G : Gauge} {k : ℕ∞} {x : ℋ E} {f : ℋ (E × ℝ → F)} {r : ℋ ℝ}

include fi cf
open Real

private theorem sym_mean' {c : ℋ (ι → ℝ)} {d : ℋ (Unit → ℝ)}
    {m : Mask ι} {n : Mask (ι ⊕ Unit)}
    (hf : ∀ t : ℋ ℝ, G.Sym k f (x, t) (Sum.elim c d) r n)
    (hm : ∀ w ∈ m, w.map Sum.inl ∈ n) :
    G.Sym k (mean f) x c r m := /-impl-/ by
  let h := Gauge.sym_intervalIntegral (a := 0) (b := 2 * π) (f := fun z t => f (z, t))
    (fun t _ => (hf t).uc) (fun t _ => (hf t).curryLeft hm)
  apply ((Gauge.Sym.fixed (2 * π)⁻¹).smul h).mono
  simpa only [one_mul] using (Gauge.Dom.refl.const_mul (2 * π - 0) : G.Dom _ r)

theorem sym_mean {c : ℋ (ι → ℝ)} {d : ℋ (Unit → ℝ)} {m : Mask ι}
    (hf : ∀ t : ℋ ℝ, G.Sym k f (x, t) (Sum.elim c d) r m.left) :
    G.Sym k (mean f) x c r m := /-impl-/ by
  apply sym_mean' hf
  intro w hw
  simpa only [Mask.left, Mask.mem_via, List.filterMap_map, Function.comp_def,
    Sum.elim_inl, List.filterMap_some] using hw

variable {c : ℋ (ι ⊕ Unit → ℝ)} {m : Mask (ι ⊕ Unit)}

theorem sym_osc (hf : ∀ t : ℋ ℝ, G.Sym k f (x, t) c r m) (t : ℋ ℝ) :
    G.Sym k (osc f) (x, t) c r m := /-impl-/ by
  let c₁ : ℋ (ι → ℝ) := c ∘ Sum.inl
  let c₂ : ℋ (Unit → ℝ) := c ∘ Sum.inr
  have he : (fun [Cur] => c) = fun [Cur] => Sum.elim c₁ c₂ := by
    funext _ i; cases i <;> rfl
  rw [he] at hf ⊢
  -- n allows precisely the left words allowed by m.
  let n := m.via (some ∘ Sum.inl)
  have h : G.Sym k (mean f) x c₁ r n := by
    apply sym_mean' hf
    intro w hw
    simpa only [n, Mask.mem_via, ← List.filterMap_map, List.filterMap_some] using hw
  apply (hf t).sub (h.liftLeft.mask ?_)
  intro w hw
  simp only [Mask.left, n, Mask.mem_via, ← List.filterMap_map, List.filterMap_some]
  -- Deleting the angular letters maintains membership.
  apply m.sub _ hw
  clear hw
  induction w with
  | nil => simp
  | cons i w ih =>
    cases i
    · exact ih.cons_cons _
    · exact ih.cons _

theorem sym_prim (hf : ∀ t : ℋ ℝ, G.Sym k f (x, t) c r m) (t : ℋ ℝ) :
    G.Sym k (prim f) (x, t) c r m := /-impl-/ by
  refine (Gauge.sym_intervalIntegral (r := r) ?_ ?_).mono (.const_mul .refl _)
  · intro s _ n hn
    evt [(hf (t + s)).uc n hn] with h
    apply ContDiffAt.smul
    · fun_prop
    · exact ContDiffAt.comp (f := fun a => (a.1.1, a.1.2 + a.2)) ((x, t), s) h (by fun_prop)
  · intro s hs
    have h : G.Sym k f ((x, t) + (0, s)) c r m := by
      simpa only [Prod.mk_add_mk, add_zero] using hf (t + s)
    have hb : G.Dom (s / (2 * π) - 1/2) 1 := by
      apply Gauge.Dom.of_le
      evt [hs]
      rw [Set.uIcc_of_le (by positivity)] at hs
      rw [Real.norm_eq_abs, abs_one, abs_le]
      have hv := div_nonneg hs.1 (by positivity : (0 : ℝ) ≤ 2 * π)
      have hw : s / (2 * π) ≤ 1 := (div_le_one (by positivity)).mpr hs.2
      constructor <;> linarith only [hv, hw]
    simpa only [one_mul, Prod.add_def, add_zero] using (Gauge.Sym.const hb).smul h.translate

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc
