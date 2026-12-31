module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym

-- end internal

/-!
# Symbol estimate for a varying-endpoint integral
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

open Set
open scoped Accelerate FastAdditive -- internal

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Finite ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {G : Gauge} {k : ℕ∞} {x : ℋ E} {c d w : ℋ ℝ}

/-- Varying-endpoints integral. The interval length and endpoint drift
sizes are bounded by `l`; also the endpoint drift size times the last-axis
cost must be bounded to pay for evaluating the integrand.

Specify `(C := Sum.elim ... ...)` or `(C := fun _ => ...)`. -/
public theorem sym_integral_var {f : ℋ (E × ℝ → F)} {a b : ℋ (E → ℝ)}
    {C : ℋ (ι ⊕ Unit → ℝ)} {l : ℋ ℝ}
    (ha : G.Drift k a x (fun i => C (.inl i)) d)
    (hb : G.Drift k b x (fun i => C (.inl i)) d)
    (hd : G.Dom d l) (hcd : G.Dom (C (.inr ()) * d) 1) (hw : G.Dom (b x - a x) l)
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ uIcc (a x) (b x)) → G.Sym k f (x, r) C w) :
    G.Sym k (fun y => ∫ r in a y..b y, f (y, r)) x (fun i => C (.inl i)) (l * w) := /-impl-/ by
  let : Fintype ι := Fintype.ofFinite _
  let r : ℋ (E → ℝ → ℝ) := fun y t => (b y - a y)*t + a y
  let g : ℋ (E → ℝ → F) := fun y t => f (y, r y t)
  have eq [Cur] (y) :
      (∫ u in a y..b y, f (y, u)) = (b y - a y) • ∫ t in (0:ℝ)..1, g y t := by
    unfold g r
    rw [intervalIntegral.smul_integral_comp_mul_add (fun u => f (y, u)),
      mul_zero, zero_add, mul_one, sub_add_cancel]
  simp only [eq]
  have dw := hb.sub ha
  have mem (t : ℋ ℝ) (ht : Ev (t ∈ uIcc 0 1)) : Ev (r x t ∈ uIcc (a x) (b x)) := by
    evt [ht]
    rw [uIcc_of_le zero_le_one] at ht
    unfold r
    rw [mul_comm, ← AffineMap.lineMap_apply_ring', ← segment_eq_uIcc]
    exact lineMap_mem_segment _ _ _ ht

  refine (((dw.mono hd).sym hw).smul (sym_intervalIntegral (r := w) ?_ ?_)).mono ?_
  · -- Regularity jointly in the point and the integration variable.
    intro t ht
    refine (hf _ (mem t ht)).uc.comp (x := (x, t)) (f := fun p => (p.1, r p.1 p.2)) ?_
    intro n hn
    evt [dw.uc n hn, ha.uc n hn] with hw ha
    exact contDiffAt_fst.prodMk
      (((hw.comp (x, t) contDiffAt_fst).mul contDiffAt_snd).add (ha.comp (x, t) contDiffAt_fst))
  · -- Estimate for each fixed t, since r has controlled drift.
    intro t ht
    refine (hf _ (mem t ht)).comp (x := x) (f := fun y => (y, r y t)) ?_
    have dt : G.Dom t 1 := Dom.of_le (ht.mono fun h => by
      rw [uIcc_of_le zero_le_one] at h
      rw [Real.norm_of_nonneg h.1, abs_one]; exact h.2)
    have dr : G.Drift k (fun y => r y t) x (fun i => C (.inl i)) d := by
      refine Drift.add ?_ ha
      simpa only [one_mul] using! dw.map (dt.clm (ContinuousLinearMap.mul ℝ ℝ).flip)
    have e [Cur] : Sum.elim (fun i => C (.inl i)) (fun _ => C (.inr ())) = C := by
      funext i; cases i <;> rfl
    simpa only [e] using! Fits.id.prodMk (dr.fits (d := fun _ => C (.inr ())) fun _ => hcd)
  · simp only [sub_zero, one_mul]; exact .refl

/-- Integrate up to a varying endpoint, at isotropic symbol cost `c`.
The interval length and the endpoint drift size are both bounded;
also, endpoint drift times `c` must be bounded to pay for evaluating
the integrand. -/
public theorem sym_integral_end {f : ℋ (E × ℝ → F)} {a : ℋ ℝ} {b : ℋ (E → ℝ)}
    (hb : G.Drift k b x (fun _ => c) d)
    (hd : G.Dom d 1) (hcd : G.Dom (c*d) 1) (hw : G.Dom (b x - a) 1)
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ uIcc a (b x)) → G.Sym k f (x, r) (fun _ => c) w) :
    G.Sym k (fun y => ∫ r in a..b y, f (y, r)) x (fun _ => c) w := /-impl-/ by
  simpa only [one_mul] using!
    sym_integral_var (a := fun _ => a) (C := fun _ => c) (.const a) hb hd hcd hw hf

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
