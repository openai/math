module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.Plot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import Mathlib.Analysis.RCLike.Basic

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import Mathlib.Analysis.RCLike.Lemmas

-- internal

/-!
# Two more rules for plots

* Derivatives on any regular view (no saturation hypothesis).
* Inversion near a reference unit.

Both used in showing plot dependence for complex acceleration (`Fifth.Beam.Acc`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {K : Scale} {m : PlotKind}

namespace View
open scoped Sat.Tactic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : View K E} {e : ℝ}

-- begin internal

/-! Plot derivative API wants a saturated domain. At the evaluation point,
restrict to a smaller inward cone on which the same regularity applies
(with a larger cap). -/

lemma reg_transfer (hr : d.Reg e) {x y : ℋ E} (hx : d.has x) (h : Ev (y = x)) :
    d.has y := by
  classical
  obtain ⟨v, δ, _, hδ, _, move⟩ := hr x hx
  -- `has` needn't come defined as an eventual condition.
  -- Use the cone property with time zero (except on a null set,
  -- where we can adjust to hit the desired sequence exactly).
  let u : ℋ E := if y = x then v else y-x
  let t : ℋ ℝ := if y = x then 0 else 1
  have eqn : @y = (fun [i : Cur] => x + t • u) := by
    funext i
    by_cases he : y = x <;> simp [u, t, he]
  rw [eqn]
  refine (move u ?_ ((e ⊔ 0) + 1) (lt_add_one _) t ?_ ?_).1
  · evt [h, hδ]
    simpa [u, h] using hδ.le
  · refine .congr .zero ?_
    evt [h]
    simp [t, h]
  · evt [h]
    simp [t, h]

open scoped Pointwise in
lemma local_domain (hr : d.bare.Reg e) (x : ℋ E) (hx : d.has x) :
    ∃ c : View K E, Sat c.has ∧ c.has x ∧ c.bare.Sub d.bare ∧
      c.bare.Reg ((e ⊔ 0) + 1) := by
  obtain ⟨v, δ, hv, hδ, hl, move⟩ := hr x hx
  let p := (e ⊔ 0) + 1
  let c : View K E := ⟨fun y => ∃ (t : ℋ ℝ) (u : ℋ E),
    K.Bd (-p) t ∧ Ev (0 ≤ t) ∧ Ev (dist u v ≤ δ) ∧ Ev (y = x+t•u), 1⟩
  refine ⟨c, ?_, ⟨0, v, .zero, Ev.all le_rfl, ?_, Ev.all (by simp)⟩, ?_, ?_⟩
  · dsimp only [c]
    sati
  · evt [hδ]
    simpa only [dist_self] using hδ.le
  · rintro y ⟨t, u, ht, ht', hu, he⟩
    exact ⟨reg_transfer hr (move u hu p (lt_add_one _) t ht ht').1 he, .refl⟩
  · rintro y ⟨t, u, ht, ht', hu, he⟩
    refine ⟨v, δ, hv, hδ, hl, fun w hw r hr s hs hs' => ⟨?_, .refl⟩⟩
    have hpr : p ≤ r := le_sup_left.trans hr.le
    have hadd : Ev (∃ z, dist z v ≤ δ ∧ (t+s) • z = t • u + s • w) := by
      evt [ht', hs', hu, hw]
      change _ ∈ (t+s) • Metric.closedBall v δ
      rw [(convex_closedBall v δ).add_smul ht' hs']
      exact Set.add_mem_add (Set.smul_mem_smul_set hu) (Set.smul_mem_smul_set hw)
    obtain ⟨z, hz⟩ := Ev.exists_iff.mp hadd
    refine ⟨t+s, z, ht.add (hs.mono (neg_le_neg hpr)), ?_, hz.mono (fun h => h.1), ?_⟩
    · evt [ht', hs']
      exact add_nonneg ht' hs'
    · evt [he, hz]
      rw [he, hz.2, add_assoc]

-- end internal

variable {ι : Type} [Axes E ι] [Finite ι]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : ℋ (ℝ → E → F)}

/-- Like `Plot.pds` without the saturation condition on `d.has`. -/
public theorem Plot.pds_reg (hp : d.Plot m f)
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → d.bare.Cap e (f t))
    (hr : d.bare.Reg e) (w : List ι) :
    d.Plot m (fun t => pds w (f t)) := /-impl-/ by
  intro x hx
  obtain ⟨c, hs, hx', hsub, hr'⟩ := local_domain hr x hx
  have pc : c.Plot m f := hp.mono fun y hy => (hsub y hy).1
  refine pc.pds (fun t ht => ?_) hs hr' w x hx'
  exact ((h t ht).restrict hsub).mono (le_sup_left.trans (lt_add_one _).le)

end View

namespace Scale

variable {R : Type} [RCLike R]

/-- Inversion of a plot moving strictly less than unit size near
some reference unit (in powers). -/
public theorem Plot.recip_of_fine {f : ℋ (ℝ → R)} (h : K.Plot m f)
    {z : ℋ R} (hz : K.Mag 0 z)
    (hf : ∀ t : ℋ ℝ, K.PlotDom m t → K.Fine 0 (f t - z)) :
    K.Plot m (fun t => (f t)⁻¹) := /-impl-/ by
  let := Axes.ofBasis (Module.finBasis ℝ R)
  have sym (y : ℋ R) (hy : K.Fine 0 (y - z)) : K.Sym 0 0 (fun w => w⁻¹) y := by
    have a : K.Mag 0 y := by
      rw [Fine, neg_zero] at hy
      simpa only [add_sub_cancel] using hz.add hy
    have r := Gauge.Drift.kid (K := K) (d := 0) y
    rw [neg_zero] at r
    exact ((r.ksym a.bd).inv a.lo.dom a.lo.ne_zero).mono
      (by simp only [Real.rpow_zero, inv_one]; exact .refl)
  exact K.plot_eval (fs := fun _ y => y⁻¹) (z := f)
    (fun _ _ => sym) (fun y hy => .const (sym y hy).kval.modt)
    (h.sub (.const hz.bd.modt)) hf

end Scale

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
