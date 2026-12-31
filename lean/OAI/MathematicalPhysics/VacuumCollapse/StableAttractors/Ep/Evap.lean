module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Evaporating errors as symbols

`Evap k f x` (see `Host`) is negligible through `k` derivatives.
Equivalent to all power savings for the unit-frequency symbol; even
if only attained with moderate frequency costs. Conversely we can
pay any non-negligible price even in ordinary big-O.

Basic conversions:
* `h.ord hs` (ordinary) and `h.sym hs` (K.g), to price `s` given
  `hs : ¬ K.Negl s`
* `h.power a` for price `Kᵃ` in K.g
* `of_power` or `of_rate` (allowing frequency cost) to construct Evap
* `dry_smooth`: smoothing alters a symbol negligibly
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Evap

set_option autoImplicit false

public section
noncomputable section
open scoped Dominance

open Filter Topology

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g u : ℋ (E → F)} {x : ℋ E} {k l : ℕ∞} {r s : ℋ ℝ}

theorem lower (h : Evap k f x) (hl : l ≤ k) : Evap l f x :=
  ⟨h.uc.lower hl, fun w hw => h.bound w (hw.trans hl)⟩

theorem ord (h : Evap k f x) (hs : ¬ K.Negl s) : ordinary.Sym k f x (fun _ => 1) s :=
  .of_one_cost h.uc fun w hw _ => by dominance only [h.bound w hw, hs]

theorem sym (h : Evap k f x) (hs : ¬ K.Negl s) : K.g.Sym k f x (fun _ => 1) s :=
  (h.ord hs).of_ordinary

theorem power (h : Evap k f x) (a : ℝ) : K.g.Sym k f x (fun _ => 1) (K.val ^ a) :=
  h.sym (by dominance only)

theorem of_power (h : ∀ a : ℝ, K.g.Sym k f x (fun _ => 1) (K.val ^ a)) :
    Evap k f x :=
  ⟨(h 0).uc, fun w hw a => Scale.bd_iff_dom.mpr ((h a).bound_one w hw)⟩

/-- With all power savings at a given weight, we can absorb any
fixed moderate frequency costs. -/
theorem absorb (hr : K.Modt r)
    (h : ∀ a : ℝ, K.g.Sym k f x (fun _ => r) (K.val ^ a * s)) (a : ℝ) :
    K.g.Sym k f x (fun _ => 1) (K.val ^ a * s) := by
  refine .of_one_cost (h 0).uc fun w hw _ => ?_
  obtain ⟨b, hb⟩ : K.Modt (r ^ w.length) := by dominance only [hr]
  exact ((h (a-b)).bound_iso w hw).trans (by dominance only [hb])

theorem of_rate (hr : K.Modt r)
    (h : ∀ a : ℝ, K.g.Sym k f x (fun _ => r) (K.val ^ a)) :
    Evap k f x := by
  apply of_power
  simpa only [mul_one] using (absorb (s := 1) hr (by simpa))

theorem congr (h : Evap k f x) (e : Ev (g =ᶠ[𝓝 x] f)) : Evap k g x :=
  of_power fun a => (h.power a).congr e

theorem zero : Evap k (0 : ℋ (E → F)) x :=
  of_power fun _ => Gauge.Sym.zero

theorem add (h : Evap k f x) (h' : Evap k g x) : Evap k (f + g) x :=
  of_power fun a => (h.power a).add (h'.power a)

theorem sub (h : Evap k f x) (h' : Evap k g x) : Evap k (f - g) x :=
  of_power fun a => (h.power a).sub (h'.power a)

theorem trans (h : Evap k (f-g) x) (h' : Evap k (g-u) x) :
    Evap k (f-u) x := by simpa using h.add h'

/-- Transport symbol estimates up to evaporation. -/
theorem via (h : Evap k (f-g) x)
    (h' : K.g.Sym k g x (fun _ => r) s)
    (hr : K.g.Dom (1 : ℋ ℝ) r) (hs : ¬ K.Negl s) :
    K.g.Sym k f x (fun _ => r) s := by
  simpa using! ((h.sym hs).cost (fun _ => hr)).add h'

private theorem pds_modt (h : K.g.Sym k f x (fun _ => r) s)
    (hr : K.Modt r) (hs : K.Modt s) (w : List ι) (hw : w.length ≤ k) :
    K.Modt (pds w f x) := by
  dominance only [h.bound_iso w hw, hr, hs]

/-- Smoothing (`f` from `g`). Symbol control at the next order, local on
an infinitesimal neighborhood (all negligible displacements), implies
smooth output at the point, with evaporating discrepancy to input. -/
theorem dry_smooth
    (h : ∀ y : ℋ E, K.Negl (y-x) → ∃ r : ℋ ℝ, K.Modt r ∧ K.g.Sym (k+1) g y (fun _ => r) 1)
    (reg : (∀ y : ℋ E, K.Negl (y-x) → Ev (ContinuousAt g y)) → Ev (CAt ⊤ f x))
    (step : ∀ w : List ι, (∀ y : ℋ E, K.Negl (y-x) →
      Ev (CAt (w.length + 1) g y) ∧ ∀ i, K.Modt (pds (i :: w) g y)) →
      K.Negl (pds w f x - pds w g x)) :
    Ev (CAt ⊤ f x) ∧ Evap k (f-g) x := by
  have uc (y : ℋ E) (hy : K.Negl (y-x)) : UCAt (k+1) g y := by
    obtain ⟨_, _, d⟩ := h y hy; exact d.uc
  have a := reg (fun y hy => (uc y hy).continuous)
  have b := (uc x (by simpa using Scale.Negl.zero)).lower (show k ≤ _ from le_self_add)
  refine ⟨a, ⟨fun n hn => ?_, fun w hw => ?_⟩⟩
  · evt [a, b n hn] with a b
    exact (a.lower le_top).sub b
  · refine (step w ?_).congr ?_
    · intro y hy
      obtain ⟨_, hr, d⟩ := h y hy
      exact ⟨d.uc _ (by simpa using add_le_add_left hw 1), fun i =>
        pds_modt d hr (by dominance only) (i :: w) (by simpa using add_le_add_left hw 1)⟩
    evt [a, b _ hw] with a b
    exact (pds_sub w (a.lower le_top) b).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Evap
