module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man

/-!
# Bare operators on a healthy bed

Relating the vacuum density operator in the WKB solver to
the one for real-valued metrics in the curvature calculus.
Here "real-valued" means valued in the zoom field K,
as opposed to its complexification KC.

Also the transfer of prices along this embedding, and the
condition on a patch for using solver estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Raw.Plain

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc EE.Spot Cal

variable [Zoom]
local notation "M" => Matrix (Fin 4) (Fin 4) K

theorem price_iff {p : ℝ} {g : M} :
    Price p (g.map KC.ofK) ↔ Price p g :=
  forall_congr' fun _ => forall_congr' fun _ => price_ofK_iff

theorem price_sub_iff {p : ℝ} {g h : M} :
    Price p (g.map KC.ofK - h.map KC.ofK) ↔ Price p (g - h) := by
  rw [← price_iff]
  refine iff_of_eq (congrArg (Price p) (Matrix.ext fun i j => ?_))
  exact (map_sub (algebraMap K KC) (g i j) (h i j)).symm

theorem det_map (g : M) : (g.map KC.ofK).det = KC.ofK g.det :=
  ((algebraMap K KC).map_det g).symm

variable {g : K4 → M} {x : K4}

theorem vol_map (neg : (g x).det < 0) :
    Raw.vol (fun y => (g y).map KC.ofK) x = KC.ofK (EE.Spot.vol g x) := by
  unfold Raw.vol
  rw [det_map, ← KC.ofK_neg, KC.sqrt_ofK (neg_pos.mpr neg)]
  change _ = KC.ofK (K.sqrt |(g x).det|)
  rw [abs_of_neg neg]

theorem E_map [ZoomTheory] (Λ : K) (reg : HolAt g x) (neg : (g x).det < 0) :
    Raw.E (KC.ofK Λ) (fun y => (g y).map KC.ofK) x =
      (density Λ (EE.Spot.vol g) g x).map KC.ofK := by
  refine Eq.trans ?_ ((scalarMap_algebraMap K KC).density_map Λ (EE.Spot.vol g)
    (niceM_zoom.mpr reg))
  unfold Raw.E density
  rw [vol_map neg]
  rfl

theorem patch {w : ℝ} (hw : 0 ≤ w)
    (reg : Hol g (disc w x)) (h : ∀ y ∈ disc w x, Healthy (g y)) :
    Patch w (fun y => (g y).map KC.ofK) x where
  nonneg := hw
  hol := fun _ a b i j => (reg a b i j).ofK
  price := fun y hy => price_iff.mpr ((h y hy).price.mono (neg_nonpos.mpr hw))
  symm := fun y hy => (h y hy).symm.map _
  pos := by
    rw [det_map, ← KC.ofK_neg, KC.ofK_re]
    exact neg_pos.mpr (h x mem_disc_self).det_neg
  low := by
    rw [det_map, ← KC.ofK_neg, KC.ofK_re]
    exact (h x mem_disc_self).det_low.neg.mono hw

/-- Comparison directly in real-valued operators. -/
theorem density_sub [ZoomTheory] [RawTheory]
    {g' : K4 → M} {Λ : K} {w p : ℝ}
    (hw : 0 ≤ w) (hΛ : Price (-w) Λ)
    (reg : Hol g (disc w x)) (h : ∀ y ∈ disc w x, Healthy (g y))
    (reg' : Hol g' (disc w x)) (h' : ∀ y ∈ disc w x, Healthy (g' y))
    (d : PriceOn (disc w x) p (g - g')) :
    Price (p - 10000 * w)
      (density Λ (EE.Spot.vol g) g x - density Λ (EE.Spot.vol g') g' x) := by
  rw [← price_sub_iff, ← E_map Λ ⟨_, reg⟩ (h _ mem_disc_self).det_neg,
    ← E_map Λ ⟨_, reg'⟩ (h' _ mem_disc_self).det_neg]
  exact E_sub (patch hw reg h) (patch hw reg' h') hΛ.ofK
    fun y hy => price_sub_iff.mpr (d y hy)

theorem density_of_ricci {Λ : K} (h : Healthy (g x))
    (vac : ricci g x = Λ • g x) : density Λ (EE.Spot.vol g) g x = 0 := by
  have m : EE.IsMetric (g x) := ⟨h.symm, h.det_neg.ne.isUnit⟩
  rw [density, EE.density, (m.einstein_zero_iff (Fintype.card_fin _) ..).mpr vac, EE.raise_zero,
    smul_zero]

open Filter in
theorem density_of_germ [ZoomTheory] {g' : K4 → M} {Λ : K}
    (reg : HolAt g x) (h : Healthy (g x))
    (e : g =ᶠ[nhdsZ x] g') (vac : ricci g' x = Λ • g' x) :
    density Λ (EE.Spot.vol g) g x = 0 := by
  refine density_of_ricci h ?_
  have e : g =ᶠ[hood x] g' := e
  have ex : g x = g' x := hood_self (p := fun y => g y = g' y) e
  have hr := niceM_zoom.mpr reg
  rw [ricci, dm_congr hr e, ddm_congr hr e, ex]
  exact vac

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Raw.Plain
