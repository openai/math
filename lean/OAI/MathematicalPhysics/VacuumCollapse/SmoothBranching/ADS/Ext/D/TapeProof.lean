module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.TapeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import Mathlib.Tactic.ScopedNS

/-!
# Differentiating tape entries

At fixed spectators, approximate by short spacetime difference
quotients. We need locally uniform convergence, not just pointwise,
to use stability of a hull. The given width and liftability supply
this by Taylor's theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false

noncomputable section

open ZoomCalc Hull

section
variable [Zoom] {β ρ : Type}

-- Bound a lifted entry on any price ball, using a containing compact box.

private theorem bound [Finite ρ] [GenericTheory] [IntegrationTheory]
    {f : Perch ρ → KC} (hf : Lifts f) (q : ℝ) :
    ∃ p, ∀ z, Price q z → Price p (f z) := by
  let r := mon (q - 1)
  obtain ⟨p, hp⟩ :=
    (boxZ (Cart.const (-r)) (Cart.const r)).compact_set.exists_price_image
      (hf.mono (Set.subset_univ _))
  refine ⟨p, fun z hz => hp z fun i => ?_⟩
  rw [Cart.coord_const, Cart.coord_const]
  have h : Price q (Cart.coord z i) := Cart.price_iff.mp hz i
  exact Set.Icc_subset_uIcc (abs_le.mp (h.high (sub_lt_self q one_pos)).abs_lt_mon.le)

private def dir (i : Fin 4) : K4 := Pi.single i 1

private theorem step (i : Fin 4) (r : ℝ) : Price r (mon r • dir i) := by
  have h : Price 0 (dir i) := by
    intro j
    rw [dir, Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  simpa only [add_zero] using (Price.mon r).smul h

private def slope (f : Strip β ρ) (i : Fin 4) (r : ℝ) : Strip β ρ :=
  (algebraMap K KC ((mon r)⁻¹)) • (Strip.shift (mon r • dir i) f - f)

open Filter in
private theorem locLim [ArcTheory] [GenericTheory] [IntegrationTheory] [Finite ρ]
    {f : Strip β ρ} {w} (hu : ∀ b, UniformZ w (f b)) (i : Fin 4) (q : ℝ) :
    LocLimAt atTop (fun n => slope f i (max q n)) (Strip.dx i f) := by
  intro b p s
  obtain ⟨a, ha⟩ := bound (hu b).lifts (min s w)
  filter_upwards [eventually_gt_atTop w, eventually_ge_atTop (p + 2 * w - a)]
    with n hw hp
  intro z hz
  let r := max q n
  have hrw : w < r := hw.trans_le (le_max_right _ _)
  let g (x : K4) := f b (z.1, x)
  have hol : Hol g (disc w z.2) := by
    refine ((hu b).hol z).comp (.pair (.const z.1) .id) ?_
    rw [disc_prod]
    exact fun _ hx => ⟨mem_disc_self, hx⟩
  have pg : ∀ x ∈ disc w z.2, Price a (g x) := by
    intro x hx
    have hc := hz.mono (min_le_left s w)
    have hdiff := (mem_disc.mp hx).price.mono (min_le_right s w)
    refine ha _ (hc.fst.pair ?_)
    simpa only [sub_add_cancel] using hdiff.add hc.snd
  have hd : Price r (z.2 + mon r • dir i - z.2) := by
    rw [add_sub_cancel_left]
    exact step i r
  have t := hol.price_sub_difZ_disc pg (mem_disc.mpr (hd.high hrw)) hd
  rw [add_sub_cancel_left, (hol.at_disc mem_disc_self).difZ_dir_smul] at t
  have scaled := (ExactPrice.mon r).inv.price.smul t
  rw [smul_sub, inv_smul_smul₀ (mon_pos r).ne', Algebra.smul_def] at scaled
  exact scaled.mono (by linarith only [hp.trans (show n ≤ r from le_max_right _ _)])

end

public theorem makeTapeTheory [ArcTheory] [GenericTheory] [IntegrationTheory] :
    TapeTheory where
  dx_of_shift := by
    intro _ _ _ _ _ _ q _ s hf shift hu i
    refine s.limNet (locLim hu i q) fun n => s.smul _ (s.sub (shift _ ?_) hf)
    exact (step _ _).mono (le_max_left _ _)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.makeTapeTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
