module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Force
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionFGTheory

/-!
# Replay: recovery of the covariant forced equation from the density equation

At the sea side of the screen (cutoff identically one) the equation received
is in density form. We invert the conversion pointwise. The wall itself uses
the FG vanishing, not division by the defining function.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ext Wave Wave.Lab Filter
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

namespace SeaRes

variable [Cal.ZoomTheory]
variable {t R : K} {w : KV 3} {g h : LabTen} {σ : Speed} {x : KV 4}

omit [Loom] [Cal.ZoomTheory] in
theorem wall_shell (hw : w ⬝ᵥ w = 1) (h : R ≤ 1) : Collar.put t w ∈ shell R 1 := by
  change krad (Collar.tail (Collar.put t w)) ∈ Set.Icc R 1
  rw [Collar.tail_put, show krad w = 1 by
    apply (sq_eq_sq₀ (krad_nonneg _) zero_le_one).mp
    rw [krad_sq, hw, one_pow]]
  exact ⟨h, le_rfl⟩

omit [Loom] in
theorem side_shell (hw : w ⬝ᵥ w = 1) (h : 0 ≤ R) (h' : R < 1) :
    ∀ᶠ y in FG.side (Collar.put t w), y ∈ shell R 1 := by
  have hsp : Cal.niceV Collar.tail (Collar.put t w) := fun i => Cal.nice_proj _
  rw [FG.side, eventually_inf_principal]
  filter_upwards [Cal.City.eventually_pos ((hsp.dot hsp).sub (Cal.nice_const (R^2)))
    (by rw [Collar.tail_put, hw]; nlinarith)] with y hy hz
  refine ⟨(sq_le_sq₀ h (krad_nonneg _)).mp ?_, (sq_le_sq₀ (krad_nonneg _) zero_le_one).mp ?_⟩
  · rw [krad_sq]; exact (sub_pos.mp hy).le
  · change 0 < 2 / (1 + space y ⬝ᵥ space y) - 1 at hz
    rw [← krad_sq, sub_pos, lt_div_iff₀ (by positivity)] at hz
    linarith

variable [TorusTheory]

omit [Cal.ZoomTheory] in
theorem stamp_nice {U} (hg : SmoothT g U) (hx : x ∈ U) (ν θ) :
    Cal.niceM (stamp ν g θ) x := by
  apply Cal.niceM_zoom.mpr
  obtain ⟨p, hp⟩ := hg.smooth
  obtain ⟨q, hq⟩ := exists_price ν
  refine ⟨max (p+1) (p+1-q), ?_⟩
  intro y hy hm
  apply hp.hol (θ + x 0 • ν, x) ⟨trivial, hx⟩ (g := fun t => (θ + y t 0 • ν, y t))
  · exact ⟨fun i => .add (.const (θ i)) (.smul (hy.apply _) (.const (ν i))), hy⟩
  intro t ht
  have h : Price (max (p+1) (p+1-q)) (y t - x) := High.price (hm ht)
  refine ⟨p+1, by linarith, ?_, ?_⟩
  · change Price _ (_ - _)
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    exact ((h.apply 0).smul hq).mono (sub_le_iff_le_add.mp (le_max_right _ _))
  · exact h.mono (le_max_left _ _)

theorem wall [Collar.Theory] [FG.Theory] (hg : FitG σ R g) (hc : Clean σ.ν g)
    (hh : FitH σ R h) (hhc : CleanVar σ.ν g h) (hw : w ⬝ᵥ w = 1) (θ) :
    dB σ.ν g h θ (Collar.put t w) = 0 := by
  let G := stamp σ.ν g (θ - (Collar.put t w) 0 • σ.ν)
  let H := stamp σ.ν h (θ - (Collar.put t w) 0 • σ.ν)
  change WAction.dB Collar.z G H _ = _
  obtain ⟨lo, hi⟩ := hg.radii
  have hx := wall_shell (t := t) hw hi.le
  have side := side_shell (t := t) hw lo hi
  have gg : FG.MetricSide G (Collar.put t w) :=
    ⟨⟨stamp_nice hg.toSmoothT hx _ _, side.mono fun _ => hg.symm _ _⟩, hg.det _ _ hx⟩
  have vh : FG.SymSide H (Collar.put t w) :=
    ⟨stamp_nice hh.toSmoothT hx _ _, side.mono fun _ => hh.symm _ _⟩
  apply FG.OrderM.eq_zero (n := 4) _ (FG.z_put hw) (by decide)
  refine (FG.order_dB hw gg ?_ ?_ vh ?_).mpr (.of_forall fun _ _ h => hhc _ _ ⟨_, h⟩)
  · obtain ⟨u, hu, r⟩ := hg.radial
    apply FG.Here.of_forall
    intro _ _ hv
    apply FG.radial3_side hv (stamp_nice hg.toSmoothT (wall_shell hv hi.le) _ _)
    exact (side_shell hv (lo.trans hu.1.le) hu.2).mono fun _ => r _ _
  · exact .of_forall fun _ _ h => hc _ _ ⟨_, h⟩
  · obtain ⟨u, hu, r⟩ := hh.radial
    apply FG.Here.of_forall
    intro _ _ hv
    apply FG.radialVar3_side hv (stamp_nice hh.toSmoothT (wall_shell hv hi.le) _ _)
    exact (side_shell hv (lo.trans hu.1.le) hu.2).mono fun _ => r _ _

open WAction

omit [Loom] [Cal.ZoomTheory] [TorusTheory] in
theorem algebra (s : Raw.State (Fin 4) K) (j : Raw.MJ (Fin 4) K)
    (hu : IsUnit s.2.1) (hs : s.2.1.IsSymm) (hn : s.2.2 ≠ 0)
    {F : KMat 4 4} (hres : Raw.S s = 0)
    (hlin : Raw.dS s j + (2*s.2.2) • EE.raise s.2.1 F = 0) :
    Raw.dB s j + F = 0 := by
  have cancel (A : KMat 4 4) : (2*s.2.2) • EE.raise s.2.1 A = 0 → A = 0 := by
    rw [smul_eq_zero_iff_right (mul_ne_zero two_ne_zero hn), EE.raise,
      hu.mul_left_eq_zero, hu.mul_right_eq_zero]
    exact id
  have e : EE.einstein (-3) s.1.1 s.2.1 s.1.2.1 s.1.2.2 = 0 := cancel _ hres
  rw [Raw.dS_eq _ _ hs, EE.linDensity, EE.density, e, ← Raw.dB_eq] at hlin
  apply cancel
  simpa [EE.linRaise, EE.raise, add_mul, mul_add, smul_add] using hlin

end SeaRes

theorem sea_res [TorusTheory] [Cal.ZoomTheory] [Collar.Theory] [FG.Theory]
    {σ : Speed} {R : K} {g h f : LabTen} (hg : FitG σ R g) (hc : Clean σ.ν g)
    (hh : FitH σ R h) (hhc : CleanVar σ.ν g h)
    {θ : Phase} {x : KV 4} (hx : x ∈ shell R 1)
    (hres : Lab.res σ.ν g θ x = 0)
    (hlin : linRes σ.ν g h θ x + Pulse.toRes g f θ x = 0)
    (hw : x ∈ shell 1 1 → f θ x = 0) :
    dB σ.ν g h θ x + f θ x = 0 := by
  by_cases hz : Collar.z x = 0
  · have v := FG.z_eq_zero.mp hz
    rw [hw (by rw [← Collar.put_tail x]; exact SeaRes.wall_shell v le_rfl), add_zero,
      ← Collar.put_tail x]
    exact SeaRes.wall hg hc hh hhc v θ
  let G := stamp σ.ν g (θ - x 0 • σ.ν)
  let H := stamp σ.ν h (θ - x 0 • σ.ν)
  have eg : G x = g θ x := by simp [G, stamp_apply]
  have hd : (G x).det ≠ 0 := eg.symm ▸ hg.det θ x hx
  have p := inv_ne_zero (pow_ne_zero 4 hz)
  change FG.res (EE.Spot.vol G) G x = _ at hres
  rw [FG.res, FG.stripM_of_ne hz, smul_eq_zero_iff_right p] at hres
  apply SeaRes.algebra (WAction.data kZ (EE.Spot.vol G) G x) (WAction.wjet kZ H x)
    _ _ (show EE.Spot.vol G x ≠ 0 from Cal.rt_ne hd) hres
  · change FG.dres (EE.Spot.vol G) G H x + _ = _ at hlin
    have ev : EE.Spot.vol G x = EE.Spot.vol (g θ) x := by simp [EE.Spot.vol, eg]
    rw [FG.dres, FG.stripM_of_ne hz, Pulse.toRes, ← ev, ← eg, div_eq_inv_mul, mul_smul,
      show kZ x = Collar.z x from rfl, ← smul_add, smul_eq_zero_iff_right p] at hlin
    exact hlin
  · change IsUnit (G x)⁻¹
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, isUnit_iff_ne_zero]
    exact inv_ne_zero hd
  · change (G x)⁻¹.IsSymm
    rw [eg]
    exact (hg.symm θ x hx).inv

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
