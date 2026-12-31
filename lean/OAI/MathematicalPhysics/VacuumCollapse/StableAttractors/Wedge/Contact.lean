module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate

-- internal

/-!
# Identities for aligned metrics

Basic algebra of the aligned contact Hamiltonian and ell, the inverse
metric with wave normalization. The axial (ratio momentum zero) velocity
and its metric dual: `axialV_speed`, `ell_axialV`, `mv_axialV`, etc. These
don't require alignment, or the point to be on axis.

Also exact readings on axis when the alignment defect `skew` vanishes,
not assuming high regularity: zero axial velocity, its derivatives fixed
in some components (`pd_v_axis`, `pd_ang_axis`), ray RHS there (`rhs_axis`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false
open scoped Accelerate

public section

noncomputable section

open scoped Entries Est PD

open Cyl Source Wave Ray

@[expose] section

/-- Velocity of the ray with momentum −dv, in terms of contact. -/
def axialV (m : Mat 4) : X 3 :=
  X.cons (contact m 0) (fun i => pd i (contact m) 0)

/-- Positive time component of ell applied to the covector (−h, 1, 0). -/
def axialE (m : Mat 4) : ℝ := (wpOf m).ell 0 1 - contact m 0

/-- Spatial coordinate covector adjusted for motion at velocity V. -/
def slip (V : X 3) (i : Fin 3) : X 4 := X.cons (-V i) (axis (X 3) i)

/-- Angular block. -/
def wing (m : Mat 4) : Mat 2 := fun i j => m i.succ.succ j.succ.succ

end

-- begin internal

private theorem pd_X_cons {n : ℕ} (t : ℝ) (x : X n) (i : Fin n) :
    pd i (X.cons t) x = axis (X (n+1)) i.succ := by
  pdiff
  funext j
  cases j using Fin.cases <;> simp [Ne.symm (Fin.succ_ne_zero i)]

-- end internal

section

variable {m : Mat 4} (hm : Temporal m)
include hm

-- begin internal

private theorem rad (p : X 2) : 0 < radicand m 0 (-X.cons 1 p) :=
  (radicand_zero_pos hm).mpr (by intro h; simpa using congrFun h 0)

-- end internal

theorem contact_reg (p : X 2) :
    CAt ⊤ (Function.uncurry contact) (m, p) := /-impl-/ by
  exact ((ham_reg hm (rad hm p)).chain (x := (m, p))
    (f := fun z => (z.1, 0, -X.cons 1 z.2)) (by est)).neg

theorem pd_contact_speed (p : X 2) (i : Fin 2) :
    pd i (contact m) p = speed m 0 (-X.cons 1 p) i.succ := /-impl-/ by
  have r := rad hm p
  have reg : CAt ⊤ (Ray.ham m 0) (-X.cons 1 p) :=
    (ham_reg hm r).chain (f := fun y => (m, 0, y)) (by est)
  unfold contact
  rw [pd_neg, pd_chain (f := fun y => -X.cons 1 y) _ (reg.diff le_top)
    (by fun_prop), speed_is_gradient hm r, pd_neg, pd_X_cons, dotProduct_neg,
    axis_pi, dotProduct_single, mul_one, neg_neg]

theorem axialV_speed : axialV m = speed m 0 (-X.cons 1 0) := /-impl-/ by
  have h : contact m 0 = speed m 0 (-X.cons 1 0) 0 := by
    entries (defs := [contact]) [dot_speed hm (rad hm 0)]
  apply X.ext_tail
  · simpa [axialV]
  · ext; simp [axialV, pd_contact_speed hm, X.tail_apply]

-- begin internal

private theorem contact_zero_reg : CAt ⊤ (fun n => contact n 0) m :=
  (contact_reg hm 0).chain (f := fun n => (n, 0)) (by est)

-- end internal

theorem axialV_reg : CAt ⊤ axialV m := /-impl-/ by
  have dv : CAt ⊤ (fun n => fderiv ℝ (contact n) 0) m :=
    (contact_reg hm 0).fderiv (g := fun _ => 0) contDiffAt_const (by simp)
  unfold axialV pd
  est [contact_zero_reg hm]

theorem axialE_reg : CAt ⊤ axialE m := /-impl-/ by
  have hell := (WP.cAt_ell _).chain hm.cAt_wpOf
  unfold axialE
  est [contact_zero_reg hm]

-- begin internal

omit hm in
private theorem slip_axis :
    slip (axialV m) 0 = -Ray.cov m 0 (-X.cons 1 0) := by
  simp only [slip, axis_pi]
  entries (defs := [axialV, contact, Ray.cov])

private theorem axial_eq :
    axialE m = -(m.inv 0 0)⁻¹ * vel m 0 (-X.cons 1 0) 0 := by
  entries (defs := [axialE, vel, Ray.cov, contact]) (rw := [hm.ell_wpOf]) [hm.inv_zero_neg.ne]

-- end internal

theorem axialE_pos : 0 < axialE m := /-impl-/ by
  rw [axial_eq hm]
  exact mul_pos (neg_pos.mpr (inv_neg''.mpr hm.inv_zero_neg)) (vel_pos hm (rad hm 0))

theorem ell_axialV :
    (wpOf m).ell.mv (slip (axialV m) 0) =
      axialE m • X.cons 1 (axialV m) := /-impl-/ by
  rw [slip_axis, hm.ell_wpOf, axial_eq hm]
  have eq : ((m.inv 0 0)⁻¹ • m.inv).mv (-Ray.cov m 0 (-X.cons 1 0)) =
      -(m.inv 0 0)⁻¹ • vel m 0 (-X.cons 1 0) := by entries (defs := [vel])
  rw [eq, axialV_speed hm, speed, clock_eq hm]
  entries [(vel_pos hm (rad hm 0)).ne']

/-- Vertical slip is null and orthogonal to all slips at `V = axialV m`;
more generally we pay the velocity error (in particular if both slips
are vertical then only vertical velocity error enters). -/
theorem ell_slip (V : X 3) (i : Fin 3) :
    (wpOf m).ell.bil (slip V 0) (slip V i) =
      (axialV m 0 - V 0) * ((wpOf m).ell 0 i.succ - V i) +
        axialE m * (axialV m i - V i) := /-impl-/ by
  have h := ell_axialV hm
  simp only [slip, axis_pi] at h ⊢
  revert i
  entries [hm.wpOf_good.ell_symm, show (wpOf m).ell 0 0 = 1 from rfl, h]

/-- Component version. -/
theorem ell_1succ (i : Fin 3) :
    (wpOf m).ell 1 i.succ =
      axialV m 0 * (wpOf m).ell 0 i.succ +
      axialE m * axialV m i := /-impl-/ by
  have h := ell_slip hm 0 i
  simp only [slip, axis_pi] at h
  fin_cases i <;> entries [h]

theorem mv_axialV :
    m.mv (X.cons 1 (axialV m)) =
      ((m.inv 0 0)⁻¹ / axialE m) • slip (axialV m) 0 := /-impl-/ by
  rw [slip_axis, axialV_speed hm, speed, clock_eq hm, axial_eq hm]
  rw [← mv_vel hm]
  entries [hm.inv_zero_neg.ne, (vel_pos hm (rad hm 0)).ne']

theorem wing_posDef : (wing m).PosDef := /-impl-/
  (Mat.slice_pos_iff hm.slice_posDef.symm).mpr (fun x h _ => hm.slice_posDef.pos x h)

theorem wing_ell_pos (hv : axialV m = 0) : Mat.PosDef (-wing (wpOf m).ell) := /-impl-/ by
  have h1 := ell_axialV hm
  have h2 := mv_axialV hm
  simp only [hv, slip, axis_pi] at h1 h2
  have eq : (wpOf m).ell.mm m = (m.inv 0 0)⁻¹ • Mat.one 4 := by
    rw [hm.ell_wpOf, Mat.smul_mm, Mat.inv_mm_self hm.isMetric.det]
  have e : (wing (wpOf m).ell).mm (wing m) = (m.inv 0 0)⁻¹ • Mat.one 2 := by
    entries (defs := [wing]) [h1, h2, hm.isMetric.symm, eq]
  have h := congrArg (fun a => Mat.mm a (wing m).inv) e
  rw [Mat.mm_assoc, Mat.mm_inv (wing_posDef hm).det, Mat.mm_one, Mat.smul_mm, Mat.one_mm] at h
  rw [h, ← neg_smul]
  exact (wing_posDef hm).inv.smul (neg_pos.mpr (inv_neg''.mpr hm.inv_zero_neg))

theorem tz_neg (hv : axialV m = 0) : m 0 1 < 0 := /-impl-/ by
  have h := mv_axialV hm
  simp only [hv, slip, axis_pi] at h
  have eq : m 0 1 = (m.inv 0 0)⁻¹ / axialE m := by entries [h, hm.isMetric.symm]
  rw [eq]
  exact div_neg_of_neg_of_pos (inv_neg''.mpr hm.inv_zero_neg) (axialE_pos hm)

end

section
variable {c : Config} {b : Rates}

theorem pds_spatial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (w : List (Fin 3))
    {f : X 4 → F} {t : ℝ} {x : X 3} (h : CAt w.length f (X.cons t x)) :
    pds w (fun z => f (X.cons t z)) x = pds (w.map Fin.succ) f (X.cons t x) := /-impl-/
  pds_axes _ (by fun_prop) (pd_X_cons t) w h

/-- Derivative on a spatial slice. -/
theorem pd_spatial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X 4 → F} {t : ℝ} {x : X 3}
    (h : CAt 1 f (X.cons t x)) (i : Fin 3) :
    pd i (fun z => f (X.cons t z)) x = pd i.succ f (X.cons t x) := /-impl-/
  pds_spatial [i] h

/-- Single-event RHS components. -/
theorem rhs_frozen {g : GField} {t : ℝ} {x q : X 3}
    (hr : CAt 1 g (X.cons t x)) (ht : Temporal (g (X.cons t x))) (hq : q ≠ 0) :
    Ray.rhs g 0 t (x, q) =
      (speed (g (X.cons t x)) 0 q,
       fun i => -pd i (fun y => Ray.ham (g (X.cons t y)) 0 q) x) := /-impl-/ by
  have rad := (radicand_zero_pos ht).mpr hq
  have reg : CAt 1 (H g 0 t) (x, q) :=
    ((ham_reg ht rad).lower le_top).chain (x := (x, q))
      (f := fun z => (g (X.cons t z.1), 0, z.2)) (by est)
  unfold rhs hamil
  apply Prod.ext
  · funext i
    refine (pd_inr i reg.diff1).trans ?_
    change pd i (Ray.ham (g (X.cons t x)) 0) q = speed (g (X.cons t x)) 0 q i
    rw [pd, speed_is_gradient ht rad, axis_pi, dotProduct_single, mul_one]
  · funext i
    exact congrArg Neg.neg (pd_inl i reg.diff1)

-- begin internal

open Filter Topology

private theorem here_zero : here 0 0 = focus := by simp [here]

section Slice
variable {g : X 3 → Mat 4} (hg : CAt 1 g focus) (ht : Temporal (g focus))
  (ha : skew c b g = 0)

private def res (g : X 3 → Mat 4) (u : Stage) := contact (g u.1) u.2

include hg ht in
private theorem res_reg : CAt 1 (res g) (focus, 0) :=
  ((contact_reg ht 0).lower le_top).chain
    (f := fun u => (g u.1, u.2)) (x := (focus, 0)) (by est)

include ha

private theorem aim (j : Key c) : Source.read c (res g) j = (target c b).1 j :=
  congrFun (sub_eq_zero.mp ha) j

private theorem pure_axis (a : AM (c.N+1)) :
    pds a.list (fun y => axialV (g (here 0 y)) 0) 0 = 0 :=
  (aim ha (.pure a)).trans (target_pure ..)

include hg ht

private theorem vert_axis :
    pd 0 (fun x => axialV (g x) 0) focus = b.κ :=
  (pd_inl 0 (res_reg hg ht).diff1).symm.trans
    ((aim ha .vert).trans (target_vert ..))

private theorem ang_axis (j : Fin 2) (a : AM c.N) :
    pds a.list (fun y => axialV (g (here 0 y)) j.succ) 0 =
      if a.list = [j] then b.b j else 0 := by
  rw [← target_angular, ← aim ha, Source.read]
  apply pds_congr
  have lim : Tendsto angleSlice (𝓝 0) (𝓝 pole) :=
    angleSlice_zero ▸ (angleSlice_reg 0).continuousAt
  filter_upwards [lim.eventually ((res_reg hg ht).ev (by simp))] with y hy
  simp only [axialV, X.cons_succ]
  exact (pd_inr j hy.diff1).symm

end Slice

-- end internal

theorem axialV_zero {g : X 3 → Mat 4} (hg : CAt 1 g focus) (ht : Temporal (g focus))
    (ha : skew c b g = 0) :
    axialV (g focus) = 0 := /-impl-/ by
  have n0 (n) : (0 : AM n).list = [] := rfl
  funext i
  induction i using Fin.cases with
  | zero => simpa [n0, here_zero] using pure_axis ha 0
  | succ i => simpa [n0, here_zero] using ang_axis hg ht ha i 0

variable {g : GField} {t : ℝ} (ha : skew c b (fun x => g (X.cons t x)) = 0)

theorem axialV_comp_reg {x : X 4} {k : ℕ∞} (hg : TemporalAt k g x) :
    CAt k (axialV ∘ g) x := /-impl-/
  ((axialV_reg hg.eventually_temporal.self_of_nhds).lower le_top).chain hg.smooth

-- begin internal

private theorem one_key {n : ℕ} (hn : 1 ≤ n) (i : Fin 2) :
    ∃ a : AM n, a.list = [i] := by
  fin_cases i
  · exact ⟨⟨1, 0, hn⟩, rfl⟩
  · exact ⟨⟨0, 1, hn⟩, rfl⟩

private theorem slice_reg (hg : TemporalAt 1 g (X.cons t focus)) :
    CAt 1 (fun x => g (X.cons t x)) focus :=
  hg.smooth.chain (by est)

private theorem slice_pd (hg : TemporalAt 1 g (X.cons t focus)) (i j : Fin 3) :
    pd i (fun x => (axialV ∘ g) (X.cons t x) j) focus =
      pd i.succ (axialV ∘ g) (X.cons t focus) j := by
  have sl := (axialV_comp_reg hg).chain (x := focus) (f := X.cons t) (by est)
  rw [pd_apply _ sl.diff1, pd_spatial (axialV_comp_reg hg)]

private theorem ang_pd (hg : TemporalAt 1 g (X.cons t focus)) (i : Fin 2) (j : Fin 3) :
    pd i (fun y => (axialV ∘ g) (X.cons t (here 0 y)) j) 0 =
      pd i.succ.succ (axialV ∘ g) (X.cons t focus) j := by
  rw [← slice_pd hg]
  have r : CAt 1 (fun x => (axialV ∘ g) (X.cons t x) j) (here 0 0) := by
    rw [here_zero]
    exact contDiffAt_pi.mp ((axialV_comp_reg hg).chain (f := X.cons t) (by est)) j
  rw [pd_chain (f := here 0) _ r.diff1 (by unfold here; fun_prop), here_zero]
  unfold here
  rw [pd_add _ (differentiableAt_const _) (by fun_prop), pd_const, zero_add, pd_X_cons]
  rfl

include ha in
private theorem ang_first (hg : TemporalAt 1 g (X.cons t focus)) (i : Fin 2) :
    pd i.succ.succ (axialV ∘ g) (X.cons t focus) 0 = 0 := by
  obtain ⟨a, ea⟩ := one_key (by omega : 1 ≤ c.N+1) i
  have h := pure_axis ha a
  rw [ea] at h
  exact (ang_pd hg i 0).symm.trans h

-- end internal

include ha

theorem axialV_axis (hg : TemporalAt 1 g (X.cons t focus)) :
    axialV (g (X.cons t focus)) = 0 := /-impl-/
  axialV_zero (g := fun x => g (X.cons t x)) (slice_reg hg) hg.eventually_temporal.self_of_nhds ha

theorem pd_v_axis (hg : TemporalAt 1 g (X.cons t focus)) :
    pd 1 (axialV ∘ g) (X.cons t focus) 0 = b.κ := /-impl-/ by
  exact (slice_pd hg 0 0).symm.trans
    (vert_axis (slice_reg hg) hg.eventually_temporal.self_of_nhds ha)

theorem pd_ang_axis (hg : TemporalAt 1 g (X.cons t focus))
    (hN : 1 ≤ c.N) (i : Fin 2) :
    pd i.succ.succ (axialV ∘ g) (X.cons t focus) =
      Pi.single i.succ (b.b i) := /-impl-/ by
  funext j
  induction j using Fin.cases with
  | zero => simp [ang_first ha hg]
  | succ j =>
    obtain ⟨a, ea⟩ := one_key hN i
    rw [← ang_pd hg]
    have h := ang_axis (slice_reg hg) hg.eventually_temporal.self_of_nhds ha j a
    rw [ea, pds_cons, pds_nil] at h
    by_cases he : i = j
    · subst j; simpa using h
    · simpa [Pi.single_apply, he, Ne.symm he] using h

theorem rhs_axis (hg : TemporalAt 1 g (X.cons t focus)) :
    Ray.rhs g 0 t (focus, X.cons (-1) 0) = (0, X.cons b.κ 0) := /-impl-/ by
  have ht := hg.eventually_temporal.self_of_nhds
  have ne : -X.cons 1 (0 : X 2) ≠ 0 := by intro h; simpa using congrFun h 0
  rw [show X.cons (-1) (0 : X 2) = -X.cons 1 0 by entries, rhs_frozen hg.smooth ht ne,
    ← axialV_speed ht, axialV_axis ha hg]
  apply Prod.ext
  · rfl
  funext i
  dsimp only
  rw [← pd_neg]
  refine (slice_pd hg i 0).trans ?_
  induction i using Fin.cases with
  | zero => exact pd_v_axis ha hg
  | succ i => simp [ang_first ha hg]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
