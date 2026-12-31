module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.StabLaserPhaseFoundation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core.Mor
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase

/-!
# Weighted wave estimates on slabs

Here the spatial section is either the torus or a chamber (ball)
with outflow at the wall.

* Divergence and the signed estimate `rate_major`: if a smooth current's
  weighted divergence is bounded *above* by a controlled mass density,
  then (accounting also for bottom flux) we obtain an analogous bound
  both for the absolute value of weighted divergence and for final density.
* `Hall.estimate`: low wave energy estimate for any exponential rate bounded
  above, using the standard stress.
* `Route.estimate`: bootstrapping via approximate solutions. The large
  potential is allowed; so is an echo term (for retarded equations).
* `Residual.makeTheory`: verify the required approximate solvability in
  a chamber via the phase correction (`Theory.repair`) and a reference
  solver with bounded potential.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open Filter Set MeasureTheory SmoothBranching.WJ SmoothBranching.Ultra SmoothBranching.Gauge

sb_fix_matrix

inductive Zone where
  | torus
  | chamber (R : ℝ) (h : 0 < R)

def Zone.cell : Zone → Set (V 3)
  | .torus => Icc 0 1
  | .chamber R _ => Residual.ball R

def slab (S : Set (V 3)) (a b : ℝ) : Set (V 4) :=
  {x | x 0 ∈ Icc a b ∧ sp x ∈ S}

def Zone.box (z : Zone) := slab z.cell

variable {S : Set (V 3)} {R a b t : ℝ}

@[simp] lemma tx_slab {y : V 3} :
    tx t y ∈ slab S a b ↔ t ∈ Icc a b ∧ y ∈ S := by
  simp only [slab,mem_ofPred_eq,tx_zero,sp_tx]

lemma slab_eq : slab S a b = txCLE 3 '' (Icc a b ×ˢ S) := by
  exact ((txCLE 3).toHomeomorph.image_eq_preimage_symm (Icc a b ×ˢ S)).symm

lemma compact_slab (h : IsCompact S) : IsCompact (slab S a b) := by
  rw [slab_eq]
  exact (isCompact_Icc.prod h).image (txCLE 3).continuous

lemma compact_cylinder : IsCompact (cylinder R a b) :=
  compact_slab (isCompact_rad_le _)

lemma interior_slab {x : V 4} :
    x ∈ interior (slab S a b) ↔ x 0 ∈ Ioo a b ∧ sp x ∈ interior S := by
  rw [slab_eq]
  change x ∈ interior ((txCLE 3).toHomeomorph '' _) ↔ _
  rw [← Homeomorph.image_interior,interior_prod_eq,interior_Icc]
  rw [Homeomorph.image_eq_preimage_symm]
  rfl

lemma interior_ball (h : 0 < R) {y : V 3} :
    y ∈ interior (Residual.ball R) ↔ rad y < R := by
  constructor
  · intro hy
    have c : ContinuousAt (fun t : ℝ => t • y) 1 := by fun_prop
    rw [← one_smul ℝ y] at hy
    obtain ⟨t,ht,hm⟩ := Filter.nonempty_of_mem (inter_mem self_mem_nhdsWithin
      (c.continuousWithinAt (mem_interior_iff_mem_nhds.mp hy)) :
        _ ∈ 𝓝[>] (1 : ℝ))
    change 1 < t at ht
    change rad (t • y) ≤ R at hm
    rw [rad_smul, abs_of_pos (zero_lt_one.trans ht)] at hm
    nlinarith
  · intro hy
    exact mem_interior_iff_mem_nhds.mpr
      ((continuous_rad.continuousAt.eventually (gt_mem_nhds hy)).mono fun x h => h.le)

lemma interior_cell {p q y : V 3} :
    y ∈ interior (Icc p q) ↔ ∀ i, y i ∈ Ioo (p i) (q i) := by
  rw [← pi_univ_Icc, interior_pi_set finite_univ]
  simp only [Set.mem_pi, mem_univ, interior_Icc, forall_const]

private lemma ae_int {n : ℕ} {S : Set (V n)} (c : Convex ℝ S) (k : IsCompact S) :
    ∀ᵐ x ∂(volume.restrict S), x ∈ interior S := by
  rw [ae_iff,Measure.restrict_apply' k.measurableSet]
  exact measure_mono_null (fun x h => (⟨subset_closure h.2, h.1⟩ : x ∈ frontier S))
    (c.addHaar_frontier volume)

namespace Zone

variable (z : Zone)

lemma cell_compact : IsCompact z.cell := by
  cases z
  · exact isCompact_Icc
  · exact isCompact_rad_le _

lemma cell_convex : Convex ℝ z.cell := by
  cases z
  · exact convex_Icc _ _
  · rename_i R _
    intro x hx y hy a b ha hb e
    refine (rad_add_le ..).trans ?_
    rw [rad_smul,rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      |>.trans_eq (by rw [← add_mul,e,one_mul])

lemma cell_ne : (interior z.cell).Nonempty := by
  cases z
  · exact ⟨fun _ => 2⁻¹, interior_cell.mpr fun i => by norm_num⟩
  · rename_i h
    exact ⟨0, (interior_ball h).mpr (rad_zero ▸ h)⟩

lemma cell_unique : UniqueDiffOn ℝ z.cell :=
  uniqueDiffOn_convex z.cell_convex z.cell_ne

lemma cell_ae : ∀ᵐ y ∂(volume.restrict z.cell), y ∈ interior z.cell :=
  ae_int z.cell_convex z.cell_compact

lemma compact : IsCompact (z.box a b) := compact_slab z.cell_compact

lemma convex : Convex ℝ (z.box a b) := by
  rw [box,slab_eq]
  exact ((convex_Icc _ _).prod z.cell_convex).linear_image (txCLE 3).toLinearMap

lemma ne (h : a < b) : (interior (z.box a b)).Nonempty := by
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr h
  obtain ⟨y,hy⟩ := z.cell_ne
  exact ⟨tx t y, interior_slab.mpr ⟨ht, by rwa [sp_tx]⟩⟩

lemma regular (h : a < b) : closure (interior (z.box a b)) = z.box a b :=
  (z.convex.closure_interior_eq_closure_of_nonempty_interior (z.ne h)).trans
    z.compact.isClosed.closure_eq

lemma unique (h : a < b) : UniqueDiffOn ℝ (z.box a b) :=
  uniqueDiffOn_convex z.convex (z.ne h)

lemma ae : ∀ᵐ x ∂(volume.restrict (z.box a b)), x ∈ interior (z.box a b) :=
  ae_int z.convex z.compact

end Zone

/-! ## Divergence on a rectangular slab with matching sides -/

local notation "Div" => Gate.currentDiv

variable {J : V 4 → V 4}

lemma continuousAt_div {x : V 4} (h : ContDiffAt ℝ 1 J x) :
    ContinuousAt (Div J) x :=
  tendsto_finsetSum _ fun i _ =>
    ((contDiffAt_pi.mp h i).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

lemma continuousOn_div {D : Set (V 4)} (h : ∀ x ∈ D, ContDiffAt ℝ 1 J x) :
    ContinuousOn (Div J) D :=
  fun x hx => (continuousAt_div (h x hx)).continuousWithinAt

def top (J : V 4 → V 4) (t : ℝ) (y : V 3) : ℝ := J (tx t y) 0

lemma continuous_tx_time (t : ℝ) : Continuous (tx t : V 3 → V 4) :=
  (txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)

lemma continuousOn_top (h : ∀ x ∈ slab S a b, ContDiffAt ℝ 1 J x)
    (ht : t ∈ Icc a b) : ContinuousOn (top J t) S :=
  fun y hy => ((contDiffAt_pi.mp (h (tx t y) (tx_slab.mpr ⟨ht,hy⟩)) 0).continuousAt.comp
    (continuous_tx_time t).continuousAt).continuousWithinAt

lemma le_iff {x y : V 4} : x ≤ y ↔ x 0 ≤ y 0 ∧ sp x ≤ sp y :=
  Fin.forall_fin_succ

lemma slab_cube (p q : V 3) :
    slab (Icc p q) a b = Icc (tx a p) (tx b q) := by
  ext x
  simp only [slab,mem_ofPred_eq,mem_Icc,le_iff,sp_tx,tx_zero,and_and_and_comm]

private def side (i : Fin 3) (t : ℝ) (y : V 3) : V 4 :=
  i.succ.insertNth (α := fun _ => ℝ) t y

private lemma rect {p q : V 3} (h : a ≤ b) (hp : p ≤ q)
    (hc : ∀ x ∈ slab (Icc p q) a b, ContDiffAt ℝ 1 J x)
    (hm : ∀ i y, J (side i (q i) y) = J (side i (p i) y)) :
    (∫ x in slab (Icc p q) a b, Div J x) =
    (∫ y in Icc p q, top J b y) - ∫ y in Icc p q, top J a y := by
  rw [slab_cube] at *
  have e : tx a p ≤ tx b q := by rwa [le_iff,tx_zero,tx_zero,sp_tx,sp_tx,and_iff_right h]
  unfold Gate.currentDiv
  rw [integral_divergence_of_hasFDerivAt_off_countable' _ _ e (fun i x => J x i)
    _ ∅ countable_empty, Fin.sum_univ_succ]
  · unfold side at hm
    simp only [Function.comp_def,Fin.zero_succAbove,tx_zero,tx_succ,Fin.insertNth_zero,
      hm,sub_self,Finset.sum_const_zero,add_zero]
    rfl
  · exact fun i x hx => (contDiffAt_pi.mp (hc x hx) i).continuousAt.continuousWithinAt
  · intro x hx i
    have hi : x ∈ Icc (tx a p) (tx b q) :=
      ⟨fun i => (hx.1 i trivial).1.le, fun i => (hx.1 i trivial).2.le⟩
    exact ((contDiffAt_pi.mp (hc x hi) i).differentiableAt one_ne_zero).hasFDerivAt
  · exact (continuousOn_div hc).integrableOn_compact isCompact_Icc

lemma torus_div (h : a ≤ b) (hc : ∀ x ∈ Zone.torus.box a b, ContDiffAt ℝ 1 J x)
    (hp : Periodic J) :
    (∫ x in Zone.torus.box a b, Div J x) =
    (∫ y in Zone.torus.cell, top J b y) - ∫ y in Zone.torus.cell, top J a y := by
  apply rect h (fun _ => zero_le_one) hc
  intro i y
  have d (j : Fin 4) (n : j ≠ i.succ) : side i 0 y j = side i 1 y j := by
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq n
    simp only [side,Fin.insertNth_apply_succAbove]
  have e : tx (side i 0 y 0) (sp (side i 0 y) + Micro.grid (Pi.single i 1)) =
      side i 1 y := by
    ext k
    refine Fin.cases (d 0 (Fin.succ_ne_zero i).symm) (fun j => ?_) k
    rw [tx_succ,Pi.add_apply,sp_apply,Micro.grid]
    by_cases n : j = i
    · simp [n,side]
    · simp [n,d _ (Fin.succ_injective _ |>.ne n)]
  change J (side i 1 y) = J (side i 0 y)
  rw [← e]
  exact (hp _ _ _).trans (congrArg J (tx_sp _))

/-! ## The chamber slab -/

lemma continuous_outer : Continuous outer := continuous_rad.comp continuous_sp

lemma ball_zero_div (h : a ≤ b) (hr : 0 < R)
    (hc : ∀ x ∈ cylinder R a b, ContDiffAt ℝ 1 J x)
    (hz : ∀ x, R < outer x → J x = 0) :
    (∫ x in cylinder R a b, Div J x) =
    (∫ y in Residual.ball R, top J b y) - ∫ y in Residual.ball R, top J a y := by
  let q : V 3 := fun _ => R + 1
  have sub : Residual.ball R ⊆ Icc (-q) q := by
    intro y hy
    have l (i : Fin 3) : |y i| ≤ R + 1 :=
      ((norm_le_pi_norm y i).trans (norm_le_rad y)).trans
        (le_trans hy (le_add_of_nonneg_right zero_le_one))
    exact ⟨fun i => (abs_le.mp (l i)).1, fun i => (abs_le.mp (l i)).2⟩
  have f (t : ℝ) : (∫ y in Icc (-q) q, top J t y) = ∫ y in Residual.ball R, top J t y :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc sub
      fun y hy => by rw [top, hz _ (by rw [outer,sp_tx]; exact lt_of_not_ge hy.2)]; rfl
  have n (x) (hx : R < outer x) : J =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_outer.continuousAt.eventually (lt_mem_nhds hx)).mono hz
  rw [← f,← f]
  rw [← rect h (fun i => by change -(R+1) ≤ R+1; linarith)]
  · symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (compact_slab isCompact_Icc).measurableSet (fun x hx => ⟨hx.1,sub hx.2⟩)
    intro x hx
    have z := n x (lt_of_not_ge fun hx' => hx.2 ⟨hx.1.1,hx'⟩)
    apply Finset.sum_eq_zero
    intro i _
    have zi : (fun y => J y i) =ᶠ[𝓝 x] fun _ => 0 :=
      z.mono fun _ h => congrFun h i
    rw [zi.fderiv_eq,fderiv_fun_const]; rfl
  · intro x hx
    rcases le_or_gt (outer x) R with l|l
    · exact hc x ⟨hx.1,l⟩
    · exact contDiffAt_const.congr_of_eventuallyEq (n x l)
  · intro i y
    have z (s : ℝ) (hs : R < |s|) : J (side i s y) = 0 := by
      apply hz _ (lt_of_lt_of_le _ ((norm_le_pi_norm _ i).trans (norm_le_rad _)))
      simpa [sp_apply,side] using hs
    rw [z _ (lt_of_lt_of_le (lt_add_one R) (le_abs_self _)), z _ (by
      rw [Pi.neg_apply,abs_neg]
      exact lt_of_lt_of_le (lt_add_one R) (le_abs_self _))]

lemma cd_outer {x : V 4} {m : ℕ∞ω} (h : 0 < outer x) :
    ContDiffAt ℝ m outer x :=
  (contDiffAt_rad (rad_pos_iff.mp h)).comp x contDiff_sp.contDiffAt

open Real (smoothTransition)

private def β (R d s : ℝ) := smoothTransition ((R - s) / d)

private lemma βcd (R d : ℝ) : ContDiff ℝ 1 (β R d) :=
  (Real.smoothTransition.contDiff (n := 1)).comp ((contDiff_const.sub contDiff_id).div_const _)

private lemma βone {d s : ℝ} (h : 0 < d) (l : d < R - s) : β R d s = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div h).mpr l.le)

private lemma βlimit {n : ℕ} {S : Set (V n)} (k : IsCompact S) {r : V n → ℝ}
    (c : Continuous r) (l : ∀ᵐ y ∂(volume.restrict S), r y < R)
    {f : V n → ℝ} (hf : ContinuousOn f S) :
    Tendsto (fun d => ∫ y in S, β R d (r y) * f y) (𝓝[>] 0) (𝓝 (∫ y in S, f y)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖)
  · exact .of_forall fun d =>
      ((((βcd R d).continuous.comp c).continuousOn.mul hf).integrableOn_compact
        k).aestronglyMeasurable
  · refine .of_forall fun d => .of_forall fun y => ?_
    rw [β,norm_mul,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · exact (hf.integrableOn_compact k).norm
  · filter_upwards [l] with y l
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr l)] with d h
    rw [βone h.1 h.2, one_mul]

private lemma βsign {d : ℝ} (hd : 0 < d) (l : d < R) (x v : V 4)
    (sg : R - d ≤ outer x → 0 ≤ grad outer x ⬝ᵥ v) :
    ContDiffAt ℝ 1 (β R d ∘ outer) x ∧ fderiv ℝ (β R d ∘ outer) x v ≤ 0 := by
  rcases lt_or_ge (outer x) (R - d) with hx | hx
  · have e : β R d ∘ outer =ᶠ[𝓝 x] fun _ => 1 :=
      (continuous_outer.continuousAt.eventually (gt_mem_nhds hx)).mono
        fun y hy => βone hd (lt_sub_comm.mp hy)
    rw [e.fderiv_eq, fderiv_fun_const]
    exact ⟨contDiffAt_const.congr_of_eventuallyEq e, le_rfl⟩
  · have c := cd_outer (m := 1) ((sub_pos.mpr l).trans_le hx)
    have c' := (βcd R d).contDiffAt (x := outer x)
    have m : Antitone (β R d) := fun _ _ h => Real.smoothTransition.monotone (by gcongr)
    refine ⟨c'.comp x c, ?_⟩
    rw [fderiv_comp x (c'.differentiableAt one_ne_zero) (c.differentiableAt one_ne_zero),
      ContinuousLinearMap.comp_apply, ← grad_dot, ← smul_eq_mul (a := grad outer x ⬝ᵥ v)
        (b := 1) |>.trans (mul_one _), map_smul, fderiv_apply_one_eq_deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (sg hx) m.deriv_nonpos

lemma chamber_div (h : a ≤ b) (hr : 0 < R)
    (hc : ∀ x ∈ cylinder R a b, ContDiffAt ℝ 1 J x) {δ : ℝ} (hδ : 0 < δ)
    (sg : ∀ x ∈ cylinder R a b, R - δ < outer x → 0 ≤ grad outer x ⬝ᵥ J x) :
    (∫ y in Residual.ball R, top J b y) - (∫ y in Residual.ball R, top J a y)
      ≤ ∫ x in cylinder R a b, Div J x := by
  have l : ∀ᵐ y ∂(volume.restrict (Residual.ball R)), rad y < R :=
    (Zone.chamber R hr).cell_ae.mono fun _ => (interior_ball hr).mp
  have m : ∀ᵐ x ∂(volume.restrict (cylinder R a b)), outer x < R :=
    (Zone.chamber R hr).ae.mono fun _ hm => (interior_ball hr).mp (interior_slab.mp hm).2
  have t (s : ℝ) (hs : s ∈ Icc a b) :=
    βlimit (show IsCompact (Residual.ball R) from isCompact_rad_le _) continuous_rad l
      (continuousOn_top hc hs)
  apply le_of_tendsto_of_tendsto ((t b ⟨h,le_rfl⟩).sub (t a ⟨le_rfl,h⟩))
    (βlimit compact_cylinder continuous_outer m (continuousOn_div hc))
  filter_upwards [Ioo_mem_nhdsGT hr,Ioo_mem_nhdsGT hδ] with d hd hd'
  let w := β R d ∘ outer
  let H := fun x => w x • J x
  have s x (hx : x ∈ cylinder R a b) :=
    βsign hd.1 hd.2 x (J x)
      (fun hx' => sg x hx ((sub_lt_sub_left hd'.2 R).trans_le hx'))
  have cd x (hx : x ∈ cylinder R a b) : ContDiffAt ℝ 1 H x :=
    (s x hx).1.smul (hc x hx)
  have z x (hx : R < outer x) : H x = 0 := by
    have : w x = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) hd.1.le)
    rw [show H x = w x • J x from rfl,this,zero_smul]
  have f t y : β R d (rad y) * top J t y = top H t y := by
    simp only [top,H,w,Function.comp_apply,outer,sp_tx,Pi.smul_apply,smul_eq_mul]
  simp only [f, ← ball_zero_div h hr cd z]
  apply setIntegral_mono_on ((continuousOn_div cd).integrableOn_compact compact_cylinder)
    ((((βcd R d).continuous.comp continuous_outer).continuousOn.mul
      (continuousOn_div hc)).integrableOn_compact compact_cylinder)
    compact_cylinder.measurableSet
  intro x hx
  rw [show H = fun x => (β R d ∘ outer) x • J x from rfl,
    Gate.currentDiv_smul ((s x hx).1.differentiableAt one_ne_zero)
      ((hc x hx).differentiableAt one_ne_zero)]
  exact add_le_of_nonpos_left (s x hx).2

/-! ## An integrated current estimate

It is enough to majorize the *positive* part of the divergence together
with the initial density. Divergence then gives the same majorant bound
for the total divergence and the final density. All estimates can then
use coercivity pointwise, without uniform constants.
-/

def Zone.repeats {E : Type} (z : Zone) (f : V 4 → E) : Prop :=
  z = .torus → Periodic f

def Zone.collar (z : Zone) (δ : ℝ) (x : V 4) : Prop :=
  match z with
  | .torus => False
  | .chamber R _ => R - δ < outer x

structure Flux (z : Zone) (a b δ : ℝ) (J : V 4 → V 4) : Prop where
  cd : ∀ x ∈ z.box a b, ContDiffAt ℝ 1 J x
  per : z.repeats J
  sign : ∀ x ∈ z.box a b, z.collar δ x → 0 ≤ grad outer x ⬝ᵥ J x
  top_nn : ∀ y ∈ z.cell, 0 ≤ top J b y

variable {z : Zone} {δ : ℝ}

lemma Flux.le (hab : a ≤ b) (hδ : 0 < δ) (h : Flux z a b δ J) :
    (∫ y in z.cell, top J b y) - (∫ y in z.cell, top J a y)
      ≤ ∫ x in z.box a b, Div J x := by
  cases z
  · exact (torus_div hab h.cd (h.per rfl)).ge
  · exact chamber_div hab (by assumption) h.cd hδ h.sign

lemma Flux.abs_le (hab : a ≤ b) (hδ : 0 < δ) (h : Flux z a b δ J) :
    (∫ x in z.box a b, ‖Div J x‖) + (∫ y in z.cell, ‖top J b y‖) ≤
      2 * (∫ x in z.box a b, max (Div J x) 0) + ∫ y in z.cell, top J a y := by
  have c := continuousOn_div h.cd
  have e (t : ℝ) : ‖t‖ = 2 * max t 0 - t := by
    rw [Real.norm_eq_abs,abs_eq_max_neg]; rcases le_total t 0 with l|l
    · rw [max_eq_right l,max_eq_right (by linarith)]; ring
    · rw [max_eq_left l,max_eq_left (by linarith)]; ring
  rw [setIntegral_congr_fun z.cell_compact.measurableSet (g := top J b) (f := fun y => ‖top J b y‖)
    (fun y hy => Real.norm_of_nonneg (h.top_nn y hy))]
  simp only [e]
  rw [integral_sub, integral_const_mul]
  · linarith [h.le hab hδ]
  · exact (continuousOn_const.mul (c.sup continuousOn_const)).integrableOn_compact z.compact
  · exact c.integrableOn_compact z.compact

lemma integral_major {n : ℕ} {D : Hy (Set (V n))} {f : Hy (V n → ℝ)} {B : Hy ℝ}
    (m : Major (volume.restrict D) (fun x A => f x ≲ (B * A)^2)) :
    (∫ x in D, f x) ≲ B^2 := by
  have g : f ≲g[L1 (volume.restrict D)] B^2 :=
    gbound_major_one.mpr (m.mono fun x A h => Budget.bound_base.mpr (by ugrow [h]))
  ugrow [Budget.bound_base.mp g.lintegral]

lemma major_integral {n : ℕ} {D : Hy (Set (V n))} {f : Hy (V n → ℝ)} {B : Hy ℝ}
    (h : Ev (IntegrableOn f D))
    (b : (∫ x in D, ‖f x‖) ≲ B^2) :
    Major (volume.restrict D) (fun x A => f x ≲ (B * A)^2) := by
  have g : f ≲g[L1 (volume.restrict D)] B^2 :=
    GBound.lof_integral (h.mono Integrable.norm) (Budget.bound_base.mpr b)
  exact g.major1.mono fun x A h => by ugrow [Budget.bound_base.mp h]

theorem flux_major {a b δ B : Hy ℝ} {J : Hy (V 4 → V 4)}
    (hab : Ev (a ≤ b)) (hδ : Ev (0 < δ)) (h : Ev (Flux z a b δ J))
    (plus : Major (volume.restrict (z.box a b)) (fun x A => max (Div J x) 0 ≲ (B * A)^2))
    (bot : Major (volume.restrict z.cell) (fun y A => top J a y ≲ (B * A)^2)) :
    Major (volume.restrict (z.box a b)) (fun x A => Div J x ≲ (B * A)^2) ∧
    Major (volume.restrict z.cell) (fun y A => top J b y ≲ (B * A)^2) := by
  have nn : Ev (0 ≤ ∫ x in z.box a b, ‖Div J x‖) :=
    .of_forall (integral_nonneg fun _ => norm_nonneg _)
  have mm : Ev (0 ≤ ∫ y in z.cell, ‖top J b y‖) :=
    .of_forall (integral_nonneg fun _ => norm_nonneg _)
  have l : Ev _ := filter_all _ => (¡h).abs_le ¡hab ¡hδ
  have p := integral_major (f := fun x => max (Div J x) 0) plus
  constructor
  · apply major_integral (h.mono fun h => (continuousOn_div h.cd).integrableOn_compact z.compact)
    ugrow [nn,mm,l,p,integral_major bot]
  · apply major_integral (filter_all _ =>
      (continuousOn_top (¡h).cd ⟨¡hab,le_rfl⟩).integrableOn_compact z.cell_compact)
    ugrow [nn,mm,l,p,integral_major bot]

/-! ## Periodicity and waves -/

def lattice (k : Micro.Λ 3) : V 4 := tx 0 (Micro.grid k)

lemma tx_add_grid (t : ℝ) (y : V 3) (k : Micro.Λ 3) :
    tx t (y + Micro.grid k) = tx t y + lattice k := by
  ext i
  cases i using Fin.cases <;> simp [lattice]

section
variable {E : Type} {f : V 4 → E}

lemma periodic_iff : Periodic f ↔ ∀ x k, f (x + lattice k) = f x := by
  constructor
  · intro h x k
    simpa only [tx_add_grid,tx_sp] using h (x 0) (sp x) k
  · intro h t y k
    simpa only [← tx_add_grid] using h (tx t y) k

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Periodic.fd (h : Periodic f) : Periodic (fderiv ℝ f) := by
  rw [periodic_iff] at *
  intro x k
  rw [← fderiv_comp_add_right, show (fun x => f (x + lattice k)) = f from
    funext fun _ => h _ k]

lemma Periodic.grad (h : Periodic f) : Periodic (SmoothBranching.grad f) :=
  fun t y k => funext fun _ => DFunLike.congr_fun (h.fd t y k) _

lemma Periodic.jet (h : Periodic f) : Periodic (j1 f) :=
  fun t y k => Prod.ext (h t y k) (h.grad t y k)

end

lemma wave_good {a : Mat 4 4} (h : GoodA a) : Gate.GoodWave a :=
  ⟨h.1, by rw [h.2]; norm_num⟩

lemma temporal [Gate.StressAPI] {a : Mat 4 4} (h : GoodA a) {n : V 4}
    (l : n ⬝ᵥ (a *ᵥ n) < 0) (s : (a *ᵥ n) 0 < 0) : (Gate.waveCone a).temporal n := by
  rw [(Gate.StressAPI.good (wave_good h)).temporal_iff, Gate.waveCone,
    Cone.ofSlice_g, Matrix.nonsing_inv_nonsing_inv a (isUnit_iff_ne_zero.mpr h.1.det_ne),
    Cone.ofSlice_time,bil_neg_neg,h.1.bil_lower,Pi.neg_apply,neg_pos]
  exact ⟨l,s⟩

/-- Weight on a current. -/
def w (ε : ℝ) (x : V 4) := Real.exp (ε * x 0)
def withWeight (ε : ℝ) (J : V 4 → V 4) (x : V 4) := w ε x ^ 2 • J x

lemma w_pos (ε : ℝ) (x : V 4) : 0 < w ε x := Real.exp_pos _
lemma w_cd (ε : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (w ε) :=
  (contDiff_const.mul (contDiff_apply ..)).exp

def rateDiv (ε : ℝ) (J : V 4 → V 4) (x : V 4) := Div J x + 2 * ε * J x 0

lemma div_weight (ε : ℝ) {x : V 4} (h : ContDiffAt ℝ 1 J x) :
    Div (withWeight ε J) x = w ε x ^ 2 * rateDiv ε J x := by
  have c := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
    (x := x)
  have d := ((c.const_mul ε).exp.pow 2)
  change HasFDerivAt (fun x => w ε x ^ 2) _ x at d
  unfold withWeight rateDiv
  rw [Gate.currentDiv_smul d.differentiableAt (h.differentiableAt one_ne_zero),
    d.fderiv]
  simp [smul_apply,w]
  ring

lemma Flux.weighted (h : Flux z a b δ J) (ε : ℝ) :
    Flux z a b δ (withWeight ε J) where
  cd x hx := ((w_cd ε).contDiffAt.pow 2).smul (h.cd x hx)
  per he t y k := by
    change withWeight ε J (tx t (y + Micro.grid k)) = withWeight ε J (tx t y)
    simp only [withWeight,w,tx_zero]
    exact congrArg (_ • ·) (h.per he t y k)
  sign x hx s := by
    rw [withWeight,dotProduct_smul]
    exact mul_nonneg (sq_nonneg _) (h.sign _ hx s)
  top_nn y hy := mul_nonneg (sq_nonneg _) (h.top_nn y hy)

variable {a b δ ε B : Hy ℝ} {J : Hy (V 4 → V 4)}

lemma amp_sq {u v A : Hy ℝ} {x : Hy (V 4)}
    (h : Ev (u = w ε x ^ 2 * v)) :
    (u ≲ (B * A)^2) ↔ (v ≲ (B * amplitude ε x A)^2) := by
  change _ ↔ (v ≲ (B * (A / w ε x))^2)
  have p : Ev (0 < w ε x) := .of_forall (w_pos ..)
  constructor <;> intro h' <;> ugrow [h,p,h']

lemma Zone.on (z : Zone) (a b : Hy ℝ) :
    Major (volume.restrict (z.box a b)) (fun x _ => Ev (x ∈ z.box a b)) :=
  major_on (filter_all _ => z.compact)

lemma Zone.onCell (z : Zone) :
    Major (volume.restrict z.cell) (fun y _ => Ev (y ∈ z.cell)) :=
  Major.restrict_mem (.of_forall z.cell_compact.measurableSet)

theorem rate_major
    (hab : Ev (a ≤ b)) (hδ : Ev (0 < δ)) (h : Ev (Flux z a b δ J))
    (plus : Major (volume.restrict (z.box a b))
      (fun x A => max (rateDiv ε J x) 0 ≲ (B * amplitude ε x A)^2))
    (bot : Major (volume.restrict z.cell)
      (fun y A => top J a y ≲ (B * amplitude ε (tx a y) A)^2)) :
    Major (volume.restrict (z.box a b))
      (fun x A => rateDiv ε J x ≲ (B * amplitude ε x A)^2) ∧
    Major (volume.restrict z.cell)
      (fun y A => top J b y ≲ (B * amplitude ε (tx b y) A)^2) := by
  refine (fun ⟨m,n⟩ => ?_) (flux_major (B := B) hab hδ (h.mono fun h => h.weighted ε) ?_ ?_)
  · majorize [z.on a b,plus] with x A hx b
    refine (amp_sq ?_).mpr b
    filter_upwards [h,hx] with i h hx
    rw [div_weight _ (h.cd x hx),mul_max_of_nonneg _ _ (sq_nonneg _),mul_zero]
  · majorize [bot] with y A b
    exact (amp_sq (.of_forall rfl)).mpr b
  · constructor
    · majorize [z.on a b,m] with x A hx m
      exact (amp_sq (filter_all _ => div_weight _ ((¡h).cd x ¡hx))).mp m
    · majorize [n] with y A n
      exact (amp_sq (u := top (withWeight ε J) b y) (.of_forall rfl)).mp n

/-- Energy estimate on one slice. -/
def Slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : Zone) (ε t : Hy ℝ) (f : Hy (V 4 → E)) (B : Hy ℝ) : Prop :=
  (fun y => weight ε f (tx t y)) ≲g[L2 (volume.restrict z.cell)] B

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t : Hy ℝ} {f : Hy (V 4 → E)}

lemma Slice.trans {C : Hy ℝ} (h : Slice z ε t f B) (l : B ≲ C) :
    Slice z ε t f C :=
  GBound.trans h (Budget.bound_base.mpr l)

lemma slice_iff :
    Slice z ε t f B ↔ Major (volume.restrict z.cell)
      (fun y A => ‖f (tx t y)‖ ≲ B * amplitude ε (tx t y) A) := by
  rw [Slice,gbound_major_two]
  simp only [weight_norm,amplitude,tx_zero]
  constructor <;> intro h <;> majorize [h] with y A h <;>
    ugrow [h, show Ev (0 < Real.exp (ε*t)) from .of_forall (Real.exp_pos _)]

alias ⟨Slice.point, Slice.of_point⟩ := slice_iff

lemma Slice.zero (h : Ev (∀ y ∈ z.cell, f (tx t y) = 0)) :
    Slice z ε t f B := by
  apply Slice.of_point
  majorize [z.onCell] with y A hy
  have l : Ev (‖f (tx t y)‖ = 0) := filter_all _ => norm_eq_zero.mpr ((¡h) _ ¡hy)
  ugrow [l]

end

/-! ## Energy with arbitrary exponential rates bounded above -/

variable {ι : Type} [Fintype ι]

/-- Hyperbolic medium on the slab (no potential bound). -/
structure Hall (z : Zone) (a b : Hy ℝ) (P : Hy (Coeff ι)) : Prop where
  le : Ev (a ≤ b)
  per : Ev (z.repeats P)
  base : ∀ x : Hy (V 4), Ev (x ∈ z.box a b) → Substrate P x

/-- The lateral wall is outflow, or the trial wave is absent. -/
def Shore (z : Zone) (a b : Hy ℝ) (P : Hy (Coeff ι)) (u : Hy (Field ι)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x : Hy (V 4), Ev (x ∈ z.box a b ∧ z.collar δ x) →
    Ev (j1 u x = 0) ∨ Outflow ((P x).a) (grad outer x)

/-- Admissible wave on the slab. -/
structure Plays (z : Zone) (a b : ℝ) (u : Field ι) : Prop where
  cd : ∀ x ∈ z.box a b, ContDiffAt ℝ 2 u x
  per : z.repeats u

variable {P : Hy (Coeff ι)} {u : Hy (Field ι)}

lemma Shore.torus : Shore .torus a b P u := by
  refine ⟨1, zero_lt_one, fun _ hx => False.elim ?_⟩
  obtain ⟨_,_,f⟩ := hx.exists
  exact f

lemma Plays.cont {a b : ℝ} {u : Field ι} (hu : Plays z a b u) :
    ContinuousOn (j1 u) (z.box a b) :=
  fun x hx => (j1_cd (m := 1) (hu.cd x hx) le_rfl).continuousAt.continuousWithinAt

lemma Plays.pay (hu : Ev (Plays z a b u)) (ε : Hy ℝ) :
    Pay ε (z.box a b) (j1 u) (cost ε (z.box a b) (j1 u)) :=
  Pay.self _ (filter_all _ => z.compact) (hu.mono Plays.cont)

lemma play_at (hu : Ev (Plays z a b u)) {x : Hy (V 4)} (hx : Ev (x ∈ z.box a b)) :
    Ev (ContDiffAt ℝ 2 u x) :=
  filter_all _ => (¡hu).cd x ¡hx

lemma Substrate.cd_a {x : Hy (V 4)} (h : Substrate P x) :
    Ev (ContDiffAt ℝ 1 (principal P) x) :=
  h.cd.mono fun c => (c.of_le (by decide : 1 ≤ high)).fst

def energy (P : Coeff ι) := Core.energyCurrent (E := ι → ℝ) (principal P)

namespace Hall

variable [Gate.StressAPI]

lemma local_energy (h : Hall z a b P) (hu : Ev (Plays z a b u))
    (x : Hy (V 4)) (hx : Ev (x ∈ z.box a b)) :
    Ev (0 ≤ energy P u x 0) ∧
    energy P u x 0 ≐ ‖j1 u x‖ ^ 2 ∧
    Div (energy P u) x ≲ ‖j1 u x‖ * (‖j1 u x‖ + ‖principalOp P u x‖) := by
  have b := h.base x hx
  obtain ⟨m,hm,hn⟩ := b.sound.limit
  exact Core.energyCurrent_est b.cd_a (play_at hu hx)
    (b.sound.good.mono fun g => g.1.isSymm) (wave_good hm) hn b.grad_a

lemma flux (h : Hall z a b P) (hu : Ev (Plays z a b u))
    (shore : Shore z a b P u) :
    ∃ d : ℝ, 0 < d ∧ Ev (Flux z a b d (energy P u)) := by
  obtain ⟨d,hd,r⟩ := shore
  refine ⟨d,hd,?_⟩
  have q : Ev (∀ x ∈ z.box a b, ContDiffAt ℝ 1 (energy P u) x ∧
      0 ≤ energy P u x 0 ∧
      (z.collar d x → 0 ≤ grad outer x ⬝ᵥ energy P u x)) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have b := h.base x hx
    refine ev_and.mpr ⟨(filter_all _ => Core.energyCurrent_cd ¡b.cd_a ¡(play_at hu hx)),
      ev_and.mpr ⟨(h.local_energy hu x hx).1, ev_imp.mpr fun l => ?_⟩⟩
    rcases r x (ev_and.mpr ⟨hx,l⟩) with v|o
    · exact v.mono fun e => by rw [energy, Core.energyCurrent_zero e, dotProduct_zero]
    filter_upwards [b.sound.good,o.timelike,o.sign] with i g t s
    exact (temporal g t s).mono _
      (Gate.StressAPI.causal (wave_good g) Core.fiber_pos _)
  filter_upwards [q,h.le,h.per,hu] with i q l p u'
  refine ⟨fun x hx => (q x hx).1, ?_, fun x hx => (q x hx).2.2,
    fun y hy => (q (tx b y) (tx_slab.mpr ⟨⟨l,le_rfl⟩,hy⟩)).2.1⟩
  intro e t y k
  dsimp only [energy,Core.energyCurrent,principal]
  exact congrArg₂ (fun (a : LC ι ℝ) j => Gate.stress a.a (Core.fiber (ι → ℝ)) j)
    (p e t y k) ((u'.per e).jet t y k)

theorem estimate (h : Hall z a b P) (hu : Ev (Plays z a b u))
    (shore : Shore z a b P u)
    (rate : max ε 0 ≲ 1)
    (jet : Pay ε (z.box a b) (j1 u) B)
    (wave : Pay ε (z.box a b) (principalOp P u) B)
    (init : Slice z ε a (j1 u) B) :
    Slice z ε b (j1 u) B ∧ √|ε| * cost ε (z.box a b) (j1 u) ≲ B := by
  obtain ⟨d,hd,f⟩ := h.flux hu shore
  refine (fun ⟨m,n⟩ => ?_) (rate_major (ε := ε) (B := B) h.le (.of_forall hd) f ?_ ?_)
  · majorize [z.on a b,jet.point,wave.point] with x A hx j v
    obtain ⟨p,c,l⟩ := h.local_energy hu x hx
    unfold rateDiv
    have e : Ev (max (Div (energy P u) x + 2 * ε * energy P u x 0) 0 ≤
        |Div (energy P u) x| + 2 * max ε 0 * energy P u x 0) := by
      filter_upwards [p] with i p
      exact max_le (add_le_add (le_abs_self _) (by gcongr; exact le_max_left ..))
        (add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg zero_le_two
          (le_max_right ..)) p))
    have nn : Ev (0 ≤ max (Div (energy P u) x + 2 * ε * energy P u x 0) 0) :=
      .of_forall (le_max_right ..)
    ugrow [rate,c,l,j,v,e,nn]
  · majorize [z.onCell,init.point] with y A hy i
    have c := h.local_energy hu (tx a y)
      (filter_all _ => tx_slab.mpr ⟨⟨le_rfl,¡h.le⟩,¡hy⟩)
    unfold top
    ugrow [c.2.1,i]
  constructor
  · apply Slice.of_point
    majorize [z.onCell,n] with y A hy n
    have c := h.local_energy hu (tx b y)
      (filter_all _ => tx_slab.mpr ⟨⟨¡h.le,le_rfl⟩,¡hy⟩)
    unfold top at n
    ugrow [c.2.1,n]
  · have k : Pay ε (z.box a b) (j1 u) (B / (1 + √|ε|)) := by
      apply Pay.of_point
      majorize [z.on a b,m,jet.point,wave.point] with x A hx m j v
      obtain ⟨p,c,l⟩ := h.local_energy hu x hx
      unfold rateDiv at m
      ugrow [c,l,m,j,v]
    ugrow [k.cost]

end Hall

open Residual (Echo)
local notation "Op" => Residual.op

lemma val_jet (u : Hy (Field ι)) (x : Hy (V 4)) : ‖u x‖ ≲ ‖j1 u x‖ :=
  by
    have l : Ev (‖u x‖ ≤ ‖j1 u x‖) := .of_forall (norm_fst_le (j1 u x))
    ugrow [l]

lemma grad_jet (u : Hy (Field ι)) (x : Hy (V 4)) : ‖grad u x‖ ≲ ‖j1 u x‖ := by
  have l : Ev (‖grad u x‖ ≤ ‖j1 u x‖) := .of_forall (norm_snd_le (j1 u x))
  ugrow [l]

lemma Pay.val {D : Hy (Set (V 4))} (h : Pay ε D (j1 u) B) : Pay ε D u B := by
  apply Pay.of_point
  majorize [h.point] with x A h
  ugrow [h,val_jet u x]

/-- Potential size on the displacement support. -/
def charge (z : Zone) (a b : Hy ℝ) (P : Hy (Coeff ι)) (u : Hy (Field ι)) (C : Hy ℝ) :=
  ∀ x : Hy (V 4), Ev (x ∈ z.box a b) → Ev (u x ≠ 0) → ‖(P x).c‖ ≲ C

variable {C r : Hy ℝ} {e : Hy (Echo ι)}

lemma principal_pay
    (hb : ∀ x : Hy (V 4), Ev (x ∈ z.box a b) → ‖(P x).b‖ ≲ 1)
    (hc : charge z a b P u C)
    (jet : Pay ε (z.box a b) (j1 u) r) (jr : r ≲ B) (cr : C*r ≲ B)
    (err : Pay ε (z.box a b) (Op P e u) B)
    (delay : Pay ε (z.box a b) (e u) B) :
    Pay ε (z.box a b) (principalOp P u) B := by
  apply Pay.of_point
  majorize [z.on a b,jet.point,err.point,delay.point] with x A hx j f d
  have n : Ev (‖wc P u x‖ ≤ ‖Op P e u x‖ + ‖e u x‖) := by
    apply Ev.of_forall
    intro
    simpa [Residual.op] using norm_sub_le (Op P e u x) (e u x)
  have v : ‖(P x).c‖ * ‖u x‖ ≲ B * amplitude ε x A := by
    by_cases l : Ev (u x = 0)
    · have hl : Ev (‖u x‖ = 0) := l.mono (fun e => norm_eq_zero.mpr e)
      ugrow [hl]
    · ugrow [hc x hx (ev_not.mpr l),cr,val_jet u x,j]
  change ‖wavePrincipal (P x).a u x‖ ≲ _
  ugrow [Core.wavePrincipal_est P u x,v,hb x hx,grad_jet u x,j,jr,n,f,d]

def Lag (z : Zone) (a b ε : Hy ℝ) (e : Hy (Echo ι)) (u : Hy (Field ι)) :=
  ∀ r : Hy ℝ, Pay ε (z.box a b) u r → Pay ε (z.box a b) (e u) r

lemma Lag.null : Lag z a b ε 0 u := by
  intro r hr
  apply Pay.of_point
  simp only [Pi.zero_apply,norm_zero]
  exact Major.of_forall (fun _ _ => by ugrow [])

@[simp] lemma op_zero (P : Coeff ι) (u : Field ι) : Op P 0 u = wc P u :=
  funext fun _ => add_zero _

namespace Hall

variable [Gate.StressAPI]

lemma op_estimate (h : Hall z a b P) (hu : Ev (Plays z a b u))
    (shore : Shore z a b P u)
    (rate : max ε 0 ≲ 1) (hc : charge z a b P u C)
    (jet : Pay ε (z.box a b) (j1 u) r) (jr : r ≲ B) (cr : C*r ≲ B)
    (lag : Lag z a b ε e u)
    (err : Pay ε (z.box a b) (Op P e u) B)
    (init : Slice z ε a (j1 u) B) :
    Slice z ε b (j1 u) B ∧ √|ε| * cost ε (z.box a b) (j1 u) ≲ B :=
  h.estimate hu shore rate (jet.trans jr) (principal_pay (fun x hx => (h.base x hx).b)
    hc jet jr cr err ((lag r jet.val).trans jr)) init

lemma rapid (h : Hall z a b P) (hu : Ev (Plays z a b u))
    (shore : Shore z a b P u)
    (neg : Ev (ε ≤ 0)) (fast : 1 ≺ ε) (small : C ≺ √|ε|)
    (hc : charge z a b P u C)
    (lag : Lag z a b ε e u)
    (err : Pay ε (z.box a b) (Op P e u) B)
    (init : Slice z ε a (j1 u) B) :
    Slice z ε b (j1 u) B ∧ Tiny ε (z.box a b) (j1 u) B := by
  let q : Hy ℝ := cost ε (z.box a b) (j1 u)
  let r : Hy ℝ := |B| + |q| + |C*q|
  have l : B ≲ r := by unfold r; ugrow []
  have jet : Pay ε (z.box a b) (j1 u) q := Plays.pay hu _
  have rate : max ε 0 ≲ 1 := by
    ugrow [show Ev (max ε 0 = 0) from neg.mono (fun l => max_eq_right l)]
  obtain ⟨s,c⟩ := h.op_estimate hu shore rate hc jet
    (by unfold r; ugrow []) (by unfold r; ugrow []) lag (err.trans l) (init.trans l)
  change √|ε| * q ≲ |B| + |q| + |C*q| at c
  exact ⟨s.trans (by unfold r; ugrow [small,fast,c]),
    jet.tiny (by ugrow [small,fast,c])⟩

end Hall

/-! ## Residual bootstrap -/

section

structure Trial (z : Zone) (a b : ℝ) (S : Set (V 4)) (u : Field ι)
    : Prop extends Plays z a b u where
  init : ∀ x ∈ z.box a b, x 0 = a → j1 u x = 0
  vanishes : ∀ x ∈ z.box a b, x ∉ S → u x = 0

variable {a b : ℝ} {S : Set (V 4)} {u v : Field ι}

lemma Plays.diff (h : Plays z a b u) {x} (hx : x ∈ z.box a b) :
    DifferentiableAt ℝ u x := (h.cd _ hx).differentiableAt (by decide)

lemma Plays.sub (hu : Plays z a b u) (hv : Plays z a b v) : Plays z a b (u - v) where
  cd x hx := (hu.cd x hx).sub (hv.cd x hx)
  per e t y k := congrArg₂ (· - ·) (hu.per e t y k) (hv.per e t y k)

lemma Plays.add (hu : Plays z a b u) (hv : Plays z a b v) : Plays z a b (u + v) where
  cd x hx := (hu.cd x hx).add (hv.cd x hx)
  per e t y k := congrArg₂ (· + ·) (hu.per e t y k) (hv.per e t y k)

lemma Trial.add (hu : Trial z a b S u) (hv : Trial z a b S v) :
    Trial z a b S (u + v) where
  toPlays := hu.toPlays.add hv.toPlays
  init x hx h := by
    rw [j1_add (hu.diff hx) (hv.diff hx),hu.init x hx h,hv.init x hx h,add_zero]
  vanishes x hx h := by
    rw [Pi.add_apply,hu.vanishes x hx h,hv.vanishes x hx h,add_zero]

lemma Trial.smul (hu : Trial z a b S u) (r : ℝ) : Trial z a b S (r • u) where
  cd x hx := (hu.cd x hx).const_smul r
  per e t y k := congrArg (r • ·) (hu.per e t y k)
  init x hx h := by rw [j1_const_smul,hu.init x hx h,smul_zero]
  vanishes x hx h := by rw [Pi.smul_apply,hu.vanishes x hx h,smul_zero]

lemma Trial.sub (hu : Trial z a b S u) (hv : Trial z a b S v) :
    Trial z a b S (u - v) := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ v]
  exact hu.add (hv.smul _)

lemma Trial.germ (hu : Trial z a b S u) (c : IsClosed S) {x : V 4}
    (hx : x ∈ interior (z.box a b)) (n : x ∉ S) :
    u =ᶠ[𝓝 x] 0 := by
  filter_upwards [mem_interior_iff_mem_nhds.mp hx,c.isOpen_compl.mem_nhds n]
    with y hy ny using hu.vanishes _ hy ny

lemma Trial.off (hu : Trial z a b S u) (c : IsClosed S) (lt : a < b) {x : V 4}
    (hx : x ∈ z.box a b) (n : x ∉ S) : j1 u x = 0 := by
  have i : x ∈ closure (interior (z.box a b)) := (z.regular lt).symm ▸ hx
  by_contra h
  obtain ⟨y, hy, ny, e⟩ := ((mem_closure_iff_frequently.mp i).and_eventually
    ((c.isOpen_compl.eventually_mem n).and
      ((j1_cd (m:=1) (hu.cd x hx) le_rfl).continuousAt.eventually_ne h))).exists
  exact e (by rw [j1_congr (hu.germ c hy ny), j1_zero])

structure Law (z : Zone) (a b : ℝ) (S : Set (V 4)) (e : Echo ι) : Prop where
  maps : ∀ u, Trial z a b S u →
    ContinuousOn (e u) (z.box a b) ∧ ∀ x ∈ z.box a b, x ∉ S → e u x = 0
  add : ∀ u v, Trial z a b S u → Trial z a b S v →
    EqOn (e (u + v)) (e u + e v) (z.box a b)
  smul : ∀ (r : ℝ) u, Trial z a b S u →
    EqOn (e (r • u)) (r • e u) (z.box a b)

variable {P : Coeff ι} {e : Echo ι}

lemma Law.null : Law z a b S (0 : Echo ι) where
  maps _ _ := ⟨continuousOn_const,fun _ _ _ => rfl⟩
  add _ _ _ _ _ _ := (add_zero _).symm
  smul _ _ _ _ _ := by simp

lemma Law.op_add (h : Law z a b S e)
    (hu : Trial z a b S u) (hv : Trial z a b S v) {x}
    (hx : x ∈ z.box a b) :
    Op P e (u+v) x = Op P e u x + Op P e v x := by
  unfold Residual.op
  rw [wc_add _ (hu.cd _ hx) (hv.cd _ hx),h.add _ _ hu hv hx,Pi.add_apply]
  exact add_add_add_comm ..

lemma Law.stable (h : Law z a b S e) (c : IsClosed S)
    (cd : ∀ x ∈ z.box a b, ContDiffAt ℝ high P x) :
    Stable (Trial z a b S) (z.box a b) S j1 (Op P e) := by
  have cont u (hu : Trial z a b S u) : ContinuousOn (Op P e u) (z.box a b) := by
    refine ContinuousOn.add (f := wc P u) (fun x hx => ?_) (h.maps _ hu).1
    exact (wc_cd ((cd x hx).of_le (by decide : 0 ≤ high)) (hu.cd x hx)
      (zero_add _).le).continuousAt.continuousWithinAt
  refine ⟨z.compact,fun _ hu => hu.cont,cont,?_,?_,?_⟩
  · intro u hu r
    refine ⟨hu.smul r,fun _ _ => j1_const_smul r,fun x hx => ?_⟩
    simp only [Residual.op,h.smul r u hu hx,wc_const_smul,Pi.smul_apply,smul_add]
  · intro u v hu hv
    refine ⟨hu.sub hv,fun _ hx => j1_sub (hu.diff hx) (hv.diff hx),fun x hx => ?_⟩
    rw [Pi.sub_apply,eq_sub_iff_add_eq,← h.op_add (hu.sub hv) hv hx,sub_add_cancel]
  · intro u hu
    filter_upwards [z.ae] with x hx n
    by_contra l
    have co := (cont _ hu x (interior_subset hx)).continuousAt
      (mem_interior_iff_mem_nhds.mp hx)
    apply n
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [isOpen_interior.mem_nhds hx,co.eventually_ne l] with y hy ly
    by_contra ny
    exact ly (by
      rw [Residual.op,wc_congr rfl (hu.germ c hy ny),wc_zero,
        (h.maps _ hu).2 y (interior_subset hy) ny,add_zero])

end

variable {S : Hy (Set (V 4))}

/-- Hypotheses for recovering the estimate with the large potential.
The last field is the *approximate* inverse on smooth tests. -/
structure Route (s : Scale) (z : Zone) (a b : Hy ℝ) (P : Hy (Coeff ι))
    (S : Hy (Set (V 4))) (e : Hy (Echo ι)) (ε : Hy ℝ) : Prop extends Hall z a b P where
  shore : ∀ u : Hy (Field ι), Ev (Trial z a b S u) → Shore z a b P u
  closed : Ev (IsClosed S)
  size : ∀ x : Hy (V 4), Ev (x ∈ z.box a b ∧ x ∈ S) → ‖(P x).c‖ ≲ s.K^2
  rate : max ε 0 ≲ 1
  law : Ev (Law z a b S e)
  bounded : ∀ u : Hy (Field ι), Ev (Trial z a b S u) → Lag z a b ε e u
  fast : ∀ u : Hy (Field ι), Ev (Trial z a b S u) → Lag z a b (-(s.K^10)) e u
  solves : ∀ f : Hy (Field ι), Ev (Residual.Force S f) → Pay ε (z.box a b) f 1 →
    ∃ u : Hy (Field ι), Ev (Trial z a b S u) ∧
      Pay ε (z.box a b) (j1 u) s.K ∧ Tiny ε (z.box a b) (Op P e u - f) 1

namespace Route

variable {s : Scale} (h : Route s z a b P S e ε) (hu : Ev (Trial z a b S u))

include h hu

lemma charged : charge z a b P u (s.K^2) :=
  fun x hx n => h.size x (filter_all _ => ⟨¡hx,by
    by_contra l; exact (¡n) ((¡hu).vanishes x ¡hx l)⟩)

lemma initial (η r : Hy ℝ) : Slice z η a (j1 u) r :=
  Slice.zero (filter_all _ => fun _ hy =>
    (¡hu).init _ (tx_slab.mpr ⟨⟨le_rfl,¡h.le⟩,hy⟩) rfl)

omit hu in
lemma stable : Ev (Stable (Trial z a b S) (z.box a b) S j1 (Op P e)) := by
  have c : Ev (∀ x ∈ z.box a b, ContDiffAt ℝ high P x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (h.base x hx).cd
  exact filter_all _ => (¡h.law).stable ¡h.closed ¡c

variable [Gate.StressAPI]

lemma rough :
    cost (-(s.K^10)) (z.box a b) (j1 u) ≲ cost (-(s.K^10)) (z.box a b) (Op P e u) := by
  have pay := Pay.self (-(s.K^10))
    (h.stable.mono Stable.compact) (filter_all _ => (¡h.stable).cL _ ¡hu)
  have neg : Ev (-(s.K^10) ≤ 0) := .of_forall (neg_nonpos.mpr (by positivity))
  exact (h.toHall.rapid (hu.mono Trial.toPlays) (h.shore _ hu) neg (by ugrow [s.K_sub]) (by ugrow [s.K_sub])
    (h.charged hu) (h.fast _ hu) pay (h.initial hu _ _)).2.pay.cost

/-- Weighted spacetime and endpoint low-energy bounds. -/
theorem estimate (err : Pay ε (z.box a b) (Op P e u) B) :
    Pay ε (z.box a b) (j1 u) (s.K * B) ∧ Slice z ε b (j1 u) (s.K^3 * B) := by
  have l := weighted_bootstrap s h.stable _ _ _ (fun _ hv => h.rough hv) h.solves u hu
  have plays := hu.mono Trial.toPlays
  have jet : Pay ε (z.box a b) (j1 u) (s.K * B) :=
    (Plays.pay plays ε).trans (by ugrow [l,err.cost])
  exact ⟨jet, (h.toHall.op_estimate plays (h.shore _ hu) h.rate (h.charged hu) jet
    (by ugrow [s.K_sub]) (by ugrow []) (h.bounded _ hu)
    (err.trans (by ugrow [s.K_sub])) (h.initial hu _ _)).1⟩

end Route

lemma fill_box {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {rel : Hy ℝ → Hy ℝ → Prop} {D : Hy (Set (V 4))} {f : Hy (V 4 → E)}
    (closed : Ev (IsClosed S)) (sub : Ev (S ⊆ D))
    (g : GBound rel (L2 (volume.restrict D)) (weight ε f) r)
    (zero : Ev (∀ x ∈ interior (z.box a b), x ∉ S → f x = 0)) :
    GBound rel (L2 (volume.restrict (z.box a b))) (weight ε f) r := by
  apply (((g.lsubset sub).lindicator (closed.mono IsClosed.measurableSet)).lrestrict).lcongr
  filter_upwards [zero] with i zero
  filter_upwards [z.ae] with x hx
  by_cases l : x ∈ S
  · exact indicator_of_mem l _
  · rw [indicator_of_notMem l,weight,zero x hx l,smul_zero]

/-! ## Correcting the potential -/

lemma wc_replace (P : Coeff ι) (c : V 4 → Matrix ι ι ℝ) (u : Field ι) (x : V 4) :
    wc P u x = wc (Residual.replace P c) u x - ((P x).c - c x) *ᵥ u x := by
  rw [Matrix.sub_mulVec]
  dsimp [wc,LC.resid,LC.lower,Residual.replace,j2,j1,LC.a,LC.b,LC.c]
  abel

def gap (P : Coeff ι) (K : ℝ) (g : Glass ι) (c : V 4 → Matrix ι ι ℝ)
    (u : Field ι) (x : V 4) : ι → ℝ :=
  ((P x).c - g.spike K x - c x) *ᵥ u x

lemma amend_id (P : Coeff ι) (K : ℝ) (g : Glass ι) (c : V 4 → Matrix ι ι ℝ)
    (u v : Field ι) (x : V 4) :
    wc P u x + wc P v x - wc (Residual.replace P c) u x =
      defect K P g u v x - gap P K g c u x := by
  rw [wc_replace P c u x,defect,gap]
  simp only [Matrix.sub_mulVec]
  abel

variable {s : Scale} {g : Hy (Glass ι)} {c : Hy (V 4 → Matrix ι ι ℝ)}
  {f v : Hy (Field ι)}

lemma Lag.tiny (lag : Lag z a b ε e u) (h : Tiny ε (z.box a b) u B) :
    Tiny ε (z.box a b) (e u) B := by
  obtain ⟨r,g,l⟩ := h
  exact (lag r (GBound.of_ball g)).tiny (Budget.little_base.mp l)

lemma amend_trial (hu : Ev (Trial z a b S u)) (hv : Ev (Trial z a b S v))
    (law : Ev (Law z a b S e))
    (eqn : Ev (EqOn (Op (Residual.replace P c) e u) f (z.box a b)))
    (ju : Pay ε (z.box a b) (j1 u) 1)
    (jv : Pay ε (z.box a b) (j1 v) s.K)
    (err : Tiny ε (z.box a b) (defect s.K P g u v) 1)
    (del : Tiny ε (z.box a b) (e v) 1)
    (gap : Tiny ε (z.box a b) (gap P s.K g c u) 1) :
    ∃ w : Hy (Field ι), Ev (Trial z a b S w) ∧
      Pay ε (z.box a b) (j1 w) s.K ∧ Tiny ε (z.box a b) (Op P e w - f) 1 := by
  refine ⟨u+v,(filter_all _ => (¡hu).add ¡hv),?_,?_⟩
  · apply (GBound.ladd (ju.trans (t := s.K) (by ugrow [s.K_sub])) jv).lcongr
    filter_upwards [hu,hv] with i hu hv
    filter_upwards [z.ae] with x hx
    simp only [weight,j1_add (hu.diff (interior_subset hx))
      (hv.diff (interior_subset hx)),smul_add]
  · apply ((GBound.lsub err gap).ladd del).lcongr
    filter_upwards [hu,hv,law,eqn] with i hu hv law eqn
    filter_upwards [z.ae] with x hx
    have h := interior_subset hx
    simp only [Pi.sub_apply,weight,← smul_sub,← smul_add,
      ← eqn h,law.op_add hu hv h,← amend_id]
    unfold Residual.op
    congr 1
    abel

lemma Lit.size {x : Hy (V 4)} {strict : Prop} (h : Lit s P g x strict) : ‖(P x).c‖ ≲ s.K^2 := by
  have est : Ev (‖g.spike s.K x‖ ≤ |s.K| * (‖g.D x‖ * ‖g.μ x‖)) := by
    apply Ev.of_forall
    intro
    rw [Glass.spike,norm_smul,Real.norm_eq_abs]
    gcongr
    apply (Matrix.norm_le_iff (by positivity)).mpr
    intro i j
    rw [Matrix.vecMulVec_apply,norm_mul]
    gcongr <;> exact norm_le_pi_norm _ _
  have l : Ev (‖(P x).c‖ ≤ ‖(P x).c - g.spike s.K x‖ + ‖g.spike s.K x‖) :=
    .of_forall (norm_le_norm_sub_add ..)
  by_cases r : Ev (1 < g.r x)
  · have d : Ev (‖g.D x‖ = 0) :=
      filter_all _ => norm_eq_zero.mpr ((¡h.power.support) ¡r).2
    ugrow [d,l,est,s.K_sub,h.power.potential]
  · have b := h.geo.beam ((ev_not.mpr r).mono fun h => lt_of_le_of_lt
      (le_of_not_gt h) (by norm_num))
    have m : Ev (‖g.μ x‖ ≤ ‖j2 g.μ x‖) :=
      .of_forall ((norm_fst_le (j1 g.μ x)).trans (norm_fst_le (j2 g.μ x)))
    have m' := b.μ
    have d := h.power.D
    unfold H at m'
    unfold small at d
    ugrow [l,m,m',d,est,s.K_sub,s.K_pos,h.power.potential]

/-! ## Application to the retarded problem -/

namespace Residual

def core (R a b : ℝ) (σ : V 4 → ℝ) : Set (V 4) :=
  {x | x ∈ cylinder R a b ∧ 0 ≤ σ x}

variable (hr : 0 < R)

section
variable {a b : ℝ} {σ : V 4 → ℝ} {u : Field ι}

lemma core_closed (c : ContinuousOn σ (cylinder R a b)) : IsClosed (core R a b σ) :=
  c.preimage_isClosed_of_isClosed compact_cylinder.isClosed isClosed_Ici

lemma core_sub : core R a b σ ⊆ active R a b σ :=
  fun _ h => ⟨h.1, (show (-1:ℝ) ≤ 0 by norm_num).trans h.2⟩

lemma cyl_extend : cylinder R a b ⊆ cylinder R a (b+1) :=
  fun _ h => ⟨⟨h.1.1,h.1.2.trans (lt_add_one b).le⟩,h.2⟩

lemma active_extend : active R a b σ ⊆ active R a (b+1) σ :=
  fun _ h => ⟨cyl_extend h.1,h.2⟩

lemma test_trial :
    Test R a b σ u ↔ Trial (.chamber R hr) a b (core R a b σ) u :=
  ⟨fun t => ⟨⟨t.cd,fun e => by cases e⟩, t.init, fun x hx n =>
      t.vanishes x hx (lt_of_not_ge fun p => n ⟨hx,p⟩)⟩,
    fun t => ⟨t.cd,fun x hx l => t.vanishes x hx (fun c => not_le_of_gt l c.2), t.init⟩⟩

lemma Test.restrict (t : Test R a (b+1) σ u) : Test R a b σ u :=
  ⟨fun x hx => t.cd x (cyl_extend hx), fun x hx => t.vanishes x (cyl_extend hx),
    fun x hx => t.init x (cyl_extend hx)⟩

lemma Suitable.law {e : Echo ι} (h : Suitable R a b σ e) :
    Law (.chamber R hr) a b (core R a b σ) e where
  maps u t := by
    obtain ⟨c,v⟩ := h.acts u ((test_trial hr).mpr t)
    exact ⟨c,fun x hx n => v x hx (lt_of_not_ge fun p => n ⟨hx,p⟩)⟩
  add _ _ hu hv := h.add _ _ ((test_trial hr).mpr hu) ((test_trial hr).mpr hv)
  smul _ _ hu := h.smul _ _ ((test_trial hr).mpr hu)

end

variable {σ : Hy (V 4 → ℝ)}

lemma Bounded.lag (h : Bounded R a b σ ε e)
    (u : Hy (Field ι)) (t : Ev (Trial (.chamber R hr) a b (core R a b σ) u)) :
    Lag (.chamber R hr) a b ε e u :=
  h u (t.mono fun t => (test_trial hr).mpr t)

lemma closed (h : Chamber s P g R a b σ ε) :
    Ev (IsClosed (core R a b σ)) := by
  have c : Ev (∀ x ∈ cylinder R a b, ContDiffAt ℝ 7 σ x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (h.rim x (hx.mono fun hx => cyl_extend hx)).1
  exact c.mono fun c => core_closed fun x hx => (c x hx).continuousAt.continuousWithinAt

lemma base (m : Mild s P g R a b σ ε c e)
    (hf : Ev (Force (core R a b σ) f)) (pay : Pay ε (cylinder R a b) f 1) :
    ∃ u : Hy (Field ι),
      Ev (Trial (.chamber R hr) a b (core R a b σ) u) ∧
      Pay ε (cylinder R a b) (j1 u) 1 ∧
      Ev (EqOn (op (replace P c) e u) f (cylinder R a b)) ∧
      Baseline P R a b σ ε u := by
  have p := test_whole (filter_all _ => compact_cylinder)
    (hf.mono fun t _ hx => (interior_subset (t.support hx)).1) pay
  obtain ⟨u,t,j⟩ := m.solve f hf p
  change Pay ε (cylinder R a (b+1)) (j1 u) 1 at j
  refine ⟨u,t.mono (fun t => (test_trial hr).mp t.1.restrict),
    j.subset (filter_all _ => cyl_extend),
    t.mono (fun t x hx => (t.2 x (cyl_extend hx)).2),?_⟩
  have delay : Pay ε (cylinder R a (b+1)) (e u) 1 :=
    m.extra u (t.mono And.left) 1 j.val
  have err : Pay ε (cylinder R a (b+1)) (op (replace P c) e u) 1 := by
    apply p.lrestrict.lcongr
    filter_upwards [t] with i t
    filter_upwards [ae_restrict_mem compact_cylinder.measurableSet] with x hx
    rw [weight,weight,(t.2 x hx).2]
  have wave := principal_pay (P := replace P c) (C := 1) (z := .chamber R hr)
    (fun x hx => (m.substrate x hx).1.b) (fun x hx _ => (m.substrate x hx).2)
    j (.refl _) (by ugrow []) err delay
  have d : Ev (active R a (b+1) σ ⊆ cylinder R a (b+1)) :=
    filter_all _ => fun _ hx => hx.1
  exact ⟨m.rate,t.mono (fun t x hx => (t.2 x hx).1),t.mono (fun t => t.1.vanishes),
    t.mono (fun t => t.1.init),j.subset d,wave.subset d⟩

lemma upgraded (h : Chamber s P g R a b σ ε)
    (hu : Ev (Trial (.chamber R hr) a b (core R a b σ) u))
    (r : Repair s P g R a b σ ε u v) :
    Ev (Trial (.chamber R hr) a b (core R a b σ) v) ∧
    Pay ε (cylinder R a b) (j1 v) s.K ∧
    Tiny ε (cylinder R a b) v 1 ∧
    Tiny ε (cylinder R a b) (defect s.K P g u v) 1 := by
  have t : Ev (Trial (.chamber R hr) a b (core R a b σ) v) :=
    filter_all _ => (test_trial hr).mp ⟨¡r.cd,
      fun x hx l => (¡r.vanishes) x hx (.inl l),¡r.init⟩
  have c := closed h
  have d : Ev (core R a b σ ⊆ active R a b σ) := filter_all _ => core_sub
  refine ⟨t, fill_box (z := .chamber R hr) c d r.bound ?_,
    fill_box (z := .chamber R hr) c d r.small ?_,
    fill_box (z := .chamber R hr) c d r.error ?_⟩
  · filter_upwards [t,c] with i t c x hx n
    rw [WJ.j1_congr (t.germ c hx n), j1_zero]
  · exact t.mono fun t _ hx => t.vanishes _ (interior_subset hx)
  · filter_upwards [t,c,hu] with i t c hu x hx n
    rw [defect,wc_congr rfl (t.germ c hx n),wc_zero,
      hu.vanishes x (interior_subset hx) n, Matrix.mulVec_zero,sub_zero]

lemma gap_tiny (m : Mild s P g R a b σ ε c e)
    (hu : Ev (Trial (.chamber R hr) a b (core R a b σ) u))
    (ju : Pay ε (cylinder R a b) (j1 u) 1) :
    Tiny ε (cylinder R a b) (gap P s.K g c u) 1 := by
  apply Tiny.of_point
  majorize [(Zone.chamber R hr).on a b,ju.val.point] with x A hx j
  by_cases l : Ev (x ∈ core R a b σ)
  · have t := m.close x (l.mono (fun l => core_sub l))
    unfold gap
    ugrow [Core.mv_est ((P x).c - g.spike s.K x - c x) (u x),t,j]
  · have d : Ev (‖gap P s.K g c u x‖ = 0) := by
      filter_upwards [hu,hx,ev_not.mpr l] with i t hx n
      rw [gap,t.vanishes x hx n,Matrix.mulVec_zero,norm_zero]
    ugrow [d]

lemma route [Phase.Theory] (h : Chamber s P g R a b σ ε)
    (m : Mild s P g R a b σ ε c e) :
    Route s (.chamber R hr) a b P (core R a b σ) e ε := by
  have law := m.suitable.mono (fun su => su.law hr)
  refine
    { le := h.lt.mono (fun l => l.le)
      per := filter_all _ => fun e => by cases e
      base := fun x hx => (m.substrate x (hx.mono fun hx => cyl_extend hx)).1
      shore := ?_
      closed := closed h
      size := ?_
      rate := by
        have l : Ev (0 ≤ max ε 0 ∧ max ε 0 ≤ |ε|) :=
          .of_forall ⟨le_max_right ..,max_le (le_abs_self _) (abs_nonneg _)⟩
        ugrow [m.rate,l]
      law := law
      bounded := m.bounded.lag hr
      fast := m.fast.lag hr
      solves := ?_ }
  · obtain ⟨δ,hd,r⟩ := h.outside
    intro u t
    refine ⟨δ,hd,fun x hx => ?_⟩
    rcases r x (hx.mono fun p => ⟨cyl_extend p.1,p.2⟩) with o|o
    · left
      filter_upwards [hx,o,t,h.lt,closed h] with _ hx l t lt c
      exact t.off c lt hx.1 (fun q => (l.trans (by norm_num)).not_ge q.2)
    · exact .inr o.2
  · exact fun x hx => (h.lit x
      (hx.mono fun p => active_extend (core_sub p.2))).size
  · intro f hf pay
    obtain ⟨u,hu,ju,eqn,base⟩ := base hr m hf pay
    obtain ⟨v,r⟩ := Phase.Theory.repair h base
    obtain ⟨hv,jv,t,err⟩ := upgraded hr h hu r
    exact amend_trial hu hv law eqn ju jv err ((m.bounded.lag hr _ hv).tiny t)
      (gap_tiny hr m hu ju)

/-- Provider of the retarded estimate from the parametrix. -/
theorem makeTheory [Phase.Theory] [Gate.StressAPI] : Theory where
  estimate h m _ hu _ err :=
    (route h.radius.1 h m).estimate (hu.mono (fun t => (test_trial _).mp t)) err

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Phase.Residual.makeTheory

end Residual

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase
