module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Edit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserNextJoints
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck

/-! # Basic deck lemmas (including taper bounds and periodic compactness) -/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Filter

variable {d : Deck} {q b : ℕ}

abbrev jump (d : Deck) : Sp := tx d.P 0

section
open SmoothBranching.Extensions

variable {X : Type} [NormedAddCommGroup X] {w : X} {U : Set X}

/-- Compact modulo a jump. -/
def Folds (U : Set X) (w : X) :=
  ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∈ U, ∃ m : ℤ, x + m • w ∈ K

theorem Folds.prod {Y : Type} [NormedAddCommGroup Y] (h : Folds U w)
    {V : Set Y} (hc : IsCompact V) : Folds (U ×ˢ V) (w, 0) := by
  obtain ⟨K, hk, hu, hs⟩ := h
  refine ⟨_, hk.prod hc, prod_mono hu Subset.rfl, fun ⟨x, y⟩ ⟨hx, hy⟩ => ?_⟩
  obtain ⟨m, hm⟩ := hs x hx
  exact ⟨m, hm, show y + m • (0 : Y) ∈ V by simpa using hy⟩

variable {E : Type}

theorem Folds.image [TopologicalSpace E] (h : Folds U w)
    {f : X → E} (hp : Function.Periodic f w) (hc : ContinuousOn f U) :
    IsCompact (f '' U) := by
  obtain ⟨K, hk, hu, hs⟩ := h
  have : f '' U = f '' K := by
    apply Subset.antisymm _ (image_mono hu)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm⟩ := hs x hx
    exact ⟨_, hm, hp.zsmul m x⟩
  rw [this]
  exact hk.image_of_continuousOn (hc.mono hu)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ X]

theorem Folds.bound {k : ℕ} (h : Folds U w)
    {f : X → E} (hp : Function.Periodic f w) (hc : ∀ x ∈ U, ContDiffAt ℝ k f x) :
    JB U k 1 f := by
  have hp' : Function.Periodic (jnorm k f) w := fun x => by
    rw [← jnorm_comp_add_right, funext hp]
  obtain ⟨B, hB⟩ := (h.image hp' (fun x hx =>
    (hc x hx).continuousAt_jnorm.continuousWithinAt)).bddAbove
  exact fun _ hx => JetAt.of_bound (B := B) (by ugrow [])
    (hx.mono fun h => ⟨hc _ h, hB (mem_image_of_mem _ h)⟩)

end

theorem Folds.of_compact {U : Set Sp} {K : Set (V 3)} (hP : 0 < d.P)
    (hk : IsCompact K) (hs : U ⊆ sp ⁻¹' K) (hc : IsClosed U)
    (hp : ∀ x, x + d.jump ∈ U ↔ x ∈ U) : Folds U d.jump := by
  refine ⟨{x ∈ U | x 0 ∈ Icc 0 (0 + d.P)}, ?_, fun _ h => h.1, fun x hx => ?_⟩
  · refine ((isCompact_Icc (a := 0) (b := 0 + d.P) |>.prod hk).image
        (txCLE 3).continuous).of_isClosed_subset
      (hc.inter (isClosed_Icc.preimage (continuous_apply 0))) ?_
    exact fun y hy => ⟨(y 0, sp y), ⟨hy.2, hs hy.1⟩, tx_sp y⟩
  · obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ico hP (x 0) 0).exists
    have per : Function.Periodic (· ∈ U) d.jump := fun _ => propext (hp _)
    exact ⟨m, (per.zsmul m x).mpr hx, hm.1, hm.2.le⟩

theorem open_field (d : Deck) : IsOpen d.field :=
  isOpen_lt (continuous_rad.comp (txCLE 3).symm.continuous.snd) continuous_const

@[simp] theorem sp_jump (x : Sp) : sp (x + d.jump) = sp x := by
  change sp x + sp (tx d.P 0) = sp x
  rw [sp_tx, add_zero]

theorem jump_periodic {E : Type} {f : Ground E} (h : Function.Periodic f d.P) :
    Function.Periodic f.uncurry d.jump := fun x => by
  rw [uncurry_apply, sp_jump, Pi.add_apply, show d.jump 0 = d.P from rfl, h]
  rfl

theorem rad_le {x} (hx : x ∈ closure d.active) : rad (sp x) ≤ d.R :=
  (isClosed_le (continuous_rad.comp (txCLE 3).symm.continuous.snd) continuous_const)
    |>.closure_subset_iff.mpr (fun _ h => le_of_lt (show rad (sp _) < d.R from h.1)) hx

open scoped ContDiff

namespace Firm

variable (hd : d.Firm q b)
include hd

theorem cd_height : ContDiff ℝ ∞ d.h := by
  simpa only [uncurry_curry] using hd.height.cd

theorem open_active : IsOpen d.active :=
  d.open_field.inter (isOpen_lt continuous_const hd.cd_height.continuous)

theorem open_collar : IsOpen d.collar :=
  hd.open_active.inter (isOpen_lt hd.cd_height.continuous continuous_const)

theorem open_shadow : IsOpen d.shadow :=
  d.open_field.inter (isOpen_lt hd.cd_height.continuous continuous_const)

theorem jump_active (x) : x + d.jump ∈ d.active ↔ x ∈ d.active := by
  change (_ ∈ d.center ∧ _) ↔ (_ ∈ d.center ∧ _)
  rw [sp_jump, hd.echo]

theorem jump_collar (x) : x + d.jump ∈ d.collar ↔ x ∈ d.collar := by
  change (_ ∈ d.active ∧ _) ↔ (_ ∈ d.active ∧ _)
  rw [hd.jump_active, hd.echo]

theorem jump_closure (x) : x + d.jump ∈ closure d.active ↔ x ∈ closure d.active := by
  let e := Homeomorph.addRight d.jump
  change x ∈ e ⁻¹' closure d.active ↔ _
  rw [e.preimage_closure, show e ⁻¹' d.active = d.active from Set.ext hd.jump_active]

theorem folds {U} (hs : U ⊆ closure d.active) (hc : IsClosed U)
    (hp : ∀ x, x + d.jump ∈ U ↔ x ∈ U) : Folds U d.jump :=
  .of_compact (zero_lt_one.trans_le hd.period) (isCompact_rad_le d.R)
    (fun _ hx => rad_le (hs hx)) hc hp

theorem folds_active : Folds (closure d.active) d.jump :=
  hd.folds Subset.rfl isClosed_closure hd.jump_closure

theorem cd_base {k : ℕ} (hk : k < q) (x) : ContDiffAt ℝ k d.u.uncurry x := by
  obtain ⟨_, h⟩ := hd.ext.iso
  rw [← tx_sp x]
  exact Iso_class (Iso_of_le h hk) isOpen_univ _ trivial _

theorem good {x} (hx : x ∈ closure d.active) : Reduced.Good (d.u.uncurry x) := by
  by_contra h
  have h' := hd.safe x hx
  unfold Safe at h'
  rw [Metric.infEDist_zero_of_mem h] at h'
  exact not_lt_bot h'

end Firm

def row (d : Deck) := {x ∈ d.active | d.h x < 0}

theorem dial_valid : EvValid (slotsGauge (E := ℝ)) :=
  Ev.of_forall (Gauge.pi_valid fun _ => Gauge.pi_valid fun _ => Gauge.ofNorm_valid)

/-! ## Taper and gluing bounds -/

section

variable {m : ℕ} {μ : Hy ℝ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U V : Set X} {ψ : X → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Filter

structure Cut (U V : Set X) (ψ : X → ℝ) : Prop where
  subset : U ⊆ V
  smooth : ∀ n, JB V n 1 ψ
  off : ∀ x ∈ V, x ∉ U → ψ =ᶠ[𝓝 x] 0

theorem Cut.bound {f : Hy (X → E)} (h : Cut U V ψ) (hf : JB U m μ f) :
    JB V m μ (ψ • f) := by
  intro z hz
  by_cases hx : Ev (z ∈ U)
  · exact (((h.smooth m z hz).smul (hf z hx) (.const _)).mono (by ugrow []))
  refine JetAt.zero.congr ?_
  filter_upwards [hz, ev_not.mpr hx] with _ hx hu
  filter_upwards [h.off _ hx hu] with y hy
  change ψ y • f y = 0
  rw [hy, Pi.zero_apply, zero_smul]

theorem Cut.shifts {f : X → E} {w} (h : Cut U V ψ) (hp : Function.Periodic ψ w)
    (hf : Shifts U w f) : Shifts V w (ψ • f) := by
  intro x hx
  change ψ (x+w) • f (x+w) = ψ x • f x
  rw [hp]
  by_cases hx' : x ∈ U
  · rw [hf x hx']
  · rw [(h.off x hx hx').eq_of_nhds, Pi.zero_apply, zero_smul, zero_smul]

end

abbrev veil (d : Deck) := d.taper.uncurry

theorem veil_eq (x) : d.veil x = Real.smoothTransition (1 - d.h x) := by
  simp [veil, uncurry_apply, taper]

theorem veil_shadow {z} (hz : d.h z ≤ 0) : d.veil z = 1 := by
  rw [veil_eq, Real.smoothTransition.one_of_one_le (by linarith)]

theorem veil_zero {z} (hz : 1 ≤ d.h z) : d.veil z = 0 := by
  rw [veil_eq, Real.smoothTransition.zero_of_nonpos (by linarith)]

abbrev curtain (d : Deck) : Pad → ℝ := d.veil ∘ Prod.fst

theorem row_collar (d : Deck) : d.row ⊆ d.collar :=
  fun _ h => ⟨h.1, h.2.trans (by norm_num)⟩

theorem collar_active (d : Deck) : d.collar ⊆ d.active :=
  fun _ h => h.1

namespace Firm

open scoped ContDiff

variable (hd : d.Firm q b)
include hd

theorem open_row : IsOpen d.row :=
  hd.open_active.inter (isOpen_lt hd.cd_height.continuous continuous_const)

theorem veil_periodic : Function.Periodic d.veil d.jump := fun z => by
  rw [veil_eq, veil_eq, hd.echo]

theorem curtain_periodic : Function.Periodic d.curtain (d.jump, 0) :=
  fun _ => hd.veil_periodic _

theorem veil_cd : ContDiff ℝ ∞ d.veil := by
  rw [funext veil_eq]
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub hd.cd_height)

theorem cut : Cut d.collar d.active d.veil where
  subset := d.collar_active
  smooth _ := (hd.folds_active.bound hd.veil_periodic (fun _ _ =>
    hd.veil_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))).restrict subset_closure
  off x hx hu := by
    have hi : 2 ≤ d.h x := le_of_not_gt fun h => hu ⟨hx, h⟩
    exact (hd.cd_height.continuous.continuousAt.eventually
      (lt_mem_nhds (by linarith : 1 < d.h x))).mono fun _ hy => veil_zero hy.le

theorem cut_pad : Cut (padded d.collar) (padded d.active) d.curtain where
  subset := padded_mono d.collar_active
  smooth _ := (hd.cut.smooth _).pad
  off x hx hu := continuousAt_fst.eventually (hd.cut.off x.1 hx hu)

end Firm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
