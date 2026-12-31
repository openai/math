module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIBlend

/-!
# The outer bend

In using a compact core (ADd; ADS exit), we must piece together its
positive-conformal-factor part and the exterior.

The overlap begins with a bent spacelike seam: the bottom of the compact
chart in an outer annulus. It is described in exterior coordinates
(core units) by a radial graph. Here `Bend` is this translation convention,
including its spacetime chart through the seam. This is fixed along with
a core model, unchanged for perturbations. We record:

* the exact geometry, including the tie to the scri sleeve;
* how much agreement to ask of a perturbation;
* cutting the annulus at an exit marker time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise

structure Bend where
  /-- Time at which the capped problem starts (0 in AD). -/
  origin : ℝ
  /-- Inner seam radius in exterior coordinates. -/
  anchor : ℝ
  /-- Radius on the compact bottom. -/
  index : ℝ → ℝ
  /-- Exterior time coordinate on the seam. -/
  beta : ℝ → ℝ
  /-- From compact core to exterior coordinates. -/
  esc : V 4 → V 4

namespace Bend

variable (d : Bend)

def seat3 (x : V 3) : V 3 := d.index (rad x) • dir x

def seat (x : V 3) : V 4 := tx 0 (d.seat3 x)

def outer (x : V 3) : V 4 := tx (d.beta (rad x)) x

def sep (p : V 4) : ℝ := p 0 - d.beta (rad (sp p))

/-- Fixed bend for a model. Radius on compact bottom approaches
`M.R` (where the bottom of the model reaches scri). -/
structure Ok (M : Model) : Prop where
  origin : 0 ≤ d.origin
  anchor : 0 < d.anchor

  index_zero : d.index 0 = 0
  index_cont : ContinuousOn d.index (Ici 0)
  index_mono : StrictMonoOn d.index (Ici 0)
  index_lim : Tendsto d.index atTop (𝓝 M.R)
  seat_cd : ∀ x, rad x ≤ d.anchor → ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ d.seat3 y
  seat_det : ∀ x, rad x ≤ d.anchor → (jacmat d.seat3 x).det ≠ 0

  flat : ∀ᶠ r in 𝓝 d.anchor, d.beta r = d.origin
  bound : ∀ r, d.anchor ≤ r → d.beta r ∈ Icc d.origin (10 * r)
  smooth : ∀ r, d.anchor ≤ r → ContDiffAt ℝ ∞ d.beta r
  mono : ∃ A, StrictMonoOn d.beta (Ici A)
  beta_lim : Tendsto (fun r => d.beta r - r) atTop (𝓝 M.sl.early)

  bottom : ∀ y, rad y ∈ Icc (d.index d.anchor) M.R →
    tx 0 y ∈ M.K ∧ 0 < M.w (tx 0 y)
  map : ∀ x, d.anchor ≤ rad x → ∀ᶠ y in 𝓝 x, d.esc (d.seat y) = d.outer y
  cd : ∀ x, d.anchor ≤ rad x → ∀ᶠ p in 𝓝 (d.seat x), ContDiffAt ℝ ∞ d.esc p
  det : ∀ x, d.anchor ≤ rad x → (jacmat d.esc (d.seat x)).det ≠ 0
  sign : ∀ x, rad x = d.anchor → 0 < pd 0 d.esc (d.seat x) 0

  seat_sleeve : ∀ᶠ r in atTop, ∀ x, rad x = r →
    d.seat x = M.sl.map (plot (d.beta r - r) r⁻¹ x)
  esc_sleeve : ∃ δ > 0, ∀ q ∈ M.sl.Collar δ, 0 < zed q →
    d.esc (M.sl.map q) = tx (q 0 + (zed q)⁻¹) ((zed q)⁻¹ • dir (sp q)) ∧
    DifferentiableAt ℝ d.esc (M.sl.map q)

/-- Agreement with the exterior at one point. Here `γ` is the physical
metric of the exterior in core coordinates and core length units. -/
def Meets (f : Rig) (γ : V 4 → Mat 4 4) (p : V 4) : Prop :=
  0 < f.Ω p ∧ f.phys p = Coord.pullback d.esc γ p

/-- Agreement with the exterior, for joining at exit depth `R`.
We use this with fixed positive `δ` even for perturbations.
No fixed margin in `seam` required. In the collar, reciprocal
radius `zed` is positive and the actual radius in the depth range.
-/
structure Agree (l : Sleeve) (δ R : ℝ) (f : Rig) (γ : V 4 → Mat 4 4) : Prop where
  seam : ∀ x, rad x ∈ Icc d.anchor (3 * R) →
    ∀ᶠ p in 𝓝 (d.seat x), d.Meets f γ p
  collar : ∀ q ∈ l.Collar δ, 0 < zed q → (zed q)⁻¹ ∈ Icc (R / 2) (5 * R) →
    d.Meets f γ (l.map q)

/-! ## Cutting at the marker time -/

/-- Radius at which the seam meets the marker (time `2*R`). -/
def cut (R : ℝ) : ℝ :=
  Classical.epsilon fun r => r ∈ Ioo R (3 * R) ∧ d.beta r = 2 * R

structure GoodCut (R : ℝ) : Prop where
  late : d.anchor < R
  mem : d.cut R ∈ Ioo R (3 * R)
  eqn : d.beta (d.cut R) = 2 * R
  lt : ∀ r, d.anchor ≤ r → r < d.cut R → d.beta r < 2 * R
  gt : ∀ r, d.cut R < r → 2 * R < d.beta r

variable {d} {M : Model}

theorem Ok.goodCut (h : d.Ok M) : ∀ᶠ R in atTop, d.GoodCut R := by
  obtain ⟨A, hA⟩ := h.mono
  obtain ⟨B, hB⟩ := eventually_atTop.mp (h.beta_lim.eventually
    (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _)))
  filter_upwards [eventually_gt_atTop d.anchor, eventually_ge_atTop A,
    eventually_ge_atTop (10 * A), eventually_ge_atTop B,
    eventually_ge_atTop (M.sl.early + 1), eventually_ge_atTop (1 - M.sl.early)]
    with R hr hrA hrA' hrB hrE hrE'
  have pos := h.anchor.trans hr
  have ht : R < 3 * R := by linarith only [pos]
  have hc : ContinuousOn d.beta (Icc R (3 * R)) := fun r hr' =>
    (h.smooth _ (hr.le.trans hr'.1)).continuousAt.continuousWithinAt
  have hmem : 2 * R ∈ Ioo (d.beta R) (d.beta (3 * R)) := by
    constructor
    · have hβ : d.beta R - R < M.sl.early + 1 := (hB R hrB).2
      linarith only [hβ, hrE]
    · have hβ : M.sl.early - 1 < d.beta (3 * R) - 3 * R := (hB _ (hrB.trans ht.le)).1
      linarith only [hβ, hrE']
  obtain ⟨hc₁, hc₂⟩ : d.cut R ∈ Ioo R (3 * R) ∧ d.beta (d.cut R) = 2 * R :=
    Classical.epsilon_spec (intermediate_value_Ioo ht.le hc hmem)
  have hca : d.cut R ∈ Ici A := hrA.trans hc₁.1.le
  refine ⟨hr, hc₁, hc₂, ?_, ?_⟩
  · intro r har hr
    rcases lt_or_ge r A with hsmall | hlarge
    · apply lt_of_le_of_lt (h.bound r har).2
      linarith only [hsmall, hrA', pos]
    · rw [← hc₂]
      exact hA hlarge hca hr
  · intro r hr
    rw [← hc₂]
    exact hA hca (le_trans hca hr.le) hr

theorem Ok.cut_top (h : d.Ok M) : Tendsto d.cut atTop atTop :=
  tendsto_atTop_mono' _ (h.goodCut.mono fun _ hc => hc.mem.1.le) tendsto_id

theorem Ok.cut_lim (h : d.Ok M) :
    Tendsto (fun R => 2 * R - d.cut R) atTop (𝓝 M.sl.early) :=
  (h.beta_lim.comp h.cut_top).congr' (h.goodCut.mono fun _ hc => congrArg (· - _) hc.eqn)

/-! ## Bottom identification -/

namespace Ok

variable (h : d.Ok M)
include h

theorem index_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ d.index r :=
  h.index_zero.symm.trans_le (h.index_mono.monotoneOn self_mem_Ici hr hr)

theorem index_pos {r : ℝ} (hr : 0 < r) : 0 < d.index r :=
  lt_of_eq_of_lt h.index_zero.symm (h.index_mono self_mem_Ici hr.le hr)

theorem index_lt {r : ℝ} (hr : 0 ≤ r) : d.index r < M.R := by
  obtain ⟨s, hs⟩ := exists_gt r
  have hs' := hr.trans hs.le
  apply lt_of_lt_of_le (h.index_mono hr hs' hs)
  exact ge_of_tendsto h.index_lim ((eventually_ge_atTop s).mono fun t ht =>
    h.index_mono.monotoneOn hs' (hs'.trans ht) ht)

theorem rad_seat3 (x : V 3) : rad (d.seat3 x) = d.index (rad x) := by
  rcases eq_or_ne x 0 with rfl | hne
  · simp only [seat3, rad_zero, h.index_zero, zero_smul]
  rw [seat3, rad_smul, abs_of_nonneg (h.index_nonneg (rad_nonneg _)), rad_dir hne, mul_one]

theorem dir_seat3 (x : V 3) : dir (d.seat3 x) = dir x := by
  rcases eq_or_ne x 0 with rfl | hne
  · simp only [seat3, dir_zero, smul_zero]
  rw [seat3, dir_smul (h.index_pos (rad_pos_iff.mpr hne)), dir_dir]

theorem inj_seat3 : Function.Injective d.seat3 := by
  intro x y e
  have hr : rad x = rad y := by
    refine h.index_mono.injOn (rad_nonneg _) (rad_nonneg _) ?_
    rw [← h.rad_seat3, ← h.rad_seat3, e]
  have hd : dir x = dir y := by rw [← h.dir_seat3 x, ← h.dir_seat3 y, e]
  exact (rad_smul_dir x).symm.trans ((congrArg₂ (· • ·) hr hd).trans (rad_smul_dir y))

theorem continuous_seat3 : Continuous d.seat3 := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases eq_or_ne x 0 with rfl | hne
  · have ha : rad (0 : V 3) ≤ d.anchor := rad_zero.trans_le h.anchor.le
    exact (h.seat_cd _ ha).self_of_nhds.continuousAt
  · have hc : Continuous (d.index ∘ rad (n := 3)) :=
      h.index_cont.comp_continuous continuous_rad rad_nonneg
    exact hc.continuousAt.smul (differentiableAt_dir hne).continuousAt

theorem onto_seat3 {b : ℝ} (hb : 0 ≤ b) {y : V 3} (hy : rad y ≤ d.index b) :
    ∃ x, rad x ≤ b ∧ d.seat3 x = y := by
  rcases eq_or_ne y 0 with rfl | hne
  · exact ⟨0, rad_zero.trans_le hb, by rw [seat3, dir_zero, smul_zero]⟩
  obtain ⟨r, ⟨hr, hrb⟩, he⟩ := intermediate_value_Icc hb
    (h.index_cont.mono (fun _ h => h.1)) ⟨h.index_zero.trans_le (rad_nonneg y), hy⟩
  have hr' : 0 < r := by
    apply lt_of_le_of_ne hr
    rintro rfl
    exact hne (rad_eq_zero.mp (he.symm.trans h.index_zero))
  have hrx : rad (r • dir y) = r := by
    rw [rad_smul, abs_of_nonneg hr, rad_dir hne, mul_one]
  exact ⟨r • dir y, hrx.trans_le hrb,
    by rw [seat3, hrx, he, dir_smul hr', dir_dir, rad_smul_dir]⟩

theorem open_seat3 : IsOpenMap d.seat3 := by
  intro s hs
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨b, hb⟩ := exists_gt (rad x)
  have hb' := (rad_nonneg _).trans hb.le
  have hr : rad (d.seat3 x) < d.index b := by
    rw [h.rad_seat3]
    exact h.index_mono (rad_nonneg _) hb' hb
  have hf := (isCompact_rad_le (n := 3) b).diff hs
  have hm : d.seat3 x ∈ (d.seat3 '' ({x | rad x ≤ b} \ s))ᶜ :=
    fun ⟨_, ⟨_, hn⟩, he⟩ => hn (h.inj_seat3 he ▸ hx)
  filter_upwards [(hf.image h.continuous_seat3).isClosed.isOpen_compl.mem_nhds hm,
      continuous_rad.continuousAt (gt_mem_nhds hr)] with y hyn hyr
  obtain ⟨z, hz, rfl⟩ := h.onto_seat3 hb' (le_of_lt hyr)
  exact ⟨z, by_contra fun hn => hyn ⟨z, ⟨hz, hn⟩, rfl⟩, rfl⟩

theorem seat_bottom {x : V 3} (hx : d.anchor ≤ rad x) :
    d.seat x ∈ M.K ∧ 0 < M.w (d.seat x) :=
  h.bottom (d.seat3 x) (by
    rw [h.rad_seat3]
    exact ⟨h.index_mono.monotoneOn h.anchor.le (rad_nonneg _) hx,
      (h.index_lt (rad_nonneg _)).le⟩)

theorem esc_seat {x : V 3} (hx : d.anchor ≤ rad x) :
    d.esc (d.seat x) = d.outer x :=
  (h.map x hx).self_of_nhds

end Ok

end Bend

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
