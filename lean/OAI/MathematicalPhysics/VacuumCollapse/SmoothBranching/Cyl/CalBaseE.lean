module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESlicedPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Canonical station for chamber merger

The E charts in `Cal` give us a metric also on distant parts of
space, but in the annular E problem that extension isn't used. Instead
we take the normalized field from an annulus and extend that to a
field on all of spacetime, periodic on the unit spatial torus. To allow
arbitrary sliced cones on that annulus we use a homotopy (`flatten`).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

open SmoothBranching.Extensions

open _root_.Set _root_.Filter PDE
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

/-! ## Auxiliary cutoffs -/

private theorem exists_ruler :
    ∃ f : V 3 → V 3, IsPeriodic f ∧ ContDiff ℝ ∞ f ∧
      ∀ x, rad x < 1 / 4 → f x = x := by
  obtain ⟨f, hp, hc, _, he⟩ := exists_contDiff_periodic_local_id_ball 0
    (r := 1 / 4) (R := 1) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨f, hp, hc, fun x hx =>
    he <| mem_closedBall_zero_iff.mpr ((norm_le_rad x).trans hx.le)⟩

private def ruler := exists_ruler.choose

/-- Smooth map back to the chart for reading the chosen representative.
Periodic, identity in the region of interest. -/
def picker (p : V 4) : V 4 := tx (p 0) (ruler (sp p))

lemma picker_per : PerOn univ picker := by
  refine PerOn.mk fun p _ n => ?_
  rw [picker, time_add_latt4, sp_add_latt4, ruler, exists_ruler.choose_spec.1.add_latt]
  rfl

lemma contDiff_picker : ContDiff ℝ ∞ picker :=
  (contDiff_apply ℝ ℝ 0).tx (exists_ruler.choose_spec.2.1.comp contDiff_sp)

@[simp] lemma time_picker (p) : picker p 0 = p 0 := by rw [picker, tx_zero]

lemma picker_eq {p : V 4} (hp : rad (sp p) < 1 / 4) : picker p = p := by
  rw [picker, ruler, exists_ruler.choose_spec.2.2 _ hp, tx_sp]

lemma picker_add_tx (p : V 4) (t : ℝ) :
    picker (p + tx t 0) = picker p + tx t 0 := by
  rw [picker, picker, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero, ← tx_add, add_zero]

private theorem exists_shade :
    ∃ f : V 3 → ℝ, ContDiff ℝ ∞ f ∧
      (∀ x, rad x ∈ Icc 0.114 0.202 → ∀ᶠ y in 𝓝 x, f y = 0) ∧
      (∀ x, rad x ∉ Ioo 0.113 0.203 → ∀ᶠ y in 𝓝 x, f y = 1) := by
  have hd : Disjoint (rad ⁻¹' Ioo 0.113 0.203)ᶜ (rad ⁻¹' Icc 0.114 0.202 : Set (V 3)) :=
    disjoint_compl_left_iff_subset.mpr <| preimage_mono <|
      Icc_subset_Ioo (by norm_num) (by norm_num)
  obtain ⟨f, hc, _, h1, h0⟩ := exists_contDiff_cutoff_of_isClosed
    ((isOpen_Ioo.preimage continuous_rad).isClosed_compl)
    (isClosed_Icc.preimage continuous_rad) hd
  exact ⟨f, hc, fun _ h => h0.filter_mono (nhds_le_nhdsSet (mem_preimage.mpr h)),
    fun x h => h1.filter_mono (nhds_le_nhdsSet (show x ∈ (rad ⁻¹' Ioo 0.113 0.203)ᶜ from h))⟩

def shade := exists_shade.choose

lemma contDiff_shade : ContDiff ℝ ∞ shade := exists_shade.choose_spec.1

/-! ## Extension -/

local notation "X₄" => V 4
local notation "M" => Mat 4 4

/-- Extension from an annulus, preserving slicing. -/
def extendE (g : X₄ → M) (p : X₄) : M :=
  flatten (shade (sp (picker p))) (g (picker p))

variable (g : X₄ → M)

lemma extendE_apply (p : X₄) :
    extendE g p = flatten (shade (sp (picker p))) (g (picker p)) := by rw [extendE]

lemma extendE_per : PerOn univ (extendE g) :=
  picker_per.comp fun p => flatten (shade (sp p)) (g p)

lemma extendE_germ {p : X₄} (hp : rad (sp p) ∈ Icc 0.114 0.202) :
    ∀ᶠ q in 𝓝 p, ∀ g, extendE g q = g q := by
  have hlt : rad (sp p) < 1 / 4 := hp.2.trans_lt (by norm_num)
  have h₁ : ∀ᶠ q in 𝓝 p, rad (sp q) < 1 / 4 :=
    (continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hlt)
  have h₂ : ∀ᶠ q in 𝓝 p, shade (sp q) = 0 :=
    continuous_sp.continuousAt.eventually (exists_shade.choose_spec.2.1 _ hp)
  filter_upwards [h₁, h₂] with q hq hz
  intro g
  rw [extendE_apply, picker_eq hq, hz, flatten_zero]

lemma extendE_eq {p : X₄} (hp : rad (sp p) ∈ Icc 0.114 0.202) :
    extendE g p = g p :=
  (extendE_germ hp).self_of_nhds g

lemma extendE_out {p : X₄} (hp : rad (sp (picker p)) ∉ Ioo 0.113 0.203) :
    ∀ᶠ q in 𝓝 p, ∀ g, extendE g q = eta 4 := by
  have h₁ : ∀ᶠ q in 𝓝 p, shade (sp (picker q)) = 1 :=
    (continuous_sp.comp contDiff_picker.continuous).continuousAt.eventually
      (exists_shade.choose_spec.2.2 _ hp)
  filter_upwards [h₁] with q hq
  intro g
  rw [extendE_apply, hq, flatten_one]

variable {g}

lemma periodic_extendE {T : ℝ}
    (h : ∀ p, rad (sp p) ∈ Ioo 0.113 0.203 → g (p + tx T 0) = g p) :
    Function.Periodic (extendE g) (tx T 0) := by
  intro p
  by_cases hp : rad (sp (picker p)) ∈ Ioo 0.113 0.203
  · rw [extendE_apply, picker_add_tx, sp_add, sp_tx, add_zero, h _ hp]
    rfl
  · have hp' : rad (sp (picker (p + tx T 0))) ∉ Ioo 0.113 0.203 := by
      rw [picker_add_tx, sp_add, sp_tx, add_zero]
      exact hp
    rw [(extendE_out hp').self_of_nhds, (extendE_out hp).self_of_nhds]

lemma sliced_extendE (hg : ∀ p, rad (sp p) ∈ Ioo 0.113 0.203 → Sliced (g p))
    (p : X₄) : Sliced (extendE g p) := by
  by_cases hp : rad (sp (picker p)) ∈ Ioo 0.113 0.203
  · exact (hg _ hp).flatten _
  · rw [(extendE_out hp).self_of_nhds]
    exact sliced_eta _

lemma tendsCAt_extendE {ι : Type*} {l : Filter ι} {g : ι → X₄ → M} {g₀ : X₄ → M}
    {k : ℕ∞ω} (hk : k ≤ ∞)
    (h : ∀ p, rad (sp p) ∈ Ioo 0.113 0.203 → TendsCAt k l g g₀ p)
    (p : X₄) : TendsCAt k l (fun i => extendE (g i)) (extendE g₀) p := by
  by_cases hp : rad (sp (picker p)) ∈ Ioo 0.113 0.203
  · have hs := (contDiff_shade.comp contDiff_sp).of_le hk
    exact (contDiff_picker.of_le hk).contDiffAt.tendsCAt.andThen
      ((hs.contDiffAt.tendsCAt.prodMk (h _ hp)).andThen
        (flatten_smooth.of_le hk).contDiffAt.tendsCAt)
  · refine (tendsCAt_const (c₀ := eta 4) tendsto_const_nhds).congr ?_ ?_
    · exact (tendsto_snd.eventually (extendE_out hp)).mono fun _ he => (he _).symm
    · exact (extendE_out hp).mono fun _ he => (he _).symm

lemma contDiff_extendE {k : ℕ∞ω} (hk : k ≤ ∞)
    (h : ∀ p, rad (sp p) ∈ Ioo 0.113 0.203 → ContDiffAt ℝ k g p) :
    ContDiff ℝ k (extendE g) :=
  contDiff_iff_contDiffAt.mpr fun p =>
    (tendsCAt_extendE (l := pure ()) hk (fun p hp => (h p hp).tendsCAt) p).contDiffAt

/-! ## Station -/

/-- The normalized merger Station of a cylinder metric. -/
@[instance_reducible, expose] def station (p : ℕ) (g : Fabric) : BaseStation where
  P := shift p
  i := gi g
  e := extendE (ge g)

lemma station_ok {p : ℕ} {g : Fabric} (hp : 0 < p) (hg : Echo p g) :
    @BaseOK (station p g) := by
  let := station p g
  exact ⟨shift_pos (by exact_mod_cast hp), hg.back .i,
    periodic_extendE fun _ _ => hg.back .e _⟩

lemma station_gi (p : ℕ) (g : Fabric) :
    @BaseStation.gi (station p g) = Coord.pullback ofI (met g) := by
  funext x
  change Real.exp (2 * (-x 0 + 0)) • gi g x = _
  rw [add_zero, ← neg_one_mul]
  exact exp_back .i g x

lemma station_ge_germ (p : ℕ) (g : Fabric) {x : X₄}
    (hx : rad (sp x) ∈ Icc 0.114 0.202) :
    @BaseStation.ge (station p g) =ᶠ[𝓝 x] Coord.pullback ofE (met g) := by
  refine (extendE_germ hx).mono fun y hy => ?_
  change Real.exp (2 * (- -y 0 + 0)) • extendE (ge g) y = _
  rw [hy, add_zero, neg_neg, ← one_mul (y 0)]
  exact exp_back .e g y

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl
