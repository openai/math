module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.BrickFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.FloorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Pan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBFeedback
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Weak.Weak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.GeoWard
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.WiringAct
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI
import Mathlib.Analysis.Normed.Module.Connected
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBInfill
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Construction of the auxiliary actuator

We install FIR channels in each outward chamber. For a channel we keep
the sensor and a *stress* to actuate with (`Slot`, rather than a fixed
sender in acceleration variables). These can be arranged very strictly
inside the shrinking ball and off-axis; we can measure a positive buffer,
using compactness and periodicity.

Here we also promote each sensor to a smooth spacetime test: cut down to
one cell, transferring to Cartesian components. Its integral pairing gets
extended linearly to all inputs. Formulas compare, to `Box.sample` on
one hand and `FIR.reading` on the other; thus a single actuator channel
can implement the chamber version on arbitrary period sheets.

Finally, `Wall.box` is a Cartesian actuator from two such slots.
`Wall.OK.playing` yields the required properties. `Wall.OK.lens_act`
and `Wall.OK.reading` tie it to the installed chamber channels: it really
does use their sensor readings as its amplitudes, and in chamber stress
variables is locally just their linear combination of stresses.

In the second part of the file we show how to tune the FIR, and check
robustness (see ‘Feeding the gauge wave’).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section
open scoped RealArith

open Ha Cyl _root_.Set MeasureTheory _root_.Filter Storm
open Render (VField)
open scoped _root_.ContDiff ENat Topology _root_.Matrix Matrix.Norms.Elementwise

sb_fix_matrix

/-- One chamber's actuator channels. Stress in chamber components. -/
structure Slot where
  count : ℕ
  sensor : ℕ → Ground (V 4)
  stress : ℕ → Ground (EAlg.Ten ℝ)
deriving Inhabited

def jacket : Set (V 4) := actRegion 0.115 {0}

def belt (δ : ℝ) : Set (V 4) :=
  {y | rad (sp y) ∈ Icc (2 * δ) 0.115}

/-- Sensor condition. -/
structure Probe (P : ℝ) (u : Ground (V 4)) : Prop where
  profile : Profile ⊤ u
  time : Function.Periodic u P
  held : footprint u ⊆ jacket
  early : ∃ pad > 0, Early P pad u

/-- Permitted stress. -/
structure Spark (P : ℝ) (u : Ground (EAlg.Ten ℝ)) : Prop where
  profile : Profile ⊤ u
  time : Function.Periodic u P
  held : footprint u ⊆ jacket
  late : ∃ pad > 0, Late P pad u

structure Slot.OK (s : Slot) (P : ℝ) : Prop where
  probe (i) : Probe P (s.sensor i)
  spark (i) : Spark P (s.stress i)
  zero : ∀ i ≥ s.count, s.sensor i = 0 ∧ s.stress i = 0

structure Slot.Gap (s : Slot) (δ : ℝ) : Prop where
  sensor (i) : footprint (s.sensor i) ⊆ belt δ
  stress (i) : footprint (s.stress i) ⊆ belt δ

/-! ## The gap in the support -/

variable {E : Type*} {P δ : ℝ}

theorem timed {f : Ground E} (hf : Function.Periodic f P) (y : V 4) (m : ℤ) :
    f.uncurry (y + tx (m * P) 0) = f.uncurry y := by
  rw [Ground.uncurry, Pi.add_apply, sp_add, sp_tx, add_zero, tx_zero,
    ← zsmul_eq_mul, hf.zsmul m (y 0)]
  rfl

theorem retime [Zero E] {f : Ground E} (hp : 0 < P) (ht : Function.Periodic f P)
    {y : V 4} (hy : y ∈ footprint f) :
    ∃ z ∈ cell P ∩ footprint f, sp z = sp y := by
  obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ico hp (y 0) 0).exists
  let u := tx (m * P) (0 : V 3)
  have step : MapsTo (· + u) (Function.support f.uncurry) (Function.support f.uncurry) :=
    fun x hx => (timed ht x m).trans_ne hx
  have e : sp (y + u) = sp y := by rw [sp_add, sp_tx, add_zero]
  have cube : sp (y + u) ∈ Ha.cube := e.symm ▸ (show sp y ∈ _ from hy.2)
  refine ⟨_, ⟨⟨?_, cube⟩, step.closure (continuous_id.add continuous_const) hy.1, cube⟩, e⟩
  unfold u
  rw [Pi.add_apply, tx_zero]
  rw [zsmul_eq_mul, zero_add] at hm
  exact Ico_subset_Icc_self hm

private theorem tapMargin [Zero E] {f : Ground E} (hp : 0 < P) (ht : Function.Periodic f P)
    (hf : footprint f ⊆ jacket) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), footprint f ⊆ belt δ := by
  let S := cell P ∩ footprint f
  have lower : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ y ∈ S, 2 * δ ≤ rad (sp y) := by
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    have hc : IsCompact S := (compact_cell P).inter_right isClosed_footprint
    obtain ⟨y, hy, hy'⟩ := hc.exists_isMinOn h (continuous_rad.comp continuous_sp).continuousOn
    have hpos : 0 < rad (sp y) :=
      (norm_pos_iff.mpr (hf hy.2).2).trans_le (norm_le_rad _)
    filter_upwards [ge_mem_nhds (half_pos hpos)] with δ hd z hz
    exact le_trans (by rarith [hd]) (show rad (sp y) ≤ _ from hy' hz)
  filter_upwards [lower] with δ hd y hy
  refine ⟨?_, (hf hy).1.le⟩
  obtain ⟨_, hz, e⟩ := retime hp ht hy
  rw [← e]
  exact hd _ hz

theorem Slot.OK.margin {s : Slot} (hs : s.OK P) (hp : 0 < P) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), s.Gap δ := by
  have h : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i ∈ Iio s.count,
      footprint (s.sensor i) ⊆ belt δ ∧ footprint (s.stress i) ⊆ belt δ :=
    (eventually_all_finite (finite_Iio _)).mpr fun i _ =>
      (tapMargin hp (hs.probe i).time (hs.probe i).held).and
        (tapMargin hp (hs.spark i).time (hs.spark i).held)
  filter_upwards [h] with δ hd
  constructor
  · intro i
    rcases lt_or_ge i s.count with h | h
    · exact (hd i h).1
    rw [(hs.zero i h).1, footprint_zero]
    exact empty_subset _
  intro i
  rcases lt_or_ge i s.count with h | h
  · exact (hd i h).2
  rw [(hs.zero i h).2, footprint_zero]
  exact empty_subset _

/-! ## Extension to all Cartesian inputs -/

theorem ink_exists :
    ∃ L : (V 4 → ℝ) →ₗ[ℝ] ℝ, ∀ f, Integrable f → L f = ∫ y, f y := by
  let s : Submodule ℝ (V 4 → ℝ) :=
    { carrier := { f | Integrable f volume }
      zero_mem' := integrable_zero _ _ _
      add_mem' := Integrable.add
      smul_mem' := fun c _ h => Integrable.smul c h }
  let ι : s →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ y, f.1 y
      map_add' := fun f g => integral_add f.2 g.2
      map_smul' := fun c f => integral_smul c f.1 }
  obtain ⟨L, hL⟩ := ι.exists_extend
  exact ⟨L, fun f hf => DFunLike.congr_fun hL ⟨f, hf⟩⟩

def ink : (V 4 → ℝ) →ₗ[ℝ] ℝ := Classical.choose ink_exists

def listen (p : ℕ) (τ : VField) (b : Bool) (m : ℤ) : VField →ₗ[ℝ] ℝ where
  toFun c := ink (fun y => τ y ⬝ᵥ c (putAt b (y + tx (m * shift p) 0)))
  map_add' c d := by
    rw [← map_add]
    exact congrArg ink (funext fun _ => dotProduct_add ..)
  map_smul' a c := by
    rw [RingHom.id_apply, ← map_smul]
    exact congrArg ink (funext fun _ => dotProduct_smul a _ _)

def fence (p : ℕ) (δ : ℝ) : Set (V 4) :=
  {y | y 0 ∈ Icc 0 (shift p) ∧ rad (sp y) ∈ Icc (2 * δ) 0.115}

variable {p : ℕ} {b : Bool} {τ c : VField} {B : Box}

theorem small_cube {x : V 3} (h : rad x ≤ 0.138) : x ∈ cube :=
  mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans (h.trans (by norm_num)))

theorem compact_fence (p : ℕ) (δ : ℝ) : IsCompact (fence p δ) :=
  (compact_cell (shift p)).of_isClosed_subset
    ((isClosed_Icc.preimage (continuous_apply 0)).inter
      (isClosed_Icc.preimage (continuous_rad.comp continuous_sp)))
    (fun _ hy => ⟨hy.1, small_cube (hy.2.2.trans (by norm_num))⟩)

theorem fence_map (b : Bool) (t : ℝ) :
    MapsTo (fun y => putAt b (y + tx t 0)) (fence p B.δ) (B.footprint b) :=
  fun y hy => ⟨_, by
    rw [mem_ofPred_eq, sp_add, sp_tx, add_zero]; exact hy.2, rfl⟩

private theorem dot_support (d : VField) :
    Function.support (fun y => τ y ⬝ᵥ d y) ⊆ Function.support τ :=
  fun y hy h => hy (by dsimp only; rw [h, zero_dotProduct])

/-- Elementary geometry facts used in handling the sensors at a chamber. -/
structure Vista (b : Bool) (p : ℕ) : Prop where
  put : Continuous (putAt b)
  shift_put y : putAt b (y + tx (shift p) 0) = dy p (putAt b y)
  X : ContDiff ℝ ∞ (lensX (putAt b))
  shift_X (y : V 4) (m : ℤ) :
    lensX (putAt b) (y + tx (m * shift p) 0) = lensX (putAt b) y

theorem sample_integrable (h : Vista b p) (hτ : B.Tester p τ)
    (hc : ContinuousOn c (B.footprint b)) (t : ℝ) :
    Integrable fun y => τ y ⬝ᵥ c (putAt b (y + tx t 0)) := by
  apply (integrableOn_iff_integrable_of_support_subset ((dot_support _).trans hτ.2)).mp
  have ha : ContinuousOn (fun y => c (putAt b (y + tx t 0))) (fence p B.δ) :=
    hc.comp (h.put.comp (continuous_id.add continuous_const)).continuousOn (fence_map b t)
  have d : Continuous (fun w : V 4 × V 4 => w.1 ⬝ᵥ w.2) :=
    continuous_fst.dotProduct continuous_snd
  exact (d.comp_continuousOn (hτ.1.continuous.continuousOn.prodMk ha)).integrableOn_compact
    (compact_fence ..)

theorem listen_eq_sample (h : Vista b p) (hτ : B.Tester p τ)
    (hc : ContinuousOn c (B.footprint b)) (m : ℤ) :
    listen p τ b m c = Box.sample p τ c b m :=
  Classical.choose_spec ink_exists _ (sample_integrable h hτ hc _)

theorem listen_recenter (h : Vista b p) (τ c : VField) (m : ℤ) :
    listen p τ b m (recenter p c) = listen p τ b (m+1) c := by
  refine congrArg ink (funext fun y => ?_)
  rw [recenter_apply, ← h.shift_put, add_assoc, ← tx_add, add_zero,
    Int.cast_add, Int.cast_one, add_mul, one_mul]

theorem listen_mute (hτ : B.Tester p τ) (hc : EqOn c 0 (B.footprint b)) (m : ℤ) :
    listen p τ b m c = 0 := by
  refine Eq.trans (congrArg ink (funext fun y => ?_)) (map_zero ink)
  by_cases he : τ y = 0
  · rw [he, zero_dotProduct]; rfl
  rw [hc (fence_map b _ (hτ.2 he)), Pi.zero_apply, dotProduct_zero]; rfl

theorem cost_dot (u v : V 4) : ‖u ⬝ᵥ v‖ ≤ 4 * ‖u‖ * ‖v‖ := by
  have h (i : Fin 4) : ‖u i * v i‖ ≤ ‖u‖ * ‖v‖ :=
    (norm_mul_le ..).trans (mul_le_mul (norm_le_pi_norm ..) (norm_le_pi_norm ..)
      (norm_nonneg _) (norm_nonneg _))
  simpa [dotProduct, mul_assoc] using norm_sum_le_of_le Finset.univ (fun i _ => h i)

theorem cost_sample (hτ : B.Tester p τ) :
    ∃ C : ℝ, ∀ (b : Bool) (m : ℤ) (c : VField) (A : ℝ),
      (∀ x ∈ B.footprint b, ‖c x‖ ≤ A) → |Box.sample p τ c b m| ≤ C * A := by
  have K := compact_fence p B.δ
  obtain ⟨D, hD⟩ := K.exists_bound_of_continuousOn hτ.1.continuous.continuousOn
  refine ⟨(4 * D) * volume.real (fence p B.δ), fun b m c A hc => ?_⟩
  rw [mul_right_comm (4 * D), Box.sample, ← Real.norm_eq_abs]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := fence p B.δ)]
  · apply norm_setIntegral_le_of_norm_le_const K.measure_lt_top
    intro y hy
    exact (cost_dot ..).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hD y hy) (by positivity)) (hc _ (fence_map b _ hy))
      (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans (hD y hy))))
  intro y hy
  have : τ y = 0 := not_not.mp (fun h => hy (hτ.2 h))
  rw [this, zero_dotProduct]

theorem senses_price (h : B.Senses p) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ c, (∀ b, ContinuousOn c (B.footprint b)) → ∀ A, 0 ≤ A →
        (∀ b, ∀ x ∈ B.footprint b, ‖c x‖ ≤ A) → cdGauge k (B.act c) (C * A) := by
  obtain ⟨tests, fin, ok, cost⟩ := h
  have : Finite tests := fin
  choose D hD using fun τ : tests => cost_sample (ok _ τ.2)
  obtain ⟨M, hM⟩ := Finite.exists_le D
  obtain ⟨C, hC, hc⟩ := cost k
  refine ⟨C * max 1 M, by positivity, fun c e A hA u => ?_⟩
  rw [mul_assoc]
  exact hc _ e _ (by positivity) fun τ hτ b m => (hD ⟨τ,hτ⟩ b m c A (u b)).trans
    (mul_le_mul_of_nonneg_right ((hM _).trans (le_max_right ..)) hA)

/-! ## The sensor as a Cartesian test -/

def coil (b : Bool) (p : ℕ) (u : Ground (V 4)) : VField :=
  (cell (shift p)).indicator (fun y => lensX (putAt b) y *ᵥ u.uncurry y)

variable {y : V 4} {u : Ground (V 4)}

theorem coil_cell (b : Bool) (u : Ground (V 4)) (hy : y ∈ cell (shift p)) :
    coil b p u y = lensX (putAt b) y *ᵥ u.uncurry y :=
  indicator_of_mem hy _

private theorem probe_cell (hp : 0 < P) (hu : Probe P u)
    (hy : y ∈ cell P) (hs : y ∈ footprint u) : cell P ∈ 𝓝 y := by
  obtain ⟨a, ha, he⟩ := hu.early
  have ht := (he.tsupport hp ha hs.1).1
  have lo : 0 < y 0 := by
    refine lt_of_le_of_ne' hy.1.1 fun e => ?_
    rw [e] at ht
    simp [slabNo] at ht
    exact ha.not_ge ht
  have hi : y 0 < P := by
    refine lt_of_le_of_ne hy.1.2 fun e => ?_
    rw [e] at ht
    simp [slabNo, hp.ne'] at ht
    exact ha.not_ge ht
  have hx := (hu.held hs).1.trans (show (0.115 : ℝ) < 0.138 by norm_num)
  filter_upwards [(continuous_apply 0).continuousAt (Icc_mem_nhds lo hi),
    (continuous_rad.comp continuous_sp).continuousAt (ge_mem_nhds hx)] with z hz h
  exact ⟨hz, small_cube h⟩

theorem coil_supp (hy : coil b p u y ≠ 0) :
    y ∈ cell (shift p) ∧ y ∈ footprint u := by
  have hc : y ∈ cell (shift p) := not_not.mp fun h => hy (indicator_of_notMem h _)
  rw [coil_cell b u hc] at hy
  exact ⟨hc, mem_footprint hc.2 (fun h => hy (by rw [h, Matrix.mulVec_zero]))⟩

theorem coil_test (hp : 0 < shift p) (h : Vista b p) (hu : Probe (shift p) u)
    (hm : footprint u ⊆ belt B.δ) :
    B.Tester p (coil b p u) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro y
    have S : IsClosed (cell (shift p) ∩ footprint u) :=
      (compact_cell _).isClosed.inter isClosed_footprint
    by_cases hy : y ∈ cell (shift p) ∩ footprint u
    · exact (h.X.matrix_mulVec hu.profile.cd).contDiffAt.congr_of_eventuallyEq
        (mem_of_superset (probe_cell hp hu hy.1 hy.2) (fun _ => coil_cell b u))
    refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
    filter_upwards [S.isOpen_compl.mem_nhds hy] with z hz
    exact not_not.mp fun hn => hz (coil_supp hn)
  exact fun y hy => ⟨(coil_supp hy).1.1, hm (coil_supp hy).2⟩

theorem coil_pair (h : Vista b p) (hu : Probe (shift p) u) (hy : y ∈ cell (shift p))
    (m : ℤ) (c : VField) :
    coil b p u y ⬝ᵥ c (putAt b (y + tx (m * shift p) 0)) =
      u.uncurry (y + tx (m * shift p) 0) ⬝ᵥ lensCov (putAt b) c (y + tx (m * shift p) 0) := by
  rw [coil_cell b u hy, timed hu.time, lensCov, h.shift_X,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-! ## Comparison with the chamber reading -/

private theorem integral_cell [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (hf : IntegrableOn f (cell P)) :
    (∫ y in cell P, f y) = ∫ t in Icc 0 P, ∫ x in cube, f (tx t x) := by
  have e : (fun z => tx z.1 z.2) ⁻¹' cell P = Icc 0 P ×ˢ cube := by
    ext
    simp [cell, strip]
  have he := (txCLE 3).toHomeomorph.measurableEmbedding
  rw [← Feedback.tx_volume.setIntegral_preimage_emb he, e]
  apply setIntegral_prod
  rw [← e]
  exact (Feedback.tx_volume.integrableOn_comp_preimage he).mpr hf

private theorem reading_cell (d : FIR (Fin 4)) (m : ℤ) (i : ℕ)
    (v : Ground (Fin 4 → ℂ)) (g : V 4 → ℂ) (hg : Integrable g)
    (hs : Function.support g ⊆ cell P)
    (he : ∀ y ∈ cell P, g y = (Complex.ofReal ∘ (d.sensor i).uncurry (y + tx (m * P) 0)) ⬝ᵥ
      v.uncurry (y + tx (m * P) 0)) :
    d.reading P v m i = ∫ y, g y := by
  have hz : ∀ y ∉ cell P, g y = 0 := fun _ h => not_not.mp fun e => h (hs e)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_cell hg.integrableOn,
    FIR.reading,
    ← (measurePreserving_add_right volume ((m : ℝ) * P)).setIntegral_preimage_emb
      (Homeomorph.addRight _).measurableEmbedding,
    preimage_add_const_Icc, sub_self, add_sub_cancel_left]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht =>
    setIntegral_congr_fun isCompact_cube.measurableSet fun x hx => ?_
  rw [he (tx t x) (by simpa only [cell, strip, mem_ofPred, tx_zero, sp_tx] using And.intro ht hx),
    ← tx_add, add_zero, Ground.uncurry_tx, Ground.uncurry_tx]

private theorem pair_complex (u a b : V 4) :
    (⟨u ⬝ᵥ a, u ⬝ᵥ b⟩ : ℂ) = (Complex.ofReal ∘ u) ⬝ᵥ (fun j => ⟨a j, b j⟩) := by
  apply Complex.ext <;> simp [dotProduct, Complex.re_sum, Complex.im_sum]

private theorem integrable_pair {f g : V 4 → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun y => (⟨f y, g y⟩ : ℂ)) := by
  have e : (fun y => (⟨f y, g y⟩ : ℂ)) = fun y => ↑(f y) + ↑(g y) * Complex.I :=
    funext fun _ => (Complex.re_add_im _).symm
  rw [e]
  exact hf.ofReal.add (hg.ofReal.mul_const _)

theorem reading_listen (h : Vista b p) (d : FIR (Fin 4)) (i : ℕ)
    (hu : Probe (shift p) (d.sensor i))
    (hτ : B.Tester p (coil b p (d.sensor i)))
    {c : Fin 2 → VField} (hc : ∀ j, ContinuousOn (c j) (B.footprint b))
    (v : Ground (Fin 4 → ℂ))
    (hv : ∀ y, rad (sp y) ≤ 0.115 → ∀ j, v.uncurry y j =
      ⟨lensCov (putAt b) (c 0) y j, lensCov (putAt b) (c 1) y j⟩)
    (m : ℤ) :
    d.reading (shift p) v m i =
      ⟨listen p (coil b p (d.sensor i)) b m (c 0), listen p (coil b p (d.sensor i)) b m (c 1)⟩ := by
  rw [listen_eq_sample h hτ (hc 0), listen_eq_sample h hτ (hc 1)]
  let f (j : Fin 2) (y : V 4) :=
    coil b p (d.sensor i) y ⬝ᵥ c j (putAt b (y + tx (m * shift p) 0))
  let g (y : V 4) : ℂ := ⟨f 0 y, f 1 y⟩
  have hf j : Integrable (f j) := sample_integrable h hτ (hc j) _
  have hg : Integrable g := integrable_pair (hf 0) (hf 1)
  rw [reading_cell d m i v g hg]
  · exact Complex.ext (integral_re hg).symm (integral_im hg).symm
  · intro y hy
    refine (coil_supp (b := b) (u := d.sensor i) (y := y) ?_).1
    intro e
    apply hy
    unfold g f
    rw [e, zero_dotProduct, zero_dotProduct]
    rfl
  intro y hy
  unfold g f
  rw [coil_pair h hu hy, coil_pair h hu hy, pair_complex]
  by_cases e : (d.sensor i).uncurry (y + tx (m * shift p) 0) = 0
  · rw [e, show Complex.ofReal ∘ (0 : V 4) = 0 from funext fun _ => Complex.ofReal_zero,
      zero_dotProduct, zero_dotProduct]
  have hs := mem_footprint (by rw [sp_add, sp_tx, add_zero]; exact hy.2) e
  rw [funext (hv _ (hu.held hs).1.le)]

/-! ## Installation

Carry stresses back to Cartesian components. The time slab decides
the multiplier, but does not affect smoothness or jet costs, since
each individual stress is off near the slab boundaries.
-/

/-- Stationary stress carried back by the inverse stress matrix. -/
def platen (b : Bool) (y : V 4) : Mat 10 10 :=
  (stressMat (lensX (putAt b) y))⁻¹

def supply (b : Bool) (q : Ground (EAlg.Ten ℝ)) : Fabric :=
  (zone b 0.132).indicator (fun x => platen b (getAt b x) *ᵥ q.uncurry (getAt b x))

def docket (p : ℕ) (b : Bool) (x : V 4) : ℤ :=
  slabNo (shift p) (getAt b x 0)

/-- Send a single stress on each sheet with amplitude given by the test there. -/
def send (p : ℕ) (b : Bool) (τ : VField) (q : Ground (EAlg.Ten ℝ)) :
    VField →ₗ[ℝ] Fabric where
  toFun c x := listen p τ b (docket p b x) c • supply b q x
  map_add' c d := by
    funext x
    simp only [Pi.add_apply, map_add, add_smul]
  map_smul' a c := by
    funext x
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul, smul_eq_mul, mul_smul]

theorem send_apply (p : ℕ) (b : Bool) (τ : VField) (q : Ground (EAlg.Ten ℝ))
    (c : VField) (x : V 4) :
    send p b τ q c x = listen p τ b (docket p b x) c • supply b q x := rfl

attribute [irreducible] send

/-- Elementary geometry facts at the two chambers. -/
structure Site : Prop where
  vista (b : Bool) (p : ℕ) : Vista b p
  ne (b : Bool) (y : V 4) : putAt b y ≠ 0
  read (b : Bool) (y : V 4) : getAt b (putAt b y) = y
  get (b : Bool) (y : V 4) : ContDiffAt ℝ ∞ (getAt b) (putAt b y)
  platen_cd (b : Bool) : ContDiff ℝ ∞ (platen b)
  stress_det (b : Bool) (y : V 4) : (stressMat (lensX (putAt b) y)).det ≠ 0
  apart {b b' : Bool} : b ≠ b' → Disjoint (zone b 0.115) (zone b' 0.132)
  in_nhds {b : Bool} {x : V 4} : x ∈ zone b 0.115 → zone b 0.132 ∈ 𝓝 x
  out_nhds {b : Bool} {x : V 4} : x ≠ 0 → x ∉ zone b 0.115 → (zone b 0.115)ᶜ ∈ 𝓝 x
  dy_zone {b : Bool} {x : V 4} (p : ℕ) : dy p x ∈ zone b 0.132 ↔ x ∈ zone b 0.132

private theorem zmono {r s : ℝ} (hrs : r ≤ s) : zone b r ⊆ zone b s :=
  image_mono (fun _ h => le_trans h hrs)

variable {x : V 4} {q : Ground (EAlg.Ten ℝ)}

theorem send_support : Function.support (send p b τ q c) ⊆ Function.support (supply b q) :=
  fun _ hx he => hx (by rw [send_apply, he, smul_zero])

namespace Site

variable (h : Site)
include h

theorem supply_put (hy : rad (sp y) ≤ 0.132) :
    supply b q (putAt b y) = platen b y *ᵥ q.uncurry y := by
  have hz : putAt b y ∈ zone b 0.132 := ⟨_, hy, rfl⟩
  rw [supply, indicator_of_mem hz, h.read]

theorem supply_support : Function.support (supply b q) ⊆ putAt b '' footprint q := by
  intro x hx
  have hz : x ∈ zone b 0.132 := not_not.mp fun e => hx (indicator_of_notMem e _)
  obtain ⟨y, hy : rad (sp _) ≤ _, rfl⟩ := hz
  exact ⟨_, mem_footprint (small_cube (hy.trans (by norm_num)))
    (fun he => hx (by rw [h.supply_put hy, he, Matrix.mulVec_zero])), rfl⟩

private theorem supply_zone (hq : Spark P q) :
    Function.support (supply b q) ⊆ zone b 0.115 :=
  h.supply_support.trans (image_mono fun _ hy => (hq.held hy).1.le)

theorem supply_echo (hq : Spark (shift p) q) : Echo p (supply b q) := by
  intro x
  by_cases hx : x ∈ zone b 0.132
  · obtain ⟨y, hy, rfl⟩ := hx
    have hz : rad (sp (y + tx (shift p) 0)) ≤ 0.132 := by rw [sp_add, sp_tx, add_zero]; exact hy
    have hq' := timed hq.time y 1
    have hX := (h.vista b p).shift_X y 1
    rw [Int.cast_one, one_mul] at hq' hX
    rw [← (h.vista b p).shift_put, h.supply_put hz, h.supply_put hy, hq', platen, hX, platen]
  rw [supply, indicator_of_notMem ((h.dy_zone p).not.mpr hx), indicator_of_notMem hx]

theorem send_recent (hp : 0 < shift p) (hq : Spark (shift p) q) :
    recenter p (send p b τ q c) = send p b τ q (recenter p c) := by
  funext x
  rw [recenter_apply, send_apply, send_apply, h.supply_echo hq]
  by_cases e : supply b q x = 0
  · rw [e, smul_zero, smul_zero]
  obtain ⟨y, -, rfl⟩ := h.supply_support e
  have sh := slabNo_add hp (y 0) 1
  rw [Int.cast_one, one_mul] at sh
  rw [listen_recenter (h.vista b p), docket, docket, ← (h.vista b p).shift_put,
    h.read, h.read, Pi.add_apply, tx_zero, sh]

private theorem supply_off (hq : Spark P q) (hx : x ≠ 0) (hz : x ∉ zone b 0.115) :
    supply b q =ᶠ[𝓝 x] 0 := by
  filter_upwards [h.out_nhds hx hz] with z hz
  exact not_not.mp fun hn => hz (h.supply_zone hq hn)

theorem supply_cd (hq : Spark P q) : IsCd ∞ (supply b q) := by
  constructor
  · by_contra hn
    obtain ⟨y, -, e⟩ := h.supply_support hn
    exact h.ne b y e
  intro x hx
  by_cases hz : x ∈ zone b 0.115
  · have hg : ContDiffAt ℝ ∞ (getAt b) x := by
      obtain ⟨y, -, rfl⟩ := hz
      exact h.get b y
    exact (((h.platen_cd b).matrix_mulVec hq.profile.cd).contDiffAt.comp _ hg).congr_of_eventuallyEq
      (mem_of_superset (h.in_nhds hz) fun _ hz => indicator_of_mem hz _)
  exact contDiffAt_const.congr_of_eventuallyEq (h.supply_off hq hx hz)

private theorem docket_near (hp : 0 < shift p) (hq : Spark (shift p) q) (hx : x ≠ 0) :
    ∀ᶠ z in 𝓝 x, supply b q z = 0 ∨ docket p b z = docket p b x := by
  by_cases hz : x ∈ zone b 0.115
  · have ht : ContinuousAt (fun x => getAt b x 0) x := by
      obtain ⟨y, -, rfl⟩ := hz
      exact (continuous_apply 0).continuousAt.comp (h.get b y).continuousAt
    by_cases e : docket p b x * shift p < getAt b x 0
    · exact (ht.eventually (eventually_slabNo hp e)).mono fun _ h => Or.inr h
    obtain ⟨_, ha, hl⟩ := hq.late
    have he := hl.eventually_zero hp ha ((sub_nonpos.mpr (not_lt.mp e)).trans (half_pos hp).le)
    filter_upwards [ht.eventually he, h.in_nhds hz] with z he hz
    left
    rw [supply, indicator_of_mem hz, Ground.uncurry, he, Pi.zero_apply, Matrix.mulVec_zero]
  exact (h.supply_off hq hx hz).mono fun _ h => Or.inl h

theorem send_germ (hp : 0 < shift p) (hq : Spark (shift p) q) (hx : x ≠ 0) :
    send p b τ q c =ᶠ[𝓝 x] listen p τ b (docket p b x) c • supply b q := by
  filter_upwards [h.docket_near (b := b) hp hq hx] with z hz
  rw [send_apply, Pi.smul_apply]
  rcases hz with hz | hz
  · rw [hz, smul_zero, smul_zero]
  rw [hz]

theorem send_cd (hp : 0 < shift p) (hq : Spark (shift p) q) :
    IsCd ∞ (send p b τ q c) where
  at_zero := by rw [send_apply, (h.supply_cd hq).at_zero, smul_zero]
  contDiffAt hx := (((h.supply_cd hq).const_smul _).contDiffAt hx).congr_of_eventuallyEq
    (h.send_germ hp hq hx)

theorem send_cost (hp : 0 < p) (b : Bool) (hτ : B.Tester p τ) (hq : Spark (shift p) q)
    (k : ℕ) :
    ∃ C : ℝ, ∀ c, ContinuousOn c (B.footprint b) → ∀ A, 0 ≤ A →
        (∀ m, |Box.sample p τ c b m| ≤ A) → cdGauge k (send p b τ q c) (C * A) := by
  have ht := shift_pos (Int.natCast_pos.mpr hp)
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  obtain ⟨C, hC⟩ :=
    (h.supply_echo (b := b) hq).cd_mem hp ((h.supply_cd hq).of_le hk)
  refine ⟨C, fun c hc A hA hs =>
    ⟨(h.send_cd ht hq).of_le hk, mul_nonneg hC.nonneg hA, fun {x} hx => ?_⟩⟩
  rw [cnorm_congr (h.send_germ ht hq hx), cnorm_const_smul _ hC.isCd hx,
    listen_eq_sample (h.vista b p) hτ hc, mul_comm C]
  exact mul_le_mul (hs _) (hC.bound hx) (cnorm_nonneg ..) hA

private theorem lens_send (hp : 0 < shift p) (hq : Spark (shift p) q)
    (hy : rad (sp y) ≤ 0.130) :
    lensStress (putAt b) (send p b τ q c) =ᶠ[𝓝 y]
      listen p τ b (slabNo (shift p) (y 0)) c • q.uncurry := by
  have he := h.send_germ (b := b) (τ := τ) (c := c) hp hq (h.ne b y)
  rw [docket, h.read] at he
  have hb : rad (sp y) < 0.132 := hy.trans_lt (by norm_num)
  filter_upwards [((h.vista b p).put.tendsto y).eventually he,
    (continuous_rad.comp continuous_sp).continuousAt (ge_mem_nhds hb)] with z he hz
  rw [lensStress, he, Pi.smul_apply, h.supply_put hz, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, platen,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.stress_det b z)), Matrix.one_mulVec]
  rfl

end Site

/-! ## A finite installation -/

structure Wall where
  δ : ℝ
  slot : Bool → Slot
deriving Inhabited

namespace Wall

structure OK (w : Wall) (p : ℕ) : Prop where
  ticks : 0 < p
  pos : 0 < w.δ
  small : w.δ ≤ 0.001
  slot (b : Bool) : (w.slot b).OK (shift p)
  gap (b : Bool) : (w.slot b).Gap w.δ

theorem exists_ok (hp : 0 < p) (s : Bool → Slot)
    (h : ∀ b, (s b).OK (shift p)) : ∃ δ, OK ⟨δ, s⟩ p := by
  have hg : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ b, (s b).Gap δ :=
    eventually_all.mpr fun b => (h b).margin (shift_pos (Int.natCast_pos.mpr hp))
  have e : ∀ᶠ δ in 𝓝[>] (0 : ℝ), OK ⟨δ, s⟩ p := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 0.001),
      nhdsWithin_le_nhds hg] with δ hd g using ⟨hp, hd.1, hd.2, h, g⟩
  exact e.exists

def test (w : Wall) (p : ℕ) (b : Bool) (i : ℕ) : VField := coil b p ((w.slot b).sensor i)

def panel (w : Wall) (p : ℕ) (b : Bool) : VField →ₗ[ℝ] Fabric :=
  ∑ i ∈ Finset.range (w.slot b).count, send p b (w.test p b i) ((w.slot b).stress i)

def box (w : Wall) (p : ℕ) : Box := ⟨w.δ, ∑ b, w.panel p b⟩

variable {w : Wall}

private theorem act_sum (c : VField) : (w.box p).act c = ∑ b, w.panel p b c :=
  LinearMap.sum_apply ..

private theorem foot_sub : (w.box p).footprint b ⊆ zone b 0.115 :=
  image_mono fun _ hy => hy.2

private theorem panel_sum (c : VField) :
    w.panel p b c =
      ∑ i ∈ Finset.range (w.slot b).count, send p b (w.test p b i) ((w.slot b).stress i) c :=
  LinearMap.sum_apply ..

namespace OK

variable (hw : w.OK p)
include hw

theorem span : 0 < shift p := shift_pos (Int.natCast_pos.mpr hw.ticks)

variable (h : Site)
include h

theorem tester (b : Bool) (i : ℕ) : (w.box p).Tester p (w.test p b i) :=
  coil_test hw.span (h.vista b p) ((hw.slot b).probe i) ((hw.gap b).sensor i)

private theorem panel_supp : Function.support (w.panel p b c) ⊆ (w.box p).footprint b := by
  intro x hx
  by_contra ho
  apply hx
  rw [panel_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => not_not.mp fun hn =>
    ho (image_mono ((hw.gap b).stress i) (h.supply_support (send_support hn)))

private theorem panel_mute (hc : EqOn c 0 ((w.box p).footprint b)) : w.panel p b c = 0 := by
  rw [panel_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  funext x
  rw [send_apply, listen_mute (hw.tester h b i) hc, zero_smul]
  rfl

private theorem supp (c : VField) :
    Function.support ((w.box p).act c) ⊆ ⋃ b, (w.box p).footprint b := by
  intro x hx
  by_contra ho
  apply hx
  rw [act_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun b _ => not_not.mp fun hn =>
    ho (mem_iUnion.mpr ⟨b, hw.panel_supp h hn⟩)

private theorem act_zone :
    EqOn ((w.box p).act c) (w.panel p b c) (zone b 0.132) := by
  intro x hx
  rw [act_sum, Finset.sum_apply]
  exact Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun b' _ ne => not_not.mp fun hn =>
    disjoint_left.mp (h.apart ne) (foot_sub (hw.panel_supp h hn)) hx

private theorem region {r : ℝ} (hr : r ∈ Icc 0.115 0.130)
    (hc : Function.support c ⊆ zone b r) :
    Function.support ((w.box p).act c) ⊆ zone b r := by
  have he : (w.box p).act c = w.panel p b c := by
    rw [act_sum]
    refine Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun b' _ ne =>
      hw.panel_mute h fun x hx => not_not.mp fun hn => ?_
    exact disjoint_left.mp (h.apart ne) (foot_sub hx)
      (zmono (hr.2.trans (by norm_num)) (hc hn))
  rw [he]
  exact (hw.panel_supp h).trans (foot_sub.trans (zmono hr.1))

private theorem silent : EqOn ((w.box p).act c) 0 (tube p w.δ) := by
  rintro x ⟨b, y, _, rfl, hy, -⟩
  have hz : putAt b y ∈ zone b 0.132 := ⟨_, (hy.trans hw.small).trans (by norm_num), rfl⟩
  rw [hw.act_zone h hz]
  by_contra hn
  obtain ⟨z, hz, e⟩ := hw.panel_supp h hn
  have he := congrArg (getAt b) e
  rw [h.read, h.read] at he
  subst z
  have : 2 * w.δ ≤ w.δ := hz.1.trans hy
  exact (lt_two_mul_self hw.pos).not_ge this

private theorem senses : (w.box p).Senses p := by
  let N (b : Bool) := Finset.range (w.slot b).count
  refine ⟨⋃ b, w.test p b '' (N b : Set ℕ),
    finite_iUnion fun b => (N b).finite_toSet.image _, ?_, fun k => ?_⟩
  · intro τ ht
    obtain ⟨b, i, -, rfl⟩ := mem_iUnion.mp ht
    exact hw.tester h b i
  choose C cost using fun b i =>
    h.send_cost hw.ticks b (hw.tester h b i) ((hw.slot b).spark i) k
  let M := ∑ b, ∑ i ∈ N b, C b i
  refine ⟨max 1 M, by positivity, fun c hc A hA hs => ?_⟩
  apply (cdGauge_valid k).mono _ (mul_le_mul_of_nonneg_right (le_max_right ..) hA)
  unfold M
  rw [act_sum, Finset.sum_mul]
  apply (cdGauge_valid k).sum
  intro b _
  rw [panel_sum, Finset.sum_mul]
  apply (cdGauge_valid k).sum
  exact fun i hi => cost b i _ (hc b) _ hA (hs _ (mem_iUnion.mpr ⟨b, i, hi, rfl⟩) b)

theorem playing : (w.box p).Playing p where
  pos := hw.pos
  small := hw.small
  recent c := by
    rw [act_sum, act_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [panel_sum, panel_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => h.send_recent hw.span ((hw.slot b).spark i)
  supp := hw.supp h
  silent _ := hw.silent h
  mute hc x hx := by
    rw [hw.act_zone h (zmono (by norm_num : (0.130 : ℝ) ≤ 0.132) hx), hw.panel_mute h hc]
  region := hw.region h
  smooth c := by
    rw [act_sum]
    refine IsCd.sum fun b _ => ?_
    rw [panel_sum]
    exact IsCd.sum fun i _ => h.send_cd hw.span ((hw.slot b).spark i)
  senses := hw.senses h
  price := senses_price (hw.senses h)

end OK

/-- The coefficient in front of each output stress. -/
def level (w : Wall) (p : ℕ) (b : Bool) (c : VField) (m : ℤ) (i : ℕ) : ℝ :=
  listen p (w.test p b i) b m c

theorem OK.lens_act (hw : w.OK p) (h : Site) (hy : rad (sp y) ≤ 0.130) :
    lensStress (putAt b) ((w.box p).act c) =ᶠ[𝓝 y]
      ∑ i ∈ Finset.range (w.slot b).count,
        w.level p b c (slabNo (shift p) (y 0)) i • ((w.slot b).stress i).uncurry := by
  let s := Finset.range (w.slot b).count
  let L (i : ℕ) := w.level p b c (slabNo (shift p) (y 0)) i • ((w.slot b).stress i).uncurry
  have e : ∀ᶠ z in 𝓝 y, ∀ i ∈ s,
      lensStress (putAt b) (send p b (w.test p b i) ((w.slot b).stress i) c) z = L i z :=
    s.eventually_all.mpr fun i _ => h.lens_send hw.span ((hw.slot b).spark i) hy
  have hb : rad (sp y) < 0.132 := hy.trans_lt (by norm_num)
  filter_upwards [e, (continuous_rad.comp continuous_sp).continuousAt (ge_mem_nhds hb)] with z he hz
  have hm : putAt b z ∈ zone b 0.132 := ⟨_, hz, rfl⟩
  rw [lensStress, hw.act_zone h hm, panel_sum, Finset.sum_apply, Matrix.mulVec_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl he

theorem OK.reading (hw : w.OK p) (h : Site) {d : FIR (Fin 4)}
    (hd : d.sensor = (w.slot b).sensor)
    {c : Fin 2 → VField} (hc : ∀ j, ContinuousOn (c j) ((w.box p).footprint b))
    (v : Ground (Fin 4 → ℂ))
    (hv : ∀ y, rad (sp y) ≤ 0.115 → ∀ j, v.uncurry y j =
      ⟨lensCov (putAt b) (c 0) y j, lensCov (putAt b) (c 1) y j⟩)
    (m : ℤ) (i : ℕ) :
    d.reading (shift p) v m i = ⟨w.level p b (c 0) m i, w.level p b (c 1) m i⟩ := by
  unfold level test
  rw [← hd]
  refine reading_listen (h.vista b p) d i ?_ ?_ hc v hv m
  · rw [hd]; exact (hw.slot b).probe i
  rw [hd]; exact hw.tester h b i

end Wall

end

/-!
# Feeding the gauge wave

After divergence, a slot of auxiliary stress actuators gives an FIR in
the chamber constraint wave. Here we define it in terms of the extended
chamber metric, check the schedules, and in particular prove a density
property of the achievable FIR senders. The latter permits genuine
stabilization: FIR tuning can use these restricted senders.

The density property comes from the absence of Killing vectors in a
spacetime tile (Einstein adjoint complex); we can arrange a shield
there. In application to PRS III.G, the actuators are just auxiliary:
they belong to the gauge regulator for solving through the launch,
not to the wave equations of the physical vacuum fields.
-/

open Ha _root_.Set _root_.Filter EAlg EAlg.Reduced WJ Boiler Storm
open Cyl (Fabric shift)
open Render (VField)
open scoped _root_.Matrix Matrix.Norms.Elementwise ENat _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ

/-- The only significant parameter for the chamber stress divergence
is the gradient of `sigma`, constant even on the wave extensions. -/
def ruleD : Param := (0, (grad sigma 0, 0), 0, 0)

def sparkFiber (j k : Jet1 G) : V 4 :=
  (normC j.1)⁻¹ *ᵥ D (ruleD, j) k

def signal (u s : Ground G) : Ground (V 4) :=
  fun t x => sparkFiber (u.j1 t x) (s.j1 t x)

/-- Wave FIR induced by a slot (with the wave acceleration
normalization). -/
def Slot.dose (l : Slot) (u : Ground G) : FIR (Fin 4) :=
  ⟨l.count, l.sensor, fun i => signal u (l.stress i)⟩

def slots (P : ℝ) (u : Ground G) : Set (Ground (V 4)) :=
  signal u '' {s | Spark P s}

/-- Regularity for the wave extension. -/
structure Sound (k : ℕ∞) (P : ℝ) (u : Ground G) : Prop where
  profile : Profile (k + 1) u
  good (y : V 4) : Good (u.uncurry y)
  time : Function.Periodic u P

section

variable {u s : Ground (Ten ℝ)} {k : ℕ∞} {P : ℝ}

/-! ## Basic formulas -/

theorem signal_uncurry (u s : Ground G) (y : V 4) :
    (signal u s).uncurry y = sparkFiber (j1 u.uncurry y) (j1 s.uncurry y) := by
  rw [← Ground.uncurry_j1, ← Ground.uncurry_j1]
  rfl

theorem sparkFiber_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    {j k : E → Jet1 G} {x} (hj : ContDiffAt ℝ n j x) (hk : ContDiffAt ℝ n k x)
    (h : Good (j x).1) :
    ContDiffAt ℝ n (fun y => sparkFiber (j y) (k y)) x :=
  ((normC_cd hj.fst h).matrix_inv h.normC_det).matrix_mulVec
    ((D_cd (contDiffAt_const.prodMk hj) h).clm_apply hk)

theorem sparkFiber_zero (j : Jet1 G) : sparkFiber j 0 = 0 := by
  rw [sparkFiber, map_zero, Matrix.mulVec_zero]

theorem signal_smul (u s : Ground G) (a : ℝ) : signal u (a • s) = a • signal u s := by
  funext t x
  simp only [signal, Ground.j1_smul, Pi.smul_apply, sparkFiber, map_smul, Matrix.mulVec_smul]

theorem signal_zero (u : Ground G) : signal u 0 = 0 := by
  simpa only [zero_smul] using signal_smul u 0 0

private theorem signal_cut (t : ℝ) (x : V 3) (h : s.j1 t x = 0) : signal u s t x = 0 := by
  rw [signal, h, sparkFiber_zero]

theorem signal_footprint : footprint (signal u s) ⊆ footprint s :=
  (footprint_of_zero signal_cut).trans footprint_j1

theorem signal_late (hp : 0 < P) (hs : Spark P s) : ∃ pad > 0, Late P pad (signal u s) := by
  obtain ⟨_, h, e⟩ := hs.late
  exact ⟨_, h, (e.j1 hp h).of_zero signal_cut⟩

theorem Sound.signal_time (hu : Sound k P u) (hs : Spark P s) :
    Function.Periodic (signal u s) P := by
  intro t
  funext x
  simp only [signal, periodic_j1 hu.time t, periodic_j1 hs.time t]

theorem Sound.signal_profile (hu : Sound k P u) (hs : Spark P s) : Profile k (signal u s) := by
  have h₁ := hu.profile.j1
  have h₂ := (hs.profile.of_le (le_top : k + 1 ≤ _)).j1
  constructor
  · exact contDiff_iff_contDiffAt.mpr fun y =>
      sparkFiber_cd h₁.cd.contDiffAt h₂.cd.contDiffAt (hu.good y)
  exact fun t x i => congrArg₂ sparkFiber (h₁.per t x i) (h₂.per t x i)

theorem Spark.zero : Spark P 0 :=
  ⟨.zero, fun _ => rfl, (by rw [footprint_zero]; exact empty_subset _), 1, one_pos, .zero⟩

theorem Spark.smul (hs : Spark P s) (a : ℝ) : Spark P (a • s) := by
  have hz : ∀ t x, s t x = 0 → (a • s) t x = 0 :=
    fun t x h => by rw [Pi.smul_apply, Pi.smul_apply, h, smul_zero]
  obtain ⟨_, h, e⟩ := hs.late
  exact ⟨hs.profile.smul a, (fun t => congrArg (a • ·) (hs.time t)),
    (footprint_of_zero hz).trans hs.held, _, h, e.of_zero hz⟩

/-! ## Getting a dose -/

variable {l : Slot}

theorem Slot.OK.dose_nice (hl : l.OK P) (hp : 0 < P) (hu : Sound k P u) :
    (l.dose u).Nice P k :=
  ⟨fun i => (hl.probe i).profile.of_le le_top, fun i => hu.signal_profile (hl.spark i),
    fun i => (hl.probe i).time, fun i => hu.signal_time (hl.spark i),
    fun i => (hl.probe i).early, fun i => signal_late hp (hl.spark i),
    fun i hi => ⟨(hl.zero i hi).1, (congrArg _ (hl.zero i hi).2).trans (signal_zero u)⟩⟩

theorem Slot.OK.dose_held (hl : l.OK P) (u : Ground G) : (l.dose u).Held jacket :=
  ⟨fun i => (hl.probe i).held, fun i => signal_footprint.trans (hl.spark i).held⟩

theorem exists_slot {d : FIR (Fin 4)}
    (hd : d.Nice P k) (hf : d.Held jacket)
    (hc : ∀ i, Profile ⊤ (d.sensor i))
    (hs : ∀ i < d.count, d.sender i ∈ slots P u) :
    ∃ l : Slot, l.OK P ∧ l.dose u = d := by
  have ex (i : ℕ) : ∃ s, Spark P s ∧ signal u s = d.sender i ∧ (d.count ≤ i → s = 0) := by
    rcases lt_or_ge i d.count with hi | hi
    · obtain ⟨_, he, e⟩ := hs i hi
      exact ⟨_, he, e, fun h => (hi.not_ge h).elim⟩
    exact ⟨0, .zero, (signal_zero _).trans (hd.zero i hi).2.symm, fun _ => rfl⟩
  choose s h₀ h₁ h₂ using ex
  refine ⟨⟨d.count, d.sensor, s⟩,
    ⟨fun i => ⟨hc i, hd.periodicSensor i, hf.sensor i, hd.early i⟩,
      h₀, fun i hi => ⟨(hd.zero i hi).1, h₂ i hi⟩⟩, ?_⟩
  exact congrArg (FIR.mk d.count d.sensor) (funext h₁)

/-- Ground convention for the boiler's wave extension. -/
def glass (b : Bool) (g : Fabric) : Ground G := Ground.curry (torU b g)

variable {b : Bool} {g : Fabric}

theorem glass_near {y : V 4} (hy : rad (sp y) ≤ 0.1385) :
    (glass b g).uncurry =ᶠ[𝓝 y] outU b g := by
  rw [glass, Ground.uncurry_curry]
  exact torU_near b g hy

theorem pan_sound {n : ℕ∞ω} {p : ℕ} {d : VField}
    (h : Pan n p b g d) (hk : (k : ℕ∞ω) ≤ n) :
    Sound k (shift p) (glass b g) := by
  have hc : ContDiff ℝ (↑(k+1) : ℕ∞ω) (torU b g) :=
    h.u.cd.of_le (add_le_add hk (by decide : (1 : ℕ∞ω) ≤ 2))
  unfold glass
  refine ⟨⟨?_, fun t => h.u.per t trivial⟩, ?_, h.u.time⟩
  · rwa [Ground.uncurry_curry]
  rw [Ground.uncurry_curry]
  exact h.goodU

/-! ## Physical interpretation -/

theorem grad_sigma_const (x : V 4) : grad sigma 0 = grad sigma x := by
  let proj : V 4 →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.proj 0
  change grad proj 0 = grad proj x
  unfold grad pd
  simp only [proj.fderiv]

private theorem sigma_cd {n : ℕ∞ω} : ContDiff ℝ n sigma :=
  contDiff_const.mul (contDiff_apply ℝ ℝ 0)

theorem signal_disk (s : Ground G) (d : VField) {y : V 4}
    (hy : rad (sp y) ≤ 0.1385) :
    (signal (glass b g) s).uncurry y =
      (normC (outU b g y))⁻¹ *ᵥ
        D (calParam b g d y, j1 (outU b g) y) (j1 s.uncurry y) := by
  have e : D (ruleD, j1 (outU b g) y) = D (calParam b g d y, j1 (outU b g) y) :=
    D_congr (state_basic rfl (grad_sigma_const y))
  rw [signal_uncurry, j1_congr (glass_near hy), sparkFiber, e]
  rfl

/-- Physical metric in the chamber, built from extended field data. -/
def stone (u : Ground G) (y : V 4) : G := phys (sigma y) (u.uncurry y)

private theorem Sound.health (hu : Sound k P u) (U : Set (V 4)) :
    Weak.Healthy (k + 1) U (stone u) :=
  ⟨fun _ _ => phys_cd sigma_cd.contDiffAt hu.profile.cd.contDiffAt,
    fun _ _ => (hu.good _).phys_det _⟩

private theorem Sound.quantity (hu : Sound k P u) (q : V 4 → G) (y : V 4) :
    sparkFiber (j1 u.uncurry y) (j1 q y) =
      (normC (u.uncurry y))⁻¹ *ᵥ Weak.D (stone u) q y := by
  have hd : DifferentiableAt ℝ u.uncurry y :=
    hu.profile.cd.differentiable (by simp) y
  rw [sparkFiber, D_phys hd (sigma_cd.differentiable (by decide : (1 : ℕ∞ω) ≠ 0) y)
    (grad_sigma_const y)]
  rfl

def venue (P : ℝ) : Set (V 4) := jacket ∩ {y | y 0 ∈ Ioo (P/2) P}

def Lit (P : ℝ) (u : Ground G) : Prop :=
  Coord.NoKilling (fun y => mat (stone u y)) (venue P)

private theorem spark_tile (hp : 0 < P) {q : V 4 → G}
    (hq : ContDiff ℝ ∞ q) (hi : Weak.Inside (venue P) q) :
    ∃ s : Ground G, Spark P s ∧ ∀ y ∈ cell P, s.uncurry =ᶠ[𝓝 y] q := by
  obtain ⟨s, hs, ht, he⟩ := exists_tile hp hq hi.1
    (fun _ hy => (norm_le_rad _).trans_lt ((hi.2 hy).1.1.trans (by norm_num)))
    (fun _ hy => Ioo_subset_Ioo (half_pos hp).le le_rfl (hi.2 hy).2)
  have hsupp : cell P ∩ footprint s ⊆ venue P := by
    rintro y ⟨⟨ht, hx⟩, hy⟩
    apply hi.2
    by_contra hn
    exact notMem_tsupport_iff_eventuallyEq.mpr
      ((he y ht hx).trans (notMem_tsupport_iff_eventuallyEq.mp hn)) hy.1
  refine ⟨s, ⟨hs, ht, ?_, tile_late hp hs.per ht (fun y hy ht => (hsupp ⟨⟨ht, hy.2⟩, hy⟩).2)⟩,
    fun _ hy => he _ hy.1 hy.2⟩
  intro y hy
  obtain ⟨z, hz, e⟩ := retime hp ht hy
  change rad (sp y) < _ ∧ sp y ∉ _
  rw [← e]
  exact (hsupp hz).1

theorem venue_open : IsOpen (venue P) :=
  ((isOpen_lt (continuous_rad.comp continuous_sp) continuous_const).inter
    (isOpen_compl_singleton.preimage continuous_sp)).inter
      (isOpen_Ioo.preimage (continuous_apply 0))

theorem cost_vec (A : Mat 4 4) (v : V 4) : ‖A *ᵥ v‖ ≤ 4 * ‖A‖ * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have h : ‖A i‖ ≤ ‖A‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun _ => Matrix.norm_entry_le_entrywise_sup_norm A
  exact (cost_dot (A i) v).trans (by gcongr)

private theorem Sound.dense [Weak.API] (hu : Sound k P u) (hk : 100 ≤ k)
    (hl : Lit P u) (hp : 0 < P)
    (f : V 4 → V 4) (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ venue P) (ε : ℝ) (hε : 0 < ε) :
    ∃ v ∈ slots P u, ∀ y : V 4, y 0 ∈ Icc 0 P → sp y ∈ cube → ‖v.uncurry y - f y‖ ≤ ε := by
  let N y := normC (u.uncurry y)
  let target y := N y *ᵥ f y
  have cd y : ContDiffAt ℝ (k+1 : ℕ∞ω) N y :=
    normC_cd hu.profile.cd.contDiffAt (hu.good _)
  have ct : Continuous target :=
    (continuous_iff_continuousAt.mpr fun y => (cd y).continuousAt).matrix_mulVec hf
  have st : tsupport target ⊆ tsupport f :=
    closure_mono fun y hy he => hy (by unfold target; rw [he, Matrix.mulVec_zero])
  have it : Weak.Inside (venue P) target :=
    ⟨hc.of_isClosed_subset (isClosed_tsupport _) st, st.trans hs⟩
  have nd y : (N y).det ≠ 0 := (hu.good _).normC_det
  have cn : Continuous (fun y => (N y)⁻¹) :=
    continuous_iff_continuousAt.mpr fun y => ((cd y).matrix_inv (nd y)).continuousAt
  obtain ⟨M, hm⟩ := (compact_cell P).exists_bound_of_continuousOn cn.continuousOn
  have mp : 0 < 4 * max M 1 := by positivity
  have reg : (50 : ℕ∞ω) ≤ k + 1 :=
    ((by decide : (50 : ℕ∞ω) ≤ 100).trans (WithTop.coe_le_coe.mpr hk)).trans le_self_add
  obtain ⟨q, hq, hi, e⟩ :=
    Weak.API.dense venue_open ((hu.health _).of_le reg) hl ct it (div_pos hε mp)
  obtain ⟨s, h, he⟩ := spark_tile hp hq hi
  refine ⟨_, ⟨s, h, rfl⟩, fun y ht hx => ?_⟩
  have back : f y = (N y)⁻¹ *ᵥ target y := by
    unfold target
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (nd y)),
      Matrix.one_mulVec]
  rw [signal_uncurry, j1_congr (he y ⟨ht, hx⟩), hu.quantity, back, ← Matrix.mulVec_sub]
  refine (cost_vec ..).trans ((mul_le_mul ?_ (e y) (norm_nonneg _) mp.le).trans ?_)
  · exact mul_le_mul_of_nonneg_left ((hm y ⟨ht,hx⟩).trans (le_max_left ..)) (by positivity)
  rw [mul_comm, div_mul_cancel₀ _ mp.ne']

theorem Sound.profile_slots (hu : Sound k P u) (v) (hv : v ∈ slots P u) : Profile k v := by
  obtain ⟨_, h, rfl⟩ := hv
  exact hu.signal_profile h

theorem Sound.play [Weak.API] (hu : Sound k P u) (hk : 100 ≤ k)
    (hl : Lit P u) (hp : 0 < P) :
    Feedback.Play P jacket (slots P u) where
  profile v hv := (hu.profile_slots v hv).of_le hk
  periodic _ hv := by obtain ⟨_, h, rfl⟩ := hv; exact hu.signal_time h
  late _ hv := by obtain ⟨_, h, rfl⟩ := hv; exact signal_late hp h
  support _ hv := by
    obtain ⟨s, h : Spark _ _, rfl⟩ := hv
    exact signal_footprint.trans h.held
  smul a _ hv := by
    obtain ⟨s, h : Spark _ _, rfl⟩ := hv
    exact ⟨_, h.smul a, signal_smul ..⟩
  dense := hu.dense hk hl hp

/-! ## The witness inside the venue -/

theorem venue_connected : IsPreconnected (venue P) := by
  have hdim : 1 < Module.rank ℝ (V 3) := by
    rw [← Module.finrank_eq_rank]
    norm_num [V]
  let S := Ioo (P/2) P ×ˢ Ioo (0 : ℝ) 0.115 ×ˢ ({0}ᶜ : Set (V 3))
  let f : ℝ × ℝ × V 3 → V 4 := fun z => tx z.1 (z.2.1 • dir z.2.2)
  have e : f '' S = venue P := by
    apply Subset.antisymm
    · rintro _ ⟨⟨t,r,x⟩, ⟨ht,hr,hx⟩, rfl⟩
      have hr' : rad (r • dir x) = r := by
        rw [rad_smul, abs_of_pos hr.1, rad_dir hx, mul_one]
      simpa only [venue, jacket, actRegion, f, mem_inter_iff, mem_ofPred, sp_tx, tx_zero,
        mem_singleton_iff, ← ne_eq, ← rad_pos_iff, hr'] using And.intro (And.intro hr.2 hr.1) ht
    rintro y ⟨⟨h, ne⟩, ht⟩
    refine ⟨(y 0, rad (sp y), sp y), ⟨ht, ⟨rad_pos_iff.mpr ne, h⟩, ne⟩, ?_⟩
    dsimp only [f]
    rw [rad_smul_dir, tx_sp]
  have cs : IsPreconnected S :=
    isPreconnected_Ioo.prod (isPreconnected_Ioo.prod
      (isConnected_compl_singleton_of_one_lt_rank hdim 0).isPreconnected)
  rw [← e]
  refine cs.image _ (continuousOn_fst.tx (continuousOn_snd.fst.smul ?_))
  exact fun z hz => ((contDiffAt_dir (k := 0) hz.2.2).continuousAt.comp (x := z)
    (f := fun z : ℝ × ℝ × V 3 => z.2.2) continuous_snd.snd.continuousAt).continuousWithinAt

private theorem ball_venue (hp : 1 ≤ P) {x : V 3} (hx : rad x = 0.113) :
    Metric.ball (tx (3 * P/4) x) 0.00001 ⊆ venue P := by
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hx' : ‖sp y - x‖ < 0.00001 := by
    simpa only [sp_sub, sp_tx] using (norm_sp_le _).trans_lt hy
  have hc : |rad (sp y) - 0.113| ≤ 2 * 0.00001 := by
    rw [← hx]
    refine (abs_rad_sub_rad_le ..).trans ((rad_le _).trans ?_)
    exact mul_le_mul (Real.sqrt_le_iff.mpr (by norm_num)) hx'.le (norm_nonneg _) (by norm_num)
  have lo := (abs_le.mp hc).1
  have hi := (abs_le.mp hc).2
  refine ⟨⟨by linarith only [hi], rad_pos_iff.mp (by linarith only [lo])⟩, ?_⟩
  have ht := (norm_le_pi_norm _ 0).trans_lt hy
  rw [Pi.sub_apply, tx_zero, Real.norm_eq_abs, abs_lt] at ht
  exact ⟨by linarith only [hp, ht.1], by linarith only [hp, ht.2]⟩

theorem Sound.lit [Coord.KillingAPI] (hu : Sound k P (glass b g)) (hk : 100 ≤ k)
    (hp : 1 ≤ P) (hs : Vacuum.Shields g)
    (hphys : ∀ y, rad (sp y) ≤ 0.115 →
      mat (phys (sigma y) (outU b g y)) = Coord.pullback (putAt b) (Cyl.met g) y) :
    Lit P (glass b g) := by
  obtain ⟨x, hx⟩ : ∃ x : V 3, rad x = 0.113 := by
    obtain ⟨x,hx⟩ := exists_ne (0 : V 3)
    exact ⟨(0.113 : ℝ) • dir x, by rw [rad_smul, rad_dir hx]; norm_num⟩
  have reg : (2 : ℕ∞ω) ≤ k + 1 :=
    ((by decide : (2 : ℕ∞ω) ≤ 100).trans (WithTop.coe_le_coe.mpr hk)).trans le_self_add
  have m := (hu.health (venue P)).of_le reg
  have i := ball_venue hp hx
  refine (hs.inner b _ x hx).noKilling.transfer Metric.isOpen_ball
    ⟨_, Metric.mem_ball_self (by norm_num)⟩ venue_open venue_connected
    (fun y hy => mat_isMetricAt (m.1 y hy) (m.2 y hy)) id i
    (fun _ _ => contDiffAt_id)
    (fun _ _ => by rw [jacmat_id, Matrix.det_one]; exact one_ne_zero) one_ne_zero ?_
  rw [one_smul]
  intro y hy
  have r := (i hy).1.1.le
  symm
  rw [Coord.pullback, pull, jacmat_id, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    id_eq, stone, (glass_near (r.trans (by norm_num))).self_of_nhds, hphys y r]
  rfl

/-! ## Recentering -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Turn (P : ℝ) (a : V 4) : Prop :=
  ∃ m : ℤ, ∃ n : Micro.Λ 3, a = tx (m • P) (Micro.grid n)

theorem exists_turn (hp : 0 < P) (y : V 4) :
    ∃ a, Turn P a ∧ a + y ∈ cell P := by
  obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ico hp (y 0) 0).exists
  obtain ⟨n, hn⟩ := cube_shift (sp y)
  refine ⟨_, ⟨m, n, rfl⟩, ?_⟩
  rw [add_comm]
  constructor
  · simpa only [Pi.add_apply, tx_zero, zero_add] using Ico_subset_Icc_self hm
  · rwa [sp_add, sp_tx]

theorem Turn.move {a : V 4} (ha : Turn P a)
    {f : Ground E} (h : Profile k f) (ht : Function.Periodic f P)
    (y : V 4) : f.uncurry (a+y) = f.uncurry y := by
  obtain ⟨m, n, rfl⟩ := ha
  rw [add_comm, Ground.uncurry, Pi.add_apply, tx_zero, sp_add, sp_tx, ht.zsmul, h.per]
  rfl

end
end

/-! ## Robustness -/

open Ultra Ultra.Budget

/-- Comparing two chambers, one with standard data, with the same slot
of controls. Only need `C¹`-proximity of the metric fields at the
footprints of the senders. -/
structure Switch (n : ℕ) (P : Hy ℝ) (l : Hy Slot) (u v : Hy (Ground G)) : Prop where
  stdP : Std n P
  stdL : Std n l
  stdU : Std n u
  pos : Ev (0 < P)
  ok : Ev (l.OK P)
  raw : Ev (Sound 0 P u)
  live : Ev (Sound 0 P v)
  fit : ∀ (i : Hy ℕ) (y : Hy (V 4)),
    Ev (y ∈ cell P ∩ footprint (l.stress i)) →
    dist (j1 v.uncurry y) (j1 u.uncurry y) ≺[level n] 1

namespace Switch
open scoped FilterAll

variable {n : ℕ} {P : Hy ℝ} {l : Hy Slot} {u v : Hy (Ground G)}
    (h : Switch n P l u v)
include h

theorem std (i : Hy ℕ) : Std n (l.sensor i, l.stress i) := by
  by_cases hi : Ev (l.count ≤ i)
  · exact (Std.const (0, 0)).congr (filter_all _ => Prod.ext
      (((¡h.ok).zero _ ¡hi).1.symm) (((¡h.ok).zero _ ¡hi).2.symm))
  have ei : Ev (i ≤ l.count) := (ev_not.mpr hi).mono (le_of_not_ge ·)
  have si := (h.stdL.map Slot.count).of_le ei
  exact h.stdL.map₂ si (fun l i => (l.sensor i, l.stress i))

private def arg (u : Ground G) (l : Slot) (i : ℕ) (y : V 4) :=
  (j1 u.uncurry y, j1 (l.stress i).uncurry y)

variable (i : Hy ℕ) (y : Hy (V 4))

private theorem shadow (hm : Ev (y ∈ cell P ∩ footprint (l.stress i))) :
    ∃ z : Hy (V 4), NearStd n z y ∧
      NearStd n (arg u l i z) (arg u l i y) ∧ NearStd n (arg u l i z) (arg v l i y) := by
  obtain ⟨z, -, hz⟩ := NearStd.of_compact (h.stdP.map cell)
    (.of_forall fun [_i : UIdx] => compact_cell _) hm.left
  have hu := hz.map (h.stdU.map (fun u => j1 u.uncurry))
    (h.raw.mono fun r => by simpa only [Ground.uncurry_j1] using
      (r.profile.j1.cd.continuous.continuousAt (x := z)))
  have hs := hz.map ((h.std i).map (fun p => j1 p.2.uncurry))
    (h.ok.mono fun ok => by
      have hs := ((ok.spark i).profile.of_le (le_top : (0 : ℕ∞) + 1 ≤ _)).j1
      simpa only [Ground.uncurry_j1] using (hs.cd.continuous.continuousAt (x := z)))
  exact ⟨_, hz, hu.prod hs, (hu.of_close (h.fit i y hm)).prod hs⟩

private theorem pad (z : Hy (V 4)) (k : ℕ∞ω) :
    Ev (ContDiffAt ℝ k (Function.uncurry sparkFiber) (arg u l i z)) :=
  h.raw.mono fun r => sparkFiber_cd contDiffAt_fst contDiffAt_snd (r.good z)

private theorem warm (hm : Ev (y ∈ cell P ∩ footprint (l.stress i))) :
    dist ((l.dose v).sender i |>.uncurry y) ((l.dose u).sender i |>.uncurry y) ≺[level n] 1 := by
  obtain ⟨z, -, hu, hv⟩ := h.shadow i y hm
  have c := (h.pad i z 0).mono ContDiffAt.continuousAt
  have mu := hu.map (.const _) c
  have mv := hv.map (.const _) c
  have d := ((mv.prod mu).map_const continuous_dist).close
  simpa only [Slot.dose, signal_uncurry, dist_self, dist_zero_right, Real.norm_eq_abs,
    abs_dist] using! d

omit h in
private theorem dark {P : ℝ} {l : Slot} {i : ℕ} {y : V 4} (u : Ground G)
    (hy : y ∈ cell P) (he : y ∉ footprint (l.stress i)) :
    ((l.dose u).sender i).uncurry =ᶠ[𝓝 y] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun h => he (signal_footprint ⟨h, hy.2⟩)

omit h in
private theorem emit {P ε : ℝ} {u v : Ground G} {l : Slot} (hp : 0 < P) (hl : l.OK P)
    (hu : Sound 0 P u) (hv : Sound 0 P v) (he : 0 < ε)
    (hd : ∀ i y, y ∈ cell P ∩ footprint (l.stress i) →
      dist (((l.dose v).sender i).uncurry y) (((l.dose u).sender i).uncurry y) ≤ ε) :
    (l.dose u).Close (l.dose v) ε := by
  refine ⟨rfl, ?_, ?_⟩
  · simpa only [Slot.dose, sub_self, norm_zero, forall_const] using he.le
  intro i t x
  obtain ⟨a, ha, hy⟩ := exists_turn hp (tx t x)
  have g {w} (hw : Sound 0 P w) : ((l.dose w).sender i).uncurry (a + tx t x)
      = (l.dose w).sender i t x := by
    have p := hl.dose_nice hp hw
    rw [ha.move (p.profileSender i) (p.periodicSender i), Ground.uncurry_tx]
  rw [← g hv, ← g hu, ← dist_eq_norm]
  by_cases h : a + tx t x ∈ footprint (l.stress i)
  · exact hd _ _ ⟨hy, h⟩
  rw [(dark v hy h).self_of_nhds, (dark u hy h).self_of_nhds, dist_self]
  exact he.le

theorem close :
    ∃ ε : Hy ℝ, ε ≺[level n] 1 ∧ Ev (0 < ε) ∧ Ev ((l.dose u).Close (l.dose v) ε) := by
  obtain ⟨ε, he, hp, hc⟩ := (level n).uniform_little
    (fun q : ℕ × V 4 => q.2 ∈ cell P ∩ footprint (l.stress q.1))
    (fun q => dist (((l.dose v).sender q.1).uncurry q.2) (((l.dose u).sender q.1).uncurry q.2))
    (fun _ => 1) (fun q hq => (h.warm q.1 q.2 hq).little)
  simp only [abs_dist, abs_one, mul_one] at hc
  exact ⟨ε, he, hp, filter_all _ => emit ¡h.pos ¡h.ok ¡h.raw ¡h.live ¡hp
    (fun i y => (¡hc) (i, y))⟩

/-! ### The price of the FIR -/

omit h in
theorem jet1 {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {B : Budget} {K : Hy ℝ} {f : Hy (V 4 → A)}
    (hf : AllJetAt B K f y) : AllJetAt B K (j1 f) y :=
  hf.prodMk (AllJetAt.pi (p := grad f) fun i => hf.pd i)

private theorem price_cell (hy : Ev (y ∈ cell P)) (hv : AllJetAt (level n) 1 v.uncurry y) :
    AllJetAt (level n) 1 ((l.dose v).sender i).uncurry y := by
  by_cases hm : Ev (y ∈ footprint (l.stress i))
  swap
  · exact AllJetAt.zero.congr (filter_all _ => dark v ¡hy ¡(ev_not.mpr hm))
  obtain ⟨z, hz, -, hn⟩ := h.shadow i y (hy.and hm)
  have s : AllJetAt (level n) 1 (l.stress i).uncurry y :=
    fun k => (hz.nearJet (.const k) ((h.std i).map fun p => p.2.uncurry)
      (h.ok.mono fun ok => (ok.spark i).profile.cd.contDiffAt.of_le
        (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ _)))).jet
  have a : AllJetAt (level n) 1 (arg v l i) y :=
    (jet1 y hv).prodMk (jet1 y s)
  have b : AllJetAt (level n) 1 (Function.uncurry sparkFiber) (arg v l i y) :=
    fun k => (hn.nearJet (.const k) (.const _) (h.pad i z k)).jet
  exact (a.comp_left b).congr (.of_forall (Eventually.of_forall (signal_uncurry _ _)))

theorem price (hv : ∀ z : Hy (V 4), AllJetAt (level n) 1 v.uncurry z) :
    AllJetAt (level n) 1 ((l.dose v).sender i).uncurry y := by
  obtain ⟨a, ha⟩ := ev_exists.mp (h.pos.mono fun hp => exists_turn hp y)
  apply ((h.price_cell i (a+y) ha.right (hv _)).comp_add_left a).congr
  filter_upwards [ha, h.ok, h.pos, h.live] with _ ha hl hp hv
  have d := hl.dose_nice hp hv
  exact Eventually.of_forall fun z =>
    (ha.1.move (d.profileSender i) (d.periodicSender i) z).symm

end Switch

/-! ### Free-switch test -/

theorem dist_j1_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : V 4 → E} {x} (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    {k : ℕ} (hk : 1 ≤ k) :
    dist (j1 f x) (j1 g x) ≤ jnorm k (f - g) x := by
  apply le_trans _ (jnorm_mono hk)
  rw [dist_eq_norm, Prod.norm_def]
  refine max_le (norm_le_jnorm 1 (f - g) x) ((pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr ?_)
  intro i
  change ‖pd i f x - pd i g x‖ ≤ _
  rw [← pd_sub (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)]
  exact (norm_le_jnorm 0 (pd i (f - g)) x).trans (jnorm_pd (k := 0) (hf.sub hg) i)

theorem switch_glass {n : ℕ} {P : Hy ℝ} {l : Hy Slot} {b : Bool} {g g' : Hy Fabric}
    (sp : Std n P) (sl : Std n l) (sg : Std n g)
    (hp : Ev (0 < P)) (hl : Ev (l.OK P))
    (h : Ev (Sound 0 P (glass b g))) (h' : Ev (Sound 0 P (glass b g')))
    {k : ℕ} (hk : 1 ≤ k)
    (f : ∀ y : Hy (V 4), jnorm k (torU b g' - torU b g) y ≺[level n] 1) :
    Switch n P l (glass b g) (glass b g') := by
  refine ⟨sp, sl, sg.map _, hp, hl, h, h', fun _ y _ => ?_⟩
  intro bad
  apply f y (bad.trans (.of_le (.of_forall dist_nonneg) ?_))
  filter_upwards [h, h'] with _ h h'
  simpa only [glass, Ground.uncurry_curry] using
    dist_j1_le (h'.profile.cd.contDiffAt (x := y)) h.profile.cd.contDiffAt hk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick
