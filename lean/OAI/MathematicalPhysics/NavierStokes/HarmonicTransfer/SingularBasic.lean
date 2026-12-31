module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DerivativeRateCalculusForPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Macro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.Analysis.AsymptoticField.CIWidth

/-!
# Singular vertical operator formulas and bounds

In addition to the usual horizontal estimates (via `Vert`) we check
preservation of the `y`-rate needed here through the primitive
operators, including `singY`. Although the divided difference
`faceDif` in that definition isn't treated as vertical in the precise
`Vert` sense (there would be a derivative loss), integration
compensates for it. Finally we show the expected bounds for the
derived elastic model terms.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer
open Analysis.AsymptoticField Set Packet
open scoped FastPack

variable [Scale]

/-! ## Unit rates in y -/

section

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {a : Tile X} {r : ℝ}

theorem yrate_liftY (f : Packet a) : Rate (0, 1) (fun _ => 1) (liftY f) := by
  intro i
  apply TrigonometricField.Rate.of_pd_eq_zero (fun _ _ => zero_le_one)
  rw [← dy_coeff, dy_liftY]
  rfl

section

variable {f : a.Ypk} (hf : Rate (0, 1) (fun _ => 1) f)
include hf

theorem Packet.Rate.priY : Rate (0, 1) (fun _ => 1) (priY f) := by
  intro i
  apply TrigonometricField.Rate.of_pd zero_lt_one (fun _ _ => le_rfl)
  rw [← dy_coeff, dy_priY]
  exact hf i

theorem Packet.Rate.lowY (b) : Rate (0, 1) (fun _ => 1) (lowY b f) := by
  rw [lowY_apply]
  split
  · exact .zero
  · exact hf.priY

theorem Packet.Rate.uppY (b) : Rate (0, 1) (fun _ => 1) (uppY b f) := by
  rw [uppY_apply]
  exact (yrate_liftY _).sub (hf.lowY b)

end

variable {v : X × 𝓡} [CellCap a]

theorem Packet.Rate.liftQ {f : a.Ypk} (hf : Rate v (fun _ => r) f) :
    Rate (v, 0) (fun _ => r) (liftQ f) := by
  intro i
  rw [liftQ_coeff]
  exact (hf i).map_const _ _ (fun _ => TrigonometricField.pd_fst ..)

theorem Packet.Rate.intQ {f : a.Qpkt} (hf : Rate (v, 0) (fun _ => r) f) :
    Rate v (fun _ => r) (intQ f) := by
  intro i
  rw [intQ_coeff]
  exact (hf i).map_const _ _ (fun _ => (a.qBand.total_pd v _).symm)

end

/-! ## Singular face -/

variable {x : 𝓡 × 𝓡} {y : 𝓡}

namespace Axis

open TrigonometricField

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {a : Tile X} (r : Axis a) {s : 𝓡} (hs : s ∈ r.span)

/-- Same average traversed in the reverse direction. -/
theorem average_to (f) {x} (hx : x ∈ a.dom) :
    (r.segment hs).run f x =
      intervalIntegral 0 1 (fun t => f (r.set x (r.coord x + (s - r.coord x) * t))) := by
  let := a.model
  let g t := f (r.slide s t x)
  rw [r.average_apply hs f hx]
  have h : NearlyInternalOn g (uIcc 0 1) :=
    (r.reg_slide hs f).ni.comp ((NearlyInternalOn.const x).prod .id) (fun _ ht => ⟨hx, ht⟩)
  have e := intervalIntegral_unit (show NearlyInternalOn g (uIcc 1 0) by rwa [uIcc_comm])
  rw [intervalIntegral_symm h, zero_sub, neg_smul, one_smul, neg_inj] at e
  refine e.trans (intervalIntegral_congr fun _ _ => ?_)
  unfold g slide
  congr 2
  ring

/-- Averaging also preserves improved rate in the segment direction. -/
theorem rate_average {b : ℝ} {f : TrigonometricField a} (h : Rate r.dir (fun _ => b) f) :
    Rate r.dir (fun _ => b) ((r.segment hs).run f) := by
  obtain ⟨A, hf⟩ := h
  refine ⟨A, fun x hx n => ?_⟩
  rw [pdn_apply _ _ _ hx, ← pds_apply _ _ hx]
  apply le_trans ((r.segment hs).norm_pds_run_le f _ hx (A := A * b ^ n) ?_)
  · simp
  intro t ht
  rw [segment, Sweep.atom_pull _ _ _ _ ht, pds_apply _ _ hx, ← pdn_apply _ _ _ hx]
  have d (x) (_hx : x ∈ a.dom) : dirDerivWithin univ r.dir (r.slide s t) x = t • r.dir := by
    simp [dirDerivWithin_slide, slideD, sub_smul]
  rw [pdn_map (fun g => pd_pull _ g _ _ d), pull_apply _ _ hx,
    pdn_smul_dir, TrigonometricField.smul_apply, norm_smul, norm_pow]
  have u : ‖t‖ ≤ 1 := by
    rw [uIcc_of_le zero_le_one] at ht
    exact (norm_mono ht.1 ht.2).trans norm_one.le
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) u)).trans
    (hf _ ((r.maps_slide hs ht).mapsTo hx) n)

end Axis

namespace TrigonometricField

def faceDif : TrigonometricField ySlab →L[𝓒] TrigonometricField ySlab := faceAvg.comp (-pd (0, 1))
def singY : TrigonometricField ySlab →L[𝓒] TrigonometricField ySlab := yBand.prim.comp faceDif

theorem faceAvg_apply (f : TrigonometricField ySlab) (hx : x ∈ slab.dom) (hy : y ∈ yBand.dom) :
    faceAvg f (x, y) = intervalIntegral 0 1 (fun t => f (x, y + (1 - y) * t)) := by
  rw [faceAvg_eq, yAxis.average_to yAxis_one f (x := (x, y)) ⟨hx, hy⟩]
  simp only [Band.axis_set]
  rfl

private theorem pd_faceAvg (v : 𝓡 × 𝓡) (f : TrigonometricField ySlab) :
    faceAvg (pd (v, 0) f) = pd (v, 0) (faceAvg f) := by
  rw [faceAvg_eq]
  exact (yAxis.pd_average_perp yAxis_one f rfl).symm

theorem vert_faceAvg : FVert faceAvg where
  dt' := pd_faceAvg _
  dz' := pd_faceAvg _
  star_eq f := by
    rw [faceAvg_eq]
    exact (yAxis.segment yAxis_one).run_star f (fun _ _ _ _ => star_one _)
  point' f := by
    rintro ⟨x, y⟩ hz A h
    rw [faceAvg_eq]
    apply le_trans ((yAxis.segment yAxis_one).bound f hz (A := A) (fun t ht => ?_))
    · simp
    apply h _ ((yAxis.segment yAxis_one).mem _ hz _ ht)
    all_goals simp only [Axis.segment, Axis.slide, Sweep.pull, Band.axis_set]; rfl

theorem faceDif_mul (f : TrigonometricField ySlab) (hx : x ∈ slab.dom) (hy : y ∈ yBand.dom) :
    (1 - y) • faceDif f (x, y) = f (x, y) - f (x, 1) := by
  have hz : (x, y) ∈ ySlab.dom := ⟨hx, hy⟩
  change (_ - yAxis.coord (x, y)) • faceAvg (-(pd yAxis.dir f)) (x, y) = _
  rw [map_neg, TrigonometricField.neg_apply, smul_neg, ← neg_smul, neg_sub, faceAvg_eq,
    ← yAxis.prim_length yAxis_one _ hz, yAxis.prim_pd yAxis_one, sub_apply,
    pull_apply _ _ hz, Band.axis_set]

private theorem singY_eq (f : TrigonometricField ySlab) :
    singY f = yBand.prim (faceAvg (-pd (0, 1) f)) := rfl

private theorem singY_pd (v : 𝓡 × 𝓡) (f : TrigonometricField ySlab) :
    singY (pd (v, 0) f) = pd (v, 0) (singY f) := by
  rw [singY_eq, singY_eq, ← Band.prim_pd,
    ← pd_faceAvg, map_neg (pd _), pd_comm]

theorem vert_singY : FVert singY where
  star_eq f := by
    rw [singY_eq, singY_eq, pd_star, ← star_neg, vert_faceAvg.star_eq, Band.prim_star]
  dt' f := singY_pd (1, 0) f
  dz' f := singY_pd (0, 1) f
  point' := by
    rintro f ⟨x, y⟩ hz A h
    have hb : ∀ t ∈ yBand.dom, ‖f (x, t)‖ ≤ A :=
      fun t ht => h _ ⟨hz.1, ht⟩ rfl rfl
    change ‖yBand.prim (faceDif f) (x, y)‖ ≤ _
    rw [Band.prim_apply _ _ hz.1 hz.2]
    apply norm_intervalIntegral_le_of_center (yBand.ni_interval _ hz.1 yBand.lo_mem hz.2) 1
    intro t ht
    have ht' := yBand.ordConnected.uIcc_subset yBand.lo_mem hz.2 ht
    rw [norm_sub_rev, ← norm_smul, faceDif_mul _ hz.1 ht']
    exact um_sub (hb _ ht') (hb _ yBand.hi_mem)

theorem rate_faceAvg {b : ℝ} {f : TrigonometricField ySlab} (hf : Rate (0, 1) (fun _ => b) f) :
    Rate (0, 1) (fun _ => b) (faceAvg f) := by
  rw [faceAvg_eq]
  exact yAxis.rate_average _ hf

end TrigonometricField

theorem faceAvg_apply (f : Ypk) (i) (hx : x ∈ slab.dom) (hy : y ∈ yBand.dom) :
    faceAvg f i (x, y) = intervalIntegral 0 1 (fun t => f i (x, y + (1 - y) * t)) :=
  TrigonometricField.faceAvg_apply _ hx hy

theorem vert_faceAvg : Vert faceAvg := TrigonometricField.vert_faceAvg.pack

theorem faceDif_mul (f : Ypk) (i) (hx : x ∈ slab.dom) (hy : y ∈ yBand.dom) :
    (1 - y) • faceDif f i (x, y) = f i (x, y) - f i (x, 1) :=
  TrigonometricField.faceDif_mul _ hx hy

theorem vert_singY : Vert singY := ⟨_, TrigonometricField.vert_singY, fun _ _ => rfl⟩

theorem dy_singY (f : Ypk) : dy (singY f) = faceDif f :=
  dy_priY (faceDif f)

variable {f : Ypk} (hf : f.YRate)
include hf

theorem Packet.Rate.faceAvg : (faceAvg f).YRate := fun i => TrigonometricField.rate_faceAvg (hf i)

theorem Packet.Rate.faceDif : (faceDif f).YRate :=
  (hf.pd (0, 1) yRateOK).neg.faceAvg

theorem Packet.Rate.singY : (singY f).YRate := hf.faceDif.priY

omit hf
open Topology Filter

/-- The divided difference identity characterizes `faceDif` even at the singularity. -/
theorem faceDif_unique (f g : Ypk) (h : ∀ i x, x ∈ slab.dom → ∀ y ∈ yBand.dom,
    (1 - y) • g i (x, y) = f i (x, y) - f i (x, 1)) : faceDif f = g := by
  refine Pack.ext fun i => TrigonometricField.ext fun ⟨x, y⟩ hz => ?_
  have away : ∀ t ∈ yBand.dom, t ≠ 1 → faceDif f i (x, t) = g i (x, t) := by
    intro t ht hne
    apply smul_right_injective _ (sub_ne_zero.mpr hne.symm)
    exact (faceDif_mul f i hz.1 ht).trans (h i _ hz.1 _ ht).symm
  by_cases e : y = 1
  · subst y
    have tend (w : TrigonometricField ySlab) : Tendsto (fun t => w (x, t)) (𝓝[≠] 1) (𝓝 (w (x, 1))) :=
      (w.diff hz).continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_id'.mpr nhdsWithin_le_nhds))
    apply tendsto_nhds_unique_of_eventuallyEq (tend _) (tend _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (yBand.isOpen_dom.mem_nhds hz.2),
      self_mem_nhdsWithin] with t ht hne
    exact away _ ht hne
  · exact away _ hz.2 e

theorem singY_mul (f g : Ypk) (h : ∀ i x, x ∈ slab.dom → ∀ y ∈ yBand.dom,
    (1 - y) • g i (x, y) = f i (x, y)) : singY f = priY g := by
  apply congrArg priY
  apply faceDif_unique
  intro i x hx y hy
  rw [h _ _ hx _ hy, ← h _ _ hx 1 yBand.hi_mem, sub_self, zero_smul, sub_zero]

/-! ## Bounds for model elasticity -/

namespace Elastic

open LinearMapClass

theorem vert_op : Vert op := vert_priY.comp vert_faceAvg

theorem faceDif_uppY {b : Block} (hb : b.edge = false) (f : Ypk) :
    faceDif (uppY b f) = faceAvg f := by
  change faceAvg (-dy (uppY b f)) = _
  rw [uppY_apply, lowY_apply, hb, ite_eq_right Bool.false_ne_true, map_sub, dy_liftY,
    dy_priY, zero_sub, neg_neg]

theorem factor {b : Block} (hb : b.edge = false) (f : Ypk) (i)
    (hx : x ∈ slab.dom) (hy : y ∈ yBand.dom) :
    uppY b f i (x, y) = (1 - y) • faceAvg f i (x, y) := by
  have h := neg_uppY hb f i x hx 1 yBand.hi_mem
  rw [intervalIntegral_same, Pack.neg_apply, TrigonometricField.neg_apply, neg_eq_zero] at h
  rw [← faceDif_uppY hb, faceDif_mul _ _ hx hy, h, sub_zero]

theorem singY_uppY {b : Block} (hb : b.edge = false) (f : Ypk) :
    singY (uppY b f) = op f := by
  exact congrArg priY (faceDif_uppY hb f)

theorem pad_apply' (f : Ypk) :
    pad f = (cpowN (-Ex.e) / K ^ 2 : 𝓡) • dz (dz (op f)) := by
  rw [pad_apply, vert_op.dz, vert_op.dz]

-- Local estimate by Bernstein in z.
theorem pad_point (f : Ypk) {x} (hx : x ∈ ySlab.dom) {i} {r : ℝ}
    (h : ∀ z, ‖z - x.1.2‖ ≤ ‖K‖⁻¹ → ∀ y ∈ yBand.dom, ‖f i ((x.1.1, z), y)‖ ≤ r) :
    ‖pad f i x‖ ≤ Real.exp (-Ex.e) * r := by
  have ht : TrigonometricField.RateAt Frame.ez ‖K‖ (op f i) x r := by
    refine TrigonometricField.rateAt_point hx (cpowN_pos _).ne' (FrameCap.ez_cap (norm_inv K).le)
      (fun z hz hy => vert_op.point _ hy ?_)
    rintro ⟨⟨s, u⟩, y⟩ hw (hs : s = _ + z • (0 : 𝓡)) (hu : u = _ + z • 1)
    rw [hs, smul_zero, add_zero]
    exact h u (by simpa only [hu, smul_eq_mul, mul_one, add_sub_cancel_left] using hz.le) y hw.2
  rw [pad_apply', Pack.smul_apply, TrigonometricField.smul_apply,
    norm_smul, norm_div, norm_pow, norm_cpowN]
  have he := ht 2
  rw [TrigonometricField.pdn_succ, TrigonometricField.pdn_one] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [mul_comm r, ← mul_assoc, div_mul_cancel₀ _ (by simp)]

theorem pad_dz (f : Ypk) : pad (dz f) = dz (pad f) := by
  rw [pad_apply, pad_apply, vert_op.dz, map_smul_of_tower]

theorem pad_star (f : Ypk) : pad (star f) = star (pad f) := by
  rw [pad_apply', pad_apply', vert_op.star, star_smul, star_trivial (_ : 𝓡), dz, pd_star, pd_star]

theorem pad_part (p : Label → Prop) (f : Ypk) :
    pad (f.part p) = (pad f).part p := by
  rw [pad_apply', pad_apply', vert_op.part, Pack.part_smul, dz, pd_part, pd_part]

theorem pad_kp (f : Ypk) : pad (kp f) = kp (pad f) := pad_part ..

theorem macro_pad {w} {f : Ypk} (hf : Macro w f) : Macro w (pad f) := by
  rw [pad_apply]
  exact (vert_op.isMacro hf.dz.dz).smul _

end Elastic

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
