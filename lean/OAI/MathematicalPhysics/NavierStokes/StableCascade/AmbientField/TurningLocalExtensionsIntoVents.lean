module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.LiftingToModelOperators
import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Theory
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac

/-!
# Turning the local extensions into vents

A common recipe for the regular and moving pole operators.
An `Inlet` gives good local fields on an ample aperture. We trim
solenoidally, then make a periodic copy for use on the chamber
torus. Both add little cost and preserve the exact input on most of
the aperture, in particular beyond any fixed multiple of the
quoted aperture.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector ContDiff

namespace AmbientField
open Analysis.AsymptoticField
open scoped FastCol

open FrameRegistration (HighJet)
open FrameRegistration.Raw (rc unitFill)
open Basin Function Metric
namespace Raw

section
variable [Scale] [p : Params]

abbrev Source := Position → (HighJet →ₗ[ℝ] Field)

structure Room (i : ℕ) (r B : ℝ) : Prop where
  rad : 0 < r
  pos : 0 < B
  small : 2 * r < casing i
  fits : casing i ≤ P i / 4
  width : B⁻¹ ≤ r / Bog.totalCost

structure Inlet (i : ℕ) (r B : ℝ) (f : Source) : Prop extends Room i r B where
  smooth (l j) : ContDiff ℝ 1 (f l j)
  sol (l j) : coordDivergence (f l j) = 0
  jet : ∃ A, 4 * Bog.totalCost * A ≤ B ∧ ∀ j k,
    JetBoundOn k 2 B⁻¹ (fun z => f z.1 j z.2) (univ ×ˢ closedBall 0 (2 * r)) (A * ‖j‖)

namespace Inlet
variable {i : ℕ} {r B : ℝ} {f : Source} (h : Inlet i r B f)
include h

lemma rad_lt : r < 2 * r := by linarith [h.rad]

lemma fees : Bog.On ℝ (trim (𝕜 := ℝ) 0 r (2 * r)) (closedBall 0 (2 * r)) univ
    (4 * Bog.totalCost) (r / Bog.totalCost) := by
  have hs : 2 * r - r = r := by ring
  convert Bog.trim_full ℝ 0 h.rad h.rad_lt using 1
  · rw [Bog.trimCost, hs, mul_div_cancel_right₀ _ h.rad.ne']
    ring
  · rw [hs]

def flat : Source :=
  fun l => {
    toFun j := trim 0 r (2 * r) (f l j)
    map_add' j k := by
      rw [map_add]
      exact funext fun _ => h.fees.add (h.smooth _ _).continuous.continuousOn
        (h.smooth _ _).continuous.continuousOn trivial
    map_smul' c j := by
      rw [map_smul]
      exact funext fun _ => h.fees.smul _ (h.smooth _ _).continuous.continuousOn trivial
  }

lemma supp (l j) : support (h.flat l j) ⊆ closedBall 0 (2 * r) :=
  Bog.trim_support h.rad h.rad_lt

lemma flat_eq l : ⇑(h.flat l) = fun j => trim 0 r (2 * r) (f l j) := by
  simp only [flat, LinearMap.coe_mk, AddHom.coe_mk]

lemma core (l j) {x} (hx : ‖x‖ ≤ r) : h.flat l j x = f l j x := by
  simp_rw [flat_eq]
  exact Bog.trim_inside h.rad h.rad_lt (mem_closedBall_zero_iff.mpr hx)

lemma spool (j) : Spool (P i) B⁻¹ (fun l => h.flat l j) (B * ‖j‖) where
  width := inv_pos.mpr h.pos
  period := by linarith [h.rad, h.fits, h.small]
  supp l := (h.supp l j).trans (closedBall_subset_closedBall (h.small.le.trans h.fits))
  sol l := by
    rw [flat_eq]
    exact Bog.trim_solution h.rad h.rad_lt (fun _ _ => (h.smooth l j).contDiffAt)
      (fun _ _ => congrFun (h.sol l j) _)
  jet := by
    simp_rw [flat_eq]
    obtain ⟨A, hA, hjet⟩ := h.jet
    intro k z _
    apply (h.fees.jetOn_param le_rfl (inv_pos.mpr h.pos).le h.width (hjet j k)
      z ⟨trivial, trivial⟩).weaken
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)

variable {b : Basin}

def per (hb : b.radius i ≤ B⁻¹) (l : Position) : HighJet →L[ℝ] b.Raw i :=
  Spool.liftL h.spool (scalePower_pos ..) hb l

lemma per_fee (hb : b.radius i ≤ B⁻¹) (l) : ‖h.per hb l‖ ≤ B :=
  Spool.norm_liftL _ _ _ l h.pos.le

lemma per_core (hb : b.radius i ≤ B⁻¹) (l j) {x} (hx : ‖x‖ ≤ r) :
    h.per hb l j x = f l j x :=
  ((h.spool j).near l (by linarith [h.small, h.fits, h.rad])).trans (h.core l j hx)

lemma roll (hb : b.radius i ≤ B⁻¹) (l j) :
    Casts i (h.flat l j) (h.per hb l j) where
  sol := (h.spool j).sol l
  supp := (h.supp _ _).trans (closedBall_subset_closedBall h.small.le)
  per := rfl

end Inlet

def HasEven (i : ℕ) (a : Aperture) : Prop :=
  ∃ f, Inlet i (rim i * aperture i a) (vaneCost i) f ∧
    ∀ j x, f 0 j x = j.eval ((aperture i a)⁻¹ • x)

def HasPole (i : ℕ) : Prop :=
  ∃ f, Inlet i (rim i * rc i) (poleCost i) f ∧
    ∀ l j x, |l.1 - 1| ≤ 1 / 2 → f l j x = fitted i l j x

theorem install {i : ℕ}
    (regular : ∀ a, HasEven i a) (pole : HasPole i)
    (width : ∀ b : Basin, b.radius i ≤ (vaneCost i)⁻¹)
    (high_width : high.radius i ≤ (poleCost i)⁻¹ / 16)
    (move : 4 / (poleCost i)⁻¹ * poleCost i ≤ scalePower (p.B 19) i)
    (rem : 64 / (poleCost i)⁻¹ ^ 2 * poleCost i ≤ scalePower (p.B 19) i) :
    ∃ w : Spout i, w.Good := by
  choose f hf ef using regular
  obtain ⟨g, hg, eg⟩ := pole
  have hw : high.radius i ≤ (poleCost i)⁻¹ :=
    high_width.trans (div_le_self (inv_pos.mpr hg.pos).le (by norm_num))
  let w : Spout i := {
    flatReg a := (hf a).flat 0
    flatPole := hg.flat
    reg a b := (hf a).per (width b) 0
    pole := hg.per hw
  }
  have hd (j) := SolX.of_joint (f := fun l => w.pole l j)
    (hg.spool j).per_jet (scalePower_pos ..) high_width
  exact ⟨w, {
    flat_reg a j :=
      ⟨((hf a).spool j).jet.slice (inv_pos.mpr (hf a).pos).le 0,
        fun hx => ((hf a).core 0 j hx).trans (ef a j _)⟩
    flat_pole j := ⟨(hg.spool j).jet, fun hl hx => (hg.core _ j hx).trans (eg _ j _ hl)⟩
    per_reg a b j :=
      ⟨((hf a).spool j).per_jet.slice (inv_pos.mpr (hf a).pos).le 0,
        fun hx => ((hf a).per_core (width b) 0 j hx).trans (ef a j _)⟩
    per_pole j :=
      ⟨(hg.spool j).per_jet, fun hl hx => (hg.per_core hw _ j hx).trans (eg _ j _ hl)⟩
    roll_reg a b := (hf a).roll (width b) 0
    roll_pole := hg.roll hw
    reg_fee a b := (hf a).per_fee (width b) 0
    pole_fee := hg.per_fee hw
    motion := Glides.of_apply (scalePower_pos ..).le (scalePower_pos ..).le fun j =>
      (hd j).mono
        ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right move (norm_nonneg j)))
        ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right rem (norm_nonneg j)))
  }⟩

/-!
# Regular local extension

The degree cost on the trimming annulus is small even paid outright:
the VJet is already priced at the aperture, and the trimming radius
only expends a very late exponent beyond this.
-/

lemma base_room [HarmonicTransfer.FarApart] (a : Aperture) :
    Ev i, 1 ≤ rim i * aperture i a ∧
      ∀ B, 1 ≤ B → Room i (rim i * aperture i a) B := by
  have hb := Bog.one_le_totalCost
  have lo : Ev i, Bog.totalCost ≤ rim i * aperture i a := by cases a <;> growth
  have hi : Ev i, 2 * (rim i * aperture i a) < casing i := by cases a <;> growth
  have fits : Ev i, casing i ≤ P i / 4 := by growth
  internal i
  refine ⟨hb.trans lo, fun B hB => ⟨zero_lt_one.trans_le (hb.trans lo),
    zero_lt_one.trans_le hB, hi, fits, ?_⟩⟩
  exact (inv_le_one_of_one_le₀ hB).trans ((one_le_div (zero_lt_one.trans_le hb)).mpr lo)

def vane (r : ℝ) : Source := fun _ => {
  toFun := fun j x => j.eval (r⁻¹ • x)
  map_add' _ _ := funext fun _ => map_add (VJet.evalL _) _ _
  map_smul' _ _ := funext fun _ => map_smul (VJet.evalL _) _ _
}

omit [Scale] in
lemma vane_pot [HarmTheory] (r : ℝ) (l j x) :
    IsPotentialAt (vane r l j) x :=
  (VJet.pot_eval _ _).comp_smul

omit [Scale] in
lemma vane_jet {r m δ C : ℝ}
    (hm : 1 ≤ m) (hr : 1 ≤ m * r) (hδ : 0 < δ)
    {k : ℕ} (hv : JetBoundOn k 2 δ (VJet.evalL (d := p.K 1070)) (closedBall 0 2) C)
    (j) :
    JetBoundOn k 2 δ (fun z => vane r z.1 j z.2)
      (univ ×ˢ closedBall 0 (2 * (m * r))) (C * m ^ (p.K 1070) * ‖j‖) := by
  let j' := VJet.scale m j
  let F := (m * r)⁻¹ • ContinuousLinearMap.snd ℝ Position R3
  have hm' : 0 < m := zero_lt_one.trans_le hm
  have hr' : 0 < m * r := zero_lt_one.trans_le hr
  have norm z : ‖F z‖ = ‖z.2‖ / (m * r) := by
    rw [smul_apply, norm_smul, norm_inv,
      Real.norm_of_nonneg hr'.le, div_eq_inv_mul]
    rfl
  have hF : ‖F‖ ≤ 1 := F.opNorm_le_bound zero_le_one fun z => by
    rw [norm, one_mul]
    exact (div_le_self (norm_nonneg _) hr).trans (norm_snd_le z)
  have hje : ‖j'‖ ≤ m ^ (p.K 1070) * ‖j‖ := by
    refine (ContinuousLinearMap.le_opNorm ..).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [abs_of_pos hm', max_eq_right hm] using VJet.norm_scale_le (p.K 1070) m
  have heq z : VJet.evalL (F z) j' = vane r z.1 j z.2 := by
    change j'.eval ((m * r)⁻¹ • z.2) = j.eval (r⁻¹ • z.2)
    rw [VJet.eval_scale, smul_smul, mul_inv, mul_inv_cancel_left₀ hm'.ne']
  intro z hz
  have hz' : F z ∈ closedBall 0 2 := by
    rw [mem_closedBall_zero_iff, norm, div_le_iff₀ hr', ← mem_closedBall_zero_iff]
    exact hz.2
  rw [← funext heq, mul_assoc]
  exact ((hv _ hz').precomp F (mul_le_of_le_one_left hδ.le hF)).clm_apply
    ((JetBoundAt.const _).weaken hje)

omit p in
lemma raise (a : ℝ) (k : ℕ) (i) : scalePower a i ^ k =
    scalePower (a * k) i := by rw [scalePower_mul_natCast]; rfl

theorem regular [HarmonicTransfer.FarApart] [HarmTheory] [HarmFrame] (a : Aperture) :
    Ev i, HasEven i a := by
  obtain ⟨δ, C, hδ, -, hv, -⟩ := VJet.extension_bound (p.K 1070) 1
  have cost : Ev i, 4 * Bog.totalCost * (C * rim i ^ p.K 1070) ≤ vaneCost i := by
    simp only [rim, raise]
    growth
  have width : Ev i, (vaneCost i)⁻¹ ≤ δ := by
    growth [show Ev _i, 0 < δ from holds_of_all fun _ => hδ]
  filter_upwards [cost, width, base_room a] with i hc hw h
  exact ⟨vane (aperture i a), {
    toRoom := h.2 _ (one_le_scalePower (p.S_pos _).le i)
    smooth _ _ := contDiff_iff_contDiffAt.mpr fun _ => (vane_pot ..).contDiffAt
    sol _ _ := funext fun _ => (vane_pot ..).coordDivergence_zero
    jet := ⟨_, hc, fun j k =>
      (vane_jet (one_le_scalePower (p.S_pos _).le i) h.1 hδ (hv k) j).shrink hw⟩
  }, fun _ _ => rfl⟩

end
/-!
# Moving singular source

Both the dilation and the reciprocal in the amplitude are continued
smoothly with support in a slightly enlarged band. For Gevrey
pricing with the dilation/offset as variables, we work jointly on
the entire parameter space and the spatial trimming ball. Offset size
doesn't enter: coordinate changes only require a bound for higher jets
and the filled profile has global control.
-/

abbrev w : ℝ := 1 / 32768
abbrev K : ℝ := 288

def χ := cutBall (1 : ℝ) (1 / 2) (3 / 4)
def sat (x : ℝ) := χ x * x
def amp (x : ℝ) := χ x * x⁻¹

lemma band (x : ℝ) (k : ℕ) :
    JetBoundAt k 2 w sat x K ∧ JetBoundAt k 2 w amp x K := by
  rcases le_or_gt (dist x 1) (3 / 4) with h | h
  · have hχ : JetBoundAt k 2 w χ x 36 := by
      rw [show w = ((3 : ℝ) / 4 - 1 / 2) / 8192 by norm_num [w]]
      exact jetAt_cutBall (by norm_num) (by norm_num)
    rw [Real.dist_eq, abs_le] at h
    constructor
    · apply (hχ.mul .id).weaken
      rw [max_eq_right (by norm_num [w]), Real.norm_of_nonneg (by linarith : 0 ≤ x)]
      dsimp [K, w]
      linarith
    · have he : 1 / 4 ≤ ‖x‖ := (by linarith : 1 / 4 ≤ x).trans (le_abs_self _)
      apply (hχ.mul (jetAt_inv_half contDiffAt_id (by norm_num) he
        (jetSeminorm_id.trans (by norm_num [w])))).weaken
      norm_num [K]
  · have e : ∀ᶠ y in 𝓝 x, χ y = 0 :=
      ((continuousAt_id.dist continuousAt_const).eventually (lt_mem_nhds h)).mono
        fun y hy => cutBall_zero (by norm_num) (by norm_num) hy.le
    have hz : JetBoundAt k 2 w (fun _ => (0 : ℝ)) x K :=
      .weaken .zero (by norm_num [K])
    exact ⟨hz.congr (e.mono fun y hy => by simp [sat, hy]),
      hz.congr (e.mono fun y hy => by simp [amp, hy])⟩

abbrev Frame := Position × R3

def mass : Frame →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.fst ..)
def shift : Frame →L[ℝ] R3 :=
  (EuclideanSpace.equiv _ ℝ).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.fst ..))
def query : Frame →L[ℝ] R3 := ContinuousLinearMap.snd ..

def loc (d : ℝ) (z : Frame) := d • (sat z.1.1 • query z - shift z)
lemma loc_eq (d : ℝ) (l x) :
    loc d (l, x) = d • (sat l.1 • x + -WithLp.toLp 2 l.2) :=
  congrArg (d • ·) (sub_eq_add_neg _ _)

abbrev scopeCost (R : ℝ) := K * (R + w * ‖query‖) + w * ‖shift‖

lemma band_frame (z : Frame) (k : ℕ) :
    JetBoundAt k 2 w (fun y : Frame => sat y.1.1) z K ∧
    JetBoundAt k 2 w (fun y : Frame => amp y.1.1) z K := by
  have hm : ‖mass‖ ≤ 1 := mass.opNorm_le_bound zero_le_one fun y => by
    rw [one_mul]
    exact (norm_fst_le y.1).trans (norm_fst_le y)
  have hw : ‖mass‖ * w ≤ w := mul_le_of_le_one_left (by norm_num [w]) hm
  exact ⟨(band _ k).1.precomp mass hw, (band _ k).2.precomp mass hw⟩

lemma loc_bill (d : ℝ) {s R : ℝ} (hs : 0 ≤ s) (hw : s ≤ w)
    {z : Frame} (hz : ‖query z‖ ≤ R) (k : ℕ) :
    ContDiffAt ℝ k (loc d) z ∧
      jetSeminorm k 2 s (loc d) z ≤ s / w * (‖d‖ * scopeCost R) := by
  have w0 : 0 < w := by norm_num [w]
  have q : JetBoundAt k 2 w query z (R + w * ‖query‖) :=
    (JetBoundAt.clm _).weaken (by rw [max_eq_right w0.le]; gcongr)
  have a := (band_frame z k).1.smul q
  have c : ContDiffAt ℝ k shift z := shift.contDiff.contDiffAt
  have smooth := a.smooth.sub c
  refine ⟨smooth.const_smul d, ?_⟩
  have sw : 0 ≤ s / w := div_nonneg hs w0.le
  nth_rw 1 [← div_mul_cancel₀ s w0.ne']
  apply (jetSeminorm_shrink sw ((div_le_one w0).mpr hw)).trans
  refine mul_le_mul_of_nonneg_left ?_ sw
  unfold loc
  rw [jetSeminorm_const_smul _ smooth]
  exact mul_le_mul_of_nonneg_left ((jetSeminorm_sub a.smooth c).trans
    (add_le_add (jetSeminorm_le_jetNorm.trans a.le)
      ((jetSeminorm_clm shift).trans (by rw [max_eq_right w0.le])))) (norm_nonneg _)

variable [Scale] [p : Params]
open Age.R (n)
abbrev gap := scalePower (p.S 1170)
abbrev zoom (i : ℕ) := gap i * ((rc i)⁻¹ * n i)
abbrev neck (i : ℕ) := rim i * rc i
abbrev resize (i : ℕ) := VJet.scaleOut (d := p.K 1070) (unitFill i)

def bore_fun (i : ℕ) (l : Position) (j : HighJet) (x : R3) :=
  n i • amp l.1 • VJet.fillL 1 (loc (zoom i) (l, x)) (resize i j)

def bore (i : ℕ) : Source := fun l => {
  toFun := bore_fun i l
  map_add' j k := funext fun x => by simp only [bore_fun, map_add, smul_add, Pi.add_apply]
  map_smul' c j := funext fun x => by
    simp only [bore_fun, map_smul, Pi.smul_apply, RingHom.id_apply]
    rw [smul_comm (amp _), smul_comm (n i)]
}

lemma bore_eq i l j : bore i l j =
    fun x => n i • amp l.1 • VJet.fillL 1 (loc (zoom i) (l, x)) (resize i j) :=
  rfl

lemma cavity (i : ℕ) (l j x) (h : |l.1 - 1| ≤ 1 / 2) :
    bore i l j x = fitted i l j x := by
  simp_rw [bore_eq, loc_eq, ← sub_eq_add_neg]
  have hχ : χ l.1 = 1 := cutBall_one (by norm_num) (by rwa [Real.dist_eq])
  simp [fitted, VJet.fill, VJet.fillL, resize, amp, sat, hχ, zoom, gap, unitFill,
    smul_smul, div_eq_mul_inv]

omit [Scale] p in
lemma dilate (b m d s : ℝ) (c : R3) {f : R3 → R3} (hf : ContDiff ℝ 1 f)
    (h : ∀ x, coordDivergence f x = 0) :
    let u := fun x => b • m • f (d • (s • x + c))
    ContDiff ℝ 1 u ∧ coordDivergence u = 0 := by
  dsimp only
  constructor
  · fun_prop
  · let g := fun x => f (d • x)
    let q := fun x => g (x + c)
    funext x
    rw [coordDivergence_op.const_smul, coordDivergence_op.const_smul, coordDivergence_op.comp_smul q]
    unfold q g
    rw [coordDivergence_op.comp_add_right g, coordDivergence_op.comp_smul f, h]
    simp

lemma bore_ok [HarmFrame] (i : ℕ) (l j) :
    ContDiff ℝ 1 (bore i l j) ∧ coordDivergence (bore i l j) = 0 := by
  have h : ContDiff ℝ 1 (VJet.fill (resize i j) 1) := by
    unfold VJet.fill
    exact ((VJet.contDiff_fillL _ _).clm_apply contDiff_const).of_le (by simp)
  simpa only [bore_eq, loc_eq, VJet.fill] using
    dilate (n i) (amp l.1) (zoom i) (sat l.1) (-WithLp.toLp 2 l.2) h (VJet.coordDivergence_fill _ _)

abbrev bite (i : ℕ) := gap i ^ 3 * gap i ^ p.K 1070

lemma resize_le (i : ℕ) (j) : ‖resize i j‖ ≤ bite i * ‖j‖ := by
  refine (ContinuousLinearMap.le_opNorm ..).trans ?_
  apply mul_le_mul_of_nonneg_right (le_trans (VJet.norm_scaleOut_le _ _) _) (norm_nonneg _)
  rw [unitFill, inv_inv, abs_scalePower, max_eq_right (one_le_scalePower (p.S_pos _).le i)]

lemma bore_price (i : ℕ) {k : ℕ} {δ C s : ℝ}
    (hf : JetBoundOn k 2 δ (VJet.fillL (d := p.K 1070) 1) univ C)
    (hs : 0 ≤ s) (hw : s ≤ w)
    (hδ : s / w * (‖zoom i‖ * scopeCost (2 * neck i)) ≤ δ) (j) :
    JetBoundOn k 2 s (fun z => bore i z.1 j z.2) (univ ×ˢ closedBall 0 (2 * neck i))
      (‖n i‖ * (K * (C * bite i)) * ‖j‖) := by
  simp_rw [bore_eq]
  intro z hz
  obtain ⟨hl, hloc⟩ := loc_bill (z := z) (zoom i) hs hw (mem_closedBall_zero_iff.mp hz.2) k
  have hfill := ((hf.everywhere _).comp' hl (hloc.trans hδ)).clm_apply
    ((JetBoundAt.const _).weaken (resize_le i j))
  rw [mul_assoc, mul_assoc, mul_assoc]
  simpa only [Function.comp_def, Prod.mk.eta] using
    (((band_frame z k).2.shrink hw).smul hfill).const_smul (n i)

theorem piercing [HarmonicTransfer.FarApart] [HarmFrame] : Ev i, HasPole i := by
  obtain ⟨δ, C, hδ, -, -, hf⟩ := VJet.extension_bound (p.K 1070) 1
  have cost : Ev i, 4 * Bog.totalCost * (‖n i‖ * (K * (C * bite i))) ≤ poleCost i := by
    simp only [bite, gap, raise]
    growth
  have scope : Ev i, (poleCost i)⁻¹ / w * (‖zoom i‖ * scopeCost (2 * neck i)) ≤ δ := by
    growth [show Ev _i, 0 < δ from holds_of_all fun _ => hδ]
  have width : Ev i, (poleCost i)⁻¹ ≤ w := by growth
  filter_upwards [cost, scope, width, base_room .wide] with i hc hs hw h
  exact ⟨bore i, {
    toRoom := h.2 _ (one_le_scalePower (p.B_pos _).le i)
    smooth l j := (bore_ok i l j).1
    sol l j := (bore_ok i l j).2
    jet := ⟨_, hc, fun j k => bore_price i (hf k) (inv_pos.mpr (scalePower_pos ..)).le hw hs j⟩
  }, cavity i⟩

theorem assembled [HarmonicTransfer.FarApart] [HarmTheory] [HarmFrame] :
    Ev i, ∃ w : Spout i, w.Good := by
  have regWidth (b : Basin) : Ev i, b.radius i ≤ (vaneCost i)⁻¹ := by cases b <;> growth
  have poleWidth : Ev i, high.radius i ≤ (poleCost i)⁻¹ / 16 := by growth
  have move : Ev i, 4 / (poleCost i)⁻¹ * poleCost i ≤ scalePower (p.B 19) i := by growth
  have rem : Ev i, 64 / (poleCost i)⁻¹ ^ 2 * poleCost i ≤ scalePower (p.B 19) i := by growth
  filter_upwards [regular .minus, regular .narrow, regular .wide, piercing,
    regWidth fog, regWidth low, regWidth high, poleWidth, move, rem]
    with i _ _ _ hp _ _ _ hw hm hl
  exact install (by intro a; cases a <;> assumption) hp
    (by intro b; cases b <;> assumption) hw hm hl

end Raw

public theorem issueLouver [HarmTheory] [HarmFrame] :
    WStep (HarmonicTransfer.FarApart) (Louver : Louver.Oiled) := by
  filter_upwards with p
  intro _ _
  have ne (i) : Nonempty (Raw.Spout i) :=
    ⟨⟨fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ => 0⟩⟩
  obtain ⟨w, h⟩ := holds_exists_dep.mp Raw.assembled
  let l : Louver := ⟨w⟩
  exact ⟨l, ⟨h⟩⟩

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
