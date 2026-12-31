module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Charter
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.SpeedJetTheory
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.BoxTheory
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Blend
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Activation.R
open Analysis.AsymptoticField PhysicalCascade Main Set Chamber Cage
open scoped FastVector FastCol ContDiff

section

variable [Scale] [Params] [Screens] [Downbeat] {i : ℕ}

/-! ## A run and its linear and quadratic data -/

/-- The movie with fixed slot backdrop `s`. -/
def movie [Cloud] (s : Extra) (z : Super i) : Movie :=
  run z.1 (s.error z) (s.wind z)

def drive [Cloud] (s : Extra) (z : Super i) : Load :=
  plus (load z.1.2) (s.wind z)

def driveDot (s : Extra) (z d : Super i) : Load :=
  plus (dload z.1.2 d.1.2) (s.wind d)

def start (s : Extra) (z : Super i) : R3 → R3 :=
  curl z.1.1 + s.error z

lemma movie_start [Cloud] (s : Extra) (z : Super i) :
    movie s z 0.18 = start s z := initial ..

section

omit [Downbeat] in
lemma start_add (s : Extra) (z d : Super i) :
    start s (z + d) = start s z + start s d := by
  have h : curl ⇑(z.1.1 + d.1.1) = curl z.1.1 + curl d.1.1 :=
    funext fun x => curl_op.add (z.1.1.differentiable x) (d.1.1.differentiable x)
  simp only [start, Extra.error, Prod.fst_add, Prod.snd_add, h, add_smul, smul_add]
  abel

omit [Downbeat] in
lemma start_smul (s : Extra) (c : ℝ) (d : Super i) :
    start s (c • d) = c • start s d := by
  have h : curl ⇑(c • d.1.1) = c • curl d.1.1 := funext (curl_op.const_smul c d.1.1)
  simp only [start, Extra.error, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h]
  module

section
omit [Screens]
variable (x y : AmbientField.Raw.WEnv i) (c t : ℝ)

omit [Downbeat] in
private lemma rate_add : rate (x + y) t = rate x t + rate y t := by
  unfold rate
  split
  · rfl
  · rw [add_zero]

omit [Downbeat] in
private lemma rate_smul : rate (c • x) t = c * rate x t := by
  unfold rate
  split
  · rfl
  · rw [mul_zero]

private lemma read_add : read (x + y) t = read x t + read y t := by
  unfold read; split <;> rfl

private lemma read_smul : read (c • x) t = c • read x t := by
  unfold read; split <;> rfl
end

variable (s : Extra) (z d f : Super i) (c : ℝ)

private lemma driveDot_add :
    driveDot s z (d + f) = driveDot s z d + driveDot s z f := by
  apply Load.ext <;> funext t <;>
    simp [driveDot, plus, dload, rate_add, read_add, Extra.wind, add_smul]
  · ring
  · split <;> abel

lemma driveDot_smul :
    driveDot s z (c • d) = c • driveDot s z d := by
  apply Load.ext <;> funext t <;>
    simp [driveDot, plus, dload, rate_smul, read_smul, Extra.wind, mul_smul]
  ring

private lemma driveDot_shift :
    driveDot s (z + c • d) d =
      driveDot s z d + (2 * c) • ddload d.1.2 := by
  apply Load.ext <;> funext t <;>
    simp [driveDot, plus, dload, speed, rate_add, rate_smul, ddload]
  ring

private lemma drive_shift [Cloud] :
    drive s (z + c • d) =
      drive s z + c • driveDot s z d + c ^ 2 • ddload d.1.2 := by
  apply Load.ext <;> funext t <;>
    simp [drive, driveDot, plus, load, dload, ddload, speed, rate_add, rate_smul,
      read_add, read_smul, Extra.wind, add_smul, mul_smul]
  · ring
  · ring
  · split <;> module
end

section
omit [Scale] [Params] [Screens] [Downbeat]

/-- Two mean value bounds for a function and its derivative. -/
private lemma chord_bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w u v : ℝ → E} {L C : ℝ} (hL : 0 ≤ L)
    (dw : ∀ t ∈ Icc 0 L, HasDerivWithinAt w (u t) (Icc 0 L) t)
    (du : ∀ t ∈ Icc 0 L, HasDerivWithinAt u ((2 : ℝ) • v t) (Icc 0 L) t)
    (hv : ∀ t ∈ Icc 0 L, ‖v t‖ ≤ C) :
    ‖w L - w 0 - L • u 0‖ ≤ 2 * C * L ^ 2 := by
  have h₀ := left_mem_Icc.mpr hL
  have h₁ := right_mem_Icc.mpr hL
  rw [sq, ← mul_assoc]
  let f (t : ℝ) := w t - t • u 0
  have df : ∀ t ∈ Icc 0 L, HasDerivWithinAt f (u t - u 0) (Icc 0 L) t := by
    intro t ht
    apply (dw t ht).sub
    simpa using (hasDerivWithinAt_id t (Icc 0 L)).smul_const (u 0)
  have hc := (norm_nonneg _).trans (hv _ h₀)
  have hv' t (ht : t ∈ Ico 0 L) : ‖(2 : ℝ) • v t‖ ≤ 2 * C := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hv t (Ico_subset_Icc_self ht)) (by norm_num)
  have huu t (ht : t ∈ Ico 0 L) : ‖u t - u 0‖ ≤ 2 * C * L := by
    refine (norm_image_sub_le_of_norm_deriv_le_segment' du hv' t (Ico_subset_Icc_self ht)).trans ?_
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left ht.2.le (by positivity)
  rw [sub_right_comm]
  simpa only [sub_zero, f, zero_smul] using norm_image_sub_le_of_norm_deriv_le_segment' df huu L h₁

private lemma decompose {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : E) {r : ℝ} (hr : 0 < r) :
    ∃ f : E, ‖f‖ ≤ r ∧ (r⁻¹ * ‖d‖) • f = d := by
  by_cases h : d = 0
  · exact ⟨0, by simpa only [norm_zero] using hr.le, by rw [smul_zero, h]⟩
  have hp := norm_pos_iff.mpr h
  refine ⟨(r / ‖d‖) • d, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hp.le),
      div_mul_cancel₀ _ hp.ne']
  · rw [smul_smul, mul_assoc, mul_div_cancel₀ _ hp.ne', inv_mul_cancel₀ hr.ne', one_smul]
end

section
omit [Screens] [Downbeat]

lemma space_pos (i) : 0 < space i := inv_pos.mpr (scalePower_pos ..)

abbrev Smooth (i : ℕ) (w : Movie) := CxPer ∞ (AmbientField.P i) w (life i)

lemma Smooth.bc {w : Movie} (h : Smooth i w) {t} (ht : t ∈ life i) (k : ℕ) :
    BoundedContDiff k (w t) :=
  ((h.slice t ht).of_le (WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top))).bc
    (scalePower_pos ..)

lemma Smooth.pay {w : Movie} (h : Smooth i w) {t} (ht : t ∈ life i) {k : ℕ} {c : ℝ}
    (hc : bcNorm k (w t) ≤ c) (a) :
    ‖w t a‖ ≤ c := (BoundedContDiffOn.norm_le (h.bc ht k) (mem_univ a)).trans hc

end

variable [Cloud]

/-! ## Response estimate -/

/-- A movie following the linearized dynamics for the given full-input direction.
By uniqueness it suffices to produce *some* such movie in each direction. -/
structure Follows (s : Extra) (z d : Super i) (u : Movie) : Prop where
  sol : Linearized (AmbientField.P i) (drive s z) (movie s z) (driveDot s z d) u (life i)
  initial : u 0.18 = start s d

variable {x : Inp i} {s : Extra} {z d : Super i} {u : Movie}

lemma Follows.smooth (h : Follows s z d u) : Smooth i u := h.sol.cx₁

lemma Follows.add [SpeedJetTheory] {e : Super i} {v : Movie}
    (h : Follows s z d u) (k : Follows s z e v) :
    Follows s z (d + e) (u + v) := by
  constructor
  · rw [driveDot_add]
    exact linearized_add h.sol k.sol
  · rw [Pi.add_apply, start_add, h.initial, k.initial]

lemma Follows.smul (h : Follows s z d u) (c : ℝ) : Follows s z (c • d) (c • u) := by
  constructor
  · rw [driveDot_smul]
    exact linearized_smul h.sol c
  · rw [Pi.smul_apply, start_smul, h.initial]

lemma Follows.eq [SpeedJetTheory] {v} (h : Follows s z d u) (k : Follows s z d v) :
    EqOn u v (life i) :=
  linearized_unique (life_lt i).le h.sol k.sol (h.initial.trans k.initial.symm)

abbrev room (x : Inp i) : Set (Super i) := Metric.closedBall (x, 0) (space i)

omit [Downbeat] [Cloud] in
lemma in_room : z ∈ room x ↔ ‖z - (x, 0)‖ ≤ space i := by
  rw [← dist_eq_norm]; rfl

private structure Chord (s : Extra) (z d : Super i) (u v : Movie) : Prop where
  sol : Quadratic (AmbientField.P i) (drive s z) (movie s z) (driveDot s z d)
    u (ddload d.1.2) v (life i)
  initial : u 0.18 = start s d
  still : v 0.18 = 0
  two : Paid i v

private lemma Chord.follows {v} (h : Chord s z d u v) : Follows s z d u :=
  ⟨h.sol.toLinearized, h.initial⟩

/-- Recenter the quadratic data on the chord to read actual derivatives throughout. -/
private lemma variation [SpeedJetTheory]
    (z d : Super i) {S : Set ℝ} {g h : ℝ → Movie}
    (hf : ∀ b ∈ S, Chord s (z + b • d) d (g b) (h b))
    {a} (ha : a ∈ S) {t} (ht : t ∈ life i) :
    Derivatives (fun b => movie s (z + b • d) t) (fun b => g b t) (h a t) S a := by
  have shift b : z + b • d = z + a • d + (b - a) • d := by
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have p := hf a ha
  refine quadratic_derivatives (life_lt i).le ha (fun b hb => (hf b hb).sol.toLinearized) p.sol
    (fun b _ => ?_) (fun b _ => ?_) (fun b _ => ?_) (fun b hb => ?_) _ ht
  · rw [shift b, drive_shift]
  · rw [shift b, driveDot_shift]
  · rw [shift b, movie_start, movie_start, start_add, start_smul,
      p.initial, p.still, smul_zero, add_zero]
  · rw [(hf b hb).initial, p.initial, p.still, smul_zero, add_zero]

variable [Tests.Cuts] [Almanac] [Castle]

/-- Charter clearance to work around `x` with this backdrop. -/
structure Permit (s : Extra) (x : Inp i) : Prop where
  ok : s.OK i
  clear : Clearance x

namespace Permit

lemma primal (p : Permit s x) (hz : z ∈ room x) :
    Sustained i (drive s z) (movie s z) ∧ Dawn i (load z.1.2) := by
  have h : ‖(0 : Super i)‖ ≤ space i := by rw [norm_zero]; exact (space_pos i).le
  have g := p.clear.rich p.ok (in_room.mp hz) h
  exact ⟨g.runs, g.dry⟩

lemma smooth (p : Permit s x) (hz : z ∈ room x) : Smooth i (movie s z) :=
  (p.primal hz).1.sol.cx

/-- For small directions we have a paid response that preserves returns. -/
lemma short (p : Permit s x) (hz : z ∈ room x) (hd : ‖d‖ ≤ space i) :
    ∃ u, Follows s z d u ∧ Paid i u ∧ Returns i (driveDot s z d) u := by
  obtain ⟨u, _, sol, hi, _, hu, _, hr⟩ := (p.clear.rich p.ok (in_room.mp hz) hd).chords
  exact ⟨u, ⟨sol.toLinearized, hi⟩, hu, hr⟩

private lemma chord (p : Permit s x) (hz : z ∈ room x) (hd : ‖d‖ ≤ space i) :
    ∃ u v, Chord s z d u v := by
  obtain ⟨u, v, sol, hi, hj, _, hv, _⟩ := (p.clear.rich p.ok (in_room.mp hz) hd).chords
  exact ⟨u, v, sol, hi, hj, hv⟩

variable [SpeedJetTheory]

/-- Bounds along a chord of parameter length L and small direction. -/
lemma line (p : Permit s x) (hz : z ∈ room x) (hd : ‖d‖ ≤ space i)
    {L : ℝ} (hL : 0 ≤ L) (he : z + L • d ∈ room x) (hu : Follows s z d u)
    {t} (ht : t ∈ life i) (a) :
    ‖movie s (z + L • d) t a - movie s z t a - L • u t a‖ ≤ 2 * cap i * L ^ 2 := by
  have hall : ∀ b ∈ Icc 0 L, z + b • d ∈ room x := by
    rw [← segment_eq_Icc hL, segment_eq_image]
    rintro _ ⟨θ, hθ, rfl⟩
    dsimp only
    rw [smul_zero, zero_add, smul_eq_mul, mul_smul]
    exact (convex_closedBall _ _).add_smul_mem hz he hθ
  choose! g h hc using fun b hb => p.chord (hall b hb) hd
  have df b hb := variation z d hc (a := b) hb ht
  have hg₀ := (hc 0 (left_mem_Icc.mpr hL)).follows
  rw [zero_smul, add_zero] at hg₀
  have bh b hb := Smooth.pay (hc b hb).sol.cx₂ ht ((hc b hb).two.cost _ ht) a
  have e := chord_bounds (w := fun b => movie s (z + b • d) t a)
    (u := fun b => g b t a) (v := fun b => h b t a) hL
    (fun b hb => (df b hb).first a) (fun b hb => (df b hb).second a) bh
  rw [zero_smul, add_zero, hg₀.eq hu ht] at e
  exact e

/-- Normalize any increment onto such a chord.
Extend its tangent by homogeneity. -/
private lemma response (p : Permit s x) (hz : z ∈ room x) (d : Super i) :
    ∃ u, Follows s z d u ∧
      (∀ t ∈ life i, ∀ a, ‖u t a‖ ≤ cap i * (space i)⁻¹ * ‖d‖) ∧
      (z + d ∈ room x → ∀ t ∈ life i, ∀ a,
        ‖movie s (z + d) t a - movie s z t a - u t a‖ ≤
          2 * cap i * (space i)⁻¹ ^ 2 * ‖d‖ ^ 2) := by
  obtain ⟨f, hf, he⟩ := decompose d (space_pos i)
  obtain ⟨v, h, hc, _⟩ := p.short hz hf
  have pn := mul_nonneg (inv_pos.mpr (space_pos i)).le (norm_nonneg d)
  refine ⟨_, he ▸ h.smul ((space i)⁻¹ * ‖d‖), ?_, ?_⟩
  · intro t ht a
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_of_nonneg pn,
      mul_assoc (cap i), mul_comm (cap i)]
    exact mul_le_mul_of_nonneg_left (h.smooth.pay ht (hc.cost _ ht) a) pn
  · intro hy t ht a
    have b := p.line hz hf pn (he.symm ▸ hy) h ht a
    rw [he, mul_pow, ← mul_assoc] at b
    exact b

end Permit

end

/-!
## Tape charges and first coefficient

Record as the outgoing proxy tape. From solution regularity this map
respects linear combinations; so we can simply map our variations.
Prices use a Gevrey envelope on the tape.
-/

open CavityDisplay

variable [Scale] [p : Params] {i : ℕ}

/-- Tape and tape response charge. -/
abbrev ink := high 929.3

/-- Cost to send movie to tape. -/
abbrev toll (i : ℕ) := ‖AmbientField.High.rawEmbed i‖ * (boxC * AmbientField.P i)

/-- Room for tape charges at this index. -/
@[mk_iff]
structure Fits (i : ℕ) : Prop where
  strict : r i ≤ AmbientField.P i
  room : boxC * AmbientField.radiusHigh i ≤ r i
  primal : toll i * cap i ≤ ink i
  slope : toll i * (cap i * (space i)⁻¹) ≤ ink i
  taylor : toll i * (2 * cap i * (space i)⁻¹ ^ 2) ≤ ink i ^ 2

lemma fits [Separated p] : Ev i, Fits i := by
  have hg := AmbientField.High.grows
  have hb : toll ≼ high 919 := by growth [hg]
  simp only [fits_iff, holds_and]
  exact ⟨by growth, by growth, by growth [hb], by growth [hb], by growth [hb]⟩

lemma ink_pos (i) : 0 < ink i := scalePower_pos ..

private lemma r_pos : 0 < r i := inv_pos.mpr (scalePower_pos ..)

/-- The extra-regular original of a tape. -/
def reel (i) (w : Movie) : AmbientField.Raw.High i :=
  rack (AmbientField.P i) (r i) (AmbientField.radiusHigh i) ((window i).indicator w)

variable {w u : Movie}

lemma Smooth.minus (hw : Smooth i w) (hu : Smooth i u) : Smooth i (w - u) :=
  hw.sub hu

lemma tape_eq (h : EqOn w u (life i)) : tape i w = tape i u := by
  have : (window i).indicator w = (window i).indicator u :=
    indicator_congr (h.mono Ico_subset_Icc_self)
  unfold tape
  rw [this]

private lemma Smooth.signal (hw : Smooth i w) : Signal (AmbientField.P i) ((window i).indicator w) :=
  BoxTheory.signal_Ico (scalePower_pos ..) hw

variable [KernelTheory]

namespace Fits

private lemma tape_box (k : Fits i) (hw : Smooth i w) (t) :
    ⇑(tape i w t) = box (AmbientField.P i) (r i) ((window i).indicator w t) :=
  BoxTheory.shelf_eq r_pos k.strict hw.signal _ _

lemma tape_on (k : Fits i) (hw : Smooth i w) {t} (ht : t ∈ window i) :
    ⇑(tape i w t) = box (AmbientField.P i) (r i) (w t) := by
  rw [k.tape_box hw, indicator_of_mem ht]

lemma tape_off (k : Fits i) (hw : Smooth i w) {t} (ht : t ∉ window i) : tape i w t = 0 := by
  apply DFunLike.coe_injective
  rw [k.tape_box hw, indicator_of_notMem ht, BoxTheory.box_zero]
  rfl

lemma tape_sub (k : Fits i) (hw : Smooth i w) (hu : Smooth i u) :
    tape i (w - u) = tape i w - tape i u := by
  have m := hw.minus hu
  apply SmTime.ext
  intro t
  rw [SmTime.sub_apply]
  by_cases ht : t ∈ window i
  · apply DFunLike.coe_injective
    change ⇑(tape i (w - u) t) = ⇑(tape i w t) - ⇑(tape i u t)
    rw [k.tape_on m ht, k.tape_on hw ht, k.tape_on hu ht]
    have hl := Ico_subset_Icc_self ht
    exact BoxTheory.box_sub r_pos (scalePower_pos ..)
      (hw.slice _ hl).continuous (hu.slice _ hl).continuous
  · rw [k.tape_off m ht, k.tape_off hw ht, k.tape_off hu ht, sub_zero]

lemma tape_add (k : Fits i) (hw : Smooth i w) (hu : Smooth i u) :
    tape i (w + u) = tape i w + tape i u := by
  have m : Smooth i (w + u) := hw.add hu
  rw [← sub_eq_iff_eq_add, ← k.tape_sub m hu, add_sub_cancel_right]

lemma tape_smul (k : Fits i) (hw : Smooth i w) (c : ℝ) : tape i (c • w) = c • tape i w := by
  have m : Smooth i (c • w) := hw.smul_time (c := fun _ => c) continuousOn_const
  apply SmTime.ext
  intro t
  rw [SmTime.smul_apply]
  by_cases ht : t ∈ window i
  · apply DFunLike.coe_injective
    change ⇑(tape i (c • w) t) = c • ⇑(tape i w t)
    rw [k.tape_on m ht, k.tape_on hw ht, Pi.smul_apply, BoxTheory.box_smul]
  · rw [k.tape_off m ht, k.tape_off hw ht, smul_zero]

lemma tape_from (k : Fits i) (hw : Smooth i w) :
    tape i w = AmbientField.High.rawEmbed i (reel i w) := by
  apply SmTime.ext
  intro t
  apply DFunLike.coe_injective
  rw [k.tape_box hw]
  exact (BoxTheory.rack_eq (scalePower_pos ..) k.room k.strict hw.signal t).symm

lemma norm_reel (k : Fits i) (hw : Smooth i w) {A}
    (h : ∀ t ∈ life i, ∀ x, ‖w t x‖ ≤ A) :
    ‖reel i w‖ ≤ boxC * AmbientField.P i * A := by
  refine BoxTheory.norm_rack (scalePower_pos ..) k.room k.strict hw.signal ?_
  intro t x
  by_cases ht : t ∈ window i
  · rw [indicator_of_mem ht]; exact h _ (Ico_subset_Icc_self ht) x
  · rw [indicator_of_notMem ht, Pi.zero_apply, norm_zero]
    exact (norm_nonneg _).trans (h _ (left_mem_Icc.mpr (life_lt i).le) 0)

private lemma norm_tape (k : Fits i) (hw : Smooth i w) {A}
    (h : ∀ t ∈ life i, ∀ x, ‖w t x‖ ≤ A) :
    ‖tape i w‖ ≤ toll i * A := by
  rw [k.tape_from hw, toll, mul_assoc]
  exact ((AmbientField.High.rawEmbed i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (k.norm_reel hw h) (norm_nonneg _))

end Fits

variable [Screens] [Downbeat] [Cloud]

/-- Tape of a run. -/
abbrev fax (s : Extra) (z : Super i) := tape i (movie s z)

variable {s : Extra} {x : Inp i} {z : Super i}

/-- First coefficient and error control at a raw record. -/
structure Rate (s : Extra) (x : Inp i) (z : Super i) (D : Super i →L[ℝ] Fax i) : Prop where
  fee : ‖D‖ ≤ ink i
  agrees {d : Super i} {u : Movie} : Follows s z d u → tape i u = D d
  taylor {y : Super i} : y ∈ room x →
    ‖fax s y - fax s z - D (y - z)‖ ≤ ink i ^ 2 * ‖y - z‖ ^ 2

variable [Tests.Cuts] [Almanac] [Castle]

namespace Permit

lemma norm_fax (p : Permit s x) (k : Fits i) (hz : z ∈ room x) :
    ‖fax s z‖ ≤ ink i :=
  (k.norm_tape (p.smooth hz) (fun _ ht =>
    (p.smooth hz).pay ht ((p.primal hz).1.fee.cost _ ht))).trans k.primal

variable [SpeedJetTheory]

/-- The linearized dynamics yield a continuous linear tape response on the entire
full-input space. Choose a movie response for each direction; tape linearity
shows these cobble together into a linear map. -/
lemma rate (p : Permit s x) (k : Fits i) (hz : z ∈ room x) :
    ∃ D, Rate s x z D := by
  choose v hv slope err using p.response hz
  have eq {d w} (hw : Follows s z d w) : tape i w = tape i (v d) :=
    tape_eq (hw.eq (hv d))
  let L : Super i →ₗ[ℝ] Fax i := {
    toFun := fun d => tape i (v d)
    map_add' := fun d e =>
      (eq ((hv d).add (hv e))).symm.trans (k.tape_add (hv d).smooth (hv e).smooth)
    map_smul' := fun c d =>
      (eq ((hv d).smul c)).symm.trans (k.tape_smul (hv d).smooth c) }
  have b (d) : ‖L d‖ ≤ ink i * ‖d‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right k.slope (norm_nonneg _))
    rw [mul_assoc]
    exact k.norm_tape (hv d).smooth (slope d)
  let D := L.mkContinuous _ b
  refine ⟨D, D.opNorm_le_bound (ink_pos i).le b, eq, ?_⟩
  intro y hy
  have h := hv (y - z)
  change ‖fax s y - fax s z - tape i (v _)‖ ≤ _
  have m := (p.smooth hy).minus (p.smooth hz)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right k.taylor (sq_nonneg _))
  rw [mul_assoc, ← k.tape_sub (p.smooth hy) (p.smooth hz), ← k.tape_sub m h.smooth]
  have bt := err (y - z)
  rw [add_sub_cancel] at bt
  exact k.norm_tape (m.minus h.smooth) (bt hy)

end Permit

end StableCascade.Activation.R

end

end OAI.MathematicalPhysics.NavierStokes
