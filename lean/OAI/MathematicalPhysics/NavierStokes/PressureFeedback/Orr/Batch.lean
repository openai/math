module

public import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import Mathlib.Analysis.Calculus.Deriv.Inv
public import OAI.Analysis.AsymptoticField.Trapezoid
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.ColumnSchedule
public import OAI.Analysis.AsymptoticField.Glue


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol
variable [Scale]

/-! ### Uniform profile smoothness -/

section

variable {𝕜 : Type} [RCLike 𝕜]

/-- A price for *variation* along an arc. -/
def Veer (f : 𝓡 → Col 𝕜) (δ : ℝ) : Prop := Fare (fun t => f t - f 0) δ

namespace Veer
variable {f g : 𝓡 → Col 𝕜} {a b : ℝ}

lemma nonneg (hf : Veer f a) : 0 ≤ a := LineExtensionBound.nonneg hf

lemma mono (hf : Veer f a) (h : a ≤ b) : Veer f b := LineExtensionBound.mono hf h

lemma ofFare (hf : Fare f a) : Veer f a :=
  hf.sub_same ((LineExtensionBound.const _ _).mono (hf.bound zero_mem_slit))

lemma full (hf : Veer f a) : Fare f (max a ‖f 0‖) :=
  (LineExtensionBound.add hf (.const _ _)).congr fun _ _ => (sub_add_cancel ..).symm

lemma le (hf : Veer f a) {t} (ht : t ∈ slit) : ‖f t - f 0‖ ≤ a := by
  unfold Veer at hf
  exact hf.bound ht

lemma norm_eq (hf : Veer f a) (hs : a < ‖f 0‖) {t} (ht : t ∈ slit) :
    ‖f t‖ = ‖f 0‖ := by trop [hs, hf.le ht]

lemma const (x : Col 𝕜) : Veer (fun _ => x) 0 :=
  (LineExtensionBound.zero solo).congr fun _ _ => sub_self x

lemma add (hf : Veer f a) (hg : Veer g b) : Veer (fun t => f t + g t) (max a b) :=
  (LineExtensionBound.add hf hg).congr fun _ _ => add_sub_add_comm ..

lemma sub (hf : Veer f a) (hg : Veer g b) : Veer (fun t => f t - g t) (max a b) :=
  (LineExtensionBound.sub hf hg).congr fun _ _ => sub_sub_sub_comm ..

lemma mul (hf : Veer f a) (hg : Veer g b) :
    Veer (fun t => f t * g t) (max (a * max b ‖g 0‖) (‖f 0‖ * b)) :=
  ((LineExtensionBound.mul hf hg.full).add
    ((LineExtensionBound.const _ (f 0)).mul hg)).congr fun _ _ => by ring

lemma sq (hf : Veer f a) : Veer (fun t => f t ^ 2) (a * max a ‖f 0‖) := by
  simp only [pow_two]; exact (hf.mul hf).mono (by trop [hf.nonneg])

lemma affine (x v : 𝓡) : Veer (fun t => x + t * v) ‖v‖ := by
  unfold Veer; simp only [zero_mul, add_zero, add_sub_cancel_left]
  exact (LineExtensionBound.fare_id.mul (.const _ _)).mono (by simp)

lemma fare_inv {f : 𝓡 → 𝓡} (hf : Veer f a) (hs : a < ‖f 0‖) :
    Fare (fun t => (f t)⁻¹) ‖f 0‖⁻¹ :=
  LineExtensionBound.fare_inv_const hf hs

lemma inv {f : 𝓡 → 𝓡} (hf : Veer f a) (hs : a < ‖f 0‖) :
    Veer (fun t => (f t)⁻¹) (a / ‖f 0‖ ^ 2) := by
  have hp := hf.nonneg.trans_lt hs
  have hn t (ht : t ∈ slit) := norm_pos_iff.mp (hp.trans_eq (hf.norm_eq hs ht).symm)
  refine LineExtensionBound.mono ?_ (show ‖f 0‖⁻¹ * a * ‖(f 0)⁻¹‖ ≤ _ by trop [hf.nonneg])
  refine (((hf.fare_inv hs).mul (LineExtensionBound.neg hf)).mul (.const _ _)).congr fun t ht => ?_
  dsimp only
  rw [neg_sub]
  exact inv_sub_inv' (hn t ht) (norm_pos_iff.mp hp)

end Veer

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {Y₀ : ℕ → Type} [Model Y Y₀]

/-- Test sheet at fixed smoothness width (directions strictly within). -/
def widthPlate (w : ℝ) : Sheet 𝓡 := plate univ {v | ‖v‖ < w}

/-- Uniform quantitative smoothness on the whole real line; bound `A`,
radius `w`. (For `w > 0`, a `JetBound` bound through `w` suffices.) -/
def Glide (w : ℝ) (f : 𝓡 → Y) (A : ℝ) := LineExtensionBound (widthPlate w) f A

namespace Glide
variable {f : 𝓡 → Y} {w A : ℝ}

lemma ok (hw : 0 < w) : (widthPlate w).OK := by
  exact plate_ok ((continuous_norm.tendsto 0).eventually (gt_mem_nhds (by simpa))) (by simp)

lemma loan (hf : Glide w f A) : LineExtensionBound (widthPlate w) f A := hf
lemma nonneg (hf : Glide w f A) : 0 ≤ A := hf.loan.nonneg
lemma ni (hf : Glide w f A) : NearlyInternal f := hf.loan.ni

lemma mk (hw : 0 < w) (hn : NearlyInternal f)
    (hb : ∀ x v : 𝓡, ‖v‖ < w → Fare (fun t => f (x + t * v)) A) :
    Glide w f A :=
  LineExtensionBound.mk' (hb 0 0 (by simpa)).nonneg hn fun _ _ hr => hb _ _ (hr.mem_dir (ok hw))

lemma fare (hf : Glide w f A) (x) {v : 𝓡} (hv : ‖v‖ < w) :
    Fare (fun t => f (x + t * v)) A :=
  hf.loan.fare ⟨.inl hv, fun _ _ => trivial⟩

variable [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]

lemma reg (hf : Glide w f A) (hw : 0 < w) : Regular f :=
  hf.loan.reg (ok hw)

lemma ofJet (hw : 0 < w) (hr : Regular f) (h : ∀ x, JetBound {v | ‖v‖ ≤ w} f x A) :
    Glide w f A := by
  refine lineExtensionBound_plate_of_cjet (ok hw) ?_ (h 0).nonneg hr (fun x _ => h x)
  intro v hv
  obtain ⟨c, hc, hcv⟩ := exists_dilator (show ‖v‖ < w from hv)
  exact ⟨c, hc, show ‖c • v‖ ≤ w from (norm_smul ..).trans_le hcv.le⟩

/-- A glide after any substitution of small enough variation is still affordable. -/
lemma pull (hf : Glide w f A) {g : 𝓡 → 𝓡} {a} (hg : Veer g a) (hs : a < w) :
    Fare (fun t => f (g t)) A := by
  have hw := hg.nonneg.trans_lt hs
  obtain ⟨v, v0, hv⟩ := exists_billet hw
  have base : Carries solo (widthPlate w) (fun _ => g 0) :=
    ⟨fun _ _ => trivial, fun h => (LineExtensionBound.const _ _).mono (h.bound trivial)⟩
  have nv := (ok hw).nudge (v := v) fun c hc _ _ =>
    show ‖c • v‖ < w by trop [hw, hv, hc]
  have hs' : a * ‖v⁻¹‖ < 1 := by trop [hg.nonneg, hs, hv]
  have offset := nv.offset base (LineExtensionBound.mul hg (.const _ _)) hs'
  simpa [mul_assoc, v0] using (offset.carries base hs'.le).pull hf.loan

end Glide

end

/-! ### Bent meshes -/

namespace Mesh

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {X₀ : ℕ → Type} [Model X X₀] [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀]

variable {f : 𝓡 → X} {a b : 𝓡} {w A : ℝ}

/-- Uniform mesh. -/
lemma plain {s J : 𝓡} (hs : 0 < s) (hw : ‖s‖ < w) (h : a ≤ b)
    (ha : -(J * s) ≤ a) (hb : b ≤ J * s)
    (hf : Glide w f A) (hc : ∀ p ∉ Icc a b, f p = 0) :
    isum (-J) J (fun j => s • f (j * s)) = intervalIntegral a b f := by
  obtain ⟨_, hi, hj⟩ := exists_between hw
  rw [← neg_mul] at ha
  have he := le_of_mul_le_mul_right (ha.trans (h.trans hb)) hs
  have w0 := (norm_nonneg _).trans_lt hw
  rw [isum_smul, trapezoid_scaled (A := A) he hs hi (hf.reg w0)]
  · exact intervalIntegral_on_support ha hb hf.ni hc
  · exact fun p hp => hc p fun h => hp ⟨ha.trans h.1, h.2.trans hb⟩
  · exact fun p => (hf.loan.cjet (Glide.ok w0) trivial).mono_set
      (fun _ hv => lt_of_le_of_lt hv hj)
  · exact hf.ni.after (by fun_prop)

/-- Pricing the pushforward seen by the bent mesh. -/
private lemma bentGlide {ε : 𝓡} {d : ℝ} (hd : 0 < d) (hw : 0 < w)
    (hf : Glide w f A) (hc : ∀ x : 𝓡, ‖x‖ < d → f (ε - x⁻¹) = 0) :
    Glide (min d (w * d ^ 2)) (fun x => (x⁻¹) ^ 2 • f (ε - x⁻¹)) (d⁻¹ ^ 2 * A) := by
  have hp : 0 < min d (w * d ^ 2) := by positivity
  apply Glide.mk hp
  · apply niOn_of_pull_cover₂ NearlyInternalOn.id (OpenRep.ball 0 d) (OpenRep.compl_singleton 0)
    · intro x _
      exact (eq_or_ne x 0).elim (fun h => .inl (h.symm ▸ Metric.mem_ball_self hd)) Or.inr
    · refine (NearlyInternalOn.const 0).congr fun x hx => ?_
      rw [hc x (by simpa [Metric.mem_ball] using hx.2), smul_zero]
    · have hi : NearlyInternalOn (fun x : 𝓡 => x⁻¹) {0}ᶜ := NearlyInternalOn.id.inv (fun _ => id)
      exact ((hi.pow 2).smul (hf.ni.after ((NearlyInternalOn.const _).sub hi))).mono fun _ h => h.2
  · intro x v hv
    rcases lt_or_ge ‖x‖ d with hx | hx
    · refine ((LineExtensionBound.zero _).mono (by trop [hd, hf.nonneg])).congr fun t ht => ?_
      rw [hc _ (by trop [norm_le_of_slit ht, hx, hv, hd]), smul_zero]
    · have hs : ‖v‖ < ‖x + 0 * v‖ := by simpa using (lt_min_iff.mp hv).1.trans_le hx
      have he : d ≤ ‖x + 0 * v‖ := by simpa
      have hv' := Veer.affine x v
      have jac := ((hv'.fare_inv hs).mono (inv_anti₀ hd he)).pow 2
      exact jac.smul (hf.pull ((Veer.const ε).sub (hv'.inv hs)) (by trop [hd, hw, hv, he]))

/-- Span covers I; pitch small compared to the radius, also after bending. -/
def Ready (m : Mesh) (w : ℝ) (I : Set 𝓡) : Prop :=
  0 < m.step ∧ ‖m.step‖ < w ∧
  match m.bend with
  | none => ∀ p ∈ I, |p| ≤ m.J * m.step
  | some ε => ∃ d : ℝ, ‖m.step‖ < min d (w * d ^ 2) ∧
    ∀ p ∈ I, d ≤ ‖(ε - p)⁻¹‖ ∧ |(ε - p)⁻¹| ≤ m.J * m.step

/-- Uniform or bent. The support interval can be smaller than `I`. -/
lemma exact_sum {m : Mesh} {I : Set 𝓡} (hr : m.Ready w I)
    (hab : a ≤ b) (hi : Icc a b ⊆ I)
    (hf : Glide w f A) (hc : ∀ p ∉ Icc a b, f p = 0) :
    isum (-m.J) m.J (fun j => m.width j • f (m.slope j)) = intervalIntegral a b f := by
  obtain ⟨hs, hs', hm⟩ := hr
  unfold width slope
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  generalize m.bend = bend at *
  cases bend with
  | none =>
    exact plain hs hs' hab (abs_le.mp (hm a (hi ha))).1 (abs_le.mp (hm b (hi hb))).2 hf hc
  | some ε =>
    obtain ⟨d, hd', hr⟩ := hm
    have hd := (norm_nonneg _).trans_lt (lt_min_iff.mp hd').1
    -- In coordinate y, the profile with Jacobian is again
    -- a compactly supported glide.
    let y := fun p => (ε - p)⁻¹
    have he : ε ∉ Icc a b := fun he => by
      have := hd.trans_le (hr ε (hi he)).1
      simp at this
    have hm : MonotoneOn y (Icc a b) := by
      rintro p ⟨pa, pb⟩ q ⟨qa, qb⟩ hpq
      have le := sub_le_sub_left hpq ε
      rcases lt_or_ge ε a with hel | hel
      · have neg := sub_neg.mpr (hel.trans_le pa)
        exact (inv_le_inv_of_neg neg (le.trans_lt neg)).mpr le
      have pos := sub_pos.mpr (qb.trans_lt (lt_of_not_ge fun h => he ⟨hel, h⟩))
      exact (inv_le_inv₀ (pos.trans_le le) pos).mpr le
    have iden (x) : y (ε - x⁻¹) = x := by simp [y]
    let g := fun x => (x⁻¹) ^ 2 • f (ε - x⁻¹)
    have hg := bentGlide (ε := ε) hd ((norm_nonneg _).trans_lt hs') hf
      (fun x hx => hc _ fun hp =>
        hx.not_ge (by rw [← iden x]; exact (hr _ (hi hp)).1))
    have hc' (x) (hx : x ∉ Icc (y a) (y b)) : g x = 0 := by
      have he' : ε - x⁻¹ ∉ Icc a b := by
        intro hp
        apply hx
        rw [← iden x]
        exact ⟨hm ha hp hp.1, hm hp hb hp.2⟩
      simp [g, hc _ he']
    -- Switch variables back on that compact segment only.
    have hn (p) (hp : p ∈ uIcc a b) : ε - p ≠ 0 := fun e =>
      he (sub_eq_zero.mp e ▸ ((uIcc_of_le hab) ▸ hp))
    have hy : NearlyInternalOn y (uIcc a b) :=
      ((NearlyInternalOn.const _).sub NearlyInternalOn.id).inv hn
    have dy (p) (hp : p ∈ uIcc a b) :
        HasDerivWithinAt y ((y p) ^ 2) (uIcc a b) p := by
      apply HasDerivAt.hasDerivWithinAt
      simpa [y, inv_pow] using! ((hasDerivAt_id' p).const_sub ε).inv (hn p hp)
    calc
      _ = isum (-m.J) m.J (fun j => m.step • g (j * m.step)) :=
        isum_congr (fun _ _ => by simp [div_eq_mul_inv, g, smul_smul, inv_pow])
      _ = intervalIntegral (y a) (y b) g :=
        plain hs hd' (hm ha hb hab)
          (abs_le.mp (hr a (hi ha)).2).1 (abs_le.mp (hr b (hi hb)).2).2 hg hc'
      _ = intervalIntegral a b (fun p => (y p) ^ 2 • g (y p)) :=
        (intervalIntegral_substitution ordConnected_univ hg.ni hy (mapsTo_univ ..) dy).symm
      _ = intervalIntegral a b f :=
        intervalIntegral_congr fun p hp => by simp [g, y, smul_smul, hn p hp]

end Mesh

/-! ### Batch convolution -/

abbrev Triad := (𝓡 × 𝓡) × 𝓡

/-- Rational part of the kernel. -/
def nozzle (e r : 𝓡) : Triad :=
  let h := e ^ 2 + r ^ 2
  h⁻¹ ^ 2 • ((r ^ 2, e * r), h)

lemma Seat.kernel_eq (s : Seat) (L p t) :
    s.kernel L p t = (s.shape t).Q • nozzle (s.peak L t - p) (s.shape t).r := by
  simp only [kernel, nozzle, smul_smul, div_eq_mul_inv, inv_pow]

lemma ni_nozzle {X : Type} {X₀ : ℕ → Type} [Model X X₀] {D : Set X}
    {e r : X → 𝓡} (he : NearlyInternalOn e D) (hr : NearlyInternalOn r D) (hn : ∀ x ∈ D, r x ≠ 0) :
    NearlyInternalOn (fun x => nozzle (e x) (r x)) D := by
  have h := (he.pow 2).add (hr.pow 2)
  have inv := h.inv fun x hx => (add_pos_of_nonneg_of_pos
    (sq_nonneg _) (sq_pos_of_ne_zero (hn x hx))).ne'
  exact (inv.pow 2).smul
    (((hr.pow 2).prod (he.mul hr)).prod h)

/-- Kernel bound if the denominator stays resolved under arc motion. -/
lemma fare_nozzle {e r : 𝓡 → 𝓡} {a b w : ℝ}
    (he : Veer e a) (hr : Veer r b)
    (hs : max a b < max ‖e 0‖ ‖r 0‖)
    (hw : 0 < w) (hg : w ≤ max ‖e 0‖ ‖r 0‖) :
    Fare (fun t => nozzle (e t) (r t)) (w⁻¹ ^ 2) := by
  let d := max ‖e 0‖ ‖r 0‖
  have h := he.sq.add hr.sq
  have n := norm_add_of_nonneg (sq_nonneg (e 0)) (sq_nonneg (r 0))
  have hz := h.fare_inv (by trop [he.nonneg, hr.nonneg, hs, n])
  have he' : Fare e d := he.full.mono (by trop [hs])
  have hr' : Fare r d := hr.full.mono (by trop [hs])
  simp only [nozzle]
  jets [he', hr', hz]
  trop [hw, hg, n]

/-- One clock's raw response to a slope density, before energy completion. -/
def Seat.batch (s : Seat) (m : Mesh) (L : 𝓡) (f : 𝓡 → 𝓡) (t : 𝓡) : Triad :=
  isum (-m.J) m.J fun j =>
    (m.width j * f (m.slope j)) • s.kernel L (m.slope j) t

private lemma nozzle_scale (e r : 𝓡) {d : 𝓡} (hd : d ≠ 0) :
    nozzle (e / d) (r / d) = d ^ 2 • nozzle e r := by
  have h (A x : 𝓡) : (d ^ 2 / A) ^ 2 * (x / d ^ 2) = d ^ 2 * ((A⁻¹) ^ 2 * x) := by field_simp
  simp only [nozzle, div_pow, ← add_div, div_mul_div_comm, ← sq]
  simp only [inv_div, Prod.smul_mk, smul_eq_mul, h]

namespace Mesh

variable {s : Seat} {L t : 𝓡}

/-- For real profiles costing A; no global lower bound on the
pole height in the estimate (only resolution over the support). -/
private lemma kernelGlide {w A : ℝ} (hw : 0 < w)
    (hn : (s.shape t).r ≠ 0)
    {f : 𝓡 → 𝓡} (hf : Glide w f A)
    (hp : ∀ p, f p ≠ 0 → w ≤ max ‖s.peak L t - p‖ ‖(s.shape t).r‖) :
    Glide w (fun p => f p • s.kernel L p t) (A * (‖(s.shape t).Q‖ * w⁻¹ ^ 2)) := by
  simp only [Seat.kernel_eq]
  apply Glide.mk hw
  · exact hf.ni.smul ((NearlyInternalOn.const _).smul
      (ni_nozzle (by fun_prop) (.const _) (fun _ _ => hn)))
  intro x v hv
  rcases lt_or_ge (max ‖s.peak L t - x‖ ‖(s.shape t).r‖) w with hx | hx
  · refine ((LineExtensionBound.zero _).mono (by trop [hf.nonneg, hw])).congr fun z hz => ?_
    have h : f (x + z * v) = 0 := by
      by_contra hf
      have h := hp _ hf
      rw [← sub_sub] at h
      trop [norm_le_of_slit hz, hv, hx, h]
    rw [h, zero_smul]
  · apply (hf.fare x hv).smul
    apply (LineExtensionBound.const _ _).smul
    refine fare_nozzle ((Veer.const _).sub (Veer.affine x v)) (Veer.const _) ?_ hw
      (by simpa using hx)
    rw [zero_mul, add_zero]
    trop [hw, hx, hv]

variable {a b c d : 𝓡}

/-- Response to density specified in an affine coordinate
(can be decreasing). -/
lemma batch {m : Mesh} {w W A : ℝ} {I : Set 𝓡} (hm : m.Ready w I)
    (hp : ∀ p ∈ I, w ≤ max ‖s.peak L t - p‖ ‖(s.shape t).r‖)
    (hn : (s.shape t).r ≠ 0) (hab : a ≤ b)
    (hi : ∀ p, (p - c) / d ∈ Icc a b → p ∈ I)
    (hd : d ≠ 0) (hw : w ≤ W * ‖d‖)
    {f : 𝓡 → 𝓡} (hf : Glide W f A)
    (hc : ∀ x ∉ Icc a b, f x = 0) :
    s.batch m L (fun p => f ((p - c) / d)) t =
      intervalIntegral a b fun x => ((s.shape t).Q / |d|) •
        (f x • nozzle ((s.peak L t - c) / d - x) ((s.shape t).r / d)) := by
  let g p := f ((p - c) / d)
  let k p := g p • s.kernel L p t
  have hw0 := (norm_nonneg _).trans_lt hm.2.1
  have gg : Glide w g A := by
    apply Glide.mk hw0
      (hf.ni.after ((NearlyInternalOn.id.sub (.const _)).div (.const _) (fun _ _ => hd)))
    intro x v hv
    have hv' : ‖v / d‖ < W := by
      rw [norm_div]
      exact (div_lt_iff₀ (norm_pos_iff.mpr hd)).mpr (hv.trans_le hw)
    exact (hf.fare ((x - c) / d) hv').congr fun z _ => congrArg f (by ring)
  have kg := kernelGlide hw0 hn gg (fun p h => hp p (hi p (by_contra fun he => h (hc _ he))))
  -- Transport the support interval; d may have either sign.
  let x := c + a * d
  let y := c + b * d
  have dn (h : d ≤ 0) : y ≤ x := add_le_add_right (mul_le_mul_of_nonpos_right hab h) _
  have dp (h : 0 ≤ d) : x ≤ y := add_le_add_right (mul_le_mul_of_nonneg_right hab h) _
  have e (p) : (p - c) / d ∈ Icc a b ↔ p ∈ uIcc x y := by
    rcases lt_or_gt_of_ne hd with hd | hd
    · rw [uIcc_of_ge (dn hd.le), mem_Icc, le_div_iff_of_neg hd, div_le_iff_of_neg hd,
        sub_le_iff_le_add', le_sub_iff_add_le']
      exact and_comm
    · rw [uIcc_of_le (dp hd.le), mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd,
        sub_le_iff_le_add', le_sub_iff_add_le']
      rfl
  have kn : NearlyInternalOn k (uIcc x y) := kg.ni.mono (subset_univ _)
  have sub : uIcc x y ⊆ I := fun p h => hi p ((e p).mpr h)
  have compact (p) (h : p ∉ uIcc x y) : k p = 0 := by
    have : g p = 0 := hc _ (h <| (e p).mp ·)
    simp only [k, this, zero_smul]
  calc
    _ = isum (-m.J) m.J (fun j => m.width j • k (m.slope j)) :=
      isum_congr (fun _ _ => mul_smul ..)
    _ = intervalIntegral (min x y) (max x y) k := exact_sum hm (min_le_max) sub kg compact
    _ = |d| • intervalIntegral a b (fun z => k (c + z * d)) := by
      rcases lt_or_ge d 0 with hd | hd
      · have h := dn hd.le
        rw [min_eq_right h, max_eq_left h, intervalIntegral_symm kn,
          abs_of_neg hd, neg_smul, intervalIntegral_affine kn]
      · have h := dp hd
        rw [min_eq_left h, max_eq_right h, abs_of_nonneg hd, intervalIntegral_affine kn]
    _ = _ := by
      rw [← intervalIntegral_smul (kg.ni.after (by fun_prop))]
      refine intervalIntegral_congr fun z _ => ?_
      dsimp only [g]
      rw [show (s.peak L t - c) / d - z = (s.peak L t - (c + z * d)) / d by field_simp; ring,
        nozzle_scale _ _ hd, Seat.kernel_eq, add_sub_cancel_left, mul_div_cancel_right₀ _ hd]
      simp only [smul_smul]
      congr 1
      rw [← sq_abs d]
      field_simp

end Mesh

namespace Resolves
variable {D : Set 𝓡} {s : Seat} {m : Mesh} {c : Beats} {licenses : 𝓡 → Set 𝓡} {P : ℝ}
  (h : Resolves D s m c licenses P)
include h

lemma ready {i} (hi : i ∈ c.keys) : m.Ready (P⁻¹ ^ 8) (licenses i) := by
  have one := h.one_lt
  have fine := h.fine
  have hh := h.reach i hi
  refine ⟨h.step_pos, by trop, ?_⟩
  generalize m.bend = bend at *
  cases bend with
  | none => exact hh
  | some ε =>
    refine ⟨P⁻¹, by trop, fun p hp => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hh p hp
    exact ⟨by trop, h3⟩

end Resolves

end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
