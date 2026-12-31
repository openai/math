module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Filter
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RILedger


open OAI.Analysis.AsymptoticField
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse.VerticalFilter

open MovingDomain Analysis.AsymptoticField Set
open scoped FastCol

set_option autoImplicit false

variable [Scale]

section
/-! ## Weights -/

def cutoff (t : 𝓡) := 1 - cstep t

structure Weight (k : 𝓡 → 𝓡) : Prop where
  reg : Regular k
  jet : ∀ x, JetBound (Metric.closedBall 0 1) k x 1

lemma bump : Weight stepDot := ⟨regular_stepDot, jetNorm_stepDot⟩

lemma cut : Weight cutoff :=
  ⟨(RegularOn.const 1).sub regular_cstep, fun x =>
    (((JetBound.const (1 : 𝓡)).sub (cjet_cstep x)).mono (by simp)).mono_set
      (fun _ hv => mem_closedBall_zero_iff.mp hv)⟩

/-! ## Average -/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [ModelVectorSpace X X₀]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [ModelVectorSpace E E₀]

def average (k : 𝓡 → 𝓡) (v : X) (f : X → E) (x : X) : E :=
  intervalIntegral 0 1 fun t => k t • f (x + t • v)

/-- Setup on a line-stable workspace. -/
structure Smoothable (S : Set X) (v : X) (f : X → E) : Prop where
  op : IsOpen S
  shift : ∀ ⦃x⦄, x ∈ S → ∀ t : 𝓡, x + t • v ∈ S
  reg : RegularOn f S

variable {S : Set X} {k : 𝓡 → 𝓡} {f : X → E} {v x : X}

lemma average_zero (h : ∀ t : 𝓡, ‖t‖ ≤ 1 → f (x + t • v) = 0) :
    average k v f x = 0 := by
  apply intervalIntegral_eq_zero_of_uIcc
  intro t ht
  rw [h t ((dc_norm_step ht).trans_eq norm_one), smul_zero]

namespace Smoothable

private lemma family (h : Smoothable S v f) (hk : Regular k) (T : Set 𝓡) :
    RegularOn (fun p => k p.2 • f (p.1 + p.2 • v)) (S ×ˢ T) :=
  (hk.comp RegularOn.id.snd (mapsTo_univ ..)).smul
    (h.reg.comp (by fun_prop) (fun _ hp => h.shift hp.1 _))

section
variable [FiniteDimensional 𝓡 X]

lemma regular_average (h : Smoothable S v f) (hk : Regular k) :
    RegularOn (average k v f) S :=
  RegularOn.intervalIntegral_const_open (h.family hk _) h.op

lemma dirDerivWithin_average (h : Smoothable S v f) (hk : Regular k) (hx : x ∈ S) (d) :
    dirDerivWithin univ d (average k v f) x = average k v (dirDerivWithin univ d f) x := by
  refine (RegularOn.cds_intervalIntegral_const_open (h.family hk _) h.op hx [d]).trans ?_
  apply intervalIntegral_congr
  intro t _
  simp only [cds_singleton, dirDerivWithin_smul_post, dirDerivWithin_comp_add_right]

end

omit [ModelVectorSpace E E₀] in
private lemma ni_line (h : Smoothable S v f) (hx : x ∈ S) :
    NearlyInternal (fun t : 𝓡 => f (x + t • v)) :=
  h.reg.ni.comp (by fun_prop) (fun _ _ => h.shift hx _)

omit [ModelVectorSpace X X₀] [ModelVectorSpace E E₀] in
lemma diff (h : Smoothable S v f) (d) : Smoothable S v (dirDerivWithin univ d f) :=
  ⟨h.op, h.shift, h.reg.cds_univ h.op [d]⟩

lemma residual (h : Smoothable S v f) (hx : x ∈ S) :
    average stepDot v f x - f x = average cutoff v (dirDerivWithin univ v f) x := by
  rw [average, average, intervalIntegral_parts
    (cut.reg.ni.mono (subset_univ _)) (g' := fun x => -stepDot x)
    (regular_stepDot.ni.neg.mono (subset_univ _)) ((h.ni_line hx).mono (subset_univ _))
    (((h.diff v).ni_line hx).mono (subset_univ _))]
  · simp_rw [neg_smul, intervalIntegral_neg
      ((regular_stepDot.ni.smul (h.ni_line hx)).mono (subset_univ _))]
    simp [cutoff, sub_eq_add_neg, add_comm]
  · intro t _
    exact ((hasDerivAt_cstep t).const_sub 1).hasDerivWithinAt
  · intro t _
    exact (hasDerivAt_dirDerivWithin_comp (h.reg.regAt (h.op.mem_nhds (h.shift hx t))).diff
      (dc_affine ..)).hasDerivWithinAt

-- Transfer a tiny shift from the field to the weight.
private lemma average_offset (h : Smoothable S v f) (hx : x ∈ S) {d : 𝓡} (hd : ‖d‖ < 1) :
    average stepDot v f (x + d • v) =
      intervalIntegral (-1) 2 (fun t => stepDot (-d + t) • f (x + t • v)) := by
  have n := regular_stepDot.ni.smul (h.ni_line (h.shift hx d))
  have e : -d ∈ Icc (-1) 1 :=
    abs_le.mp (col_abs_lt zero_le_one (by simpa)).le
  rw [average, ← intervalIntegral_on_support (c := -d + -1) (d := -d + 2)
    (by linarith only [e.2]) (by linarith only [e.1]) n, ← intervalIntegral_comp_add_left (n.mono (subset_univ _))]
  · simp [add_assoc, ← add_smul]
  · intro t ht
    rw [stepDot_silent (fun h => ht ⟨h.1.le, h.2.le⟩), zero_smul]

variable [FiniteDimensional 𝓡 E] {A : ℝ} {p : 𝓡 → X}

private lemma fare_offset (h : Smoothable S v f) (hk : Weight k) {a b d : 𝓡} (hab : ‖b - a‖ = 1)
    (hd : ‖d‖ < 1) (hn : NearlyInternalOn p MovingDomain.slit) (hm : MapsTo p MovingDomain.slit S)
    (hf : ∀ t : 𝓡, Fare (fun s => f (p s + t • v)) A) :
    Fare (fun s => intervalIntegral a b (fun t => k (-(s * d) + t) • f (p s + t • v))) A := by
  rw [show A = ‖b - a‖ * A by rw [hab, one_mul]]
  apply LineExtensionBound.ci
  · apply NearlyInternalOn.smul
    · exact hk.reg.ni.comp (by fun_prop) (fun _ _ => mem_univ _)
    · have pi : NearlyInternalOn (fun z => p z.1) (MovingDomain.solo.dom ×ˢ uIcc a b) :=
        hn.comp NearlyInternalOn.id.fst fun _ hz => hz.1
      exact h.reg.ni.comp (pi.add (by fun_prop)) (fun _ hz => h.shift (hm hz.1) _)
  intro t _
  obtain ⟨c, hc, hv⟩ := MovingDomain.exists_dilator hd
  have hkt : Fare (fun s => k (-(s * d) + t)) 1 := by
    simpa only [smul_eq_mul, mul_neg, add_comm t] using
      MovingDomain.fare_of_cjet (x := t) (v := -d) hk.reg isOpen_univ (fun _ _ => trivial)
        (fun _ _ => hk.jet _) hc (by simpa [norm_smul] using hv.le)
  simpa only [one_mul] using hkt.smul (hf t)

lemma fare_basic (h : Smoothable S v f) (hk : Weight k)
    (hn : NearlyInternalOn p MovingDomain.slit) (hm : MapsTo p MovingDomain.slit S)
    (hf : ∀ t : 𝓡, Fare (fun s => f (p s + t • v)) A) :
    Fare (fun s => average k v f (p s)) A := by
  simpa [average] using h.fare_offset hk (a := 0) (b := 1) (by simp) (d := 0) (by simp) hn hm hf

private lemma fare_smoothed (h : Smoothable S v f) {d : 𝓡} (hd : ‖d‖ < 1)
    (hn : NearlyInternalOn p MovingDomain.slit) (hm : MapsTo p MovingDomain.slit S)
    (hf : ∀ t : 𝓡, Fare (fun s => f (p s + t • v)) A) :
    Fare (fun s => average stepDot v f (p s + (s * d) • v)) A := by
  refine (h.fare_offset bump (a := -1) (b := 2) (by norm_num) hd hn hm hf).congr (fun s hs => ?_)
  have ht : ‖s * d‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (MovingDomain.norm_le_of_slit hs)).trans_lt hd
  exact h.average_offset (hm hs) ht

end Smoothable

variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  [ModelVectorSpace F F₀]

include F₀ in
lemma Smoothable.map_zero [FiniteDimensional 𝓡 E] (h : Smoothable S v f) (hk : Regular k) (hx : x ∈ S)
    (L : E →ₗ[𝓡] F) (hz : ∀ y ∈ S, L (f y) = 0) :
    L (average k v f x) = 0 := by
  rw [average, ← intervalIntegral_lm ((hk.ni.smul (h.ni_line hx)).mono (subset_univ _))]
  exact intervalIntegral_eq_zero_of_uIcc fun t _ => by rw [map_smul, hz _ (h.shift hx t), smul_zero]

end

/-! ## Spatial rates -/

section
variable {H R Z C : ℝ} {v : AsymptoticVector3}

/-- Horizontal shifts at price scale H. -/
def Flat (H : ℝ) (v : AsymptoticVector3) : Prop := ‖v‖ < H⁻¹ ∧ v 2 = 0

def width (R : ℝ) : 𝓡 := (Geo.rod R)⁻¹

lemma norm_width (hR : 0 < R) : ‖width R‖ = R⁻¹ := by
  rw [width, norm_inv, Geo.norm_rod hR]

def up (R : ℝ) : AsymptoticVector3 := width R • asymptoticUnitVec 2

lemma unshift {K Δ : Set AsymptoticVector3} (hR : 0 < R)
    (hd : ∀ x ∈ K, ∀ u : 𝓡, ‖u‖ ≤ R⁻¹ → x + u • asymptoticUnitVec 2 ∈ Δ)
    {t : 𝓡} (ht : ‖t‖ ≤ 1) {x : AsymptoticVector3} (hx : x + t • up R ∈ K) : x ∈ Δ := by
  have h := hd _ hx (-(t * width R)) (by
    rw [norm_neg, norm_mul, norm_width hR]
    exact mul_le_of_le_one_left (by positivity) ht)
  rwa [neg_smul, mul_smul, ← up, add_neg_cancel_right] at h

private lemma cap_split (hH : 0 < H) (hR : H ≤ R) (hv : ‖cap H R v‖ < 1) :
    ∃ u, Flat H u ∧ ∃ a : 𝓡, ‖a‖ < 1 ∧ v = u + a • up R := by
  obtain ⟨hv, hz⟩ := (cap_lt hH hR).mp hv
  have hw := norm_width (hH.trans_le hR)
  have hp : 0 < ‖width R‖ := hw.symm ▸ inv_pos.mpr (hH.trans_le hR)
  refine ⟨v - v 2 • asymptoticUnitVec 2,
    ⟨um_sub_lt hv ?_, by simp [asymptoticUnitVec]⟩, v 2 / width R, ?_, ?_⟩
  · simpa only [norm_smul, norm_asymptoticUnitVec, mul_one] using (norm_le_pi_norm v 2).trans_lt hv
  · rwa [norm_div, div_lt_one hp, hw]
  · rw [up, ← mul_smul, div_mul_cancel₀ _ (norm_pos_iff.mp hp), sub_add_cancel]

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {f : AsymptoticVector3 → E}

def Horizontal (H : ℝ) (g : AsymptoticVector3 → E) (C : ℝ) : Prop :=
  ∀ x v, Flat H v → Fare (fun s => g (x + s • v)) C

private lemma horizontal (hH : 0 < H) (hZ : H ≤ Z)
    (hf : MovingDomain.LineExtensionBound (space H Z) f C) :
    Horizontal H f C := by
  rintro x v ⟨hv, hz⟩
  apply hf.fare ((space_ok ..).ray (mem_univ _) ((cap_lt hH hZ).mpr ⟨hv, ?_⟩))
  rw [hz, norm_zero]
  exact inv_pos.mpr (hH.trans_le hZ)

private lemma smoothable (hf : Regular f) : Smoothable univ v f :=
  ⟨isOpen_univ, fun _ _ _ => mem_univ _, hf⟩

variable [ModelVectorSpace E E₀]
section
variable [FiniteDimensional 𝓡 E]

/-- The vertical step has size 1/R; horizontal slit control becomes
a full spatial price at vertical rate R. -/
lemma lineExtensionBound_smoothed (hH : 0 < H) (hR : H ≤ R) (hc : 0 ≤ C) (hr : Regular f)
    (hf : Horizontal H f C) :
    MovingDomain.LineExtensionBound (space H R) (average stepDot (up R) f) C := by
  have h := smoothable (v := up R) hr
  refine LineExtensionBound.mk' hc (h.regular_average bump.reg).ni (fun x v ray => ?_)
  obtain ⟨u, hu, a, ha, rfl⟩ := cap_split hH hR (ray.mem_dir (space_ok ..))
  simp_rw [smul_add, ← mul_smul, ← add_assoc]
  apply h.fare_smoothed ha (by fun_prop) (mapsTo_univ ..)
  intro t
  simp_rw [add_right_comm _ (_ • u)]
  exact hf _ u hu

private lemma lineExtensionBound_cut (hf : MovingDomain.LineExtensionBound (space H Z) f C) :
    MovingDomain.LineExtensionBound (space H Z) (average cutoff v f) C := by
  have h := smoothable (v := v) (space_regular hf)
  refine LineExtensionBound.mk' hf.nonneg
    (h.regular_average cut.reg).ni (fun x w ray => ?_)
  apply h.fare_basic cut (by fun_prop) (mapsTo_univ ..)
  intro t
  simp_rw [add_right_comm _ (_ • w)]
  exact hf.fare ((space_ok ..).ray (mem_univ _) (ray.mem_dir (space_ok ..)))

end

private lemma support_average {k : 𝓡 → 𝓡} {Δ : Set AsymptoticVector3} (hR : 0 < R)
    (hd : ∀ x ∈ Function.support f, ∀ u : 𝓡, ‖u‖ ≤ R⁻¹ → x + u • asymptoticUnitVec 2 ∈ Δ) :
    Function.support (average k (up R) f) ⊆ Δ := by
  rw [Function.support_subset_iff']
  exact fun _ hx => average_zero fun _ ht => not_not.mp fun hn => hx (unshift hR hd ht hn)

end

/-! ## Launch filter -/

open Function (support)

variable {H Z R C : ℝ} {Δ K : Set AsymptoticVector3} {g : AsymptoticVector3 → 𝓡}

private lemma curl_average {k : 𝓡 → 𝓡} (hr : Regular k) (hR : 0 < R) (hg : Regular g)
    (hc : support (ccurl univ (vertical g)) ⊆ K)
    (hk : ∀ x ∈ K, ∀ u : 𝓡, ‖u‖ ≤ R⁻¹ → x + u • asymptoticUnitVec 2 ∈ K) :
    support (ccurl univ (vertical (average k (up R) g))) ⊆ K := by
  have h := smoothable (v := up R) hg
  rw [support_ccurl_vertical (h.regular_average hr)]
  intro i hi
  have he : dirDerivWithin univ (asymptoticUnitVec i) (average k (up R) g) =
      average k (up R) (dirDerivWithin univ (asymptoticUnitVec i) g) :=
    funext fun x => h.dirDerivWithin_average hr (mem_univ x) _
  rw [he]
  exact support_average hR (fun x hx =>
    hk x (((support_ccurl_vertical hg).mp hc) i hi hx))

/-- Vertical filter for launch. -/
theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.filter_launch
    (hH : 0 < H) (hZ : H ≤ Z) (hrate : H ≤ R)
    (hg : MovingDomain.LineExtensionBound (space H Z) g C)
    (hc : support (ccurl univ (vertical g)) ⊆ K)
    (hd : ∀ x ∈ support g, ∀ u : 𝓡, ‖u‖ ≤ R⁻¹ → x + u • asymptoticUnitVec 2 ∈ Δ)
    (hk : ∀ x ∈ K, ∀ u : 𝓡, ‖u‖ ≤ R⁻¹ → x + u • asymptoticUnitVec 2 ∈ K) :
    ∃ p q, LaunchFiltered H Z R C Δ K g p q := by
  have hR := hH.trans_le hrate
  let b := average cutoff (up R) g
  have hr := space_regular hg
  have hb : MovingDomain.LineExtensionBound (space H Z) b C := lineExtensionBound_cut hg
  have hq : MovingDomain.LineExtensionBound (space H Z) (fun x => width R • b x) (C / R) :=
    ((LineExtensionBound.const _ _).smul hb).mono (by rw [norm_width hR, div_eq_inv_mul])
  have br := space_regular hb
  refine ⟨average stepDot (up R) g, _,
    lineExtensionBound_smoothed hH hrate hg.nonneg hr (horizontal hH hZ hg),
    hq, support_average hR hd, ?_, curl_average bump.reg hR hr hc hk, ?_, ?_⟩
  · have bs : support b ⊆ Δ := support_average hR hd
    exact fun _ hx => bs (fun hz => hx (by simp [hz]))
  · have bc := curl_average cut.reg hR hr hc hk
    rw [support_ccurl_vertical (space_regular hq)]
    intro i hi x hx
    exact (support_ccurl_vertical br).mp bc i hi
      (fun hz => hx (by rw [dirDerivWithin_smul_post, hz, smul_zero]))
  · funext x
    have h := smoothable (v := up R) hr
    have he : dirDerivWithin univ (up R) b x = _ :=
      h.dirDerivWithin_average cut.reg (mem_univ x) (up R)
    rw [h.residual (mem_univ x), ← he, dirDerivWithin_smul_post, up, dirDerivWithin_smul_dir]

end PressureFeedback.StressInverse.VerticalFilter

end

end OAI.MathematicalPhysics.NavierStokes
