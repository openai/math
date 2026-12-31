module

public import OAI.Analysis.Langlands.Age.Motion
public import OAI.Analysis.Langlands.Age.VarLE.Variation

/-!
# Pitch windows and scalar ages
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Multiplicative
open scoped Topology

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Pitch rate of a path. -/
def speed (P : Path G) : ℝ := (P (ofAdd 1)).1.toAdd

section speed
omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem pitch_path (P : Path G) (t : ℝ) :
    (P (ofAdd t)).1.toAdd = speed P * t := by
  let f : ℝ →+ ℝ := {
    toFun := fun t => (P (ofAdd t)).1.toAdd
    map_zero' := by simp
    map_add' := by simp
  }
  have hf : Continuous f := show Continuous (fun t => (P (ofAdd t)).1.toAdd) by fun_prop
  simpa [speed, mul_comm] using! map_real_smul f hf t (1 : ℝ)

theorem pitch_shift (P : Path G) (t : ℝ) (a) (s) (z) :
    (shift P t a s z).1.toAdd = z.1.toAdd + speed P * t := by
  cases s <;> simp [shift, pitch_path]; abel

end speed

variable {p : ℝ → ℝ} {A B C D : ℝ}

theorem ae_cont_pitch (hp : VarLE p A) :
    ∀ᵐ z ∂kappa G, ContinuousAt (fun z => p z.1.toAdd) z :=
  (pitch_preserving.quasiMeasurePreserving.ae hp.ae_cont).mono fun _ h =>
    h.comp (f := fun z : TimeGroup G => z.1.toAdd) continuous_fst.toAdd.continuousAt

theorem pitch_modulus (hp : VarLE p A) (P : Path G) :
    Modulus (fun z => p z.1.toAdd) P (A * |speed P|) := by
  intro t a s _
  simp_rw [pitch_shift, Real.norm_eq_abs]
  obtain ⟨hi, h⟩ := hp.delta (speed P * t)
  rw [int_mp pitch_preserving hi.aestronglyMeasurable, mul_assoc, ← abs_mul]
  exact h

theorem pitch_regular (hp : VarLE p A)
    (hb : ∃ C, 0 ≤ C ∧ ∀ x, |p x| ≤ C * Real.exp (-|x|)) :
    Regular (fun z : TimeGroup G => p z.1.toAdd) where
  measurable := hp.measurable.comp continuous_fst.toAdd.measurable
  ae_cont := ae_cont_pitch hp
  bound := by
    obtain ⟨C, h, h'⟩ := hb
    exact ⟨C, h, fun _ => h' _⟩
  modulus P := ⟨_, mul_nonneg hp.nonneg (abs_nonneg _), pitch_modulus hp P⟩

theorem Modulus.pitch_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : TimeGroup G → E} {P : Path G}
    (hf : Modulus F P B) (hi : Integrable F (kappa G))
    (hb : ∀ z, ‖F z‖ ≤ D)
    (hp : VarLE p A) (hc : ∀ x, |p x| ≤ C) :
    Modulus (fun z => p z.1.toAdd • F z) P (C * B + D * (A * |speed P|)) := by
  intro t a s ht
  have hC : 0 ≤ C := (abs_nonneg _).trans (hc 0)
  have hD : 0 ≤ D := (norm_nonneg _).trans (hb 1)
  rw [add_mul, mul_assoc C, mul_assoc D]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (hf t a s ht) hC)
    (mul_le_mul_of_nonneg_left (pitch_modulus hp P t a s ht) hD))
  rw [← integral_const_mul, ← integral_const_mul]
  have hpi : Integrable (fun z =>
      ‖p (shift P t a s z).1.toAdd - p z.1.toAdd‖) (kappa G) := by
    simp_rw [pitch_shift, Real.norm_eq_abs]
    exact pitch_preserving.integrable_comp_of_integrable (hp.delta _).1
  have i₁ := (int_delta hi P t a s).const_mul C
  have i₂ := hpi.const_mul D
  rw [← integral_add i₁ i₂]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (i₁.add i₂) (ae_of_all _ fun z => ?_)
  dsimp
  set y := shift P t a s z
  rw [← sub_add_sub_cancel (p y.1.toAdd • F y) (p y.1.toAdd • F z),
    ← smul_sub, ← sub_smul]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul, mul_comm D]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (by rw [Real.norm_eq_abs]; apply hc) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))

variable {F : TimeGroup G → ℝ}

theorem Regular.bounded (hf : Regular F) : ∃ D, 0 ≤ D ∧ ∀ z, |F z| ≤ D := by
  obtain ⟨D, hD, h⟩ := hf.bound
  exact ⟨D, hD, fun z => (h z).trans (mul_le_of_le_one_right hD
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))⟩

theorem Regular.pitch_mul (hf : Regular F) (hp : VarLE p A) :
    Regular (fun z => p z.1.toAdd * F z) where
  measurable := (hp.measurable.comp continuous_fst.toAdd.measurable).mul hf.measurable
  ae_cont := ((ae_cont_pitch hp).and hf.ae_cont).mono fun _ h => h.1.mul h.2
  bound := by
    obtain ⟨D, hD, hb⟩ := hf.bound
    obtain ⟨C, hC, hc⟩ := hp.bounded
    exact ⟨_, mul_nonneg hC hD, fun z => by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hc _) (hb _) (abs_nonneg _) hC⟩
  modulus P := by
    obtain ⟨D, hD, hb⟩ := hf.bounded
    obtain ⟨C, hC, hc⟩ := hp.bounded
    obtain ⟨B, hB, hm⟩ := hf.modulus P
    have := hp.nonneg
    simp_rw [← Real.norm_eq_abs] at hb
    exact ⟨_, by positivity, hm.pitch_mul hf.integrable hb hp hc⟩

def pitchMul (f : Age G) (p : ℝ → ℝ) (hp : VarLE p A) : Age G :=
  ofSig _ (f.regular.pitch_mul hp)

variable (f g : Age G)

@[simp] theorem sig_pitchMul (hp : VarLE p A) (z) :
    (f.pitchMul p hp).sig z = p z.1.toAdd * f.sig z := by simp [pitchMul]

@[simp] theorem pitchMul_apply (hp : VarLE p A) (z) :
    f.pitchMul p hp z = p z.1.toAdd * f z := by
  rw [apply_eq, sig_pitchMul, f.apply_eq, mul_left_comm]

section cut
open scoped Classical

/-- Restrict to a pitch interval (zero if not an interval). -/
def cut (f : Age G) (I : Set ℝ) : Age G :=
  if h : I.OrdConnected then f.pitchMul _ (VarLE.indicator_one h) else 0

variable {I : Set ℝ}

theorem cut_apply (h : I.OrdConnected) (z) :
    f.cut I z = if z.1.toAdd ∈ I then f z else 0 := by
  by_cases hz : z.1.toAdd ∈ I <;> simp [cut, h, hz]

theorem sig_cut (h : I.OrdConnected) (z) :
    (f.cut I).sig z = if z.1.toAdd ∈ I then f.sig z else 0 := by
  rw [sig_apply, cut_apply _ h]
  split
  · rfl
  · simp

theorem cut_inPitch (I : Set ℝ) : (f.cut I).InPitch I := by
  intro z hz
  by_cases h : I.OrdConnected
  · rw [cut_apply _ h, ite_eq_right hz]
  · simp [cut, h]

theorem abs_cut_le (I : Set ℝ) : |f.cut I| ≤ |f| := by
  rw [le_iff]
  intro z
  by_cases h : I.OrdConnected
  · rw [abs_apply, abs_apply, cut_apply _ h]
    split <;> simp
  · simp [cut, h]

variable (I : Set ℝ)

private theorem cut_formula (z) :
    f.cut I z = if I.OrdConnected ∧ z.1.toAdd ∈ I then f z else 0 := by
  by_cases h : I.OrdConnected
  · simp [cut_apply _ h, h]
  · simp [cut, h]

theorem cut_mono : Monotone (fun f : Age G => f.cut I) := by
  intro f g h
  apply le_iff.mpr
  intro z
  rw [cut_formula, cut_formula]
  split
  · exact le_iff.mp h z
  · exact le_rfl

@[simp] theorem cut_zero : (0 : Age G).cut I = 0 := by ext; simp [cut_formula]

@[simp] theorem cut_add : (f + g).cut I = f.cut I + g.cut I := by
  ext; simp only [cut_formula, add_apply]; split <;> simp

@[simp] theorem cut_sub : (f - g).cut I = f.cut I - g.cut I := by
  ext; simp only [cut_formula, sub_apply]; split <;> simp

@[simp] theorem cut_smul (c : ℝ) : (c • f).cut I = c • f.cut I := by
  ext; simp only [cut_formula, smul_apply]; split <;> simp

@[simp] theorem cut_abs : (|f|).cut I = |f.cut I| := by
  ext; simp only [cut_formula, abs_apply]; split <;> simp

theorem cut_nonneg {f : Age G} (hf : 0 ≤ f) : 0 ≤ f.cut I := by
  simpa using cut_mono I hf

theorem cut_le {f : Age G} (hf : 0 ≤ f) : f.cut I ≤ f :=
  (le_abs_self _).trans (by simpa [abs_of_nonneg hf] using f.abs_cut_le I)

theorem modulus_cut {P : Path G}
    (hf : Modulus f.sig P B) (hb : ∀ z, |f.sig z| ≤ D) :
    Modulus (f.cut I).sig P (B + D * (2 * |speed P|)) := by
  by_cases h : I.OrdConnected
  · simp only [cut, h, ↓reduceDIte, pitchMul, sig_ofSig]
    rw [← one_mul B]
    apply hf.pitch_mul f.regular.integrable _ (VarLE.indicator_one h)
    · intro x
      by_cases hx : x ∈ I <;> simp [hx]
    · intro z; simpa using hb z
  · have hD : 0 ≤ D := (abs_nonneg _).trans (hb 1)
    have hB := (integral_nonneg fun _ => norm_nonneg _).trans (hf 1 1 false (by norm_num))
    rw [abs_one, mul_one] at hB
    simp only [cut, h, ↓reduceDIte, sig_zero]
    exact Modulus.zero.mono (by positivity)

end cut

/-- Compact truncation at radius R. -/
def trunc (f : Age G) (R : ℝ) : Age G := f.cut (Icc (-R) R)

open scoped Classical in
theorem trunc_apply (R) (z) :
    f.trunc R z = if z.1.toAdd ∈ Icc (-R) R then f z else 0 := by
  rw [trunc, cut_apply _ ordConnected_Icc]; split_ifs <;> rfl

theorem compact_trunc (R) : (f.trunc R).Compact :=
  ⟨R, cut_inPitch f _⟩

theorem exp_abs_var {c : ℝ} (hc : 0 ≤ c) :
    VarLE (fun x => Real.exp (-c * |x|)) 2 := by
  let p (x : ℝ) := Real.exp (c * min x 0)
  have hp : Monotone p := by intro x y h; unfold p; gcongr
  have hb (x) : p x ∈ Icc 0 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hc (min_le_right ..))⟩
  have h := ((VarLE.of_monotone hp hb).add
    (VarLE.of_antitone (f := fun x => p (-x))
      (fun _ _ h => hp (neg_le_neg h)) (fun _ => hb _))).sub (VarLE.const 1)
  convert! h using 1
  · ext x
    dsimp [p]
    rcases le_total x 0 with hx|hx
    · simp [abs_of_nonpos hx, min_eq_left hx, min_eq_right (neg_nonneg.mpr hx)]
    · simp [abs_of_nonneg hx, min_eq_right hx, min_eq_left (neg_nonpos.mpr hx)]
  · norm_num

/-- Positive envelope: an order unit. -/
def barrier (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : Age G :=
  ofSig (fun z => Real.exp (-|z.1.toAdd|)) (pitch_regular
    (p := fun x => Real.exp (-|x|)) (A := 2) (by simpa using exp_abs_var zero_le_one)
    ⟨1, zero_le_one, fun x => by rw [abs_of_pos (Real.exp_pos _), one_mul]⟩)

@[simp] theorem sig_barrier (z) : (barrier G).sig z = Real.exp (-|z.1.toAdd|) := by
  rw [barrier, sig_ofSig]

theorem barrier_nonneg : 0 ≤ barrier G :=
  sig_nonneg.mp (fun z => by rw [sig_barrier]; exact (Real.exp_pos _).le)

theorem abs_le_barrier : ∃ C : ℝ, 0 ≤ C ∧ |f| ≤ C • barrier G := by
  obtain ⟨C, hC, h⟩ := f.regular.bound
  refine ⟨C, hC, sig_le_sig.mp (fun z => ?_)⟩
  simpa using h z

/-- Compactly supported scalar signal. -/
def ofPitch (p : ℝ → ℝ) (hp : VarLE p A)
    (hc : ∃ R, ∀ x, R < |x| → p x = 0) : Age G :=
  ofSig (fun z => p z.1.toAdd) (pitch_regular hp (by
    obtain ⟨R, hR⟩ := hc
    obtain ⟨C, hC, h⟩ := hp.bounded
    refine ⟨C * Real.exp R, by positivity, fun x => ?_⟩
    rcases lt_or_ge R |x| with hx|hx
    · rw [hR _ hx, abs_zero]; positivity
    · rw [mul_assoc, ← Real.exp_add]
      exact (h x).trans (le_mul_of_one_le_right hC
        (Real.one_le_exp_iff.mpr (by linarith)))))

@[simp] theorem sig_ofPitch (p : ℝ → ℝ) (hp : VarLE p A) (hc) (z : TimeGroup G) :
    (ofPitch p hp hc).sig z = p z.1.toAdd := by simp [ofPitch]

section Box

/-- Exponential truncated above. -/
theorem exp_cap_var (c T : ℝ) :
    VarLE (fun x => Real.exp (min (c * x) T)) (Real.exp T) := by
  have hb (x : ℝ) : Real.exp (min (c * x) T) ∈ Icc 0 (Real.exp T) :=
    ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (min_le_right ..)⟩
  rcases le_total 0 c with hc|hc
  · exact VarLE.of_monotone (fun x y h => Real.exp_le_exp.mpr (by gcongr)) hb
  · exact VarLE.of_antitone (fun x y h => Real.exp_le_exp.mpr
      (min_le_min (mul_le_mul_of_nonpos_left h hc) le_rfl)) hb

/-- A scalar box signal of exponent c on (a,b]. -/
def box (c a b : ℝ) : Age G :=
  let T := max (c * a) (c * b)
  ofPitch ((Ioc a b).indicator (fun _ => 1) * (fun x => Real.exp (min (c * x) T)))
    ((VarLE.indicator_one ordConnected_Ioc).mul (exp_cap_var c T)
      (a := 1) (b := Real.exp T)
      (fun x => by by_cases hx : x ∈ Ioc a b <;> simp [hx])
      (fun x => by rw [abs_of_pos (Real.exp_pos _)]
                   exact Real.exp_le_exp.mpr (min_le_right ..)))
    ⟨max (-a) b, fun x hx => by
      have : x ∉ Ioc a b := fun h =>
        (not_le.mpr hx) (abs_le.mpr ⟨(neg_le.mpr (le_max_left ..)).trans h.1.le,
          h.2.trans (le_max_right ..)⟩)
      simp [this]⟩

theorem sig_box (c a b : ℝ) (z : TimeGroup G) :
    (box c a b).sig z =
      if z.1.toAdd ∈ Ioc a b then Real.exp (c * z.1.toAdd) else 0 := by
  simp only [box, sig_ofPitch, Pi.mul_apply]
  split
  · next hz =>
      rw [indicator_of_mem hz, one_mul, min_eq_left]
      rcases le_total 0 c with hc|hc
      · exact (mul_le_mul_of_nonneg_left hz.2 hc).trans (le_max_right ..)
      · exact (mul_le_mul_of_nonpos_left hz.1.le hc).trans (le_max_left ..)
  · next hz => simp [hz]

theorem box_apply (c a b : ℝ) (z : TimeGroup G) :
    box c a b z = if z.1.toAdd ∈ Ioc a b then Real.exp ((c - 1/2) * z.1.toAdd) else 0 := by
  rw [apply_eq, rt, sig_box]
  split
  · rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  · rw [mul_zero]

theorem box_nonneg (c a b : ℝ) : 0 ≤ box (G := G) c a b :=
  le_iff.mpr fun z => by rw [zero_apply, box_apply]; split <;> positivity

theorem box_inPitch (c a b : ℝ) : (box (G := G) c a b).InPitch (Ioc a b) :=
  fun z hz => by rw [box_apply, ite_eq_right hz]

end Box

end OAI.Analysis.Langlands.Age
