module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Rule
public import OAI.Analysis.AsymptoticField.Offset
public import OAI.Analysis.AsymptoticField.Homotopy
public import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.ElemJet
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.VectorOps


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

open Set Metric Function

namespace HarmonicTransfer.TwoRegionControl.Workshop

open Analysis.AsymptoticField Filter
open scoped FastCol Topology

variable [Scale]

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
variable [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

lemma ball_map [ModelVectorSpace Y Y₀] {r} {P : Set X} {x : X} {f : X → Y} (h : CJetOffset P f x r) :
    PositiveOrderJetBound P f x (closedBall 0 r) :=
  h.toMap.mono (fun _ => mem_closedBall_zero_iff.mpr)

end

/-! ## Logarithmic clocks -/

section

/-- Positive slide from a to b (for positive endpoints). -/
def slider (a b t : 𝓡) : 𝓡 :=
  cexp (clog a + cstep t * (clog b - clog a))

/-- Logarithmic speed. -/
def pace (a b t : 𝓡) : 𝓡 :=
  stepDot t * (clog b - clog a)

theorem regular_pace (a b) : Regular (pace a b) := regular_stepDot.mul (.const _)

private theorem small (a b : 𝓡) : 1 * ‖clog b - clog a‖ ≤ 1 := by
  rw [one_mul, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (norm_clog_le b) ?_)
  rw [norm_neg]
  exact norm_clog_le a

theorem jet_pace (a b t) : JetBound (closedBall 0 1) (pace a b) t 1 :=
  ((jetNorm_stepDot t).mul (JetBound.const _)).mono (small a b)

theorem pace_silent (a b) {t} (h : t ∉ Ioo (0 : 𝓡) 1) : pace a b t = 0 := by
  rw [pace, stepDot_silent h, zero_mul]

private theorem legit (a b t : 𝓡) : ExpOK (clog a + cstep t * (clog b - clog a)) := by
  rcases le_total (clog a) (clog b) with h | h
  · apply (expOK_clog b).mono
    rw [← le_sub_iff_add_le', mul_comm]
    exact mul_le_of_le_one_right (sub_nonneg.mpr h) (cstep_le_one t)
  · apply (expOK_clog a).mono
    exact add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (cstep_nonneg t) (sub_nonpos.mpr h))

theorem regular_slider (a b) : Regular (slider a b) :=
  RegularOn.cexp (.add (.const _) (.mul regular_cstep (.const _))) (fun t _ => legit a b t)

theorem jet_slider (a b t) : JetBound (closedBall 0 1) (slider a b) t ‖slider a b t‖ :=
  (((JetBound.const _).add ((cjet_cstep t).mul (.const _))).cexp (legit a b t)
    (max_le (norm_clog_le a) (small a b))).mono_set fun _ h => mem_closedBall_zero_iff.mp h

theorem hasDerivAt_slider (a b t) :
    HasDerivAt (slider a b) (pace a b t * slider a b t) t := by
  rw [mul_comm]
  exact (hasDerivAt_cexp (legit a b t)).comp t
    (((hasDerivAt_cstep t).mul_const (clog b - clog a)).const_add (clog a))

variable {a b t : 𝓡}

theorem slider_left (ha : 0 < a) (b) (h : t ≤ 0) : slider a b t = a := by
  rw [slider, cstep_zero_of_nonpos h, zero_mul, add_zero, cexp_clog ha]

theorem slider_right (a) (hb : 0 < b) (h : 1 ≤ t) : slider a b t = b := by
  rw [slider, cstep_one_of_one_le h, one_mul, add_sub_cancel, cexp_clog hb]

theorem slider_mono (ha : 0 < a) (h : a ≤ b) : Monotone (slider a b) :=
  fun _ _ h' => cexp_le_cexp (legit _ _ _) (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (monotone_cstep h') (sub_nonneg.mpr (clog_le_clog ha h))))

theorem slider_anti (hb : 0 < b) (h : b ≤ a) : Antitone (slider a b) :=
  fun _ _ h' => cexp_le_cexp (legit _ _ _) (add_le_add le_rfl (mul_le_mul_of_nonpos_right
    (monotone_cstep h') (sub_nonpos.mpr (clog_le_clog hb h))))

theorem slider_mem (ha : 0 < a) (hb : 0 < b) (t) : slider a b t ∈ uIcc a b := by
  have f := slider_left ha b (min_le_left 0 t)
  have g := slider_right a hb (le_max_left 1 t)
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]
    exact ⟨f.symm.trans_le (slider_mono ha h (min_le_right ..)),
      (slider_mono ha h (le_max_right ..)).trans_eq g⟩
  · rw [uIcc_of_ge h]
    exact ⟨g.symm.trans_le (slider_anti hb h (le_max_right ..)),
      (slider_anti hb h (min_le_right ..)).trans_eq f⟩

theorem slider_pos (ha : 0 < a) (hb : 0 < b) (t) : 0 < slider a b t :=
  lt_of_lt_of_le (lt_min ha hb) (slider_mem ha hb t).1

end

/-! ## Masking -/

/-- Smooth spatial cutoff with jets controlled at width r. -/
structure Mask (r : ℝ) where
  χ : AsymptoticVector3 → 𝓡
  reg : Regular χ
  jet (x) : JetBound (closedBall 0 r) χ x 1

namespace Mask
variable {r : ℝ}

/-- At such points localization agrees on a neighborhood. -/
def «on» (m : Mask r) (x : AsymptoticVector3) : Prop := ∀ᶠ y in 𝓝 x, m.χ y = 1

/-- At such points localization vanishes on a neighborhood. -/
def off (m : Mask r) (x : AsymptoticVector3) : Prop := ∀ᶠ y in 𝓝 x, m.χ y = 0

instance : Mul (Mask r) where
  mul a b := ⟨_, a.reg.mul b.reg, fun x => ((a.jet x).mul (b.jet x)).mono (one_mul _).le⟩

variable {a b : Mask r} {x : AsymptoticVector3}

theorem on.mul (ha : a.on x) (hb : b.on x) : (a * b).on x :=
  ha.mp (hb.mono fun y hy hy' => show a.χ y * b.χ y = 1 by rw [hy, hy', mul_one])

theorem off.mul_left (a : Mask r) (hb : b.off x) : (a * b).off x :=
  hb.mono fun y hy => show a.χ y * b.χ y = 0 by rw [hy, mul_zero]

theorem off.mul_right (b : Mask r) (ha : a.off x) : (a * b).off x :=
  ha.mono fun y hy => show a.χ y * b.χ y = 0 by rw [hy, zero_mul]

def complement (m : Mask r) : Mask r where
  χ x := 1 - m.χ x
  reg := .sub (.const _) m.reg
  jet x := ((JetBound.const _).sub (m.jet x)).mono (by simp)

theorem on.complement (ha : a.on x) : a.complement.off x :=
  ha.mono fun y hy => show 1 - a.χ y = 0 by rw [hy, sub_self]

theorem off.complement (ha : a.off x) : a.complement.on x :=
  ha.mono fun y hy => show 1 - a.χ y = 1 by rw [hy, sub_zero]

/-- Ball cutoff, exact on the strict ball. -/
theorem ball {R} (h : 0 < R) (hr : r ≤ R) :
    ∃ m : Mask r, (∀ x, ‖x‖ < R → m.on x) ∧ (∀ x, R < ‖x‖ → m.off x) := by
  obtain ⟨f, hf⟩ := exists_ballMask (0 : AsymptoticVector3) h
  exact ⟨⟨f, hf.reg, fun x => (hf.jetNorm x).mono_set fun _ hx =>
    (mem_closedBall_zero_iff.mp hx).trans hr⟩,
    fun _ hx => ((continuous_norm.continuousAt).eventually (gt_mem_nhds hx)).mono
      (fun _ hy => hf.one hy),
    fun _ hx => ((continuous_norm.continuousAt).eventually (lt_mem_nhds hx)).mono
      (fun _ hy => hf.vanishes hy)⟩

theorem strip (i : Fin 3) {R} (h : 0 < R) (hr : r ≤ R) :
    ∃ m : Mask r, (∀ x, ‖x i‖ < R → m.on x) ∧ (∀ x, ¬m.off x → ‖x i‖ ≤ R) := by
  let L : AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
    (ContinuousLinearMap.single 𝓡 _ i).comp (.proj i)
  have n x : ‖L x‖ = ‖x i‖ := Pi.norm_single _
  obtain ⟨m, hm, hn⟩ := ball h hr
  refine ⟨⟨_, m.reg.after (RegularOn.id.clm L), fun x => (m.jet _).comp_linear L ?_⟩, ?_, ?_⟩
  · intro v hv
    exact mem_closedBall_zero_iff.mpr ((n v).trans_le
      ((norm_le_pi_norm v i).trans (mem_closedBall_zero_iff.mp hv)))
  · intro x hx
    exact L.continuous.continuousAt.eventually (hm _ ((n x).trans_lt hx))
  · intro x hx
    exact le_of_not_gt fun k => hx (L.continuous.continuousAt.eventually
      (hn _ (k.trans_eq (n x).symm)))

/-- Upper half-space with a buffer. -/
theorem above (i : Fin 3) {a b : 𝓡} (h : a < b) (hr : r ≤ ‖b - a‖) :
    ∃ m : Mask r, (∀ x, b ≤ x i → m.on x) ∧ (∀ x, x i ≤ a → m.off x) := by
  let L : AsymptoticVector3 →L[𝓡] 𝓡 := .proj i
  have hp := (sub_pos.mpr h)
  have cont : Continuous (fun x : AsymptoticVector3 => (x i - a) / (b - a)) := by fun_prop
  refine ⟨⟨_, (cramp.reg a (b - a)).after (RegularOn.id.clm L),
    fun x => (cramp.jetNorm hr).comp_linear L (fun v hv =>
      (norm_le_pi_norm v i).trans (mem_closedBall_zero_iff.mp hv))⟩, ?_, ?_⟩
  · intro x hx
    exact cont.continuousAt.eventually
      (flat_cstep_right ((one_le_div hp).mpr (sub_le_sub_right hx _)))
  · intro x hx
    exact cont.continuousAt.eventually (flat_cstep_left
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hp.le))

theorem below (i : Fin 3) {a b : 𝓡} (h : a < b) (hr : r ≤ ‖b - a‖) :
    ∃ m : Mask r, (∀ x, x i ≤ a → m.on x) ∧ (∀ x, b ≤ x i → m.off x) := by
  obtain ⟨m, l, r⟩ := above i h hr
  exact ⟨m.complement, fun x hx => (r x hx).complement, fun x hx => (l x hx).complement⟩

/-! ## Solenoidal localization -/

open DeRham
open scoped Matrix

/-- Localization at the spatial cutoff. At each time take
the radial vector potential, multiply by the cutoff, and take curl.
For divergence-free input, that's the expression below. -/
def cover (m : Mask r) (w : Wind) : Wind := fun t x =>
  cgrad univ m.χ x ⨯₃ primitive (w t) x + m.χ x • w t x

variable {m : Mask r} {w : Wind} {t : 𝓡}

theorem on.cover (hx : m.on x) (w : Wind) (t : 𝓡) :
    m.cover w t x = w t x := by
  change m.χ =ᶠ[𝓝 x] fun _ => 1 at hx
  simp [Mask.cover, cgrad_congr hx, hx.eq_of_nhds]

theorem off.cover (hx : m.off x) (w : Wind) (t : 𝓡) :
    m.cover w t x = 0 := by
  change m.χ =ᶠ[𝓝 x] fun _ => 0 at hx
  simp [Mask.cover, cgrad_congr hx, hx.eq_of_nhds]

theorem cover_rest (m : Mask r) (h : ∀ x, w t x = 0) (x) :
    m.cover w t x = 0 := by
  simp [cover, h, primitive]

private theorem star : DeRham.Star univ := ⟨isOpen_univ, fun _ _ => trivial⟩

private theorem slice (hw : Regular (uncurry w)) (t) : Regular (w t) :=
  hw.after (.prod (.const t) .id)

theorem cover_add (m : Mask r) (hw : Regular (uncurry w)) {v} (hv : Regular (uncurry v)) :
    m.cover (w + v) = m.cover w + m.cover v := by
  funext t x
  simp only [Pi.add_apply, cover]
  rw [star.primitive_add (slice hw t) (slice hv t) (mem_univ x), map_add, smul_add,
    add_add_add_comm]

theorem cover_smul (m : Mask r) (hw : Regular (uncurry w)) (c : 𝓡) :
    m.cover (c • w) = c • m.cover w := by
  funext t x
  simp only [Pi.smul_apply, cover]
  rw [star.primitive_smul (slice hw t) (mem_univ x), map_smul, smul_comm _ c, smul_add]

theorem cover_div (m : Mask r) (hw : Regular (uncurry w))
    (hd : ∀ x, cdiv univ (w t) x = 0) (x) :
    cdiv univ (m.cover w t) x = 0 := by
  have p := star.reg_primitive (slice hw t)
  have e : m.cover w t = ccurl univ (fun y => m.χ y • primitive (w t) y) := by
    funext y
    rw [cover, (m.reg.regAt univ_mem).ccurl_smul (p.regAt univ_mem),
      star.curl_primitive (slice hw t) (fun y _ => hd y) (mem_univ y)]
  rw [e]
  exact ((m.reg.smul p).regAt univ_mem).cdiv_ccurl

private abbrev X := 𝓡 × AsymptoticVector3

private def radial (w : Wind) (p : X) (t : 𝓡) : AsymptoticVector3 :=
  w p.1 (t • p.2) ⨯₃ (t • p.2)

private theorem joint (hw : Regular (uncurry w)) :
    RegularOn (fun p => radial w p.1 p.2) (univ ×ˢ uIcc 0 1) :=
  (hw.after (.prod (.fst (.fst .id)) (.smul (.snd .id) (.snd (.fst .id))))).cross
    (.smul (.snd .id) (.snd (.fst .id)))

theorem cover_regular (m : Mask r) (hw : Regular (uncurry w)) :
    Regular (uncurry (m.cover w)) :=
  (((m.reg.cgrad uniqueDiffOn_univ).after (.snd .id)).cross
    ((joint hw).intervalIntegral_const_open isOpen_univ)).add ((m.reg.after (.snd .id)).smul hw)

variable {R s A : ℝ}

/-- Jet bound on radius-R ball. No time restriction. -/
theorem cover_jet (m : Mask r) (pos : 0 < s) (hR : r ≤ R) (hs : s ≤ r)
    (hw : Regular (uncurry w))
    (hj : ∀ p, ‖p.2‖ ≤ R → JetBound (closedBall 0 s) (uncurry w) p A)
    (p) (hx : ‖p.2‖ ≤ R) :
    JetBound (closedBall 0 s) (uncurry (m.cover w)) p (A * (R / r)) := by
  have hr := pos.trans_le hs
  have id := CJetOffset.id_closedBall p pos.le
  have u := hj p hx
  -- Cost A*R for the potential.
  have v : JetBound (closedBall 0 s) (fun q => primitive (w q.1) q.2) p (A * R) := by
    rw [show A * R = ‖(1 : 𝓡) - 0‖ * (A * R) by simp]
    apply JetBound.ci (joint hw) isOpen_univ (mem_univ p)
    intro t ht
    have n := col_unit_le' ht
    have b : ‖t • p.2‖ ≤ R := (norm_smul ..).trans_le
      ((mul_le_of_le_one_left (norm_nonneg _) n).trans hx)
    have j := (id.snd.const_smul t).mono (mul_le_of_le_one_left pos.le n)
    refine ((hj _ ?_).comp (ball_map (id.fst.prod_same j))).cross
      ((j.mono (hs.trans hR)).cjet b)
    exact b
  -- Cost 1/r for the gradient.
  have g : JetBound (closedBall 0 r) (cgrad univ m.χ) p.2 (1 / r) := by
    refine .pi (by positivity) fun i => ?_
    simpa only [norm_asymptoticUnitVec, one_mul] using! (m.jet p.2).dirDerivWithin_ball hr
      (asymptoticUnitVec i)
  have label := ball_map (id.snd.mono hs)
  refine (((g.comp label).cross v).add (((m.jet p.2).comp label).smul u)).mono
    (max_le ((by ring : _ = _).le) ?_)
  rw [one_mul]
  exact le_mul_of_one_le_right u.nonneg ((one_le_div hr).mpr hR)

/-- Global jets if cutoff ensures larger-radius support. -/
theorem cover_jet_all (m : Mask r) (pos : 0 < s) (hR : r ≤ R) (hs : s ≤ r)
    (off : ∀ x, R < ‖x‖ → m.off x)
    (hw : Regular (uncurry w))
    (hj : ∀ p, ‖p.2‖ ≤ R → JetBound (closedBall 0 s) (uncurry w) p A)
    (p) :
    JetBound (closedBall 0 s) (uncurry (m.cover w)) p (A * (R / r)) := by
  rcases le_or_gt ‖p.2‖ R with h | h
  · exact m.cover_jet pos hR hs hw hj p h
  have hr := pos.trans_le hs
  have nn := le_trans hr.le hR
  have non := (hj (0, 0) (by simpa)).nonneg
  apply ((JetBound.const 0).mono (by rw [norm_zero]; positivity)).congr
  exact (continuous_snd.norm.continuousAt.eventually (lt_mem_nhds h)).mono
    fun q hq => (off _ hq).cover w q.1

end Mask

end HarmonicTransfer.TwoRegionControl.Workshop

end

end

end OAI.MathematicalPhysics.NavierStokes
