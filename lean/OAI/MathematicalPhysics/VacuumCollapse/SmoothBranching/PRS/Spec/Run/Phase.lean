module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Profile
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsNem
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Energy phases away from turns

For q above −1, on our energy band. Two separate wings (tail disappears
at q=0), including momentum integration and the characteristic derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Sphere.Radial Pair
open scoped FastInstances ContDiff Topology

abbrev K : Set ℝ := Icc 1.6 1.9

theorem wide {e : ℝ} (he : e ∈ K) : 1.5 < e :=
  lt_of_lt_of_le (by norm_num) he.1

inductive Wing
| tr
| ta
deriving DecidableEq

def gap (q e : ℝ) := Real.sqrt (e^2 + 2*q)

/-- Sign of energy in the tail. -/
def way (q : ℝ) : ℝ := if q < 0 then 1 else -1

namespace Wing

/-- Decide which packet a momentum is in. Only used on band. -/
def pick (q z : ℝ) : Wing :=
  if energy q z ∈ Ioo 0 z then tr else ta

def z (w : Wing) := match w with
  | tr => zTr
  | ta => zTail

def x (w : Wing) (q : ℝ) := match w with
  | tr => (1:ℝ)
  | ta => -q

def sgn (w : Wing) (q : ℝ) := match w with
  | tr => (1:ℝ)
  | ta => way q

/-- Scaled characteristic speed factor. -/
def pace (w : Wing) (q e : ℝ) := match w with
  | tr => (zTr q e * gap q e)⁻¹
  | ta => -zTr q e / (2 * gap q e)

structure Chart (w : Wing) (q e : ℝ) : Prop where
  base : -1 < q
  wide : 1.5 < e
  exists_ : w = ta → q ≠ 0

variable {w : Wing} {q e : ℝ}

theorem rad_pos (hq : -1 < q) (he : 1.5 < e) : 0 < e^2 + 2*q := by
  nlinarith

theorem gap_pos (hq : -1 < q) (he : 1.5 < e) : 0 < gap q e :=
  Real.sqrt_pos.mpr (rad_pos hq he)

theorem gap_sq (hq : -1 < q) (he : 1.5 < e) : (gap q e)^2 = e^2 + 2*q :=
  Real.sq_sqrt (rad_pos hq he).le

theorem tr_pos (hq : -1 < q) (he : 1.5 < e) : 0 < zTr q e :=
  add_pos (by linarith only [he]) (gap_pos hq he)

theorem pace_ne (w : Wing) (hq : -1 < q) (he : 1.5 < e) : w.pace q e ≠ 0 := by
  have g := (gap_pos hq he).ne'
  have z := (tr_pos hq he).ne'
  cases w
  · exact inv_ne_zero (mul_ne_zero z g)
  · exact div_ne_zero (neg_ne_zero.mpr z) (mul_ne_zero two_ne_zero g)

theorem ta_prod (hq : -1 < q) (he : 1.5 < e) :
    zTr q e * (e-gap q e) = -(2*q) := by
  change (e + gap q e) * _ = _
  linear_combination - gap_sq hq he

theorem ta_eq (hq : -1 < q) (he : 1.5 < e) :
    zTail q e = way q * (e - gap q e) := by
  change |e-gap q e| = _
  unfold way
  split
  · rename_i hn
    rw [one_mul, abs_of_nonneg]
    apply nonneg_of_mul_nonneg_right _ (tr_pos hq he)
    rw [ta_prod hq he]
    linarith only [hn]
  · rename_i hn
    rw [neg_one_mul, abs_of_nonpos]
    apply nonpos_of_mul_nonpos_right _ (tr_pos hq he)
    rw [ta_prod hq he]
    linarith only [hn]

theorem ta_scaled (hq : -1 < q) (he : 1.5 < e) :
    zTail q e = (-q) * (2 * way q / zTr q e) := by
  rw [ta_eq hq he, ← mul_div_assoc, eq_div_iff (tr_pos hq he).ne']
  linear_combination way q * ta_prod hq he

namespace Chart

variable (h : w.Chart q e)
include h

theorem epos : 0 < e :=
  lt_trans (by norm_num) h.wide

theorem gpos : 0 < gap q e := gap_pos h.base h.wide

theorem xne : w.x q ≠ 0 := by
  cases w
  · exact one_ne_zero
  · exact neg_ne_zero.mpr (h.exists_ rfl)

theorem pos : 0 < w.z q e := by
  cases w
  · exact tr_pos h.base h.wide
  · apply abs_pos.mpr
    have hn := h.exists_ rfl
    have ne : zTr q e * (e-gap q e) ≠ 0 := by
      rw [ta_prod h.base h.wide]
      exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hn)
    exact right_ne_zero_of_mul ne

theorem eng : Sphere.Radial.energy q (w.z q e) = w.sgn q * e := by
  rw [Sphere.Radial.energy, div_eq_iff h.pos.ne']
  cases w
  · change (e + gap q e)^2 / 2 - q = 1 * e * (e + gap q e)
    linear_combination gap_sq h.base h.wide / 2
  · simp only [z, sgn, ta_eq h.base h.wide, way]
    split <;> linear_combination gap_sq h.base h.wide / 2

theorem abs_eng : |energy q (w.z q e)| = e := by
  rw [h.eng, abs_mul, abs_of_pos h.epos]
  cases w
  · simp only [sgn, abs_one, one_mul]
  · simp only [sgn, way]
    split <;> simp

theorem pick_eq : pick q (w.z q e) = w := by
  rw [pick, h.eng]
  cases w
  · rw [ite_eq_left]
    change 1*e ∈ Ioo 0 (e + gap q e)
    rw [one_mul]
    exact ⟨h.epos, lt_add_of_pos_right _ h.gpos⟩
  · rw [ite_eq_right]
    simp only [z, sgn, ta_eq h.base h.wide, way]
    split
    · intro h'
      linarith only [h.gpos,h'.2]
    · intro h'
      linarith only [h.epos,h'.1]

theorem mass :
    q + (w.z q e)^2/2 =
      w.z q e * gap q e * (if w = ta then -way q else 1) := by
  have h1 := (div_eq_iff h.pos.ne').mp h.eng
  have h2 : w.z q e - w.sgn q * e = gap q e * (if w = ta then -way q else 1) := by
    cases w
    · rw [ite_eq_right (by decide)]
      change (e + gap q e) - 1*e = _
      ring
    · simp only [z, sgn, ta_eq h.base h.wide, ite_true]
      ring
  linear_combination -h1 + w.z q e * h2

theorem pace_mul :
    w.pace q e * (q + (w.z q e)^2/2) = w.x q := by
  rw [h.mass]
  cases w
  · rw [ite_eq_right (by decide), mul_one]
    exact inv_mul_cancel₀ (mul_ne_zero h.pos.ne' h.gpos.ne')
  · simp only [pace, z, x, ta_scaled h.base h.wide, ite_true]
    have zn := (tr_pos h.base h.wide).ne'
    have gp := h.gpos.ne'
    field_simp
    unfold way
    split <;> ring

theorem mass_ne : q + (w.z q e)^2/2 ≠ 0 :=
  right_ne_zero_of_mul (h.pace_mul.symm ▸ h.xne)
end Chart

private theorem cover {t : ℝ} (hq : -1 < q) (ht : 0 < t) (he : 1.5 < |energy q t|) :
    ∃ w : Wing, w.Chart q |energy q t| ∧ w.z q |energy q t| = t := by
  have rel : t^2/2-q = energy q t*t := (div_eq_iff ht.ne').mp rfl
  have D : gap q |energy q t| = |t-energy q t| := by
    rw [gap, sq_abs, show (energy q t)^2 + 2*q = (t-energy q t)^2 by
      linear_combination -2*rel, Real.sqrt_sq_eq_abs]
  have tail (hz : zTail q |energy q t| = t) : ta.Chart q |energy q t| := by
    refine ⟨hq,he,fun _ => ?_⟩
    rw [ta_scaled hq he] at hz
    intro h
    rw [h,neg_zero,zero_mul] at hz
    exact ht.ne hz
  rcases lt_or_ge (energy q t) 0 with h|h
  · have z : zTail q |energy q t| = t := by
      change abs (|energy q t|-gap q |energy q t|) = t
      rw [D, abs_of_neg h, abs_of_pos (sub_pos.mpr (h.trans ht)),
        show -(energy q t) - (t-energy q t) = -t by ring,
        abs_neg, abs_of_pos ht]
    exact ⟨ta, tail z, z⟩
  rcases le_or_gt (energy q t) t with l|l
  · refine ⟨tr, ⟨hq,he,by simp⟩, ?_⟩
    change |energy q t| + gap q |energy q t| = t
    rw [D, abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr l)]
    ring
  · have z : zTail q |energy q t| = t := by
      change abs (|energy q t|-gap q |energy q t|) = t
      rw [D, abs_of_nonneg h, abs_of_neg (sub_neg.mpr l),
        show energy q t - -(t-energy q t) = t by ring, abs_of_pos ht]
    exact ⟨ta, tail z, z⟩

theorem cover_pick {t : ℝ} (hq : -1 < q) (ht : 0 < t) (he : 1.5 < |energy q t|) :
    (pick q t).Chart q |energy q t| ∧ (pick q t).z q |energy q t| = t := by
  obtain ⟨w,h,hz⟩ := cover hq ht he
  have hp := h.pick_eq
  rw [hz] at hp
  rw [hp]
  exact ⟨h,hz⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Q Z : X → ℝ} {u : X}
    {n : ℕ∞ω}

theorem cd_gap (hq : ContDiffAt ℝ n Q u) (he : ContDiffAt ℝ n Z u)
    (base : -1 < Q u) (wide : 1.5 < Z u) :
    ContDiffAt ℝ n (fun x => gap (Q x) (Z x)) u :=
  ((he.pow _).add (contDiffAt_const.mul hq)).sqrt (rad_pos base wide).ne'

theorem cd_abs (hz : ContDiffAt ℝ n Z u) (hne : Z u ≠ 0) :
    ContDiffAt ℝ n (fun x => |Z x|) u := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact hz.neg.congr_of_eventuallyEq
      ((hz.continuousAt.eventually (gt_mem_nhds h)).mono fun _ h => abs_of_neg h)
  · exact hz.congr_of_eventuallyEq
      ((hz.continuousAt.eventually (lt_mem_nhds h)).mono fun _ h => abs_of_pos h)

theorem Chart.cd_z (h : w.Chart (Q u) (Z u))
    (hq : ContDiffAt ℝ n Q u) (he : ContDiffAt ℝ n Z u) :
    ContDiffAt ℝ n (fun x => w.z (Q x) (Z x)) u := by
  have g := cd_gap hq he h.base h.wide
  cases w
  · exact he.add g
  · exact cd_abs (he.sub g) (abs_pos.mp h.pos)

theorem cd_pace (w : Wing) (hq : ContDiffAt ℝ n Q u) (he : ContDiffAt ℝ n Z u)
    (base : -1 < Q u) (wide : 1.5 < Z u) :
    ContDiffAt ℝ n (fun x => w.pace (Q x) (Z x)) u := by
  have g := cd_gap hq he base wide
  have gp := (gap_pos base wide).ne'
  cases w
  · exact ((he.add g).mul g).inv (mul_ne_zero (tr_pos base wide).ne' gp)
  · exact (he.add g).neg.div (contDiffAt_const.mul g) (mul_ne_zero two_ne_zero gp)

omit [NormedSpace ℝ X] in
theorem Chart.eventually (h : w.Chart (Q u) (Z u))
    (hq : ContinuousAt Q u) (he : ContinuousAt Z u) :
    ∀ᶠ x in 𝓝 u, w.Chart (Q x) (Z x) := by
  have hn : ∀ᶠ x in 𝓝 u, w = ta → Q x ≠ 0 := by
    by_cases hw : w = ta
    · exact (hq.eventually_ne (h.exists_ hw)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ e => (hw e).elim
  filter_upwards [hq.eventually (lt_mem_nhds h.base), he.eventually (lt_mem_nhds h.wide), hn]
    with x b w n using ⟨b,w,n⟩

omit [NormedSpace ℝ X] in
theorem pick_eventually (hq : ContinuousAt Q u) (hz : ContinuousAt Z u)
    (base : -1 < Q u) (pos : 0 < Z u) (he : 1.5 < |energy (Q u) (Z u)|) :
    ∀ᶠ x in 𝓝 u, pick (Q x) (Z x) = pick (Q u) (Z u) := by
  have c : ContinuousAt (fun x => energy (Q x) (Z x)) u :=
    (((hz.pow _).div_const _).sub hq).div hz pos.ne'
  rcases lt_or_gt_of_ne (abs_pos.mp ((by norm_num : (0:ℝ) < 1.5).trans he)) with h|h
  · filter_upwards [c.eventually (gt_mem_nhds h)] with x hx
    rw [pick, ite_eq_right (fun a => hx.asymm a.1), pick, ite_eq_right (fun a => h.asymm a.1)]
  have n : energy (Q u) (Z u) ≠ Z u := by
    have cv := cover_pick base pos he
    have m := cv.1.mass_ne
    rw [cv.2] at m
    intro h
    have e := (div_eq_iff pos.ne').mp h
    apply m
    linear_combination -e
  rcases lt_or_gt_of_ne n with l|l
  · filter_upwards [c.eventually (lt_mem_nhds h), c.eventually_lt hz l] with x hx lx
    rw [pick, ite_eq_left ⟨hx,lx⟩, pick, ite_eq_left ⟨h,l⟩]
  · filter_upwards [hz.eventually_lt c l] with x lx
    rw [pick, ite_eq_right (fun a => lx.asymm a.2), pick, ite_eq_right (fun a => l.asymm a.2)]

theorem Chart.der_e (h : w.Chart q e) :
    HasDerivAt (w.z q)
      ((if w = ta then -1 else 1) * w.z q e / gap q e) e := by
  have gd : HasDerivAt (gap q) (e / gap q e) e := by
    refine ((((hasDerivAt_id' e).pow 2).add_const (2*q)).sqrt
      (rad_pos h.base h.wide).ne').congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    change 2 * e / (2 * gap q e) = _
    rw [mul_div_mul_left _ _ two_ne_zero]
  have ne := h.gpos.ne'
  cases w
  · rw [ite_eq_right (by decide), one_mul]
    apply ((hasDerivAt_id' e).add gd).congr_deriv
    change 1 + e / gap q e = (e + gap q e) / gap q e
    field_simp
    ring
  · have d := ((hasDerivAt_id' e).sub gd).const_mul (way q)
    have eq : ta.z q =ᶠ[𝓝 e] fun t => way q * (t-gap q t) :=
      (lt_mem_nhds h.wide).mono fun _ he => ta_eq h.base he
    apply (d.congr_of_eventuallyEq eq).congr_deriv
    rw [ite_eq_left rfl, eq.self_of_nhds]
    field_simp
    ring

omit [NormedSpace ℝ X] in
theorem way_eventually (h : ContinuousAt Q u) (hn : Q u ≠ 0) :
    ∀ᶠ x in 𝓝 u, way (Q x) = way (Q u) := by
  rcases lt_or_gt_of_ne hn with l|l
  · filter_upwards [h.eventually (gt_mem_nhds l)] with x lx
    rw [way, ite_eq_left lx, way, ite_eq_left l]
  · filter_upwards [h.eventually (lt_mem_nhds l)] with x lx
    rw [way, ite_eq_right lx.not_gt, way, ite_eq_right l.not_gt]

theorem Chart.der_y {Q : ℝ → ℝ} {y k : ℝ} (h : w.Chart (Q y) e)
    (dq : HasDerivAt Q (-k) y) :
    HasDerivAt (fun t => w.z (Q t) e)
      (-k * w.z (Q y) e / (Q y + (w.z (Q y) e)^2/2)) y := by
  have gd : HasDerivAt (fun t => gap (Q t) e) (-k / gap (Q y) e) y := by
    refine (((dq.const_mul 2).const_add (e^2)).sqrt
      (rad_pos h.base h.wide).ne').congr_deriv ?_
    exact mul_div_mul_left _ _ two_ne_zero
  cases w
  · apply (gd.const_add e).congr_deriv
    rw [h.mass, ite_eq_right (by decide), mul_one, mul_comm (tr.z _ _) _, mul_div_mul_right _ _ h.pos.ne']
  · have d := (gd.const_sub e).const_mul (way (Q y))
    refine (d.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [way_eventually dq.continuousAt (h.exists_ rfl),
        dq.continuousAt.eventually (lt_mem_nhds h.base)] with t ht hq
      rw [← ht]
      exact ta_eq hq h.wide
    · rw [eq_div_iff h.mass_ne, h.mass, ite_eq_left rfl]
      have gp := h.gpos.ne'
      field_simp
      unfold way
      split <;> ring

/-! ## Substitution -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E}

private theorem integral_image (h : ∀ e ∈ K, w.Chart q e) :
    (∫ t in w.z q '' K, (t:ℂ)⁻¹ • f t) =
      ∫ e in K, (gap q e : ℂ)⁻¹ • f (w.z q e) := by
  let d e := (if w = ta then -1 else 1) * w.z q e / gap q e
  have hd : ∀ e ∈ K, HasDerivWithinAt (w.z q) (d e) K e :=
    fun e he => (h e he).der_e.hasDerivWithinAt
  have hi : InjOn (w.z q) K := by
    intro e he e' he' eq
    calc
      _ = _ := (h e he).abs_eng.symm
      _ = _ := by rw [eq, (h e' he').abs_eng]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd hi]
  apply setIntegral_congr_fun measurableSet_Icc
  intro e he
  have dabs : |d e| = w.z q e / gap q e := by
    rw [abs_div, abs_mul, abs_of_pos (h e he).pos, abs_of_pos (h e he).gpos]
    split <;> simp
  have ne : (w.z q e : ℂ) ≠ 0 := by exact_mod_cast (h e he).pos.ne'
  dsimp only
  rw [dabs, ← Complex.coe_smul, Complex.ofReal_div, smul_smul, div_eq_mul_inv,
    mul_right_comm, mul_inv_cancel₀ ne, one_mul]

theorem integral_zero (hz : ∀ t, 0 < t → |energy 0 t| ∉ K → f t = 0) :
    (∫ t in Ioi (0:ℝ), (t:ℂ)⁻¹ • f t) =
      ∫ e in K, (gap 0 e : ℂ)⁻¹ • f (tr.z 0 e) := by
  have h : ∀ e ∈ K, tr.Chart 0 e :=
    fun _ he => ⟨by norm_num,wide he,by simp⟩
  rw [← integral_image h]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
  · rintro _ ⟨e,he,rfl⟩
    exact (h e he).pos
  intro t ht
  rw [hz _ ht.1, smul_zero]
  intro he
  obtain ⟨w,c,z⟩ := cover (by norm_num) ht.1 (wide he)
  cases w
  · exact ht.2 ⟨_,he,z⟩
  · exact c.exists_ rfl rfl

theorem integral_wings (hq : -1 < q) (ne : q ≠ 0)
    (hc : IntegrableOn (fun t : ℝ => (t:ℂ)⁻¹ • f t) (Ioi 0))
    (hz : ∀ t, 0 < t → |energy q t| ∉ K → f t = 0) :
    (∫ t in Ioi (0:ℝ), (t:ℂ)⁻¹ • f t) =
      (∫ e in K, (gap q e : ℂ)⁻¹ • f (tr.z q e)) +
      ∫ e in K, (gap q e : ℂ)⁻¹ • f (ta.z q e) := by
  have h : ∀ w : Wing, ∀ e ∈ K, w.Chart q e :=
    fun _ _ he => ⟨hq,wide he,fun _ => ne⟩
  have cp (w : Wing) : IsCompact (w.z q '' K) :=
    isCompact_Icc.image_of_continuousOn fun e he => (h w e he).der_e.continuousAt.continuousWithinAt
  have pos (w : Wing) : w.z q '' K ⊆ Ioi 0 := by
    rintro _ ⟨e,he,rfl⟩; exact (h w e he).pos
  have int (w : Wing) : IntegrableOn (fun t : ℝ => (t:ℂ)⁻¹ • f t) (w.z q '' K) :=
    hc.mono_set (pos w)
  have dis : Disjoint (tr.z q '' K) (ta.z q '' K) := by
    rw [Set.disjoint_left]
    rintro _ ⟨e,he,rfl⟩ ⟨e',he',eq⟩
    have l := (h ta e' he').pick_eq
    rw [eq, (h tr e he).pick_eq] at l
    contradiction
  rw [← integral_image (h tr), ← integral_image (h ta),
    ← setIntegral_union dis (cp ta).measurableSet (int _) (int _)]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (union_subset (pos _) (pos _))
  intro t ht
  rw [hz _ ht.1, smul_zero]
  intro he
  obtain ⟨w,c,z⟩ := cover hq ht.1 (wide he)
  apply ht.2
  cases w
  · exact .inl ⟨_,he,z⟩
  · exact .inr ⟨_,he,z⟩

end Wing

/-! ## Phase packing and reconstruction -/

open Wing Sphere Function
open scoped FastInstances.Normed Tempo

variable {m n : ℕ} {g : Radial} {y q z e : ℝ} {w : Wing}
variable {E : Type} {P : Fields E m}

/-- A wing available throughout the band. -/
structure Wide (w : Wing) (q : ℝ) : Prop where
  base : -1 < q
  exists_ : w = ta → q ≠ 0

theorem Wide.chart (h : Wide w q) (he : e ∈ K) : w.Chart q e :=
  ⟨h.base, wide he, h.exists_⟩

theorem Wing.Chart.wideWing (h : w.Chart q e) : Wide w q :=
  ⟨h.base,h.exists_⟩

theorem Wide.eventually (h : Wide w (g.q y)) (hq : ContinuousAt g.q y) :
    ∀ᶠ t in 𝓝 y, Wide w (g.q t) :=
  ((h.chart (e := 1.6) (by constructor <;> norm_num)).eventually hq continuousAt_const).mono
    fun _ c => c.wideWing

def pack (w : Wing) (g : Radial) (P : Fields E m) (y : ℝ) : BandData m :=
  Packet.mk fun e => P.gas y (w.z (g.q y) e)

theorem pack_congr (hw : Wide w (g.q y)) {Q : Fields E m} (h : P.IsAt y Q) :
    pack w g P y = pack w g Q y :=
  Packet.mk_congr fun _ he => h.gas _ (hw.chart he).pos

def unpack (q : ℝ) (f : Wing → BandData m) (z : ℝ) : Gas m :=
  f (pick q z) |energy q z|

theorem unpack_banded (q : ℝ) (f : Wing → BandData m) :
    Banded q (unpack q f) :=
  fun _ _ he => Packet.vanish _ he

theorem Wing.Chart.unpack_z (h : w.Chart q e) (f : Wing → BandData m) :
    unpack q f (w.z q e) = f w e := by
  rw [unpack, h.abs_eng, h.pick_eq]

theorem pack_unpack {f : Wing → BandData m}
    (hp : ∀ z, 0 < z → P.gas y z = unpack (g.q y) f z) (hw : Wide w (g.q y)) :
    pack w g P y = f w := by
  refine Eq.trans (Packet.mk_congr ?_) (show Packet.mk (f w) = _ from
    Packet.ext (Packet.mk_apply (f w).continuous (fun _ => (f w).vanish)))
  intro e he
  specialize hp _ (hw.chart he).pos
  exact hp.trans ((hw.chart he).unpack_z _)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pack_chart (hp : P.RegAt g n y) (h : w.Chart (g.q y) e) :
    pack w g P y e = P.gas y (w.z (g.q y) e) := by
  have ch := h.wideWing
  have v {e} (h : w.Chart (g.q y) e) (he : e ∉ Ioo 1.6 1.9) :
      P.gas y (w.z (g.q y) e) = 0 :=
    hp.band _ h.pos (by rw [h.abs_eng]; exact he)
  by_cases he : e ∈ Ioo 1.6 1.9
  · refine Packet.mk_on ?_ (v (ch.chart (by constructor <;> norm_num)) (by simp))
      (v (ch.chart (by constructor <;> norm_num)) (by simp)) (Ioo_subset_Icc_self he)
    intro e he
    have c := ch.chart he
    exact ((hp.gas_right c.pos).continuousAt.comp c.der_e.continuousAt).continuousWithinAt
  · rw [Packet.vanish _ he, v h he]

theorem unpack_pack (hp : P.RegAt g n y) (base : -1 < g.q y) (hz : 0 < z) :
    unpack (g.q y) (fun w => pack w g P y) z = P.gas y z := by
  by_cases he : |energy (g.q y) z| ∈ Ioo 1.6 1.9
  · obtain ⟨h,k⟩ := cover_pick base hz (wide (Ioo_subset_Icc_self he))
    exact (pack_chart hp h).trans (congrArg _ k)
  · rw [unpack_banded _ _ _ hz he, hp.band _ hz he]

theorem norm_pack (hp : P.RegAt g n y) (hw : Wide w (g.q y)) {B : ℝ}
    (h : ∀ z, 0 < z → ‖P.gas y z‖ ≤ B) :
    ‖pack w g P y‖ ≤ B := by
  apply (Packet.norm_le _).mpr
  intro e he
  rw [pack_chart hp (hw.chart he)]
  exact h _ (hw.chart he).pos

theorem norm_gas (hp : P.RegAt g n y) (base : -1 < g.q y) (hz : 0 < z)
    {B : ℝ} (h : ∀ w, ‖pack w g P y‖ ≤ B) :
    ‖P.gas y z‖ ≤ B := by
  rw [← unpack_pack hp base hz, unpack]
  exact (Packet.norm_apply_le _ _).trans (h _)

theorem cd_slice (hp : P.RegAt g n y) (hq : ContDiffAt ℝ n g.q y)
    (h : w.Chart (g.q y) e) :
    ContDiffAt ℝ n
      (fun p : ℝ × ℝ => P.gas p.1 (w.z (g.q p.1) p.2)) (y,e) :=
  (hp.gas _ h.pos).comp (y,e) (contDiffAt_fst.prodMk
    (h.cd_z (hq.comp (y,e) contDiffAt_fst) contDiffAt_snd))

section
variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {f : X → ℝ → H} {x : X}

/-- Currying on the band. -/
def tab (f : ℝ → H) : C(K,H) :=
  ContinuousMap.mkD (fun e => f e) 0

theorem cd_tab (h : ∀ e ∈ K, ContDiffAt ℝ n (uncurry f) (x,e)) :
    ContDiffAt ℝ n (fun x => tab (f x)) x :=
  contDiffAt_mkD (γ := ⟨Subtype.val,continuous_subtype_val⟩) (r₀ := uncurry f)
    (fun e => h _ e.property) (by simp)

omit [NormedSpace ℝ H] in
theorem tab_apply {f : ℝ → H} (h : ContinuousOn f K) (e : K) :
    tab f e = f e := by
  rw [tab, ContinuousMap.mkD_of_continuous (show Continuous (fun e : K => f e) from h.domRestrict)]
  rfl
end

theorem cd_pack (hp : P.RegAt g n y) (hq : ContDiffAt ℝ n g.q y)
    (hw : Wide w (g.q y)) :
    ContDiffAt ℝ n (pack w g P) y := by
  let f t e := P.gas t (w.z (g.q t) e)
  have H := cd_tab (f := f) (fun _ he => cd_slice hp hq (hw.chart he))
  exact ((Packet.project.restrictScalars ℝ).contDiff.comp_contDiffAt y H).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => Packet.mk_eq _)

/-- Joint regularity of a packet path at a time. -/
def Joint (n : ℕ) (u : ℝ → BandData m) (y : ℝ) : Prop :=
  ∀ e ∈ K, ContDiffAt ℝ n (fun p : ℝ × ℝ => u p.1 p.2) (y,e)

theorem Joint.any {u : ℝ → BandData m} (h : Joint n u y) (e : ℝ) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => u p.1 p.2) (y,e) := by
  by_cases he : e ∈ K
  · exact h e he
  refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => 0) ?_
  filter_upwards [continuousAt_snd.eventually (isClosed_Icc.isOpen_compl.mem_nhds he)]
    with p hp using Packet.vanish _ (fun l => hp (Ioo_subset_Icc_self l))

theorem Joint.cd {u : ℝ → BandData m} (h : Joint n u y) :
    ContDiff ℝ n (u y) :=
  contDiff_iff_contDiffAt.mpr fun e =>
    (h.any e).comp e (contDiffAt_const.prodMk contDiffAt_id)

theorem joint_pack (hp : ∀ᶠ t in 𝓝 y, P.RegAt g n t)
    (hq : ContDiffAt ℝ n g.q y) (hw : Wide w (g.q y)) :
    Joint n (pack w g P) y := by
  intro e he
  have c := hw.chart he
  refine (cd_slice hp.self_of_nhds hq c).congr_of_eventuallyEq ?_
  have h1 := c.eventually (hq.continuousAt.comp (continuousAt_fst (p := (y,e)))) continuousAt_snd
  filter_upwards [continuousAt_fst.eventually hp, h1] with p hp c
  exact pack_chart hp c

theorem cd_unpack {f : Wing → ℝ → BandData m} (hq : ContDiffAt ℝ n g.q y)
    (base : -1 < g.q y) (h : ∀ w, Wide w (g.q y) → Joint n (f w) y)
    (hz : 0 < z) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => unpack (g.q p.1) (f · p.1) p.2) (y,z) := by
  have q := hq.comp (y,z) contDiffAt_fst
  have e := Radial.contDiffAt_energy q contDiffAt_snd hz.ne'
  by_cases he : |energy (g.q y) z| ∈ K
  · have l := wide he
    have aux := h _ (cover_pick base hz l).1.wideWing _ he
    have a := cd_abs e (abs_pos.mp ((by norm_num : (0:ℝ) < 1.5).trans l))
    refine (aux.comp (y,z) (contDiffAt_fst.prodMk a)).congr_of_eventuallyEq ?_
    filter_upwards [pick_eventually q.continuousAt continuousAt_snd base hz l] with p hp
    change pick (g.q p.1) p.2 = _ at hp
    rw [unpack,hp]
    rfl
  refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => 0) ?_
  filter_upwards [e.continuousAt.abs.eventually (isClosed_Icc.isOpen_compl.mem_nhds he)] with p hp
  exact Packet.vanish _ fun h => hp (Ioo_subset_Icc_self h)

/-! ## Packet transport -/

theorem der_pkt {f : ℝ → BandData m} {v : BandData m} (h : HasDerivAt f v y) (e : ℝ) :
    HasDerivAt (fun t => f t e) (v e) y := by
  rw [← Packet.eval_apply]
  simp only [← Packet.eval_apply e]
  exact ((Packet.eval e).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y h

theorem der_pack (hp : ∀ᶠ t in 𝓝 y, P.RegAt g n t)
    (hq : ContDiffAt ℝ n g.q y) (hn : 1 ≤ n) (hw : Wide w (g.q y)) :
    HasDerivAt (pack w g P) (deriv (pack w g P) y) y :=
  ((cd_pack hp.self_of_nhds hq hw).differentiableAt
    (by exact_mod_cast Nat.ne_zero_of_lt hn)).hasDerivAt

theorem char_pack (hp : ∀ᶠ t in 𝓝 y, P.RegAt g n t)
    (hq : ContDiffAt ℝ n g.q y) (dq : HasDerivAt g.q (-g.k y) y)
    (hn : 1 ≤ n) (hc : w.Chart (g.q y) e) :
    let z := w.z (g.q y) e
    fderiv ℝ (uncurry P.gas) (y,z) (z^2 / 2 + g.q y, -g.k y * z) =
      (g.q y + z^2 / 2) • deriv (pack w g P) y e := by
  let z t := w.z (g.q t) e
  have dx := (hasDerivAt_id' y).prodMk (hc.der_y dq)
  have dp := (hp.self_of_nhds.gas _ hc.pos).differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt hn)
  have ds := dp.hasFDerivAt.comp_hasDerivAt y dx
  have eq : (fun t => pack w g P t e) =ᶠ[𝓝 y] fun t => P.gas t (z t) := by
    filter_upwards [hp,hc.eventually dq.continuousAt continuousAt_const] with t pt c
    exact pack_chart pt c
  have d := (der_pkt (der_pack hp hq hn hc.wideWing) e).unique (ds.congr_of_eventuallyEq eq)
  dsimp only
  rw [d, ← map_smul, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one,
    mul_div_cancel₀ _ hc.mass_ne]
  rw [add_comm]

/-- The wing equation, pointwise in energy. -/
def WindAt (w : Wing) (g : Radial) (lam : ℂ) (F : Force m) (Q : Profile m)
    (y e : ℝ) : Prop :=
  let q := g.q y
  let z := w.z q e
  let h := pack w g Q y e
  (w.x q : ℂ) • deriv (pack w g Q) y e = (w.pace q e : ℂ) •
    ((1 + lam) • h - (z : ℂ) • spin h +
      gasSource (g.l y) (ray q z) (particle g y z) (Q.state y) + pack w g F y e)

variable {lam : ℂ} {Q : Profile m} {F : Force m}

theorem windAt_iff (hp : ∀ᶠ t in 𝓝 y, Q.RegAt g n t)
    (hf : F.RegAt g n y)
    (hq : ContDiffAt ℝ n g.q y) (dq : HasDerivAt g.q (-g.k y) y)
    (hn : 1 ≤ n) (hc : w.Chart (g.q y) e) :
    WindAt w g lam F Q y e ↔
      vlasov g lam Q y (w.z (g.q y) e) = F.gas y (w.z (g.q y) e) := by
  simp only [WindAt, Complex.coe_smul, pack_chart hp.self_of_nhds hc, pack_chart hf hc]
  rw [vlasov, char_pack hp hq dq hn hc, ← hc.pace_mul, mul_smul,
    smul_right_inj (w.pace_ne hc.base hc.wide), sub_eq_iff_eq_add']

/-- Site where the transverse packet exists. -/
structure Site (p : Pair) (i : Bool) (y : ℝ) : Prop where
  valid : p.Valid
  lt : y < p.Y - p.c (!i)
  base : -1 < (p.rad i).q y

/-- Site off the horizon; both packets. -/
structure Deck (p : Pair) (i : Bool) (y : ℝ) : Prop extends Site p i y where
  ne : (p.rad i).q y ≠ 0

variable {p : Pair} {i : Bool}

theorem Site.wide_tr (h : Site p i y) : Wide tr ((p.rad i).q y) := ⟨h.base, by simp⟩

theorem Deck.both (h : Deck p i y) (w : Wing) : Wide w ((p.rad i).q y) :=
  ⟨h.base, fun _ => h.ne⟩

theorem Site.dq (h : Site p i y) :
    HasDerivAt (p.rad i).q (-(p.rad i).k y) y :=
  (h.valid.frozen i y h.lt).dq

theorem Site.eventually (h : Site p i y) : ∀ᶠ t in 𝓝 y, Site p i t := by
  filter_upwards [gt_mem_nhds h.lt,h.dq.continuousAt.eventually (lt_mem_nhds h.base)]
    with t l b using ⟨h.valid,l,b⟩

theorem Deck.eventually (h : Deck p i y) : ∀ᶠ t in 𝓝 y, Deck p i t := by
  filter_upwards [h.toSite.eventually,h.dq.continuousAt.eventually_ne h.ne] with t s n using ⟨s,n⟩

theorem Deck.rad (h : Deck p i y) (n : ℕ) : RadialAt (p.rad i) n y :=
  radialAt h.valid h.lt (.inl h.ne)

theorem Deck.vlasov_iff (h : Deck p i y)
    (hp : ∀ᶠ t in 𝓝 y, Q.RegAt (p.rad i) n t)
    (hf : F.RegAt (p.rad i) n y) (hn : 1 ≤ n) :
    (∀ z, 0 < z → vlasov (p.rad i) lam Q y z = F.gas y z) ↔
      ∀ w : Wing, ∀ e ∈ K, WindAt w (p.rad i) lam F Q y e := by
  have q := (h.rad n).q
  constructor
  · intro v w e he
    have c := (h.both w).chart he
    exact (windAt_iff hp hf q h.dq hn c).mpr (v _ c.pos)
  intro v z hz
  by_cases e : |energy ((p.rad i).q y) z| ∈ K
  · obtain ⟨c,eq⟩ := cover_pick h.base hz (Run.wide e)
    have r := (windAt_iff hp hf q h.dq hn c).mp (v _ _ e)
    rw [eq] at r
    exact r
  have eq : uncurry Q.gas =ᶠ[𝓝 (y,z)] 0 := by
    have c := (Radial.contDiffAt_energy (q.comp (y,z) contDiffAt_fst) contDiffAt_snd
      hz.ne').continuousAt.abs
    filter_upwards [c.eventually (isClosed_Icc.isOpen_compl.mem_nhds e),
      continuousAt_fst.eventually hp, continuousAt_snd.eventually (lt_mem_nhds hz)]
      with _ e r z
    exact r.band _ z (fun l => e (Ioo_subset_Icc_self l))
  have nmem : |energy ((p.rad i).q y) z| ∉ Ioo 1.6 1.9 := fun l => e (Ioo_subset_Icc_self l)
  rw [vlasov, eq.fderiv_eq, hp.self_of_nhds.band _ hz nmem, hf.band _ hz nmem,
    particle_zero h.valid h.lt hz nmem, gasSource_zero]
  simp

/-! ## Pressure -/

def drop (w : Wing) (g : Radial) (y : ℝ) (u : Polar m) (b : BandData m) : Source m :=
  (g.R y : ℂ)^2 • ∫ e in K, (gap (g.q y) e : ℂ)⁻¹ •
    stressInt (ray (g.q y) (w.z (g.q y) e)) (g.f y (w.z (g.q y) e)) (u, b e)

private def density (g : Radial) (y : ℝ) (u : Polar m) (f : ℝ → Gas m) (z : ℝ) :=
  stressInt (ray (g.q y) z) (g.f y z) (u,f z)

private theorem stress_eq (g : Radial) (y : ℝ) (u : Polar m) (f : ℝ → Gas m) :
    stress g y u f = (g.R y : ℂ)^2 •
      ∫ z in Ioi (0:ℝ), (z:ℂ)⁻¹ • density g y u f z := by
  simp only [stress, density, ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.coe_smul]

private theorem Site.density_support (h : Site p i y) (u : Polar m) (f : ℝ → Gas m)
    (z) (hz : 0 < z) (he : |energy ((p.rad i).q y) z| ∉ K) :
    density (p.rad i) y u f z = 0 := by
  rw [density,f_zero h.valid h.lt hz (fun l => he (Ioo_subset_Icc_self l)),
    Complex.ofReal_zero, stressInt_zero]
  rfl

private theorem drop_eq {f : ℝ → Gas m} {b : BandData m}
    (h : ∀ e ∈ K, b e = f (w.z (g.q y) e)) (u : Polar m) :
    drop w g y u b = (g.R y : ℂ)^2 • ∫ e in K,
      (gap (g.q y) e : ℂ)⁻¹ • density g y u f (w.z (g.q y) e) := by
  rw [drop]
  exact congrArg _ (setIntegral_congr_fun measurableSet_Icc fun e he => by rw [density,h e he])

theorem Deck.stress_split (h : Deck p i y)
    (hp : P.RegAt (p.rad i) n y) (u : Polar m) :
    stress (p.rad i) y u (P.gas y) =
      drop tr (p.rad i) y u (pack tr (p.rad i) P y) +
      drop ta (p.rad i) y u (pack ta (p.rad i) P y) := by
  have eq (w : Wing) (e) (he : e ∈ K) :=
    pack_chart hp ((h.both w).chart he)
  rw [drop_eq (eq tr), drop_eq (eq ta), stress_eq, integral_wings h.base h.ne _
    (h.toSite.density_support _ _), smul_add]
  simp only [← Complex.ofReal_inv, Complex.coe_smul]
  exact integrable_stress h.valid h.lt u hp.continuousOn

theorem Site.stress_zero (h : Site p i y) (hz : (p.rad i).q y = 0)
    (u : Polar m) (b : BandData m) :
    stress (p.rad i) y u (fun z => b (z/2)) = drop tr (p.rad i) y u b := by
  let f z := b (z/2)
  have eq (e) (he : e ∈ K) : b e = f (tr.z ((p.rad i).q y) e) := by
    change b e = b (_ / 2)
    have pos := (h.wide_tr.chart he).epos
    rw [hz, z, zTr, mul_zero, add_zero, Real.sqrt_sq pos.le, add_self_div_two]
  have supp := h.density_support u f
  rw [hz] at supp
  rw [drop_eq eq, stress_eq, hz, Wing.integral_zero supp]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run
