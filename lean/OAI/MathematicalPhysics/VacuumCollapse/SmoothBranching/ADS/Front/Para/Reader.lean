module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpatAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsCuts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Cups
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para.Generator
import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Construction of the observable operators

Towards operator transport in our treatment of ADS.

For each `Mark` (symbol), cut it into dyadic pieces and quantize
separately. Keep each piece within its frequency annulus exactly,
by sandwiching between widened annulus filters. This defines our
`Cups` reader.

For the marks of interest (`Lens`), we prove frequency and time
properties and identify the operator's principal part after
anchoring (a wide annular restriction). In particular, we can
differentiate exactly — no need to approximate a time difference
using the principal symbol. The observable is ready for a
commutator calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix RealArith

section

open Micro hiding zoom
open RM Ultra Years Lamp Cups Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## The reader -/

/-- Annuli from the frequency partition (positive frequencies). -/
def ann (x : ℝ) : ℝ := Ramp.step (2 * x) * Null.bumpBand x

/-- Shield for one annulus. -/
def cape (x : ℝ) : ℝ :=
  Ramp.step (4 * x - 1) * Ramp.step (2 - x / 2)

/-- Raw quantization at a dyad. -/
def rawMark [Period] (q : ℝ) (a : Mark) : Tool :=
  snapQuant .space q (focus ann a q)

/-- One dyadic piece (both sides filtered). -/
def piece [Period] (q : ℝ) (a : Mark) : Tool :=
  ringOp cape q ⊚ rawMark q a ⊚ ringOp cape q

/-- The reader. -/
def readMark [Request] [Design] [Moment] (a : Mark) : Tool :=
  ∑ q ∈ Null.dyads, piece q a

@[instance_reducible]
def cups [Request] [Design] [Scene] : Cups where
  reader := readMark

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Para.cups

theorem piece_get [Period] (q : ℝ) (a : Mark) (j i : Slot) :
    (piece q a).get j i =
    cape (slam j.1 / q) * (rawMark q a).get j i * cape (slam i.1 / q) := by
  rw [piece, ringOp, MatOp.diag_mul_get, MatOp.mul_diag_get, ← mul_assoc]

/-! ## Annuli and focusing -/

theorem plate_cut : RingCut plate :=
  ⟨plate_smooth, 2^201, one_le_pow₀ one_le_two, fun _ h => by
    simpa only [mem_Icc, one_div] using plate_support h⟩

theorem cape_support {x} (h : cape x ≠ 0) : x ∈ Icc (1/4) 4 := by
  unfold cape at h
  constructor <;> apply le_of_not_gt <;> intro e
  · exact h (by rw [Ramp.step_zero (by rarith [e]), zero_mul])
  · exact h (by rw [Ramp.step_zero (x := 2 - x/2) (by rarith [e]), mul_zero])

theorem cape_one {x} (h : x ∈ Icc (1/2) 2) : cape x = 1 := by
  rw [cape, Ramp.step_one (by rarith [h.1]), Ramp.step_one (by rarith [h.2]), mul_one]

theorem cape_cut : RingCut cape := by
  refine ⟨?_, 4, by norm_num, fun x h => by simpa only [mem_Icc, one_div] using cape_support h⟩
  exact (Ramp.step_smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Ramp.step_smooth.comp (contDiff_const.sub (contDiff_id.div_const _)))

section
variable [Null.CutAPI]

theorem ann_pos {x} (hx : 0 ≤ x) : ann x = Null.bumpBand x := by
  by_cases h : Null.bumpBand x = 0
  · rw [ann, h, mul_zero]
  have g := Null.bumpBand_support zero_lt_one (by rwa [div_one] : Null.bumpBand (x/1) ≠ 0)
  rw [abs_of_nonneg hx] at g
  rw [ann, Ramp.step_one (by rarith [g.1]), one_mul]

theorem ann_support {x} (h : ann x ≠ 0) : x ∈ Icc (1/2) 2 := by
  have hx : 0 ≤ x := le_of_not_gt fun e =>
    h (by rw [ann, Ramp.step_zero (by rarith [e]), zero_mul])
  rw [ann_pos hx] at h
  have g := Null.bumpBand_support zero_lt_one (by rwa [div_one] : Null.bumpBand (x/1) ≠ 0)
  rw [abs_of_nonneg hx, mul_one] at g
  exact Ioo_subset_Icc_self g

theorem ann_cut : RingCut ann :=
  ⟨(Ramp.step_smooth.comp (contDiff_const.mul contDiff_id)).mul Null.bumpBand_smooth,
    2, one_le_two, fun x h => by simpa only [mem_Icc, one_div] using ann_support h⟩

end

theorem zoom_radius {a : Mark} {r : ℝ} {x : S3} {ξ : V 3} {w : Set ℝ}
    (hr : 0 ≤ r) (hs : ∀ v, a x v ≠ 0 → rad v ∈ w)
    (h : zoom a r x ξ ≠ 0) : r * rad ξ ∈ w := by
  contrapose! h
  have e : (fun i : WaveIx => (a x (r • i.1.val • ξ) : ℂ)) = fun _ => 0 := by
    funext i
    refine Complex.ofReal_eq_zero.mpr (not_ne_iff.mp fun g => h ?_)
    simpa only [rad_smul, abs_of_nonneg hr, Sense.abs_val, one_mul] using hs _ g
  rw [zoom, e, Matrix.diagonal_zero]

theorem focus_off (χ : ℝ → ℝ) (a : Mark) (q : ℝ) (x ξ) (j i) (h : j ≠ i) :
    focus χ a q x ξ j i = 0 := by
  rw [focus, zoom, Matrix.smul_apply, Matrix.diagonal_apply_ne _ h, smul_zero]

theorem focus_diag (χ : ℝ → ℝ) (a : Mark) (q : ℝ) (x ξ) (j i : WaveIx) (h : j.1 = i.1) :
    focus χ a q x ξ j j = focus χ a q x ξ i i := by
  simp only [focus, zoom, Matrix.smul_apply, Matrix.diagonal_apply_eq, h]

theorem focus_hermitian (χ : ℝ → ℝ) (a : Mark) (q : ℝ) (x ξ) :
    (focus χ a q x ξ)ᴴ = focus χ a q x ξ := by
  simp [focus, zoom, Matrix.diagonal_conjTranspose]

  congr 2
  funext i
  exact Complex.conj_ofReal _

private theorem cape_focus [Null.CutAPI] (a : Mark) (q : ℝ) (x ξ) :
    ((cape (rad ξ) • 1) * focus ann a q x ξ) * (cape (rad ξ) • 1) = focus ann a q x ξ := by
  by_cases h : ann (rad ξ) = 0
  · rw [focus, h, zero_smul, mul_zero, zero_mul]
  · rw [cape_one (ann_support h), one_smul, one_mul, mul_one]

private theorem focus_rescale (a : Mark) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) (x ξ) :
    focus ann a q x ((p/q) • ξ) = ann (p * rad ξ / q) • zoom a p x ξ := by
  rw [focus, rad_smul, abs_of_nonneg (div_nonneg hp hq.le), div_mul_eq_mul_div]
  refine congrArg _ (congrArg Matrix.diagonal (funext fun i => ?_))
  rw [smul_comm i.1.val, smul_smul, mul_div_cancel₀ _ hq.ne']

/-! ## Elementary frequency geometry -/

section
variable [Request] [Design] [Moment]

/-- At most a fixed number of dyads in an octave range. -/
theorem octaves_card (k : ℕ) (p : ℝ) :
    (Null.dyads.filter fun q => p ≤ q * 2^k ∧ q ≤ p * 2^k).card ≤ k+k+1 := by
  let s := Null.dyads.filter fun q => p ≤ q * 2^k ∧ q ≤ p * 2^k
  change s.card ≤ _
  have hpow (x) (hx : x ∈ s) : ∃ i : ℕ, (2:ℝ)^i = x := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
    exact ⟨_, rfl⟩
  rcases s.eq_empty_or_nonempty with e | e
  · rw [e, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨x, hx, h⟩ := Finset.exists_min_image s id e
  obtain ⟨i, rfl⟩ := hpow x hx
  apply le_trans (b := (Finset.Icc i (i+k+k)).card) _ (by rw [Nat.card_Icc]; omega)
  apply Finset.card_le_card_of_surjOn (fun j => 2^j)
  intro y hy
  obtain ⟨j, rfl⟩ := hpow y hy
  refine ⟨_, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
  · exact (pow_le_pow_iff_right₀ one_lt_two).mp (h _ hy)
  · apply (pow_le_pow_iff_right₀ (one_lt_two : (1:ℝ) < 2)).mp
    rw [pow_add, pow_add]
    exact (Finset.mem_filter.mp hy).2.2.trans
      (mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hx).2.1 (by positivity))

variable [Null.CutAPI]

theorem ann_sum {z : ℝ} (hz : z ∈ Icc 1 (Null.overflow/2)) :
    ∑ q ∈ Null.dyads, ann (z/q) = 1 := by
  have z0 := zero_le_one.trans hz.1
  have ho : 0 < Null.overflow := by rarith [hz.1, hz.2]
  rw [Finset.sum_congr rfl (fun _ h => ann_pos (div_nonneg z0
      (zero_le_one.trans (Null.dyads_size h).1))), Null.bumpBand_sum hz.1]
  apply Null.bumpLow_eq_one
  rw [abs_of_nonneg (by positivity), div_le_one ho]
  rarith [hz.2]

end

private theorem cape_bounds {z q : ℝ} (hq : 0 < q) (h : cape (z/q) ≠ 0) :
    z ∈ Icc (q/4) (4*q) := by
  obtain ⟨h₁, h₂⟩ := cape_support h
  exact ⟨by simpa only [one_div, inv_mul_eq_div] using (le_div_iff₀ hq).mp h₁, (div_le_iff₀ hq).mp h₂⟩

private theorem pair_near {p q z : ℝ} (hp : 0 < p) (h : plate (z/p) ≠ 0)
    (hz : z ∈ Icc (q/4) (4*q)) : p ≤ q * 2^203 ∧ q ≤ p * 2^203 := by
  have h₁ := (le_div_iff₀ hp).mp (plate_support h).1
  have h₂ := (div_le_iff₀ hp).mp (plate_support h).2
  constructor <;> linarith only [h₁, h₂, hz.1, hz.2]

private theorem of_piece_get [Period] {q : ℝ} {a : Mark} {j i : Slot} (hq : 0 < q)
    (h : (piece q a).get j i ≠ 0) :
    slam j.1 ∈ Icc (q/4) (4*q) ∧ slam i.1 ∈ Icc (q/4) (4*q) ∧
      (rawMark q a).get j i ≠ 0 := by
  rw [piece_get, mul_ne_zero_iff, mul_ne_zero_iff, Complex.ofReal_ne_zero,
      Complex.ofReal_ne_zero] at h
  exact ⟨cape_bounds hq h.1.1, cape_bounds hq h.2, h.1.2⟩

variable [Request] [Design]

/-! ## Exact anchor sums -/

private def nearby [Moment] (p : ℝ) : Finset ℝ :=
  Null.dyads.filter fun q => p ≤ q * 2^203 ∧ q ≤ p * 2^203

section
variable [Moment] [Null.CutAPI] {p : ℝ} (hp : 0 < p)
include hp

private theorem anchor_sum (a : Mark) :
    ∑ q ∈ nearby p, anchor (piece q a) p = anchor (readMark a) p := by
  refine MatOp.ext fun j i => ?_
  simp only [readMark, MatOp.sum_get, anchor_get, Finset.sum_mul]
  refine Finset.sum_subset (Finset.filter_subset ..) fun q hq h => not_ne_iff.mp fun e => h ?_
  rw [mul_ne_zero_iff, Complex.ofReal_ne_zero] at e
  exact Finset.mem_filter.mpr ⟨hq, pair_near hp e.2
    (of_piece_get (zero_lt_one.trans_le (Null.dyads_size hq).1) e.1).2.1⟩

private theorem symbol_sum {a : Mark}
    (h : ∀ x ξ, a x ξ ≠ 0 → rad ξ ∈ Icc 1 (Null.overflow/2)) :
    ∑ q ∈ nearby p, (fun x ξ => ann (p * rad ξ / q) • focus plate a p x ξ)
      = focus plate a p := by
  funext x ξ
  simp only [Finset.sum_apply, ← Finset.sum_smul]
  by_cases e : focus plate a p x ξ = 0
  · rw [e, smul_zero]
  rw [focus, ← ne_eq, smul_ne_zero_iff] at e
  have hz := zoom_radius hp.le (h x) e.2
  rw [nearby, Finset.sum_subset (Finset.filter_subset _ Null.dyads) ?_, ann_sum hz, one_smul]
  intro q hq h
  refine not_ne_iff.mp fun v => h (Finset.mem_filter.mpr ⟨hq, pair_near (z := p * rad ξ)
    hp (by rw [mul_div_cancel_left₀ _ hp.ne']; exact e.1) ?_⟩)
  have w := cape_one (ann_support v)
  exact cape_bounds (zero_lt_one.trans_le (Null.dyads_size hq).1) (by rw [w]; exact one_ne_zero)

end

private theorem in_track [Moment] [Tempo] {hot : Bool} {t z y : ℝ}
    (hz0 : 0 ≤ z) (hz : z ∈ track hot 1000 t) (hl : z ≤ 10*y) (hr : y ≤ 10*z) :
    y ∈ track hot (10^6) t := by
  constructor
  · rarith [hz0, hz.1, hl]
  · rarith [hz0, hz.2, hr]

theorem track_upper [Moment] [Tempo] {hot : Bool} (h : BandRoom hot)
    {t z} (ht : t ∈ hours) (hz : z ∈ track hot (10^6) t) :
    z ∈ Icc (lo hot) (m⁻¹ ^ 2) := by
  have a := h.shift ht hz (q := z) (by norm_num)
  rw [band_eq] at a
  exact ⟨a.1, by rarith [a.2, h.high, sq_nonneg m⁻¹]⟩

theorem overflow_room [Scene] [Sparse] [Null.CutAPI] :
    Ev (2^100 * m⁻¹ ^ 2 ≤ Null.overflow/2) := by
  have h : Ev (2^100 * m⁻¹ ^ 2 ≤ m ^ (-10:ℝ)/2) := by price []
  exact h.mono fun g => g.trans (div_le_div_of_nonneg_right Null.overflow_size.1.le (by norm_num))

/-- Rim support condition (also used on the derivative). -/
def OnRim [Moment] [Tempo] (hot : Bool) (t : ℝ) (X : Tool) : Prop :=
  ∀ j i, X.get j i ≠ 0 →
    slam j.1 ∈ track hot (10 ^ 6) t ∧ slam i.1 ∈ track hot (10 ^ 6) t ∧
    slam j.1 ≤ 128 * slam i.1 ∧ slam i.1 ≤ 128 * slam j.1 ∧ j.2.1 = i.2.1

private theorem onRim_of [Moment] [Tempo] [Null.CutAPI]
    {hot : Bool} {t : ℝ} {a : Mark} (hs : ∀ x ξ, a x ξ ≠ 0 → rad ξ ∈ track hot 1000 t)
    (hoff : ∀ q ∈ Null.dyads, ∀ j i, (rawMark q a).get j i ≠ 0 → j.2 = i.2) :
    OnRim hot t (readMark a) := by
  intro j i h
  rw [readMark, MatOp.sum_get] at h
  obtain ⟨q, hq, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hq0 := zero_lt_one.trans_le (Null.dyads_size hq).1
  obtain ⟨hj, hi, e⟩ := of_piece_get hq0 h
  have v : ∃ x ξ, focus ann a q x ξ ≠ 0 := by
    by_contra! g
    exact e (by rw [rawMark, show focus ann a q = 0 from funext₂ g, map_zero]; rfl)

  obtain ⟨x, ξ, w⟩ := v
  rw [focus, smul_ne_zero_iff] at w
  have hz := zoom_radius hq0.le (hs x) w.2
  have hin {y} (hy : y ∈ Icc (q/4) (4*q)) : y ∈ track hot (10^6) t := by
    have b := ann_support w.1
    apply in_track (mul_nonneg hq0.le (rad_nonneg ξ)) hz
    · rarith [hy.1, mul_le_mul_of_nonneg_left b.2 hq0.le, hq0]
    · rarith [hy.2, mul_le_mul_of_nonneg_left b.1 hq0.le, hq0]
  exact ⟨hin hj, hin hi, by rarith [hj.2, hi.1, hq0], by rarith [hj.1, hi.2, hq0],
    congrArg Prod.fst (hoff q hq j i e)⟩

/-! ## One observable at one time -/

abbrev SignSym := Page.space.Sym WaveIx WaveIx

variable [Scene] [Pace]
  {hot thick : Bool} {r : ℝ} {t p q : Hy ℝ}

/-- Symbol input at a time. -/
structure Shot (hot thick : Bool) (r : ℝ) (k : ℕ) (t : Hy ℝ) (a : Hy Mark) : Prop where
  hour : Ev (t ∈ hours)
  support : Ev (∀ x ξ, a x ξ ≠ 0 → rad ξ ∈ track hot 1000 t)
  profile {q : Hy ℝ} (hq : Ev (1 ≤ q)) :
    Profile .space .base (cost thick r q) 1 16384 k (focus ann a q)

/-- Anchoring at a time with given level of regularity. -/
structure Face (hot thick : Bool) (r : ℝ) (k : ℕ) (t : Hy ℝ)
    (X : Hy Tool) (a : Hy Mark) : Prop where
  hour : Ev (t ∈ hours)
  support : Ev (OnRim hot t X)
  snap {p : Hy ℝ} (hp : Ev (1 ≤ p)) :
    Snap .space .base (cost thick r p) p 1 4096 k (anchor X p) (focus plate a p)

section
omit [Request] [Design] [Scene] [Pace]

private theorem snap_sum [HPeriod] [SnapAPI]
    {A : Hy ℝ} {k : ℕ} {X : Hy (ℝ → Tool)} {a : Hy (ℝ → SignSym)}
    {s : Hy (Finset ℝ)} {n : ℕ} (hs : Ev (s.card ≤ n))
    (h : ∀ q : Hy ℝ, Ev (q ∈ s) → Snap .space .base A p 1 4096 k (X q) (a q)) :
    Snap .space .base A p 1 4096 k (∑ q ∈ s, X q) (∑ q ∈ s, a q) := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases e : Ev (s = ∅)
    · exact Snap.zero.congr (e.mono fun g => by rw [g, Finset.sum_empty])
        (e.mono fun g => by rw [g, Finset.sum_empty])
    have ne := (ev_not.mpr e).mono Finset.nonempty_iff_ne_empty.mpr
    obtain ⟨q, hq⟩ := ev_exists.mp ne
    have hn := ev_const.mp ((ne.and hs).mono (fun t => t.1.card_pos.trans_le t.2))
    have he : Ev ((s.erase q).card ≤ n-1) := (hq.and hs).mono fun t => by
      rw [Finset.card_erase_of_mem t.1]
      exact Nat.sub_le_sub_right t.2 _
    have g := ih _ (by omega) he
      (fun r hr => h r (hr.mono fun t => Finset.mem_of_mem_erase t))
    exact ((h q hq).add g (by decide)).congr
      (hq.mono fun h => Finset.add_sum_erase _ _ h)
      (hq.mono fun h => Finset.add_sum_erase _ _ h)

end

namespace Shot

variable [Null.CutAPI] [SnapAPI]
  {k : ℕ} {a : Hy Mark} (h : Shot hot thick r k t a)
include h

private theorem off {q : Hy ℝ} (hq : Ev (q ∈ Null.dyads)) :
    Ev (∀ j i, (rawMark q a).get j i ≠ 0 → j.2 = i.2) := by
  have g := hq.mono (fun h => (Null.dyads_size h).1)
  filter_upwards [(h.profile g).quant_entry (by decide) g] with _ h j i e
  exact not_ne_iff.mp fun v => e
    (congrArg (fun A => A.get j.1 i.1) (h _ _ fun _ _ => focus_off _ _ _ _ _ _ _ v))

theorem rim : Ev (OnRim hot t (readMark a)) := by
  refine (h.support.and ?_).mono fun g => onRim_of g.1 g.2
  exact ev_forall.mpr fun _ => ev_imp.mpr (h.off)

variable [SpatAPI]

private theorem piece_snap (hq : Ev (1 ≤ q)) :
    Snap .space .base (cost thick r q) q 1 4160 k (piece q a) (focus ann a q) := by
  let r : SnapRange .base q 1 := .one hq
  have qnt := Snap.quant (n := 16320) (h.profile hq) r
  have e : Snap .space .base _ _ _ 4160 k (piece q a) _ :=
    (cape_cut.snap hq _).mul ((qnt.lower hq (by decide)).mul (cape_cut.snap hq _) r) r
  simp only [mul_one, one_mul] at e
  refine e.congr (.of_forall rfl) (.of_forall <| funext₂ fun x ξ => ?_)
  rw [← mul_assoc, cape_focus]

private theorem anchor_piece (hp : Ev (1 ≤ p)) (hn : Ev (q ∈ nearby p)) :
    Snap .space .base (cost thick r p) p 1 4096 k (anchor (piece q a) p)
      (fun x ξ => ann (p * rad ξ / q) • focus plate a p x ξ) := by
  have aux {y z : Hy ℝ} (hy : Ev (1 ≤ y)) (h : Ev (y ≤ z * 2^203)) : y ≲[.base] z := by
    simp_rw [mul_comm _ ((2:ℝ)^203)] at h
    exact .trans (.of_le (hy.mono (zero_le_one.trans)) h)
      (Budget.of_bound _ (.const_mul _ .rfl))
  have g := hn.mono Finset.mem_filter.mp
  have hq := g.mono fun h => (Null.dyads_size h.1).1
  have e : q ≐[.base] p := ⟨aux hq g.right.right, aux hp g.right.left⟩
  have c : cost thick r q ≲[.base] cost thick r p := by
    apply Budget.Bound.mul .rfl
    cases thick
    · exact .rfl
    · exact e.1
  have b := ((h.piece_snap hq).rescale hq hp e (by decide)).mono c
  have b' := Snap.mul (n := 4096) b (plate_cut.snap hp _) (.one hp)
  simp only [mul_one] at b'
  refine b'.congr (.of_forall rfl) ?_
  filter_upwards [hp, hq] with i hp hq
  refine funext₂ fun x ξ => ?_
  rw [focus_rescale _ _ _ (zero_le_one.trans hp) (zero_lt_one.trans_le hq),
    smul_mul_assoc, mul_smul_comm, mul_one, focus]

theorem face [Sparse] [Timing] : Face hot thick r k t (readMark a) a := by
  refine ⟨h.hour, h.rim, fun {p} hp => ?_⟩
  refine (snap_sum (.of_forall (octaves_card 203 p))
    (X := fun q => anchor (piece q a) p)
    (a := fun q x ξ => ann (p * rad ξ / q) • focus plate a p x ξ)
    (fun _ hq => h.anchor_piece hp hq)).congr ?_ ?_
  · exact hp.mono fun hp => anchor_sum (zero_lt_one.trans_le hp) _
  · filter_upwards [hp, h.support, h.hour, bandRoom hot, overflow_room] with i hp hs ht hr e
    apply symbol_sum (zero_lt_one.trans_le hp)
    intro x ξ h
    have g : rad ξ ≤ 10 * rad ξ := by rarith [rad_nonneg ξ]
    have z := track_upper hr ht (in_track (rad_nonneg _) (hs _ _ h) g g)
    refine ⟨(le_trans (by norm_num) hr.low).trans z.1, z.2.trans ?_⟩
    exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ one_le_two)).trans e

end Shot

/-! ## Time differentiation

Obtain exact differentiation from weak kernel estimates for the
Taylor remainder. Here we work piece-by-piece and entry-by-entry,
so no need for the rate to be good.
-/

section
omit [Request] [Design] [Scene] [Pace]
open Filter Topology Asymptotics

private theorem ev_isBigO {s : Hy (Set ℝ)} {A : Hy ℝ} {e : Hy (ℝ → ℂ)}
    {d : Hy (ℝ → ℝ)}
    (h : ∀ u : Hy ℝ, Ev (u ∈ s) → ‖e u‖ ≲[.base] A * d u) :
    Ev (e =O[𝓝[s] t] d) := by
  obtain ⟨C, _, _, f⟩ := Budget.uniform .base (fun u => u ∈ s)
    (fun u => ‖e u‖) (fun u => A * d u) h
  filter_upwards [f] with _ f
  refine isBigO_iff.mpr ⟨C * |A|, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  simpa only [Real.norm_eq_abs, mul_assoc, abs_mul, abs_norm] using f u hu

private theorem tendsto_zero_sub (s : Set ℝ) (t : ℝ) :
    Tendsto (fun u => u-t) (𝓝[s] t) (𝓝 0) := by
  exact tendsto_sub_nhds_zero_iff.mpr (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

private theorem ev_deriv {s : Hy (Set ℝ)} {A : Hy ℝ} {f g : Hy (ℝ → ℂ)}
    (hf : ∀ u : Hy ℝ, Ev (u ∈ s) → ‖f u - f t - (u-t) • g t‖ ≲[.base] A * (u-t)^2)
    (hg : ∀ u : Hy ℝ, Ev (u ∈ s) → ‖g u - g t‖ ≲[.base] A * |u-t|) :
    Ev (HasDerivWithinAt f (g t) s t ∧ ContinuousWithinAt g s t) := by
  filter_upwards [ev_isBigO (e := fun u => f u - f t - (u-t) • g t) (t := t)
      (d := fun u => (u-t)^2) hf,
    ev_isBigO (e := fun u => g u - g t) (t := t) (d := fun u => |u-t|) hg] with _ hf hg
  have e := tendsto_zero_sub s t
  exact ⟨hasDerivWithinAt_iff_isLittleO.mpr (hf.trans_isLittleO
      ((isLittleO_pow_id (by decide : 1 < 2)).comp_tendsto e)),
    tendsto_sub_nhds_zero_iff.mp (hg.trans_tendsto (by simpa using e.abs))⟩

end

omit [Pace] in
private theorem quant_bound [SnapAPI] [KernelAPI] (j i : Hy Slot)
    (hq : Ev (1 ≤ q)) (a : Hy SignSym) {A : Hy ℝ}
    (hf : ∀ x : Hy S3, Fleet .base A 16384 (a x))
    (hc : Ev (Continuous (Function.uncurry a))) :
    ‖(snapQuant .space q a).get j i‖ ≲[.base] A := by
  have s := Swift.swift_quant (n := 16352) (a := a) hf hc (.of_forall trivial) hq

  simpa using (s.omb (hq.mono <| lt_of_lt_of_le zero_lt_one) (by decide)).get_le j i

variable {a da : Hy (ℝ → Mark)}

private theorem differentiate [SnapAPI] [KernelAPI] (hq : Ev (1 ≤ q))
    (h : Focused thick r a da q ann)
    (ht : Ev (t ∈ hours)) (j i : Hy Slot) :
    Ev (HasDerivWithinAt (fun u => (rawMark q (a u)).get j i)
      ((rawMark q (da t)).get j i) hours t ∧
      ContinuousWithinAt (fun u => (rawMark q (da u)).get j i) hours t) := by
  apply ev_deriv (g := fun u => (rawMark q (da u)).get j i) (A := cost thick r q)
  · intro u hu
    have g := quant_bound j i hq
      (focus ann (a u) q - focus ann (a t) q - (u-t) • focus ann (da t) q)
      (h.time t u ht hu) (by
        filter_upwards [(h.profile u hu).cont, (h.profile t ht).cont, (h.profile' t ht).cont]
          with _ f g v
        exact (f.sub g).sub (v.const_smul (u-t)))
    simp only [map_sub, LinearMap.map_smul_of_tower] at g
    exact g
  · intro u hu
    have g := quant_bound j i hq (focus ann (da u) q - focus ann (da t) q)
      (h.time' t u ht hu) (by
        filter_upwards [(h.profile' u hu).cont, (h.profile' t ht).cont] with _ f g
        exact f.sub g)
    simp only [map_sub] at g
    exact g

variable [WGeo.Yard]

/-- Lens data, with derivative specified. -/
structure Shoot (hot thick : Bool) (r : ℝ) (a da : Hy (ℝ → Mark)) : Prop where
  law : Ev (RayLaw hot a da)
  frame {p : Hy ℝ} (hp : Ev (1 ≤ p)) {χ} (hχ : RingCut χ) : Focused thick r a da p χ

theorem shoot (h : Lens hot thick r a) : ∃ da : Hy (ℝ → Mark), Shoot hot thick r a da := by
  obtain ⟨da, l, g⟩ := h
  refine ⟨da, l, fun {_} hp {_} hχ => g _ hp _ hχ.smooth ?_⟩
  obtain ⟨L, hL, f⟩ := hχ.supp
  exact ⟨L, zero_lt_one.trans_le hL, fun x hx => by rw [one_div]; exact f x hx⟩

def rolling [UIdx] (a : ℝ → Mark) (t : ℝ) : Tool := readMark (a t)

namespace Shoot

variable [SnapAPI] [KernelAPI] [Null.CutAPI]
  (h : Shoot hot thick r a da)
include h

theorem entry (ht : Ev (t ∈ hours)) (j i : Hy Slot) :
    Ev (HasDerivWithinAt (fun u => (rolling a u).get j i)
      ((rolling da t).get j i) hours t ∧
      ContinuousWithinAt (fun u => (rolling da u).get j i) hours t) := by
  have g : Ev (∀ q ∈ Null.dyads,
      HasDerivWithinAt (fun u => (rawMark q (a u)).get j i)
        ((rawMark q (da t)).get j i) hours t ∧
        ContinuousWithinAt (fun u => (rawMark q (da u)).get j i) hours t) := by

    refine ev_forall.mpr fun q => ev_imp.mpr fun g => ?_
    have hq := g.mono (fun h => (Null.dyads_size h).1)
    exact differentiate hq (h.frame hq ann_cut) ht j i
  filter_upwards [g] with _ g
  simp only [rolling, readMark, MatOp.sum_get, piece_get]
  exact ⟨.fun_sum fun q hq => ((g q hq).1.const_mul _).mul_const _,
    tendsto_finsetSum _ fun q hq => ((g q hq).2.const_mul _).mul_const _⟩

theorem deriv : Ev (MatDeriv hours (rolling a) (rolling da)) :=
  ev_forall.mpr fun j => ev_forall.mpr fun i => ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
    (h.entry ht j i).left

private theorem cont' :
    Ev (∀ j i, ContinuousOn (fun t => (rolling da t).get j i) hours) :=
  ev_forall.mpr fun j => ev_forall.mpr fun i => ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
    (h.entry ht j i).right

variable [SpatAPI] [Sparse] [Timing]

omit [KernelAPI] in
theorem face (ht : Ev (t ∈ hours)) :
    Face hot thick r 2 t (rolling a t) (a t) :=
  Shot.face ⟨ht, (h.law.and ht).mono (fun g _ _ e => g.1.support t g.2 _ _ (.inl e)),
    fun hq => (h.frame hq ann_cut).profile t ht⟩

omit [KernelAPI] in
theorem face' (ht : Ev (t ∈ hours)) :
    Face hot thick r 1 t (rolling da t) (da t) :=
  Shot.face ⟨ht, (h.law.and ht).mono (fun g _ _ e => g.1.support t g.2 _ _ (.inr e)),
    fun hq => (h.frame hq ann_cut).profile' t ht⟩

theorem rim : Ev (Rim hot (rolling a)) :=
  (h.deriv.and (show Ev (∀ t ∈ hours, OnRim hot t (rolling a t)) from
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => (h.face ht).support)).mono fun g =>
    ⟨fun j i t ht => (g.1 j i t ht).continuousWithinAt, g.2⟩

theorem rim' : Ev (Rim hot (rolling da)) :=
  (h.cont'.and (show Ev (∀ t ∈ hours, OnRim hot t (rolling da t)) from
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => (h.face' ht).support)).mono fun g =>
    ⟨g.1, g.2⟩

theorem probe [BaseAPI] : Ev (Probe hours arena (rolling a) (rolling da)) := by
  classical
  filter_upwards [h.rim, h.rim', h.deriv, bandRoom hot] with _ r s d b
  refine ⟨fun t ht => ?_, rim_columns b r, rim_columns b s, d⟩
  constructor
  · refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
    funext j
    refine not_ne_iff.mp fun e => ?_
    obtain ⟨i, g, f⟩ := Null.exists_of_ap_ne e
    exact f (by rw [Pi.sub_apply, projOp_apply, ite_eq_left (b.in_track ht (r.support t ht j i g).2.1),
      sub_self])
  · refine LinearMap.ext fun x => funext fun j => ?_
    rw [LinearMap.comp_apply, projOp_apply]
    split
    · rfl
    · rename_i e
      symm
      refine not_ne_iff.mp fun g => ?_
      obtain ⟨i, g, -⟩ := Null.exists_of_ap_ne g
      exact e (b.in_track ht (r.support t ht j i g).1)

end Shoot

end

section

open Micro hiding zoom
open RM Ultra Years Lamp Cups Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## The smaller symbol near a focus

For order-one observables, we need the gain from the vanishing
factor in the symbol to carry over to the operator. We multiply
by the Lipschitz weight `R / tag` near a focus and cash in a whole
factor `R` in size at the expense of base variation rate `R⁻¹`.
-/

section

theorem tag_lip (R : ℝ) (x y : S3) : |tag R x - tag R y| ≤ dist x y :=
  (abs_max_sub_max_le_max ..).trans (max_le (by simp)
    ((abs_norm_sub_norm_le ..).trans (by
      rw [← dist_eq_norm]
      exact (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist x.val y.val i.castSucc)))

variable {R : ℝ} (h : 0 < R)
include h

theorem tag_pos (x : S3) : 0 < tag R x := h.trans_le (le_max_left ..)

theorem weight_continuous : Continuous (weight R) :=
  continuous_const.div
    (LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul
      fun x y => by simpa [Real.dist_eq] using tag_lip R x y))
    (fun x => (tag_pos h x).ne')

theorem weight_pos (x) : 0 < weight R x := div_pos h (tag_pos h x)

theorem weight_le (x) : weight R x ≤ 1 :=
  (div_le_one (tag_pos h x)).mpr (le_max_left ..)

theorem weight_tag (x) : weight R x * tag R x = R := div_mul_cancel₀ _ (tag_pos h x).ne'

theorem weight_eq {x : S3} (hx : ‖imQ x.val‖ ≤ R) : weight R x = 1 := by
  rw [weight, tag, max_eq_left hx, div_self h.ne']

theorem weight_lip (x y) : |weight R x - weight R y| * tag R y ≤ dist x y := by
  rw [← abs_of_pos (tag_pos h y), ← abs_mul, sub_mul, weight_tag h y]
  nth_rw 3 [← weight_tag h x]
  rw [← mul_sub, abs_mul, abs_of_pos (weight_pos h x), abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le h x)).trans (tag_lip R x y)

end

/-- Real multiplication pairing with the observable on either side. -/
def tagOp (R : ℝ) : Tool := sscalarOp fun x => weight R x

theorem tagOp_dag (R : ℝ) : (tagOp R)† = tagOp R := by
  rw [tagOp, dag_sscalarOp]; simp

private theorem weight_bound {R : Hy ℝ} (h : Ev (0 < R)) (x : Hy S3) :
    weight R x ≲[.base] 1 :=
  .of_le (h.mono fun h => (weight_pos h x).le) (h.mono fun h => weight_le h x)

theorem same_fee {b : Budget} {x y : Hy ℝ} (h : Ev (x = y)) : x ≲[b] y :=
  .of_abs_le (h.mono fun h => h ▸ le_rfl)

private theorem weighted_profile [HPeriod]
    {A R : Hy ℝ} {s : Hy SignSym} {n : ℕ} (hR : Ev (0 < R))
    (h : Profile .space .base A 1 n 1 s)
    (hg : ∀ x : Hy S3, Fleet .base (A * tag R x) n (s x)) :
    Profile .space .base (A * R) R⁻¹ n 1 (fun x => weight R x • s x) := by
  refine ⟨fun x => ?_, fun x y => ?_, fun h => by omega, fun h => by omega⟩
  · exact ((hg x).const_smul .rfl).mono (same_fee (hR.mono fun h =>
      by rw [mul_left_comm, weight_tag h]))
  · have hw : (weight R x - weight R y) * (A * tag R y) ≲[.base] A * dist x y := by
      refine (same_fee (.of_forall (mul_left_comm ..))).trans ?_
      refine .mul .rfl (.of_abs_le (hR.mono fun h => ?_))
      rw [abs_mul, abs_of_pos (tag_pos h y), abs_of_nonneg dist_nonneg]
      exact weight_lip h x y
    have l := (h.lip x y).const_smul (weight_bound hR x)
    simp only [one_mul, mul_one] at l
    have e := l.add (((hg y).const_smul .rfl).mono hw)
    refine (e.congr (.of_forall ?_)).mono (same_fee (hR.mono fun h =>
      by rw [mul_inv_cancel_right₀ h.ne']))
    intro _; rw [smul_sub, sub_smul]; abel

private theorem tag_left [HPeriod] [SnapAPI]
    {A p R : Hy ℝ} {s : Hy SignSym} {X : Hy Tool}
    (r : SnapRange .base p R⁻¹) (hR : Ev (0 < R))
    (h : Snap .space .base A p 1 2096 1 X s)
    (hg : ∀ x : Hy S3, Fleet .base (A * tag R x) 2096 (s x)) :
    Snap .space .base (A * R) p R⁻¹ 2080 1
      (tagOp R ⊚ X) (fun x => weight R x • s x) := by
  let μ : Hy (S3 → ℂ) := fun x => weight R x
  have e : Ev ((fun x ξ => μ x • s x ξ) = fun x => weight R x • s x) :=
    .of_forall <| funext₂ fun x ξ => Complex.coe_smul _ _
  refine (h.of_multiply (n := 2080) (.one r.hp) r (μ := μ)
    (hR.mono fun h => Complex.continuous_ofReal.comp (weight_continuous h))
    (.of_forall trivial) ?_ ?_).congr (.of_forall rfl) e
  · exact ((weighted_profile hR h.profile hg).lower (by decide)).congr (e.mono Eq.symm)
  · intro x
    simp only [μ, Complex.norm_real, Real.norm_eq_abs, mul_one]
    refine ((weight_bound hR x).abs.mul .rfl).trans (same_fee (hR.mono fun h => ?_))
    rw [one_mul, mul_inv_cancel_right₀ h.ne']

/-- Pair of estimates with the weight inserted in either position. -/
def Tagged [HPeriod] (A p R : Hy ℝ) (X : Hy Tool) (s : Hy SignSym) : Prop :=
  Snap .space .base (A * R) p R⁻¹ 2048 1
      (tagOp R ⊚ X) (fun x => weight R x • s x) ∧
  Snap .space .base (A * R) p R⁻¹ 2048 1
      (X ⊚ tagOp R) (fun x => weight R x • s x)

private theorem tagged_of [HPeriod] [SnapAPI]
    {A p R : Hy ℝ} {s : Hy SignSym} {X : Hy Tool}
    (r : SnapRange .base p R⁻¹) (hR : Ev (0 < R))
    (h : Snap .space .base A p 1 2128 1 X s)
    (hg : ∀ x : Hy S3, Fleet .base (A * tag R x) 2096 (s x))
    (hh : Ev (∀ x ξ, (s x ξ)ᴴ = s x ξ)) : Tagged A p R X s := by
  refine ⟨(tag_left r hR (h.lower r.hp (by decide)) hg).lower r.hp (by decide), ?_⟩
  have g := (h.dag (n := 2096) (.one r.hp)).congr (.of_forall rfl) (hh.mono fun e => funext₂ e)
  refine ((tag_left r hR g hg).dag r).congr (.of_forall ?_) (hh.mono fun e => funext₂ fun x ξ => ?_)
  · intro _
    rw [MatOp.dag_mul, MatOp.dag_dag, tagOp_dag]
  · rw [Pi.smul_apply, Matrix.conjTranspose_smul, star_trivial, e]

variable [Request] [Design]

def byPole [Moment] (t p R : ℝ) : Prop :=
  1 ≤ p * R ∧ R ≤ 1 ∧ Optic.A ≤ R ∧ |Real.sin t| ≤ R

variable [Scene] {t p R : Hy ℝ}

theorem pole_pos (h : Ev (byPole t p R)) : Ev (0 < R) :=
  h.mono fun g => Optic.A_pos.trans_le g.2.2.1

theorem pole_snapRange (hp : Ev (1 ≤ p)) (h : Ev (byPole t p R)) :
    SnapRange .base p R⁻¹ := by
  have g := pole_pos h
  exact ⟨hp, (g.and h).mono fun e => (one_le_inv₀ e.1).mpr e.2.2.1,
    .of_le (g.mono fun g => (inv_pos.mpr g).le)
      ((g.and h).mono fun e => by rw [← one_div]; exact (div_le_iff₀ e.1).mpr e.2.1)⟩

private theorem tag_size (h : Ev (byPole t p R)) (x : Hy S3) :
    Optic.A + |Real.sin t| + ‖imQ x.val‖ ≲[.base] tag R x := by
  refine .trans (.of_le (.of_forall (add_nonneg (add_nonneg Optic.A_pos.le (abs_nonneg _))
    (norm_nonneg _))) ?_) (Budget.of_bound _ (Bound.const_mul 3 .rfl))
  filter_upwards [h] with _ h
  unfold tag
  rarith [h.2.2.1, h.2.2.2, le_max_left R ‖imQ x.val‖, le_max_right R ‖imQ x.val‖]

variable [Pace] [WGeo.Yard]
  {hot thick : Bool} {r : ℝ} {a da : Hy (ℝ → Mark)}

/-! ## The stamps

Full properties to be used in the commutator argument.
Besides the public anchoring properties, we keep track of
the derivative as an observable and of transport.
-/

/-- Observable and derivative, anchored with transported principals. -/
structure Stamp (hot thick : Bool) (r : ℝ)
    (X Y : Hy (ℝ → Tool)) (a da : Hy (ℝ → Mark)) : Prop where
  law : Ev (RayLaw hot a da)
  rim : Ev (Rim hot X)
  probe : Ev (Probe hours arena X Y)
  face {t : Hy ℝ} (ht : Ev (t ∈ hours)) :
    Face hot thick r 2 t (X t) (a t)
  face' {t : Hy ℝ} (ht : Ev (t ∈ hours)) :
    Face hot thick r 1 t (Y t) (da t)
  tagged (h : thick = true) {t p R : Hy ℝ} (ht : Ev (t ∈ hours)) (hp : Ev (1 ≤ p))
      (hR : Ev (byPole t p R)) :
    Tagged (cost thick r p) p R (anchor (X t) p) (focus plate (a t) p)

/-- The construction provides such stamps. -/
class StampAPI [Cups] : Prop where
  stamp {hot thick : Bool} {r : ℝ} {a : Hy (ℝ → Mark)} (h : Lens hot thick r a) :
    ∃ (da : Hy (ℝ → Mark)) (Y : Hy (ℝ → Tool)),
      Stamp hot thick r (fun t => reader (a t)) Y a da

variable [SnapAPI]

section

variable [Sparse] [Timing] [KernelAPI] [BaseAPI] [Null.CutAPI] [SpatAPI]

theorem Shoot.stamp (h : Shoot hot thick r a da) :
    Stamp hot thick r (rolling a) (rolling da) a da where
  law := h.law
  probe := h.probe
  rim := h.rim
  face := h.face
  face' := h.face'
  tagged eth _ _ _ ht hp hR :=
    tagged_of (pole_snapRange hp hR) (pole_pos hR)
      (((h.face ht).snap hp).adjust hp .rfl .rfl (by decide) (by decide))
      (fun x => (((h.frame hp plate_cut).near eth _ ht x).lower (by decide)).mono
        (.mul .rfl (tag_size hR x)))
      (.of_forall <| focus_hermitian _ _ _)

attribute [local instance] cups in
theorem provideStamp : StampAPI where
  stamp h := by
    obtain ⟨_, g⟩ := shoot h
    exact ⟨_, _, g.stamp⟩

end

variable [Cups] [StampAPI]

theorem anchored (h : Lens hot thick r a) :
    Anchored hot thick r (fun t => reader (a t)) a := by
  obtain ⟨_, _, g⟩ := StampAPI.stamp h
  exact ⟨g.rim,
    fun _ _ ht hp => ((g.face ht).snap hp).adjust hp .rfl .rfl (by decide) (by decide),
    fun eth _ _ _ ht hp hR => (g.tagged eth ht hp hR).1⟩

theorem provideCupsAPI [LensAPI] : CupsAPI where
  j hot f hf := anchored (LensAPI.j hot f hf)
  y f hf := anchored (LensAPI.y f hf)
  z hot a i := anchored (LensAPI.z hot a i)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Para.provideStamp
  SmoothBranching.ADS.Front.Para.provideCupsAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para
