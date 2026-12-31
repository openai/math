module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.DiagDiagonalAngles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsExpose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Pairing rule

A consequence of demodulation at moving frame labels and concentration
of wave amplitudes near the TT projection. If the amplitude pairing is,
on the ray, the standard weighted amplitude pairing (with TT inserted)
times a suitable test `H`, then the physical pairing is approximately
the density applied to `H`, integrated on the time strip.
Compare ADS Xray on diagonal replacement.

* `Instruction`, `Reads`: the symbolic readings.
* `scan`: density applied to `H`.
* `ScanTest.tt_err`: low cost in inserting TT.
* `ScanTest.matchPair`: the pairing rule.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Auction

open Ultra Micro RM Years Front Action Matrix
open scoped Matrix.Norms.Elementwise ComplexConjugate Topology
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

/-! ## Root-line contractions

When pairing a pair of letters on opposite labels it is convenient to reverse
the sense index on the second wave slot. -/

def opposite (v : Arr WaveIx) : Arr WaveIx :=
  fun i => v (-i.1, i.2)

/-- Sent amplitudes have this form, taking an amplitude on the wave
space and outputting one on an index type `I`. Unlike the physical
operators, some of the symbol calculations will be exact. -/
abbrev Instruction (I : Type) := ESU → V 4 → Arr WaveIx → Arr I

namespace Instruction

variable {I J : Type}

def start [StagePt] [KitSym] (a : FSym RawIx I) : Instruction I :=
  fun y ζ v => (Turn.plain.waveSym a y ζ) *ᵥ v

def thenMul [Fintype I] (f : Instruction I) (c : FSym I J) : Instruction J :=
  fun y ζ v => c y ζ *ᵥ f y ζ v

end Instruction

/-- Pairing two letters by these instructions reads off a weight on the
direction and the projected pairing. This relation says which weight. -/
def Reads {I : Type} [Fintype I] [StagePt] (p q : ℝ) (f g : Instruction I)
    (H : ESU → S2 → ℂ) : Prop :=
  ∀ (y : ESU) (s : Sense) (u : V 3), u ≠ 0 →
    let ζ := rootCov (solderMetric (bothSolder pump y)) s u
    rad ζ ≤ 2 * rad u →
    0.9 * rad u ≤ -(s.val * ζ 0) →
    ∀ v w, f y ζ v ⬝ᵥ g y (-ζ) w =
      bandWeight p q s y.1 y.2 u •
        (((singleTT s u *ᵥ v) ⬝ᵥ opposite w) * H y (direction s u))

theorem reverse_mul (x : Arr Ix.State) (a : Matrix Ix.State WaveIx ℂ) (w : Arr WaveIx) :
    x ⬝ᵥ (barFiber a *ᵥ w) = (aᴴ *ᵥ x) ⬝ᵥ opposite w := by
  have hm : barFiber a *ᵥ w = (aᴴ)ᵀ *ᵥ opposite w := by
    funext j
    simp only [mulVec, dotProduct]
    apply Fintype.sum_equiv (Equiv.mk Swap.rev Swap.rev Swap.involutive Swap.involutive)
    intro i
    change star (a j (Swap.rev i)) * w i =
      star (a j (Swap.rev i)) * w (Swap.rev (Swap.rev i))
    rw [Swap.involutive]
  rw [hm, dotProduct_mulVec, vecMul_transpose]

open MeasureTheory
open scoped Real

/-- Density reading at time `t`. -/
def scan [StagePt] [Period] (r : Rake) (p q : ℝ) (v w : Wave) (H : ESU → S2 → ℂ)
    (t : ℝ) : ℂ :=
  densityPair r p q v w t (fun z => H (t,z.1) z.2)

def look [StagePt] [Period] [RakePt] (P R tc p q : ℝ)
    (x y : RunField) (H : ESU → S2 → ℂ) : ℂ :=
  ∫ t in dTime R tc, scan (rake P R tc) p q (wavePart x) (wavePart y) H t

section Letter
variable [Period] [RakePt] [StagePt]
variable (P R tc : ℝ)

namespace Instruction

variable {I J : Type}

/-- Follow the instruction on the frame labels. -/
def send (f : Instruction I) (x : RunField) : Mail P R tc I :=
  fun t s j =>
    let r := rake P R tc
    f (r.site t s j) (r.cov t s j)
      (rawMail P R tc (wavePart x) t s j)

theorem start_send [KitSym] (a : FSym RawIx I) (x : RunField) :
    (start a).send P R tc x = Turn.plain.send P R tc a x := rfl

theorem thenMul_send [Fintype I] (f : Instruction I) (c : FSym I J) (x : RunField) :
    (f.thenMul c).send P R tc x = carry c (f.send P R tc x) := rfl

end Instruction

def stamp (p q : ℝ) (H : ESU → S2 → ℂ) (t : ℝ) (s : Sense)
    (j : Fin (rake P R tc).n) : ℂ :=
  let r := rake P R tc
  bandWeight p q s t (r.pos t s j) (r.freq t s j) •
    H (r.site t s j) (direction s (r.freq t s j))

theorem scan_sum (p q : ℝ) (v w : Wave) (H : ESU → S2 → ℂ) (t : ℝ) :
    scan (rake P R tc) p q v w H t =
      ∑ s, ∑ j, stamp P R tc p q H t s j *
        (rawMail P R tc v t s j ⬝ᵥ opposite (rawMail P R tc w t (-s) j)) := by
  unfold scan densityPair
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  symm
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single s]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [rawMail, opposite, ite_true, stamp]
    rw [smul_mul_assoc, mul_comm (H ..)]
  · intro u _ hus
    simp only [rawMail, hus, ite_false, zero_mul, Finset.sum_const_zero]
  · simp

variable {P R tc}

theorem scan_swap (h : GoodLabels P R tc (rake P R tc)) (p q : ℝ) (v w : Wave)
    (H : ESU → S2 → ℂ) (t : ℝ) :
    scan (rake P R tc) p q v w H t = scan (rake P R tc) q p w v H t := by
  unfold scan densityPair
  let neg (l : (rake P R tc).Label) : (rake P R tc).Label := (l.1, -l.2.1, l.2.2)
  have hn (l) : neg (neg l) = l := by simp only [neg, Sense.neg_neg]
  refine Fintype.sum_equiv ⟨neg, neg, hn, hn⟩ _ _ fun l => ?_
  obtain ⟨j, s, i⟩ := l
  simp only [neg, Equiv.coe_fn_mk, h.pos_neg, h.freq_neg, direction_neg, Sense.neg_neg,
    bandWeight, WGeo.Ray.rootCov_neg, rad_neg]
  rw [mul_right_comm, mul_comm (((rake P R tc).coeff v t).ofLp _)]

theorem look_swap (h : GoodLabels P R tc (rake P R tc)) (p q : ℝ) (x y : RunField)
    (H : ESU → S2 → ℂ) :
    look P R tc p q x y H = look P R tc q p y x H := by
  rw [look, look, funext (scan_swap h p q _ _ H)]

variable {I : Type} [Fintype I] {p q : ℝ} {f g : Instruction I} {H : ESU → S2 → ℂ}

def readLetter (b c : Mail P R tc I) (t : ℝ) : ℂ :=
  ∑ s, ∑ j, b t s j ⬝ᵥ c t (-s) j

/-- Full-covector TT on a letter. -/
def marked (u : Mail P R tc WaveIx) : Mail P R tc WaveIx :=
  fun t s j => singleTT s ((rake P R tc).freq t s j) *ᵥ u t s j

theorem Reads.eq (h : Reads p q f g H) (hl : GoodLabels P R tc (rake P R tc))
    (x y : RunField) (t : ℝ) :
    readLetter (f.send P R tc x) (g.send P R tc y) t =
      ∑ s, ∑ j, stamp P R tc p q H t s j *
        (marked (rawMail P R tc (wavePart x)) t s j ⬝ᵥ
          opposite (rawMail P R tc (wavePart y) t (-s) j)) := by
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Instruction.send, hl.cov_neg, Rake.site, hl.pos_neg]
  unfold Rake.cov
  rw [h _ s _ (hl.freq_ne t s j) (hl.cov_cmp ..).2 (hl.time_cmp ..).1,
    stamp, smul_mul_assoc, mul_comm _ (H ..)]
  rfl

omit [StagePt] [Period] in
theorem readLetter_cont {b c : Mail P R tc I}
    (hb : ContinuousOn b (dTime R tc)) (hc : ContinuousOn c (dTime R tc)) :
    ContinuousOn (readLetter b c) (dTime R tc) := by
  unfold readLetter dotProduct
  unfold Mail Arr at b c
  fun_prop

theorem scan_cont [CutAPI] (hl : GoodLabels P R tc (rake P R tc)) {v w : Wave}
    (hv : ContinuousOn ((rake P R tc).coeff v) (dTime R tc))
    (hw : ContinuousOn ((rake P R tc).coeff w) (dTime R tc))
    (hh : Continuous (Function.uncurry H)) :
    ContinuousOn (scan (rake P R tc) p q v w H) (dTime R tc) := by
  unfold scan densityPair
  refine continuousOn_finsetSum _ fun l _ => ?_
  let r := rake P R tc
  let j := l.1
  let s := l.2.1
  have ha : Continuous fun t => direction s (r.freq t s j) :=
    continuous_iff_continuousAt.mpr fun t =>
      (direction_cont s (hl.freq_ne t s j)).comp (f := fun t => r.freq t s j)
        (hl.freq_cont s j).continuousAt
  have hc (p : ℝ) : Continuous fun t => bumpBand (rad (r.cov t s j) / p) :=
    bumpBand_smooth.continuous.comp ((continuous_rad.comp (hl.cov_cont s j)).div_const _)
  have e₁ : ContinuousOn (fun t => (r.coeff v t).ofLp l) (dTime R tc) := by
    dsimp only [r]; fun_prop
  have e₂ : ContinuousOn (fun t => (r.coeff w t).ofLp (l.1, -l.2.1, l.2.2)) (dTime R tc) := by
    dsimp only [r]; fun_prop
  exact ((((continuous_rad.comp (hl.freq_cont s j)).div_const 2).mul (hc p)).mul
    (hc q)).continuousOn.smul ((e₁.mul e₂).mul
      (hh.comp ((continuous_id.prodMk (hl.pos_cont s j)).prodMk ha)).continuousOn)

private def tally {J : Type} [Fintype J] (u : J → Arr WaveIx) : ℝ := √(∑ j, ‖u j‖ ^ 2)

omit [Period] [RakePt] [StagePt] in
private theorem tally_bound {J : Type} [Fintype J] (u v : J → Arr WaveIx)
    {s : J → ℂ} {a : ℝ} (ha : 0 ≤ a) (hs : ∀ j, ‖s j‖ ≤ a) :
    ‖∑ j, s j * (u j ⬝ᵥ opposite (v j))‖ ≤ a * Fintype.card WaveIx * (tally u * tally v) := by
  have hd (j : J) : ‖u j ⬝ᵥ opposite (v j)‖ ≤ Fintype.card WaveIx * (‖u j‖ * ‖v j‖) := by
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const, dotProduct]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_mul]
    unfold opposite
    exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)
      (norm_nonneg _) (norm_nonneg _)
  unfold tally
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt ..) (by positivity))
  rw [Finset.mul_sum]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (hs j) (hd j) (norm_nonneg _) ha

omit [StagePt] in
private theorem raw_tally_le (v : Wave) (t : ℝ) (s : Sense)
    {c : (rake P R tc).Label → ℝ}
    (hc : ∀ l, ‖(rake P R tc).coeff v t l‖ ≤ c l) :
    tally (rawMail P R tc v t s) ≤ √(∑ l, c l ^ 2) := by
  rw [Fintype.sum_prod_type]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  rw [rawMail]
  split
  · refine (hc (j,i)).trans ?_
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => c (j,i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  · rw [norm_zero]; positivity

omit [Period] in
theorem stamp_le [CutAPI] (hl : GoodLabels P R tc (rake P R tc)) {t : ℝ}
    (ht : t ∈ dTime R tc) (p q : ℝ) (H : ESU → S2 → ℂ)
    {A : ℝ} (hh : ∀ y n, ‖H y n‖ ≤ A)
    (s : Sense) (j : Fin (rake P R tc).n) :
    ‖stamp P R tc p q H t s j‖ ≤ 2 ^ 46 * P * A := by
  have hr := (hl.cov_cmp t s j).1.trans (hl.cov_band (dTime_sub ht) s j).2
  have hp (a : ℝ) : |bumpBand a| ≤ 1 := by
    rw [abs_of_nonneg (bumpBand_mem a).1]
    exact (bumpBand_mem a).2
  rw [stamp, norm_smul, Real.norm_eq_abs, bandWeight, abs_mul, abs_mul]
  have hs : |rad ((rake P R tc).freq t s j) / 2| ≤ 2 ^ 46 * P := by
    rw [abs_of_nonneg (div_nonneg (rad_nonneg _) (by norm_num))]
    exact (half_le_self (rad_nonneg _)).trans hr
  calc
    _ ≤ 2 ^ 46 * P * 1 * 1 * A := by
      have hn : 0 ≤ P := by linarith only [hr, rad_nonneg ((rake P R tc).freq t s j)]
      gcongr
      · exact hp _
      · exact hp _
      · exact hh _ _
    _ = _ := by rw [mul_one, mul_one]

end Letter

/-! ## Reading the TT test -/

theorem sense_sum {Z : Type} [SeminormedAddCommGroup Z] {f : Hy (Sense → Z)}
    {b : Budget} {A : Hy ℝ} (h : ∀ s : Sense, ‖f s‖ ≲[b] A) :
    ‖∑ s, f s‖ ≲[b] A := by
  have e : (Finset.univ : Finset Sense) = {.pos, .neg} := by decide
  simp only [e, Finset.sum_insert (by decide : Sense.pos ∉ ({.neg} : Finset Sense)),
    Finset.sum_singleton]
  aprice [h .pos, h .neg, show Ev (‖f .pos + f .neg‖ ≤ _) from .of_forall (norm_add_le _ _)]

theorem rebase {b : Budget} {x y z : Hy ℝ} (h : x ≲[b] y) (he : Ev (z = x)) :
    z ≲[b] y := by aprice [h, he]

theorem rebase_norm {b : Budget} {Z : Type} [Norm Z] {x z : Hy Z} {y : Hy ℝ}
    (h : ‖x‖ ≲[b] y) (he : Ev (z = x)) :
    ‖z‖ ≲[b] y := rebase h (he.mono fun h => congrArg _ h)

theorem join_gap {b : Budget} {Z : Type} [SeminormedAddCommGroup Z]
    {x y z : Hy Z} {A : Hy ℝ} (hx : ‖x - y‖ ≲[b] A) (hy : ‖y - z‖ ≲[b] A) :
    ‖x - z‖ ≲[b] A := by
  aprice [hx, hy, show Ev (‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖) from
    .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)]

theorem stripIntegral {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {b : Budget} {R tc A : Hy ℝ} {f : Hy (ℝ → Z)} (hr : Ev (0 < R))
    (hf : ∀ t : Hy ℝ, Ev (t ∈ dTime R tc) → R * ‖f t‖ ≲[b] A) :
    ‖∫ t in dTime R tc, f t‖ ≲[b] A := by
  have hs : Ev (volume (dTime R tc) < ⊤) :=
    .of_forall (isCompact_dTime .. |>.measure_lt_top)
  have hv : Ev (volume.real (dTime R tc) = 2 * (0.001 * R)) :=
    hr.mono fun hr => Real.volume_real_closedBall (by positivity)
  exact Budget.Bound.norm_setIntegral hs fun t ht => by aprice [hf t ht, hv]

variable [Request] [Design] [Scene]

/-- Test for scanning ray densities. -/
structure ScanTest (A : Hy ℝ) (H : Hy (ESU → S2 → ℂ)) : Prop where
  cont : Ev (Continuous (Function.uncurry H))
  bound (y : Hy ESU) (n : Hy S2) : ‖H y n‖ ≲[faint] A

variable [RakeData] [Stage] {P R tc A : Hy ℝ} {H : Hy (ESU → S2 → ℂ)}

private theorem stamped_bound [CutAPI] [LabelAPI]
    (h : RakeScale P R) (hh : ScanTest A H)
    (p q : Hy ℝ) {t : Hy ℝ} (ht : Ev (t ∈ dTime R tc))
    (u v : HMail P R tc WaveIx)
    {B D : Hy ℝ} (hu : ∀ s : Sense, tally (u t s) ≲[faint] B)
    (hv : ∀ s : Sense, tally (v t s) ≲[faint] D) :
    ‖∑ s, ∑ j, stamp P R tc p q H t s j *
      (u t s j ⬝ᵥ opposite (v t (-s) j))‖ ≲[faint] P * A * B * D := by
  obtain ⟨C, hC, hc, he⟩ := faint.uniform (fun _ : ESU × S2 => True)
    (fun yn => ‖H yn.1 yn.2‖) (fun _ => A) (fun yn _ => hh.bound _ _)
  apply sense_sum
  intro s
  have hb : Ev (‖∑ j, stamp P R tc p q H t s j *
      (u t s j ⬝ᵥ opposite (v t (-s) j))‖ ≤
        2 ^ 46 * P * (C * |A|) * Fintype.card WaveIx *
          (tally (u t s) * tally (v t (-s)))) := by
    filter_upwards [LabelAPI.labels h tc, h.p_pos, ht, hc, he] with _ hl hp ht hc he
    apply tally_bound _ _ (by positivity)
    exact stamp_le hl ht _ _ _ (fun y n => le_trans (le_abs_self _) (he (y,n) trivial)) _
  aprice [hb, hC, hu s, hv (-s)]

variable [Kit] [AlphaAPI] {x y : Hy RunField}

omit [Stage] in
private theorem raw_tally (hx : Modest x) (h : RakeScale P R)
    {t : Hy ℝ} (ht : Ev (t ∈ dTime R tc)) (s : Sense) :
    tally (rawMail P R tc (wavePart x) t s) ≲[faint] 1 := by
  obtain ⟨c, hc, he⟩ := hx.coeff_max h tc
  have hl : Ev (0 ≤ tally (rawMail P R tc (wavePart x) t s) ∧
              tally (rawMail P R tc (wavePart x) t s) ≤ √(∑ l, c l ^ 2)) := by
    filter_upwards [ht, he] with _ ht he
    exact ⟨Real.sqrt_nonneg _, raw_tally_le _ _ _ (he t (dTime_sub ht))⟩
  aprice [hl, hc]

omit [Stage] in
theorem coeff_cont (hx : Modest x) (h : RakeScale P R) (tc : Hy ℝ) :
    Ev (ContinuousOn ((rake P R tc).coeff (wavePart x)) (dTime R tc)) := by
  obtain ⟨a, ha, -, he⟩ := hx.coeff_path h tc
  filter_upwards [ha, he] with _ ha he
  exact ha.diff.continuous.continuousOn.congr fun t ht => (he t (dTime_sub ht)).symm

variable [CutAPI] [LabelAPI]

theorem ScanTest.cont_scan (hh : ScanTest A H) (hx : Modest x) (hy : Modest y)
    (h : RakeScale P R) (tc p q : Hy ℝ) :
    Ev (ContinuousOn (scan (rake P R tc) p q (wavePart x) (wavePart y) H)
      (dTime R tc)) := by
  filter_upwards [LabelAPI.labels h tc, coeff_cont hx h tc,
    coeff_cont hy h tc, hh.cont] with _ hl hx hy hc
  exact scan_cont hl hx hy hc

theorem ScanTest.scan_bound (hh : ScanTest A H) (hx : Modest x) (hy : Modest y)
    (h : RakeScale P R) (p q : Hy ℝ) {t : Hy ℝ} (ht : Ev (t ∈ dTime R tc)) :
    ‖scan (rake P R tc) p q (wavePart x) (wavePart y) H t‖ ≲[faint] P * A := by
  simpa only [scan_sum, mul_one] using
    stamped_bound h hh p q ht _ _ (raw_tally hx h ht) (raw_tally hy h ht)

theorem ScanTest.look_bound (hh : ScanTest A H) (hx : Modest x) (hy : Modest y)
    (h : RakeScale P R) (tc p q : Hy ℝ) :
    ‖look P R tc p q x y H‖ ≲[faint] P * R * A := by
  apply stripIntegral h.R_pos
  intro t ht
  aprice [hh.scan_bound hx hy h p q ht]

variable [KitSym] [ExposeAPI]

theorem ScanTest.tt_err (hh : ScanTest A H) (hx : Modest x) (hy : Modest y)
    (h : RakeScale P R) (p q : Hy ℝ) {t : Hy ℝ} (ht : Ev (t ∈ dTime R tc)) :
    ‖(∑ s, ∑ j, stamp P R tc p q H t s j *
        (marked (rawMail P R tc (wavePart x)) t s j ⬝ᵥ
          opposite (rawMail P R tc (wavePart y) t (-s) j))) -
      scan (rake P R tc) p q (wavePart x) (wavePart y) H t‖
        ≲[faint] P * A * (1 / √(P * R)) := by
  let b : HMail P R tc WaveIx := rawMail P R tc (wavePart x)
  have hu (s : Sense) : tally ((marked b - b) t s) ≲[faint] 1 / √(P * R) :=
    hx.tt_err h (ht.mono fun ht => dTime_sub ht) s
  simpa only [scan_sum, ← Finset.sum_sub_distrib, ← mul_sub, ← sub_dotProduct, mul_one,
    Pi.sub_apply] using
    stamped_bound h hh p q ht (marked b - b) _ hu (raw_tally hy h ht)

variable {I : Type} [Fintype I] {f g : Hy (Instruction I)} {p q : Hy ℝ}

theorem ScanTest.letter_err (hh : ScanTest A H)
    (hx : Modest x) (hy : Modest y) (h : RakeScale P R)
    (he : Ev (Reads p q f g H)) {t : Hy ℝ} (ht : Ev (t ∈ dTime R tc)) :
    ‖readLetter (f.send P R tc x) (g.send P R tc y) t -
      scan (rake P R tc) p q (wavePart x) (wavePart y) H t‖
        ≲[faint] P * A * (1 / √(P * R)) := by
  apply rebase_norm (hh.tt_err hx hy h p q ht)
  filter_upwards [he, LabelAPI.labels h tc] with _ he hl
  rw [he.eq hl]

theorem ScanTest.dRead_err (hh : ScanTest A H)
    (hx : Modest x) (hy : Modest y) (h : RakeScale P R)
    (he : Ev (Reads p q f g H))
    (cf : Ev (ContinuousOn (f.send P R tc x) (dTime R tc)))
    (cg : Ev (ContinuousOn (g.send P R tc y) (dTime R tc))) :
    ‖dReadBi (f.send P R tc x) (g.send P R tc y) -
      look P R tc p q x y H‖ ≲[faint] √(P * R) * A := by
  let gap : Hy (ℝ → ℂ) := fun t =>
    readLetter (f.send P R tc x) (g.send P R tc y) t -
      scan (rake P R tc) p q (wavePart x) (wavePart y) H t
  apply rebase_norm (x := ∫ t in dTime R tc, gap t)
  · apply stripIntegral h.R_pos
    intro t ht
    unfold gap
    aprice [hh.letter_err hx hy h he ht, h.R_pos, h.p_pos]
  · filter_upwards [hh.cont_scan hx hy h tc p q, cf, cg] with _ hc cf cg
    have hi := isCompact_dTime R tc
    exact (integral_sub ((readLetter_cont cf cg).integrableOn_compact hi)
      (hc.integrableOn_compact hi)).symm

theorem ScanTest.matchPair [DemodAPI] (hh : ScanTest A H)
    (hx : Modest x) (hy : Modest y) (he : Ev (Reads p q f g H))
    {B D : Hy ℝ} (hbd : B * D ≲[faint] P * A)
    {u v : Hy (CField I)}
    (hu : Demod P R tc B u (f.send P R tc x))
    (hv : Demod P R tc D v (g.send P R tc y)) :
    ‖dPair R tc (barOp u) v - look P R tc p q x y H‖
      ≲[faint] √(P * R) * A := by
  have herr := hh.dRead_err hx hy hu.scale he hu.cont hv.cont
  apply join_gap _ herr
  aprice [hu.pair_bi hv, hbd, hu.scale.p_pos, hu.scale.R_pos]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag
