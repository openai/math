module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Capture.Weight
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.Growth


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Capture

open Analysis.AsymptoticField MovingLoop Meridian Set Filter
open scoped Topology FastNormed FastCol FastAv

variable [Scale]

/-! ## A convenient ascent scale -/

def bracket (x : 𝓡) := csqrt (1 + x ^ 2)

lemma bracket_sq (x) : bracket x ^ 2 = 1 + x ^ 2 := sq_csqrt (by positivity)

lemma bracket_one (x) : 1 ≤ bracket x :=
  le_trans csqrt_one.ge (csqrt_le_csqrt (le_add_of_nonneg_right (sq_nonneg x)))

lemma bracket_pos (x) : 0 < bracket x := zero_lt_one.trans_le (bracket_one x)

lemma bracket_regular : Regular bracket :=
  ((RegularOn.const _).add (RegularOn.id.pow 2)).csqrt fun _ _ => by positivity

def arcsinh (x : 𝓡) := clog (bracket x + x)

lemma plus_bracket (x) : 0 < bracket x + x := by
  refine neg_lt_iff_pos_add.mp (lt_of_pow_lt_pow_left₀ 2 (bracket_pos x).le ?_)
  rw [bracket_sq, neg_sq]
  exact lt_add_of_pos_left _ zero_lt_one

lemma arcsinh_regular : Regular arcsinh :=
  (bracket_regular.add RegularOn.id).clog fun _ _ => (plus_bracket _).ne'

lemma arcsinh_cd (x v) : HasRegularDerivAlongAt x v arcsinh (v / bracket x) := by
  have h := ((HasRegularDerivAlongAt.const 1).add
    ((HasRegularDerivAlongAt.id (x := x) (v := v)).pow 2))
  refine ((log_cd (plus_bracket x).ne' _).comp (f := fun t => bracket t + t)
    ((h.csqrt (by positivity)).add .id)).of_eq ?_
  have := (plus_bracket x).ne'
  have := (bracket_pos x).ne'
  rw [← bracket]
  field_simp; ring

lemma arcsinh_bound {x : 𝓡} (hx : x ≼ₐ emissionTimescale ^ 2) :
    |arcsinh x| ≤ fixed (3:ℝ) * clogN := by
  change x ≼ₐ (cpowN 1) ^ 2 at hx
  have b := bracket_sq x
  apply log_bound (plus_bracket x)
  · rw [show (bracket x + x)⁻¹ = bracket x - x from
      inv_eq_of_mul_eq_one_right (by linear_combination b)]
    ctrop [b, hx]
  · ctrop [b, hx]

/-! ## Growth bill at a frozen time -/

structure Frame.Valid (b : Frame) : Prop where
  loc : 0 ≤ b.loc.1
  sw : 0 ≤ b.sw

/-- The variation energy on strained space. -/
def density (u : Pt × Pt × 𝓡) :=
  u.2.1.1 ^ 2 + rad2 u.1 * u.2.1.2 ^ 2 + u.2.2

private abbrev Plane₀ := ℝ × ℝ
private abbrev Frame₀ := (ℝ × Plane₀) × Plane₀ × ℝ

private def density₀ (u : Plane₀ × Plane₀ × ℝ) :=
  u.2.1.1 ^ 2 + (1 + 2 * u.1.1 + u.1.2 ^ 2) * u.2.1.2 ^ 2 + u.2.2

private lemma density_sm : SMRepOn (fun _ => density₀) density univ :=
  have h := SMRepOn.id (S := (univ : Set (Pt × Pt × 𝓡)))
  have m := h.snd.fst
  have y := h.fst
  have r := (SMRepOn.one.add ((SMRepOn.const repTwo).mul y.fst)).add (y.snd.pow 2)
  ((m.fst.pow 2).add (r.mul (m.snd.pow 2))).add h.snd.snd

lemma density_regular : Regular density := density_sm.regOn

lemma density_dirDerivWithin (u v : Pt × Pt × 𝓡) :
    dirDerivWithin univ v density u =
    2 * u.2.1.1 * v.2.1.1 + (2 * (v.1.1 + u.1.2 * v.1.2) * u.2.1.2 ^ 2
      + rad2 u.1 * (2 * u.2.1.2 * v.2.1.2)) + v.2.2 := by
  have h := HasRegularDerivAlongAt.id (x := u) (v := v)
  have m := h.snd.fst
  have r := (rad2_cd _ _).comp h.fst
  refine ((((m.fst.pow 2).add (r.mul (m.snd.pow 2))).add h.snd.snd).of_eq ?_).eqn
  norm_num

variable [Score]

lemma unit_one {y : Pt} (hy : 0 ≤ y.1) : 1 ≤ unit y := one_le_pow₀ (rad_one hy)

namespace Gauge
variable (g : Gauge)

/-- Potential ascent rate in a frozen test. No cap; no fast strain. -/
def rise (y : Pt) := D (pot voice) (g.soft y) (strain g.d (wind g.air y))
def horizon (y) := bracket (pot voice (g.soft y))
/-- Rate of ascent in `asinh(potential)`. -/
def climb (y) := g.rise y / g.horizon y

/-- Play-time rate for errors. -/
def tax (y) := 1 + unit y ^ 2 / g.horizon y

/-- Softened coordinates. -/
def strained (b : Frame) := (g.soft b.loc, g.soft b.mer, g.d * b.sw)
def energy (b : Frame) := density (g.strained b)

/-- Applying one profile, with softening factor frozen. -/
def moveBy (b : Frame) (f : Profile) :=
  (g.soft (wind f b.loc), g.soft (matrix f b.loc b.mer), g.d * (2 * drift f b.loc * b.sw))

def billBy (b : Frame) (f : Profile) :=
  dirDerivWithin univ (g.moveBy b f) density (g.strained b)

/-- The energy rate, in the frozen wind test. -/
def fare (b : Frame) := g.billBy b g.air

/-- Pay by time and potential ascent. Set aside the tax for errors
and give the remainder to fund the variation energy bill. -/
def surplus (k : 𝓡) (y : Pt) :=
  k * (k + g.climb y) - g.tax y

/-- Per-gauge payment test, unrestricted meridian location (`b.Valid`
says `a ≥ 0` and `sw ≥ 0`). -/
def Covers (k : 𝓡) :=
  ∀ b : Frame, b.Valid → |g.fare b| ≤ g.surplus k b.loc * g.energy b

lemma horizon_one (y) : 1 ≤ g.horizon y := bracket_one _

lemma soft_fst (y) : (g.soft y).1 = g.d * y.1 := rfl
lemma soft_snd (y) : (g.soft y).2 = g.d⁻¹ * y.2 := rfl

lemma move_add (m : Gauge) (b : Frame) {f g : Profile}
    (hf : RegularAt f b.loc) (hg : RegularAt g b.loc) :
    m.moveBy b (fun x => f x + g x) = m.moveBy b f + m.moveBy b g := by
  simp [Gauge.moveBy, Gauge.soft, wind_add hf hg, matrix_add hf hg, drift_add hf hg,
    strain_add, add_mul, mul_add]

variable {g} {y : Pt} {b : Frame}

namespace Sound
variable (s : g.Sound)
include s

lemma soft2 (h : 0 ≤ y.1) : 0 < rad2 (g.soft y) ∧
    rad2 (g.soft y) ≼ₐ rad y ^ 2 ∧ rad y ^ 2 ≼ₐ rad2 (g.soft y) := by
  refine ⟨rad2_pos (s.valid h), ?_⟩
  rw [rad2, ← rad_sq (s.valid h)]
  constructor <;> ctrop [s.size h]

lemma energy_ge (h : b.Valid) : 0 ≤ g.energy b ∧
    b.mer.1 ^ 2 ≼ₐ g.energy b ∧ (rad b.loc * b.mer.2) ^ 2 ≼ₐ g.energy b ∧ b.sw ≼ₐ g.energy b := by
  dsimp only [energy, density, strained, soft_fst, soft_snd]
  have := s.pos
  have := h.sw
  have := (s.soft2 h.loc).1
  refine ⟨by positivity, ?_, ?_, ?_⟩ <;> ctrop [s.soft2 h.loc, s.range, h.sw]

lemma bill_cost (h : b.Valid) {f k}
    (hf : Gust (rad b.loc) b.loc f k) :
    g.billBy b f ≼ₐ k / rad b.loc * g.energy b := by
  rw [billBy, density_dirDerivWithin]
  dsimp only [moveBy, strained, soft_fst, soft_snd]
  have c := s.energy_ge h
  have v := hf.matrix_cost h.loc (v := b.mer)
    (r := csqrt (g.energy b) / rad b.loc ^ 2) (by constructor <;> ctrop [c, rad_pos h.loc])
  ctrop [c, v, hf.wind_cost h.loc, hf.drift_cost h.loc, rad_pos h.loc,
    s.soft2 h.loc, (rad_shell h.loc).2, s.range]

lemma fare_cost (h : b.Valid) : g.fare b ≼ₐ rate b.loc * g.energy b :=
  s.bill_cost h (s.air_cost h.loc)

lemma pot_dir (he : 0 ≤ y.1) {k} {v : Pt}
    (h : v.1 ≼ₐ rad y * k ∧ v.2 ≼ₐ k) :
    D (pot voice) (g.soft y) (strain g.d v) ≼ₐ unit y * k := by
  have hy := s.valid he
  refine Arch.trans ((pot_cost hy).dir (rad_pos hy).ne' (B := k / rad (g.soft y)) ?_)
    (by ctrop [s.cost he])
  dsimp only [strain]
  constructor <;> ctrop [h, s.range, rad_pos hy, s.size he]

lemma rise_cost (he : 0 ≤ y.1) :
    g.rise y ≼ₐ unit y ^ 2 := by
  rw [sq]
  exact s.pot_dir he ((s.air_cost he).wind_cost he)

lemma horizon_cost (he : 0 ≤ y.1) :
    pot voice (g.soft y) ≼ₐ unit y * rad y ∧
    g.horizon y ≼ₐ unit y * rad y := by
  unfold horizon bracket
  constructor <;> ctrop [(pot_cost (s.valid he)).val, s.cost he, s.size he, rad_one he, unit_one he]

lemma tax_ok (h : 0 ≤ y.1) :
    1 ≤ g.tax y ∧ rate y ≼ₐ g.tax y ∧ unit y ^ 2 / g.horizon y ≼ₐ g.tax y := by
  unfold tax
  have z := zero_lt_one.trans_le (g.horizon_one y)
  refine ⟨le_add_of_nonneg_right (by positivity), ?_, ?_⟩
  · ctrop [z, s.horizon_cost h, rad_one h, unit_one h]
  · ctrop [z]

variable {ε : ℝ} (tol : Tolerance voice ε)
  (small : |g.d - 1| ≤ fixed ε)
include tol small

/-- At unlimited radius: pure top has firm ascent (`positive_test`).
Removed the fast strain; lower terms are now cheap. -/
lemma rise_high (he : 0 ≤ y.1) (h : 1 ≺ₐ rad y) :
    0 < g.rise y ∧ unit y ^ 2 ≼ₐ g.rise y := by
  have ok := positive_test tol small (s.valid he) (by ctrop [h, s.size he])
  refine stout (mul_pos s.beta_ok.1 ok.1).le (by ctrop [ok, s.cost he, s.beta_ok]) ?_
  unfold rise air
  rw [wind_add (high_cost s.beta_ok.2.1 he).reg (s.quiet_cost he).reg, wind_high,
    strain_add, strain_smul, D, dirDerivWithin_add_dir,
    dirDerivWithin_smul_dir, smul_eq_mul, ← D, ← D, heatD, strainedLead,
    show strain g.d⁻¹ (g.soft y) = y from strain_inv s.pos.ne' _]
  rw [add_sub_cancel_left]
  ctrop [s.pot_dir he ((s.quiet_cost he).wind_cost he), h, unit_pos he]

/-- At large distance the rate of ascent controls the growth rate.
Elsewhere we can pay at a limited rate. Hence any positive unlimited
coefficient suffices. -/
lemma covers {k : 𝓡} (pos : 0 < k) (high : 1 ≺ₐ k) : g.Covers k := by
  intro b hb
  rw [surplus, sub_mul, le_sub_iff_add_le]
  have nn := (s.energy_ge hb).1
  have hz := g.horizon_one b.loc
  have ok := s.tax_ok hb.loc
  have f := s.fare_cost hb
  unfold climb
  by_cases hl : rad b.loc ≼ₐ 1
  · have u : unit b.loc ≼ₐ 1 := Arch.pow_unit hl _
    rw [mul_add, add_mul, ← sub_le_iff_le_add]
    unfold tax
    ctrop [pos, high, hz, s.rise_cost hb.loc, f, nn, u, rad_one hb.loc]
  · unfold tax at ok ⊢
    ctrop [s.rise_high tol small hb.loc hl, pos, high, hz, f, ok, nn]

end Sound

/-! ## Early choice of coefficient, before setting the ambient scale -/

/-- Test box: strain tolerance ε and session price K. -/
def box (K ε : ℝ) : Set Gauge :=
  Icc (1 - fixed ε) (1 + fixed ε) ×ˢ Icc ((fixed K)⁻¹) (fixed K) ×ˢ
    {c | ∀ i, c i ∈ Icc (-fixed K) (fixed K)}

variable {K ε : ℝ}

lemma box_sound (tol : Tolerance voice ε) (one : 1 ≤ K)
    (h : g ∈ box K ε) : g.Sound := by
  have pos : 0 < fixed K := fixed_pos_iff.mpr (zero_lt_one.trans_le one)
  refine ⟨⟨?_, ?_⟩, ⟨(inv_pos.mpr pos).trans_le h.2.1.1, ?_, ?_⟩, fun i => ?_⟩
  · apply le_trans _ ((sub_le_sub_left tol.1.2 1).trans h.1.1)
    norm_num
  · exact h.1.2.trans ((add_le_add_right tol.1.2 _).trans (by norm_num))
  · ctrop [h.2.1.1, h.2.1.2, pos]
  · ctrop [h.2.1.1, pos]
  · ctrop [abs_le.mpr (h.2.2 i)]

lemma box_small (h : g ∈ box K ε) : |g.d - 1| ≤ fixed ε :=
  abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr h.1.2, sub_le_comm.mpr h.1.1⟩

end Gauge

namespace Test

/-!
We'll ask for a real coefficient working in `Covers` for every gauge in
the box and at every scale. For this, we use the analogous test over ℝ.
If there were violations for every real coefficient, the scale
could be chosen so large that we'd see a failure at an unlimited coefficient
in Col as well. Conversely, the real bound will transfer to all scales.
-/

omit [Scale] [Score] in
private lemma shadow_family {X : Type} {X₀ : ℕ → Type} [Model X X₀] {ι : Type} [Finite ι]
    (s : ∀ i, Set (X₀ i)) :
    shadow (fun i => {x | ∀ j, x j ∈ s i}) = {x : ι → X | ∀ j, x j ∈ shadow s} := by
  ext x
  constructor
  · rintro ⟨u, hu, r⟩ j
    exact ⟨fun i => u i j, hu.mono (fun _ h => h j), r j⟩
  · intro h
    choose u hu r using h
    exact ⟨fun i j => u j i, eventually_all.mpr hu, r⟩

omit [Score] in
private lemma shadow_interval (a b : ℝ) :
    shadow (fun _ => Icc a b) = Icc (fixed a : 𝓡) (fixed b) := by
  ext x
  constructor
  · rintro ⟨u, h, r⟩
    exact ⟨(represents_fixed a).le r (h.mono fun _ p => p.1),
      r.le (represents_fixed b) (h.mono fun _ p => p.2)⟩
  · intro h
    exact (represents_fixed a).hit_Icc (represents_fixed b)
      (Eventually.of_forall fun _ => fixed_le.mp (h.1.trans h.2)) h

omit [Score] in
private lemma shadow_ray : shadow (fun _ => Ici 0) = Ici (0 : 𝓡) := by
  ext x
  constructor
  · rintro ⟨u, h, r⟩
    exact Represents.zero.le r h
  · intro h
    have r := Represents.zero.max (represents_reprSeq x)
    rw [max_eq_right h] at r
    exact ⟨_, Eventually.of_forall (fun i => le_max_left 0 (reprSeq x i)), r⟩

private abbrev Gauge₀ := ℝ × ℝ × (Part.Idx → ℝ)

private def tests (K ε : ℝ) : Set (Gauge₀ × Frame₀) :=
  (Icc (1 - ε) (1 + ε) ×ˢ Icc K⁻¹ K ×ˢ {c | ∀ i, c i ∈ Icc (-K) K}) ×ˢ
    (univ ×ˢ Ici 0 ×ˢ univ) ×ˢ univ ×ˢ Ici 0

private lemma tests_shadow (K ε : ℝ) :
    shadow (fun _ => tests K ε) = Gauge.box K ε ×ˢ {b : Frame | b.Valid} := by
  simp only [tests, shadow_prod, shadow_family, shadow_ray, shadow_interval, shadow_univ,
    fixed_add, fixed_sub, fixed_inv, fixed_neg, fixed_one, Gauge.box]
  congr 1
  ext b
  exact ⟨fun h => ⟨h.1.2.1, h.2.2⟩, fun h => ⟨⟨trivial, h.loc, trivial⟩, trivial, h.sw⟩⟩

/-- Excess cost above the desired coverage bound, as a real formula. -/
private def excess (k : ℝ) (test : Gauge₀ × Frame₀) : ℝ :=
  let (⟨d, β, c⟩, ⟨_, y⟩, v, w) := test
  let air x := β * (zon ℝ voice).eval x +
    ∑ i ∈ Finset.univ.erase Part.tip, c i * (zon ℝ i.val).eval x
  let flux (x : Plane₀) := x.1 * air x
  let vel x := (-(fderiv ℝ flux x (0, 1)), fderiv ℝ flux x (1, 0))
  let drift := -(fderiv ℝ air y (0, 1)) / 2
  let soft (x : Plane₀) := (d * x.1, d⁻¹ * x.2)
  let state := (soft y, soft v, d * w)
  let move := (soft (vel y), soft (fderiv ℝ vel y v), d * (2 * drift * w))
  let Φ := (zpot ℝ voice).eval
  let horizon := Real.sqrt (1 + Φ (soft y) ^ 2)
  let climb := fderiv ℝ Φ (soft y) (soft (vel y)) / horizon
  let cost := 1 + ((Real.sqrt (1 + 2 * y.1 + y.2 ^ 2)) ^ voice) ^ 2 / horizon
  |fderiv ℝ density₀ state move| - (k * (k + climb) - cost) * density₀ state

/-- The test commutes with representation. For the spatial derivatives,
use smooth transfer for the gauge air as a function of location
(and similarly for density on strained space). -/
private lemma represents_excess {K : ℕ → ℝ} {test : ℕ → Gauge₀ × Frame₀}
    {k : 𝓡} {g : Gauge} {b : Frame} (ne : g.d ≠ 0)
    (rk : Represents K k) (r : Represents test (g, b)) :
    Represents (fun i => excess (K i) (test i)) (|g.fare b| - g.surplus k b.loc * g.energy b) := by
  have d := r.fst.fst
  have y := r.snd.fst.snd
  have v := r.snd.snd.fst
  have w := r.snd.snd.snd
  have air := ((SMRepOn.const r.fst.snd.fst).mul (Bin.sm_eval (represents_zon voice))).add
    (SMRepOn.sum (s := Finset.univ.erase Part.tip) fun j _ =>
      (SMRepOn.const (r.fst.snd.snd j)).mul (Bin.sm_eval (represents_zon j.val)))
  have flux := SMRepOn.id.fst.mul air
  have vel := (flux.cd uniqueDiffOn_univ (.prod .zero .one)).neg.prodMk
    (flux.cd uniqueDiffOn_univ (.prod .one .zero))
  have drift := ((air.cd uniqueDiffOn_univ (.prod .zero .one)).repOn trivial y).neg.div
    repTwo two_ne_zero
  have soft {x : ℕ → Plane₀} {p : Pt} (h : Represents x p) :=
    (d.mul h.fst).prod ((d.inv ne).mul h.snd)
  have state := (soft y).prod ((soft v).prod (d.mul w))
  have z := soft (vel.repOn trivial y)
  have move := z.prod ((soft ((vel.cd uniqueDiffOn_univ v).repOn trivial y)).prod
    (d.mul ((repTwo.mul drift).mul w)))
  have Φ := Bin.sm_eval (represents_zpot voice)
  have horizon := (Represents.one.add ((Φ.repOn trivial (soft y)).pow 2)).csqrt
  have nz := (zero_lt_one.trans_le (g.horizon_one b.loc)).ne'
  have climb := ((Φ.cd uniqueDiffOn_univ z).repOn trivial (soft y)).div horizon nz
  have u := ((Represents.one.add (repTwo.mul y.fst)).add (y.snd.pow 2)).csqrt.pow voice
  have cost := Represents.one.add ((u.pow 2).div horizon nz)
  exact ((density_sm.cd uniqueDiffOn_univ move).repOn trivial state).abs.sub
    (((rk.mul (rk.add climb)).sub cost).mul (density_sm.repOn trivial state))

omit [Score] in
private lemma infinite {k : 𝓡} (r : Represents (fun i => (i : ℝ)) k) :
    0 < k ∧ 1 ≺ₐ k := by
  have h (x : ℝ) : fixed x ≤ k := by
    apply (represents_fixed x).le r
    apply Nat.hyperfilter_le_atTop
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact (eventually_ge_atTop n).mono fun _ hi =>
      hn.le.trans (Nat.cast_le.mpr hi)
  refine ⟨lt_of_lt_of_le (by simp) (h 1), ?_⟩
  intro small
  obtain ⟨x, _, lt⟩ := (limited_real.mpr small).bound
  rw [cmag_real] at lt
  exact lt.not_ge ((h x).trans (le_abs_self _))

omit [Scale] [Score] in
private lemma big_scale {X : Type} [NormedAddCommGroup X] (x : ℕ → X) :
    ∃ _ : Scale, PolyGrowth x := by
  let n i := max (max 2 i) ⌈‖x i‖⌉₊
  have two (i) : 2 ≤ n i := le_max_of_le_left (le_max_left ..)
  have huge m : Ev i, m ≤ n i := Nat.hyperfilter_le_atTop
    ((eventually_ge_atTop m).mono fun _ hi => le_max_of_le_left (le_max_of_le_right hi))
  let := Scale.ofNat n two huge
  refine ⟨this, polyGrowth_iff_le_scalePower.mpr ⟨1, Eventually.of_forall fun i => ?_⟩⟩
  rw [scalePower_one]
  exact show ‖x i‖ ≤ (n i : ℝ) from (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))

omit [Scale] in
private lemma possible {K ε : ℝ} (one : 1 ≤ K)
    (tol : ∀ [Scale], Tolerance voice ε) :
    ∃ k, ∀ u ∈ tests K ε, excess k u ≤ 0 := by
  by_contra! bad
  choose u hu high using fun i : ℕ => bad i

  -- Preserve strict positivity by lifting reciprocals too.
  obtain ⟨_, poly⟩ := big_scale fun i => ((i : ℝ), u i, (excess i (u i))⁻¹)
  obtain ⟨⟨k, ⟨g, b⟩, w⟩, r⟩ := (poly_iff_represents (X := 𝓡 × (Gauge × Frame) × 𝓡)).mp poly
  have mem : (g, b) ∈ Gauge.box K ε ×ˢ {z | z.Valid} := by
    rw [← tests_shadow]
    exact ⟨u, Eventually.of_forall hu, r.snd.fst⟩
  have pos : 0 ≤ w := Represents.zero.le r.snd.snd
    (Eventually.of_forall fun i => (inv_pos.mpr (high i)).le)
  have s := Gauge.box_sound tol one mem.1
  obtain ⟨pk, hk⟩ := infinite r.fst
  have c := sub_nonpos.mpr (s.covers tol (Gauge.box_small mem.1) pk hk _ mem.2)
  exact zero_lt_one.not_ge (le_trans
    (Represents.one.le ((represents_excess s.pos.ne' r.fst r.snd.fst).mul r.snd.snd)
      (Eventually.of_forall fun i => (mul_inv_cancel₀ (high i).ne').ge))
    (mul_nonpos_of_nonpos_of_nonneg c pos))

end Test

omit [Scale] in
/-- Freeze one growth coefficient before the scale, or the
actual session, has been chosen. -/
lemma forecast {K ε : ℝ} (one : 1 ≤ K)
    (tol : ∀ [Scale], Tolerance voice ε) :
    ∃ k, ∀ [Scale], ∀ g ∈ Gauge.box K ε, g.Covers (fixed k) := by
  obtain ⟨k, ok⟩ := Test.possible one tol
  refine ⟨k, ?_⟩
  intro _ g hg b hb
  obtain ⟨_, h, r⟩ : (g, b) ∈ shadow (fun _ => Test.tests K ε) :=
    Test.tests_shadow K ε ▸ (show (g, b) ∈ Gauge.box K ε ×ˢ {z | z.Valid} from ⟨hg, hb⟩)
  have s := Gauge.box_sound tol one hg
  exact sub_nonpos.mp ((Test.represents_excess s.pos.ne' (represents_fixed k) r).le Represents.zero
    (h.mono fun _ hu => ok _ hu))

/-! ## Applying the forecast at any qualifying session -/

variable [Session]

lemma Part.soft_price (p : Part) {K : ℝ} (price : SessionPrice K) (i t) :
    |p.soft i t| ≤ fixed K := by
  have k : 1 ≤ fixed K := by simpa using fixed_le.mpr price.one
  unfold soft
  split
  · cases p
    · simpa [sign, sigma] using zero_le_one.trans k
    · simpa [sign, sigma] using k
  · next h =>
    have ni : i.val ≠ 1 := fun e => h (Fin.ext e)
    unfold coeff
    cases p
    · simpa [sign, song] using price.dp (-t) _ ni
    · simpa [sign, song] using price.np t _ ni

lemma Part.gauge_box (p : Part) {K ε : ℝ}
    (price : SessionPrice K) (small : Session.error ≤ ε) (t) :
    p.gauge t ∈ Gauge.box K ε := by
  have k : 1 ≤ fixed K := by simpa using fixed_le.mpr price.one
  have a : |p.d t - 1| ≤ fixed ε := (p.side.small _).trans (fixed_le.mpr small)
  obtain ⟨hi, lo⟩ := abs_sub_le_iff.mp a
  refine ⟨⟨sub_le_comm.mp lo, sub_le_iff_le_add'.mp hi⟩,
    ⟨?_, ?_⟩, fun i => abs_le.mp (p.soft_price price i t)⟩
  · exact (inv_le_comm₀ (zero_lt_one.trans_le k) beta_ok.1).mpr price.beta
  · have ne := (Finset.mem_erase.mp one_mem).1
    have c := p.soft_price price tip t
    rw [soft, ite_eq_right (Ne.symm ne), coeff_tip] at c
    exact (le_abs_self _).trans c

/-- Test passed at coefficient `k` for the frozen parameters at
*each time*, on both parts of our session. -/
def NearReady (k : ℝ) : Prop := ∀ p : Part, ∀ t, (p.gauge t).Covers (fixed k)

/-! ## The ascent reserve -/

/-- Total reserve budget (apart from `log T`). -/
def nearFactor (k : ℝ) := |k| * (|k| * 1e102 + 3)

namespace Part

variable (p : Part)

def altitude (e : Event) := arcsinh (pot voice (p.softY e))

lemma altitude_regular : Regular p.altitude :=
  arcsinh_regular.after ((pot_regular _).after p.soft_regular)

/-- The ascent reserve, paying for the variation energy during Near. -/
def nearReserve (k : ℝ) (b : Frame) :=
  fixed k * (fixed k * b.atT + p.altitude b.1)

lemma nearReserve_regular (k : ℝ) : Regular (p.nearReserve k) :=
  (RegularOn.const _).mul (((RegularOn.const _).mul RegularOn.id.fst.fst).add
    (p.altitude_regular.after RegularOn.id.fst))

lemma gauge_d (p : Part) (t) : (p.gauge t).d = p.d t := rfl

/-- Variation energy, in time-dependent softened coordinates. -/
def nearEnergy (b : Frame) := (p.gauge b.atT).energy b

lemma nearEnergy_regular : Regular p.nearEnergy :=
  density_regular.after ((p.soft_regular.after RegularOn.id.fst).prod ((p.soft_regular.after
    (.prod (.fst (.fst .id)) (.fst (.snd .id)))).prod
    ((p.d_regular.after RegularOn.id.fst.fst).mul (.snd (.snd .id)))))

variable [Params] [Sea]
variable {b : Frame} {e d : Event}

lemma nearReserve_bound (k : ℝ) (h : Aboard b.1) (t : |b.atT| ≤ fixed (1e102:ℝ) * clogN) :
    |p.nearReserve k b| ≤ fixed (nearFactor k) * clogN := by
  rw [nearFactor, fixed_mul, fixed_add, fixed_mul, fixed_abs, mul_assoc, add_mul, mul_assoc,
    nearReserve, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add ?_ ?_)) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left t (abs_nonneg _)
  · exact arcsinh_bound (Arch.trans ((p.sound b.atT).horizon_cost h.valid).1 (by
      ctrop [h.within, costs, fee_upper, bills h.valid]))

/-- Margin in slot-time rates. Spend half on errors in
computing ascent and half on errors in the variation energy rate. -/
def safety (e d : Event) := d.1 * (p.gauge e.1).tax e.2 + 2 * ζ

variable {p}

lemma Ride.safety (h : p.Ride e d) :
    0 < p.safety e d ∧ ζ ≼ₐ p.safety e d ∧ d.1 * (p.gauge e.1).tax e.2 ≼ₐ p.safety e d := by
  have := mul_nonneg h.forward (zero_le_one.trans ((p.sound e.1).tax_ok h.valid).1)
  unfold Part.safety
  exact ⟨add_pos_of_nonneg_of_pos this (by have := ζ_pos; positivity),
    by ctrop [ζ_pos, this], by ctrop [ζ_pos, this]⟩

/-- Rate error vs frozen ascent test. -/
lemma Ride.altitude (h : p.Ride e d) (hn : Near e) :
    dirDerivWithin univ d p.altitude e - d.1 * (p.gauge e.1).climb e.2 ≺ₐ p.safety e d := by
  have pr := (pot_regular voice).regAt (univ_mem (f := 𝓝 (p.softY e)))
  unfold Part.altitude
  rw [((arcsinh_cd _ _).comp (h.soft_cd.after _ pr)).eqn]
  -- The soft wind includes the cap. Isolate that and velocity error.
  rw [softWind, p.wind_base h.toAboard, strain_add, dirDerivWithin_add_dir,
    dirDerivWithin_smul_dir, dirDerivWithin_add_dir,
    smul_eq_mul, softMiss, ← gauge_d, ← D, ← D, ← D,
    show p.softY e = (p.gauge e.1).soft e.2 from rfl,
    show p.air e.1 = (p.gauge e.1).air from rfl, ← Gauge.rise, ← Gauge.horizon,
    Gauge.climb, ← mul_div_assoc, ← sub_div, mul_add, add_assoc, add_sub_cancel_left]
  have err := (p.sound e.1).pot_dir h.valid (k := fee⁻¹ ^ 800) (v := p.miss e d)
    (by constructor <;> ctrop [h.err, rad_one h.valid])
  ctrop [(p.sound e.1).pot_dir h.valid ((stroke_cost h.toZone h.clock).wind_cost h.valid),
    (p.sound e.1).tax_ok h.valid, h.safety, hn.small, err, costs, h.within,
    bills h.valid, (p.gauge e.1).horizon_one e.2]

variable {v : Frame}

/-- Half the margin is still there after accounting for ascent errors. -/
lemma Brake.margin (k : ℝ) (h : p.Brake b v) (hn : Near b.1) :
    v.atT * (p.gauge b.atT).surplus (fixed k) b.loc + p.safety b.1 v.1 / 2 ≤
      dirDerivWithin univ v (p.nearReserve k) b + 3 * ζ := by
  have err : -(fixed k * (dirDerivWithin univ v.1 p.altitude b.1 -
      v.atT * (p.gauge b.atT).climb b.loc)) ≤ p.safety b.1 v.1 / 2 := by
    ctrop [h.altitude hn, h.safety]
  have c := ((HasRegularDerivAlongAt.const (fixed k)).mul
    (((HasRegularDerivAlongAt.const (fixed k)).mul HasRegularDerivAlongAt.id.fst.fst).add
      ((HasRegularDerivAlongAt.id (x := b) (v := v)).fst.after _
        (p.altitude_regular.regAt univ_mem)))).eqn
  unfold Part.nearReserve Frame.atT Gauge.surplus
  rw [c]
  unfold Part.safety Frame.atT at err
  unfold Part.safety
  linear_combination err + ζ_pos.le

/-! ## Paying the variation energy -/

variable (p)

def strainedErr (b v : Frame) :=
  (p.softMiss b.1 v.1, strain (p.d b.atT) (p.merErr b v), p.d b.atT * p.swErr b v)

variable {p}

namespace Brake

/-- Softening cancels the fast strain; `base` includes the cap
but not the fast strain. -/
lemma state_cd (h : p.Brake b v) :
    HasRegularDerivAlongAt b v (fun x => (p.gauge x.atT).strained x)
      (v.atT • (p.gauge b.atT).moveBy b (p.base b.atT) + p.strainedErr b v) := by
  refine (h.toRide.soft_cd.comp HasRegularDerivAlongAt.id.fst).prod
    (HasRegularDerivAlongAt.prod ?_ ?_)
  · refine (p.soft_cancel b.atT v.atT b.mer v.mer (matrix (p.base _) b.loc b.mer)
      (p.merErr b v) ?_).comp (f := fun x : Frame => (x.atT, x.mer))
        (HasRegularDerivAlongAt.id.fst.fst.prod HasRegularDerivAlongAt.id.snd.fst)
    rw [p.actual_mer b v, p.matrix_base h.toAboard]
  · refine (((p.d_cd b.atT v.atT).comp HasRegularDerivAlongAt.id.fst.fst).mul
      HasRegularDerivAlongAt.id.snd.snd).of_eq ?_
    change _ = v.atT * (p.d b.atT * (2 * drift (p.base _) b.loc * b.sw)) +
      p.d _ * p.swErr b v
    rw [show v.2.2 = v.sw from rfl, p.actual_sw b v, p.drift_base h.toAboard]
    ring

/-- Energy rate: frozen fare + meridian cap bill + brake errors. -/
lemma nearEnergy_dirDerivWithin (h : p.Brake b v) :
    dirDerivWithin univ v p.nearEnergy b = v.atT * (p.gauge b.atT).fare b
      + v.atT * (p.gauge b.atT).billBy b (stroke b.atT)
      + dirDerivWithin univ (p.strainedErr b v) density ((p.gauge b.atT).strained b) := by
  have s : RegularAt (stroke b.atT) b.loc := (stroke_cost h.toZone h.clock).reg
  unfold Part.nearEnergy Gauge.energy
  rw [(h.state_cd.after _ (density_regular.regAt univ_mem)).eqn]
  unfold base
  rw [Gauge.move_add (p.gauge b.atT) b (p.air_cost b.atT h.valid).reg s, dirDerivWithin_add_dir,
    dirDerivWithin_smul_dir, dirDerivWithin_add_dir, smul_eq_mul, mul_add]
  rfl

lemma sample (h : p.Brake b v) : Frame.Valid b :=
  ⟨h.valid, h.nn⟩

lemma nearEnergy_ok (h : p.Brake b v) :
    0 ≤ p.nearEnergy b ∧ b.crude ≼ₐ p.nearEnergy b ∧ p.nearEnergy b ≼ₐ fee * b.crude := by
  unfold Part.nearEnergy
  have u := (p.sound b.atT).energy_ge h.sample
  refine ⟨u.1, ?_, ?_⟩
  · unfold Frame.crude
    ctrop [u, rad_one h.valid]
  · dsimp only [Gauge.energy, density, Gauge.strained, Gauge.soft_fst, Gauge.soft_snd, gauge_d]
    ctrop [costs, (p.sound b.atT).soft2 h.valid, p.d_range b.atT, h.within, Frame.powers h.nn]

lemma err_nearEnergy (h : p.Brake b v) :
    dirDerivWithin univ (p.strainedErr b v) density ((p.gauge b.atT).strained b) ≼ₐ
      p.safety b.1 v.1 * fee⁻¹ * p.nearEnergy b := by
  have a : Part.pulse v ≼ₐ p.safety b.1 v.1 := by
    ctrop [(p.sound b.atT).tax_ok h.valid, h.safety, h.pulse, costs]
  rw [density_dirDerivWithin]
  dsimp only [Gauge.strained, Gauge.soft_fst, Gauge.soft_snd, strainedErr, strain, gauge_d]
  ctrop [a, h.nearEnergy_ok, h.safety, Frame.powers h.nn, h.swirl, h.mer, h.soft_err, p.d_range b.atT,
    costs, (p.sound b.atT).soft2 h.valid, (rad_shell h.valid).2, h.within]

/-- The brake errors are cheap. The cap bill carries an extra factor `ratio`,
infinitesimal within Near. -/
lemma nearEnergy_extra (h : p.Brake b v) (hn : Near b.1) :
    |dirDerivWithin univ v p.nearEnergy b - v.atT * (p.gauge b.atT).fare b| ≤
      p.safety b.1 v.1 / 2 * p.nearEnergy b := by
  rw [h.nearEnergy_dirDerivWithin, add_assoc, add_sub_cancel_left]
  have s : (p.gauge b.atT).billBy b (stroke b.atT) ≼ₐ
      ratio b.loc * unit b.loc / rad b.loc * p.nearEnergy b :=
    (p.sound b.atT).bill_cost h.sample (stroke_cost h.toZone h.clock)
  ctrop [s, (p.sound b.atT).tax_ok h.valid, h.safety,
    h.nearEnergy_ok, hn.small, h.err_nearEnergy, costs]

lemma near_funded {k : ℝ} (ready : NearReady k) (h : p.Brake b v) (hn : Near b.1) :
    Funded (nearFactor k) p.nearEnergy (p.nearReserve k) b v := by
  have due := ready p b.atT _ h.sample
  refine ⟨p.nearEnergy_regular.regAt univ_mem,
    (p.nearReserve_regular k).regAt univ_mem, h.nearEnergy_ok.1,
    ?_, ?_, p.nearReserve_bound k h.toAboard⟩
  · constructor <;> ctrop [h.nearEnergy_ok, costs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.margin k hn) h.nearEnergy_ok.1)
  rw [add_mul, mul_assoc]
  rw [← add_sub_cancel (v.atT * (p.gauge b.atT).fare b) (dirDerivWithin univ v p.nearEnergy b)]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg h.forward]
  exact add_le_add (mul_le_mul_of_nonneg_left due h.forward) (h.nearEnergy_extra hn)

end Brake

variable (p)

lemma near_paid {k : ℝ} (ready : NearReady k) : Paid p Near (nearFactor k) :=
  ⟨_, _, p.nearEnergy_regular.ni.mono (subset_univ _),
    (p.nearReserve_regular k).ni.mono (subset_univ _),
    fun _ _ hn h => h.near_funded ready hn⟩

end Part

end HarmonicTransfer.Capture

end

end OAI.MathematicalPhysics.NavierStokes
