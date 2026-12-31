module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartVocab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPriceRules
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Parameters for ordinary membranes

Reflecting proof, ADS §hcell.

We will solve a membrane problem throughout a parameter region including the
stress branches. `Reel` gives the parameters, `Reach` the region (including the
allowed widths).

We set mean frequencies here. The winding integrality constraint is quite loose
in relative size; still, if rounding separately for every width, we would have to
ensure choices also well-behaved for lifting. Instead we work at a single reference
width and use the dyadic nature of the rest.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

set_option genSizeOf false
set_option genInjectivity false

variable [Request] [Design] [Block]

@[ext (iff := false)] structure Reel where
  /-- Main width -/
  ell : K
  /-- Satellite width ratio, zero if absent -/
  ts : K
  /-- Ruling imbalance -/
  j : K
  /-- Normalized rotation coefficient -/
  w : K
  /-- Inclination sine -/
  s : K
  /-- Inclination cosine -/
  c : K
  /-- Target total energy -/
  σ : K
  /-- Extra parameter adjusting proportions -/
  z : K

namespace Reel
open Hart

instance : Inhabited Reel := ⟨⟨0,0,0,0,0,0,0,0⟩⟩

def tuple : Reel ≃ (K × K × K × K) × (K × K × K × K) where
  toFun p := ((p.ell,p.ts,p.j,p.w), (p.s,p.c,p.σ,p.z))
  invFun := fun ((l,t,j,w),(s,c,σ,z)) => ⟨l,t,j,w,s,c,σ,z⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Back := (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ)

instance : Reps Reel Back where
  Reads p := Reads (tuple p)
  exists_reads p := exists_reads (tuple p)
  unique hx hy := tuple.injective (hx.uniq hy)
  congr h := h.congr

theorem reads_iff {p : Reel} {x : Hy Back} : Reads p x ↔ Reads (tuple p) x := Iff.rfl

instance : Prices Reel := Gauze.prices tuple
instance : Arcs Reel := Gauze.arcs tuple

theorem arc_iff {p : K → Reel} : Arc p ↔ Arc (fun t => tuple (p t)) := Iff.rfl

theorem price_iff {q : ℝ} {p : Reel} : Price q p ↔ Price q (tuple p) := Iff.rfl

variable (p : Reel)

/-- Large logarithm -/
def Λ : K := -K.log p.ell

/-- Signed large parameter controlling longitudinal modulation -/
def k : K := p.j * p.Λ / 2 + p.w * p.c

def beta : K := p.σ * p.w

/-- Rotation in body frame -/
def spin : Fin 3 → K := p.beta • arr3 p.s 0 p.c

/-- Body to world frame at zero azimuth -/
def frm : KS3 :=
  let v := K.sqrt ((1 + p.c) / 2)
  KSph.toSph (packQ (arr3 0 (-p.s / (2*v)) 0) v)

/-- Primary-width regularized absolute sine -/
def size : K := |p.s| + plume

/-- Main valuation -/
def r : ℝ := (valZ p.ell).toReal

/-- Satellite valuation when present; otherwise same as main -/
def sat : ℝ := p.r + (valZ p.ts).toReal

/-- Nominal satellite for the Hartree system: can be present there passively,
even when absent in the actual membrane. -/
def ghost : K := if p.ts = 0 then mon a₁ else p.ts

/-- Total ruling energy, indexed on all its species -/
def share (i : Species) : K := p.σ * (1 + i.σ * p.j) / 2

/-- Species used as coordinates in the membrane -/
def used (i : Species) : Prop := i ≠ .sat ∨ p.ts ≠ 0

section

variable [Selection]

structure Reach : Prop where
  widths : ∃ c v, (Port.mk p.ell p.ts c v).Admits
  circle : p.s^2 + p.c^2 = 1
  sine : -0.01 ≤ p.s
  cosine : -0.01 ≤ p.c
  mass : p.σ ∈ Set.Icc 0.5 2
  imbal : p.j * K.sqrt p.Λ ≲ₖ[haze] 1
  left : K.sqrt p.Λ ≲ₖ[haze] p.k
  right : Price (-1 + a₀/2) p.w
  tube : p.w ≲ₖ[haze] p.k
  tune : |p.z| ≤ Selection.margin

def mass (i : Species) : K :=
  if i = .sat then 1 else p.share i * Selection.frac p.z i

/-- Positive reference width (larger than all admitted widths) -/
def spool : K :=
  let n := K.floor (K.log (mon (-0.5)) / K.log 2)
  mon 1 * K.exp (n * K.log 2)

def rounded (i : Species) : K :=
  2 * spool^2 * K.floor (Selection.freq 1 i / (2 * spool^2))

/-- Mean frequency in rescaled units. Actual winding uses division by width squared. -/
def freq (i : Species) : K :=
  if i = .sat then rounded i / p.ghost^2 else rounded i

end

section Colors
variable [Loom]

/-- Assign chamber species to cell colors. -/
def col : Species → Clr
  | .sat => 0
  | .narrow => 1
  | .broad => 2
  | .outer (false,false) => 3
  | .outer (false,true) => 4
  | .outer (true,false) => 5
  | .outer (true,true) => 6

/-- Used color -/
def Active (c : Clr) : Prop := ∃ i, p.used i ∧ col i = c

open Classical in
/-- Extract species from an active color. -/
def shade (c : Clr) : Species := Classical.epsilon fun i => col i = c

open Classical in
/-- Re-index active data to colors; set to `off` at all inactive colors. -/
def wire {X : Type} (off : X) (f : Species → X) (c : Clr) : X :=
  if p.Active c then f (shade c) else off

end Colors

/-! ### Rounding -/

private theorem ln2 : 0 < K.log (2:K) := by
  simpa only [K.log_one] using K.log_lt_log zero_lt_one (one_lt_two (α := K))

-- Exact powers of two are integers when the exponent is a positive
-- model integer. Use the log to stay safely inside the moderate range.

private theorem dyadic {x : K} (hx : 1 < x) (h : IntK (K.log x / K.log 2)) : IntK x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog : 0 < K.log x := by simpa using K.log_lt_log zero_lt_one hx
  obtain ⟨z,hz⟩ := h
  have hl : Reads (K.log 2) (Real.log 2) := Reads.log (Reads.ofNat ..) (by norm_num)
  have ha := hz.mul hl
  rw [div_mul_cancel₀ _ ln2.ne'] at ha
  have hb := ha.exp (.log x)
  rw [K.exp_log hx0] at hb
  refine ⟨(2:ℤ) ^ Int.toNat z, hb.congr ((hz.ev_pos (div_pos hlog ln2)).mono ?_)⟩
  intro _ hz0
  have hn : 0 ≤ (z:ℤ) := by exact_mod_cast hz0.le
  simp only [Int.cast_pow, Int.cast_ofNat]
  have e : ((z:ℤ) : ℝ) = z.toNat := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
  rw [e, Real.exp_nat_mul, Real.exp_log (by norm_num)]

private theorem log_round (v : K) (hv : 0 < v) :
    let n := K.floor (K.log v / K.log 2)
    let x := K.exp (n * K.log 2)
    0 < x ∧ K.log x = n * K.log 2 ∧ x ≐ₖ[thin] v := by
  intro n x
  have le : n * K.log 2 ≤ K.log v := (le_div_iff₀ ln2).mp (K.floor_le _)
  have ok := (ExpOK.log v).of_le le
  have lt : K.log v < n * K.log 2 + K.log 2 := by
    rw [← add_one_mul]
    exact (div_lt_iff₀ ln2).mp (K.lt_floor_add_one _)
  have le1 : x ≤ v := (K.exp_le_exp (.log v) le).trans_eq (K.exp_log hv)
  have le2 := K.exp_le_exp (ok.add (.log 2)) lt.le
  rw [K.exp_log hv, K.exp_add ok (.log 2), K.exp_log (by norm_num)] at le2
  have hp := pos_of_mul_pos_left (hv.trans_le le2) (by norm_num)
  have two : (2:K) ≲ₖ[thin] 1 := by simpa only [map_ofNat] using (KBound.real (b := thin) 2)
  exact ⟨hp,K.log_exp ok hp,.of_le hp.le le1,
    (KBound.of_le hv.le le2).trans (.mul_right .rfl two)⟩

theorem spool_pos : 0 < spool :=
  mul_pos (mon_pos _) (log_round _ (mon_pos (-0.5))).1

theorem spool_price : ExactPrice 0.5 spool := by
  have h := exactPrice_iff_ksame.mpr (log_round _ (mon_pos (-0.5))).2.2
  rw [show (0.5:ℝ) = 1 + -0.5 by norm_num]
  exact (ExactPrice.mon 1).mul h

theorem spool_log : IntK (K.log (spool / mon 1) / K.log 2) := by
  unfold spool
  dsimp only
  rw [mul_div_cancel_left₀ _ (mon_pos _).ne', (log_round _ (mon_pos (-0.5))).2.1,
    mul_div_cancel_right₀ _ ln2.ne']
  exact .floor _

variable [Selection] {p}

theorem Reach.ell_pos (h : p.Reach) : 0 < p.ell := by
  obtain ⟨_,_,hw⟩ := h.widths
  exact hw.ell_pos

theorem Reach.spool_int (h : p.Reach) : IntK (spool / p.ell) := by
  obtain ⟨_,_,hw⟩ := h.widths
  have e : High 0.5 p.ell := hw.ell_price.high (by norm_num)
  refine dyadic ((one_lt_div h.ell_pos).mpr ?_) ?_
  · have k := high_iff_kstrict.mp e
    have lt := (k.trans_bound (low_iff_kbound.mp spool_price.low)).lt
    rwa [abs_of_pos h.ell_pos,abs_of_pos spool_pos] at lt
  · rw [← div_mul_div_cancel₀ (mon_pos 1).ne' (a := spool) (c := p.ell),
      K.log_mul (div_pos spool_pos (mon_pos 1)).ne' (div_pos (mon_pos 1) h.ell_pos).ne',
      add_div]
    exact spool_log.add hw.ell_int

theorem Reach.ts_int (h : p.Reach) : IntK p.ts⁻¹ := by
  by_cases e : p.ts = 0
  · rw [e,inv_zero]; exact .zero
  obtain ⟨_,_,hw⟩ := h.widths
  have sg : 0 < satGap := by unfold satGap; price []
  have ht : 0 < p.ts := lt_of_le_of_ne hw.ts_nonneg (Ne.symm e)
  have k := (high_iff_kstrict.mp (hw.ts_price.high sg)).lt
  change |p.ts| < |mon 0| at k
  rw [mon_zero, abs_one, abs_of_pos ht] at k
  apply dyadic ((one_lt_inv₀ ht).mpr k)
  rw [K.log_inv,neg_div]
  exact (hw.ts_int e).neg

private theorem wind_rounded (h : p.Reach) (i : Species) :
    IntK (rounded i / p.ell^2 / 2) := by
  let n := K.floor (Selection.freq 1 i / (2 * spool^2))
  have eq : rounded i / p.ell^2 / 2 = n * (spool / p.ell)^2 := by
    change 2 * spool^2 * n / p.ell^2 / 2 = _
    rw [div_pow]; ring
  rw [eq,sq]
  exact (IntK.floor _).mul (h.spool_int.mul h.spool_int)

/-- Windings satisfy integrality even after division by two. -/
theorem Reach.wind_freq (h : p.Reach) {i} (hi : p.used i) :
    IntK (p.freq i / p.ell^2 / 2) := by
  by_cases e : i = .sat
  · have ht := hi.resolve_left (not_not_intro e)
    rw [freq, ite_eq_left e, ghost, ite_eq_right ht, div_right_comm _ (p.ts^2),
      div_right_comm _ (p.ts^2), div_eq_mul_inv _ (p.ts^2), ← inv_pow, sq p.ts⁻¹]
    exact (wind_rounded h i).mul (h.ts_int.mul h.ts_int)
  rw [freq, ite_eq_right e]
  exact wind_rounded h i

theorem rounded_sub (i : Species) : Price 1 (rounded i - Selection.freq 1 i) := by
  let b := 2 * spool^2
  have hp : 0 < b := mul_pos (by norm_num) (pow_pos spool_pos _)
  have hb : Price 1 b := by
    have q := (Price.ofNat 2).mul (spool_price.price.pow 2)
    norm_num at q
    exact q
  let x := Selection.freq 1 i
  refine hb.of_abs_le ?_
  change |b * K.floor (x / b) - x| ≤ |b|
  have le := (le_div_iff₀' hp).mp (K.floor_le (x / b))
  rw [abs_of_nonpos (sub_nonpos.mpr le), neg_sub, abs_of_pos hp]
  have lt := (div_lt_iff₀' hp).mp (K.lt_floor_add_one (x / b))
  rw [mul_add,mul_one] at lt
  exact sub_le_iff_le_add'.mpr lt.le

theorem Reach.ghost_pos (h : p.Reach) : 0 < p.ghost := by
  obtain ⟨_,_,hw⟩ := h.widths
  unfold ghost
  split
  · exact mon_pos _
  · exact lt_of_le_of_ne hw.ts_nonneg (Ne.symm (by assumption))

theorem target_pos (i : Species) : 0 < Selection.freq 1 i := by
  refine inv_pos.mpr (pow_pos ?_ _)
  cases i with
  | narrow => exact slip_pos
  | broad => exact zero_lt_one
  | sat => exact zero_lt_one
  | outer o => exact mul_pos halo_pos (Selection.plain.scale_pos _)

theorem target_price (i : Species) : ExactPrice 0 (Selection.freq 1 i) := by
  have a : ExactPrice 0 (Selection.kit.aim 1 i) := by
    cases i with
    | narrow => exact slip_price
    | broad => exact .one
    | sat => exact .one
    | outer o =>
      have cost : ExactPrice 0 (Selection.α o) := by
        rw [exactPrice_iff_ksame, mon_zero]
        exact (Selection.plain.scale o).mono (Budget.base_le _)
      change ExactPrice 0 (halo * Selection.α o)
      simpa using halo_price.mul cost
  change ExactPrice 0 ((Selection.kit.aim 1 i ^ 2)⁻¹)
  simpa only [mul_zero, neg_zero] using (a.pow 2).inv

theorem rounded_price (i : Species) : ExactPrice 0 (rounded i) := by
  have h := (target_price i).add ((rounded_sub i).high zero_lt_one)
  rwa [add_sub_cancel] at h

theorem rounded_pos (i : Species) : 0 < rounded i := by
  have hp := target_pos i
  have hs := high_iff_kstrict.mp ((rounded_sub i).high zero_lt_one)
  have k := (hs.trans_bound (exactPrice_iff_ksame.mp (target_price i)).2).lt
  rw [abs_of_pos hp,abs_sub_comm] at k
  exact (sub_lt_self_iff _).mp ((le_abs_self _).trans_lt k)

theorem Reach.freq_pos (h : p.Reach) (i) : 0 < p.freq i := by
  unfold freq; split
  · exact div_pos (rounded_pos i) (pow_pos h.ghost_pos _)
  exact rounded_pos i

theorem Reach.freq_approx (h : p.Reach) (i) :
    Price 1 (p.freq i / Selection.freq p.ghost i - 1) := by
  have e : p.freq i / Selection.freq p.ghost i = rounded i / Selection.freq 1 i := by
    cases i with
    | sat =>
      change _ / ((p.ghost^2)⁻¹) = _ / (((1:K)^2)⁻¹)
      rw [freq, ite_eq_left rfl,div_inv_eq_mul,div_mul_cancel₀ _ (pow_pos h.ghost_pos _).ne',
        one_pow, inv_one, div_one]
    | _ => rfl
  rw [e]
  have k := (rounded_sub i).div (target_price i).low
  rwa [sub_zero,sub_div,div_self (target_pos i).ne'] at k

/-! ### Some consequences of `Reach` -/

omit [Selection] in
private theorem exactVal {x : K} (e : x ≠ 0) : ExactPrice (valZ x).toReal x := by
  obtain ⟨r,hr⟩ := exists_exact e
  rw [exactPrice_iff_valZ.mp hr, EReal.toReal_coe]
  exact hr

namespace Reach

theorem ell_price (h : p.Reach) : ExactPrice p.r p.ell := exactVal h.ell_pos.ne'

theorem r_lo (h : p.Reach) : 1 ≤ p.r := by
  obtain ⟨_,_,hw⟩ := h.widths
  exact hw.ell_price.le h.ell_price.low

theorem r_hi (h : p.Reach) : p.r ≤ 1+a₁/8 := by
  obtain ⟨_,_,hw⟩ := h.widths
  exact neg_le_neg_iff.mp (hw.ell_inv.le h.ell_price.inv.low)

theorem Λ_lo (h : p.Reach) : K.logSize / 2 ≤ p.Λ := by
  have q : 1 / (2:ℝ) < p.r := lt_of_lt_of_le (by norm_num) h.r_lo
  have k := (high_iff_kstrict.mp (h.ell_price.price.high q)).lt
  rw [abs_of_pos h.ell_pos,abs_of_pos (mon_pos _)] at k
  have g := neg_le_neg (K.log_le_log h.ell_pos k.le)
  rw [K.log_mon,map_div₀,map_one,map_ofNat,neg_mul,neg_neg,mul_comm,← mul_div_assoc,
    mul_one] at g
  exact g

theorem Λ_hi (h : p.Reach) : p.Λ ≤ 2 * K.logSize := by
  have q : p.r < 2 := lt_of_le_of_lt h.r_hi (by price [])
  have k := ((high_iff_kstrict.mp ((Price.mon _).high q)).trans_bound
    (exactPrice_iff_ksame.mp h.ell_price).2).lt
  rw [abs_of_pos h.ell_pos,abs_of_pos (mon_pos _)] at k
  have g := neg_le_neg (K.log_le_log (mon_pos _) k.le)
  rw [K.log_mon,map_ofNat,neg_mul,neg_neg] at g
  exact g

theorem Λ_pos (h : p.Reach) : 0 < p.Λ :=
  lt_of_lt_of_le (half_pos K.logSize_pos) h.Λ_lo

theorem Λ_same (h : p.Reach) : p.Λ ≐ₖ K.logSize := by
  have two : (2:K) ≲ₖ 1 := by simpa only [map_ofNat] using KBound.real (b := Budget.base) 2
  have lo : K.logSize ≤ p.Λ * 2 := (div_le_iff₀ (by norm_num)).mp h.Λ_lo
  exact ⟨(KBound.of_le h.Λ_pos.le h.Λ_hi).trans (.mul_left two .rfl),
    (KBound.of_le K.logSize_pos.le lo).trans (.mul_right .rfl two)⟩

theorem root_large (h : p.Reach) : 1 ≺ₖ[haze] K.sqrt p.Λ := by
  intro e
  apply haze_logSize
  have hp := (e.pow 2)
  rw [K.sq_sqrt h.Λ_pos.le, one_pow] at hp
  exact h.Λ_same.2.up.trans hp

theorem k_large (h : p.Reach) : 1 ≺ₖ[haze] p.k := h.root_large.trans_bound h.left
theorem k_ne (h : p.Reach) : p.k ≠ 0 := h.k_large.nz

theorem j_small (h : p.Reach) : p.j ≺ₖ[haze] 1 := by
  intro e
  apply h.root_large
  rw [← one_mul (K.sqrt p.Λ)]
  exact (e.mul .rfl).trans h.imbal

theorem k_price (h : p.Reach) : Price (-1+a₀/2) p.k := by
  have cp : Price 0 p.c :=
    (Price.one).of_abs_le (by
      rw [abs_one, ← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow,
        ← h.circle]; exact le_add_of_nonneg_left (sq_nonneg _))
  have j := (haze_price h.j_small.bound).mul (Price.log p.ell).neg
  have two : Low 0 (2:K) := by
    simpa only [map_ofNat] using (ExactPrice.real (by norm_num : (2:ℝ) ≠ 0)).low
  exact ((j.div two).mono (by price [])).add (by simpa using h.right.mul cp)

theorem sat_lo (h : p.Reach) : p.r ≤ p.sat := by
  by_cases e : p.ts = 0
  · simp [sat, e,valZ_top_iff.mpr (rfl (a := (0:K)))]
  obtain ⟨_,_,hw⟩ := h.widths
  exact le_add_of_nonneg_right ((by unfold satGap; price [] : 0 ≤ satGap).trans
    (hw.ts_price.le (exactVal e).low))

theorem sat_hi (h : p.Reach) : p.sat ≤ 1 + a₁ := by
  by_cases e : p.ts = 0
  · simp [sat, e,valZ_top_iff.mpr (rfl (a := (0:K)))]
    exact h.r_hi.trans (by price [])
  obtain ⟨_,_,hw⟩ := h.widths
  have eq : p.ell = mon 1 := hw.sat_ell e
  have one := h.ell_price
  rw [eq] at one
  exact add_le_add (one.price.le (ExactPrice.mon 1).low)
    (neg_le_neg_iff.mp (hw.ts_inv.le (exactVal e).inv.low))

end Reach

omit [Selection]

theorem lifts_iff {P R : Type} [Reps P R] {s : Set P} {f : P → Reel} :
    LiftsOn f s ↔ LiftsOn (fun x => tuple (f x)) s := Iff.rfl

variable [Loom]

private def back : ℕ → Species
  | 0 => .sat
  | 1 => .narrow
  | 2 => .broad
  | 3 => .outer (false,false)
  | 4 => .outer (false,true)
  | 5 => .outer (true,false)
  | _ => .outer (true,true)

theorem col_injective : Function.Injective col := by
  have hn := Loom.nclr_ge
  have h (a : ℕ) (ha : a < 8) : (Fin.ofNat Loom.nclr a).val = a :=
    (Fin.val_ofNat _ a).trans (Nat.mod_eq_of_lt (ha.trans_le hn))
  apply Function.LeftInverse.injective (g := fun i => back i.val)
  rintro (_|_|⟨_|_,_|_⟩|_)
  · exact congrArg back (h 1 (by decide))
  · exact congrArg back (h 2 (by decide))
  · exact congrArg back (h 3 (by decide))
  · exact congrArg back (h 4 (by decide))
  · exact congrArg back (h 5 (by decide))
  · exact congrArg back (h 6 (by decide))
  · exact congrArg back (h 0 (by decide))

theorem shade_col (i : Species) : shade (col i) = i :=
  col_injective (Classical.epsilon_spec (p := fun s => col s = col i) ⟨i, rfl⟩)

theorem active_col (i : Species) : p.Active (col i) ↔ p.used i := by
  constructor
  · rintro ⟨j,h,e⟩; exact col_injective e ▸ h
  · exact fun h => ⟨i,h,rfl⟩

theorem wire_col {i : Species} (hi : p.used i) {X : Type} (off : X) (f : Species → X) :
    p.wire off f (col i) = f i := by
  rw [wire, ite_eq_left ((active_col _).mpr hi), shade_col]

theorem Active.col {c} (h : p.Active c) : col (shade c) = c := by
  obtain ⟨_,_,rfl⟩ := h
  rw [shade_col]

theorem Active.used {c} (h : p.Active c) : p.used (shade c) :=
  (active_col _).mp (by rwa [h.col])

end Reel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
