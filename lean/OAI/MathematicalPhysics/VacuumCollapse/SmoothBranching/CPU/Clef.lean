module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkScene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.PermitAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# Chords in the coarse frequency group (Ck6)

Implement the keys for event certificates. We can keep the frequency
bookkeeping separate from the prices (even coarse ones) by switching to
a coarser valuation for the geometric part of the argument.

* `oct`: the subpower budget for the coarse valuation
* `Below x d`, `Above x d`, `Rings x d`: upper, lower and two-sided
  bounds on the magnitude of `x` in coarse valuation (frequency units).
* `Key`, `press`: hyper-vector modulo terms below 430 (soft errors)

This group of keys can include arbitrarily large frequencies.
We keep track of their magnitudes only up through 1000.
We then set up scenes, and prove rules involving two-wave interactions.
Finally we prove the incidence rule via gate geometry.
The kit and its soundness lemma are at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Clef

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section
open scoped CArith RealArith Ultra.Grow

section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Param
open scoped FastInstances FastInstances.Normed

variable [Scale]

/-! ## The coarse valuation -/

def oct : Budget := Budget.subpow 0 hh⁻¹
def peak (a : ℝ) : Hy ℝ := (hh⁻¹) ^ (a / 1000)

def Below (x : Hy ℝ) (a : ℝ) := x ≲[oct] peak a
def Above (x : Hy ℝ) (a : ℝ) := peak a ≲[oct] x

structure Rings (x : Hy ℝ) (a : ℝ) : Prop where
  below : Below x a
  above : Above x a

section
variable {x y z : Hy ℝ} {a b : ℝ}
variable {E : Type} [NormedAddCommGroup E] {k p : Hy E}

lemma Below.zero : Below 0 a := Budget.Bound.zero

lemma Below.upper (h : Below x a) : x ≲[oct] peak a := h
lemma Above.lower (h : Above x a) : peak a ≲[oct] x := h

lemma Below.of_le (h : Below y a) (g : x ≲[oct] y) : Below x a :=
  g.trans h

lemma Above.of_ge (h : Above x a) (g : x ≲[oct] y) : Above y a :=
  h.lower.trans g

lemma Below.of_eq (h : Below x a) (e : Ev (y = x)) : Below y a :=
  h.of_le (.of_ev_eq e)

lemma Above.of_eq (h : Above x a) (e : Ev (x = y)) : Above y a :=
  h.of_ge (.of_ev_eq e)

lemma Rings.of_same (h : Rings x a) (g : y ≐[oct] x) : Rings y a :=
  ⟨h.below.of_le g.1, h.above.of_ge g.2⟩

lemma Rings.of_eq (h : Rings x a) (e : Ev (x = y)) : Rings y a :=
  ⟨h.below.of_eq (e.mono Eq.symm), h.above.of_eq e⟩

lemma Below.add (h : Below x a) (g : Below y a) : Below (x + y) a :=
  h.upper.add g

lemma Below.norm_zero : Below ‖(0 : E)‖ a := by
  simp only [_root_.norm_zero]; exact .zero

lemma Below.norm_add (h : Below ‖k‖ a) (g : Below ‖p‖ a) :
    Below ‖k+p‖ a :=
  (h.add g).of_le (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))

lemma Below.norm_neg (h : Below ‖k‖ a) : Below ‖-k‖ a :=
  h.of_eq (.of_forall (_root_.norm_neg _))

lemma Below.norm_sub (h : Below ‖k‖ a) (g : Below ‖p‖ a) : Below ‖k-p‖ a := by
  simp only [sub_eq_add_neg]; exact h.norm_add g.norm_neg

lemma Rings.norm_neg (h : Rings ‖k‖ a) : Rings ‖-k‖ a :=
  h.of_eq (.of_forall (_root_.norm_neg _).symm)

lemma peak_rings (a : ℝ) : Rings (peak a) a :=
  ⟨Budget.Bound.rfl, Budget.Bound.rfl⟩

lemma one : Rings 1 0 :=
  (peak_rings 0).of_eq (.of_forall (by intro; rw [peak, zero_div, Real.rpow_zero]))

section
variable [Fact Scale.Ok]

lemma sub_le_oct : sub ≤ oct :=
  scaleOk.huge.subpow_anti (Nat.zero_le _)

lemma level_le_oct : Budget.level YY ≤ oct :=
  level_le_sub.trans sub_le_oct

lemma huge : Huge 0 hh⁻¹ := scaleOk.huge.of_level (Nat.zero_le _)

lemma peak_cmp : peak a ≲[oct] peak b ↔ a ≤ b := by
  unfold peak oct
  rw [huge.rpow_le_rpow (.const _) (.const _), ev_const,
    div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 1000)]

lemma peak_pos (a : ℝ) : Ev (0 < peak a) :=
  huge.rpow_pos _

lemma peak_add (a b : ℝ) : Ev (peak (a+b) = peak a * peak b) :=
  huge.pos.mono fun e => by rw [peak, add_div, Real.rpow_add e]; rfl

lemma Below.mono (h : Below x a) (e : a ≤ b) : Below x b :=
  h.upper.trans (peak_cmp.mpr e)

lemma Above.mono (h : Above x a) (e : b ≤ a) : Above x b :=
  (peak_cmp.mpr e).trans h

lemma Above.le (h : Above x a) (g : Below x b) : a ≤ b :=
  peak_cmp.mp (h.lower.trans g)

lemma Rings.unique (h : Rings x a) (g : Rings x b) : a = b :=
  le_antisymm (h.above.le g.below) (g.above.le h.below)

lemma Below.lt (h : Below x a) (g : Above y b) (e : a < b) : x ≺[oct] y :=
  fun q => e.not_ge (g.le (h.of_le q))

lemma Below.lt_sub (h : Below x a) (g : Above y b) (e : a < b) : x ≺[sub] y :=
  fun q => h.lt g e (q.mono sub_le_oct)

lemma Below.lt_level (h : Below x a) (g : Above y b) (e : a < b) :
    x ≺[Budget.level YY] y :=
  fun q => h.lt g e (q.mono level_le_oct)

lemma Above.nz (h : Above x a) : Ev (x ≠ 0) :=
  (Below.zero.lt h (sub_lt_self a one_pos)).nz

lemma Above.norm_nz (h : Above ‖k‖ a) : Ev (k ≠ 0) :=
  h.nz.mono norm_ne_zero_iff.mp

lemma Below.mul (h : Below x a) (g : Below y b) :
    Below (x * y) (a+b) :=
  (h.upper.mul g).trans (.of_ev_eq ((peak_add ..).mono Eq.symm))

lemma Above.mul (h : Above x a) (g : Above y b) :
    Above (x * y) (a+b) :=
  .of_ge ((peak_rings _).of_eq (peak_add ..)).above (h.lower.mul g)

lemma Rings.mul (h : Rings x a) (g : Rings y b) : Rings (x*y) (a+b) :=
  ⟨h.below.mul g.below, h.above.mul g.above⟩

lemma Below.cancel (h : Below (x * y) a) (g : Above y b) : Below x (a-b) := by
  have e := peak_add (a-b) b
  rw [sub_add_cancel] at e
  show x ≲[oct] _
  ugrow [e, h.upper, g.lower, peak_pos b]

lemma Below.unsq (h : Below (x ^ 2) a) : Below x (a/2) := by
  have e := peak_add (a/2) (a/2)
  rw [add_halves] at e
  show x ≲[oct] _
  ugrow [e, h.upper]

lemma Rings.noise (h : Rings ‖k‖ a) (g : Below ‖p-k‖ b) (e : b < a) :
    Rings ‖p‖ a := by
  have n : Ev (|‖p‖ - ‖k‖| ≤ ‖p-k‖) :=
    .of_forall (abs_norm_sub_norm_le ..)
  exact h.of_same (by ugrow [n, g.lt h.above e])

lemma rings_between (lo : Above x a) (hi : Below x b) :
    ∃ d, Rings x d := by
  let pol : Budget := Budget.poly 0 hh⁻¹
  have le : oct ≤ pol := Budget.subpow_le_poly _ _
  have same (t : ℝ) : peak t ≐[pol] 1 :=
    huge.same_poly_rpow (.const _)
  have mid : x ≐[pol] 1 :=
    ⟨(hi.upper.mono le).trans (same _).1, (same a).2.trans (lo.lower.mono le)⟩
  obtain ⟨r, hr, h⟩ := huge.exists_exponent mid
  obtain ⟨s, hs⟩ := std_zero_iff.mp hr
  refine ⟨1000*s, ((peak_rings _).of_eq ?_).of_same h⟩
  filter_upwards [hs] with _ e
  rw [peak, e, mul_div_cancel_left₀ s (by norm_num : (1000:ℝ) ≠ 0)]

lemma rpow0 {r : Hy ℝ} (hr : Freq0 r a) : Rings (hh ^ (-r)) a := by
  simp only [Real.rpow_neg_eq_inv_rpow]
  constructor
  · apply huge.bound_subpow_rpow_iff.mpr
    intro ε he pos
    obtain ⟨t, e⟩ := std_zero_iff.mp he
    have p : 0 < t := ev_const.mp <| (e.and pos).mono fun ⟨e,p⟩ => p.trans_eq e
    carith [hr, p, e]
  · apply huge.bound_subpow_rpow_iff.mpr
    intro ε he pos
    obtain ⟨t, e⟩ := std_zero_iff.mp he
    have p : 0 < t := ev_const.mp <| (e.and pos).mono fun ⟨e,p⟩ => p.trans_eq e
    carith [hr, p, e]

lemma rpow (r : ℝ) : Rings (hh ^ r) (-1000 * r) := by
  simpa only [neg_neg, neg_mul, mul_neg] using rpow0 (Freq0.const (-r))

lemma rings_of_freq {r : Hy ℝ} (hk : Freq k r) (hr : Freq0 r a) :
    Rings (‖k‖ + 1) a :=
  (rpow0 hr).of_same ⟨hk.2.1.mono sub_le_oct, hk.2.2.mono sub_le_oct⟩

end

lemma above_not_below (h : ¬Below x a) : Above x a :=
  (show peak a ≺[oct] x from h).bound

end

/-! ## Keys and pitches -/

def mute : AddSubgroup (Hy (V 4)) where
  carrier := {k | Scale.Ok → Below ‖k‖ 430}
  zero_mem' _ := .norm_zero
  add_mem' h g ok := (h ok).norm_add (g ok)
  neg_mem' h ok := (h ok).norm_neg

def Key := Hy (V 4) ⧸ mute

instance : AddCommGroup Key := inferInstanceAs (AddCommGroup (Hy (V 4) ⧸ mute))

def press (k : Hy (V 4)) : Key := QuotientAddGroup.mk' mute k

variable {k p : Hy (V 4)} {a d : ℝ} {q : Key}

lemma press_exists (q : Key) : ∃ k : Hy (V 4), press k = q :=
  QuotientAddGroup.mk'_surjective mute q

lemma press_add (k p : Hy (V 4)) : press (k+p) = press k + press p :=
  rfl

lemma press_zero : press 0 = 0 :=
  rfl

lemma press_sub (k p : Hy (V 4)) : press (k-p) = press k - press p :=
  rfl

lemma press_sum {ι : Type} [Fintype ι] (k : ι → Hy (V 4)) :
    press (∑ i, (k i : V 4)) = ∑ i, press (k i) := by
  have e : Eq (α := Hy (V 4)) (∑ i, (k i : V 4)) (@Finset.sum _ _ _ Finset.univ k) := by
    funext j
    rw [Finset.sum_apply]
  rw [e]
  exact map_sum (QuotientAddGroup.mk' mute) k _

lemma press_eq' : press k = press p ↔ (Scale.Ok → Below ‖k-p‖ 430) :=
  QuotientAddGroup.eq_iff_sub_mem

lemma press_congr (e : Ev (k = p)) : press k = press p :=
  press_eq'.mpr fun _ =>
    (Below.zero.of_eq (e.mono fun e => by rw [e, sub_self, norm_zero]))

lemma press_close (e : ‖k - p‖ ≲[sub] hh ^ (-(0.43 : ℝ))) : press k = press p := by
  refine press_eq'.mpr fun ok => ?_
  let := ok.fact
  exact ((rpow _).below.of_le (e.mono sub_le_oct)).mono (by norm_num)

/-- The key has frequency at most a, after clamping within [430, 1000]. -/
def LowPass (q : Key) (a : ℝ) :=
  430 ≤ a ∧ (a < 1000 → ∀ {k : Hy (V 4)}, press k = q → Below ‖k‖ a)

def pitch (q : Key) : ℝ := sInf {a | LowPass q a}

section
variable [Fact Scale.Ok]

lemma mute_of_eq (e : press k = press p) : Below ‖k-p‖ 430 :=
  press_eq'.mp e scaleOk

lemma press_eq_zero : press k = 0 ↔ Below ‖k‖ 430 := by
  rw [← press_zero, press_eq']
  simp only [sub_zero]
  exact ⟨fun h => h scaleOk, fun h _ => h⟩

lemma lowPass_iff :
    LowPass (press k) a ↔ 430 ≤ a ∧ (a < 1000 → Below ‖k‖ a) := by
  refine ⟨fun h => ⟨h.1, fun e => h.2 e rfl⟩, fun h => ⟨h.1, fun e p eq => ?_⟩⟩
  simpa only [sub_add_cancel] using ((mute_of_eq eq).mono h.1).norm_add (h.2 e)

private lemma least (k : Hy (V 4)) :
    ∃ b, ∀ a, LowPass (press k) a ↔ b ≤ a := by
  by_cases lo : Below ‖k‖ 430
  · exact ⟨430, fun a => lowPass_iff.trans
      ⟨And.left, fun e => ⟨e, fun _ => lo.mono e⟩⟩⟩
  by_cases hi : Below ‖k‖ 1000
  · obtain ⟨b, r⟩ := rings_between (above_not_below lo) hi
    refine ⟨b, fun a => lowPass_iff.trans ⟨?_, ?_⟩⟩
    · intro h
      by_cases e : a < 1000
      · exact r.above.le (h.2 e)
      · exact (r.above.le hi).trans (le_of_not_gt e)
    · exact fun e => ⟨((above_not_below lo).le r.below).trans e, fun _ => r.below.mono e⟩
  · refine ⟨1000, fun a => lowPass_iff.trans ⟨?_, ?_⟩⟩
    · exact fun h => le_of_not_gt fun e => hi ((h.2 e).mono e.le)
    · exact fun h => ⟨le_trans (by norm_num) h, fun e => (h.not_gt e).elim⟩

lemma pitch_le_iff : pitch q ≤ a ↔ LowPass q a := by
  obtain ⟨k, rfl⟩ := press_exists q
  obtain ⟨b,h⟩ := least k
  have eq : pitch (press k) = b :=
    IsLeast.csInf_eq ⟨(h _).mpr le_rfl, fun _ e => (h _).mp e⟩
  rw [eq, h]

lemma pitch_lower (q : Key) : 430 ≤ pitch q :=
  (pitch_le_iff.mp le_rfl).1

lemma pitch_upper (q : Key) : pitch q ≤ 1000 :=
  pitch_le_iff.mpr ⟨by norm_num, fun e => (lt_irrefl _ e).elim⟩

lemma pitch_zero : pitch 0 = 430 := by
  apply le_antisymm _ (pitch_lower _)
  exact pitch_le_iff.mpr ⟨le_rfl, fun _ _ e => press_eq_zero.mp e⟩

lemma pitch_below (h : pitch (press k) ≤ a) (cap : a < 1000) : Below ‖k‖ a :=
  (pitch_le_iff.mp h).2 cap rfl

lemma pitch_strict (n : q ≠ 0) : 430 < pitch q := by
  obtain ⟨k, rfl⟩ := press_exists q
  exact lt_of_not_ge fun h => n (press_eq_zero.mpr (pitch_below h (by norm_num)))

lemma pitch_add (q r : Key) :
    pitch (q+r) ≤ max (pitch q) (pitch r) := by
  obtain ⟨k, rfl⟩ := press_exists q
  obtain ⟨p, rfl⟩ := press_exists r
  rw [← press_add, pitch_le_iff, lowPass_iff]
  exact ⟨(pitch_lower _).trans (le_max_left ..), fun cap =>
    (pitch_below (le_max_left ..) cap).norm_add (pitch_below (le_max_right ..) cap)⟩

lemma Rings.pitch_eq (h : Rings ‖k‖ a) (lo : 430 ≤ a) (hi : a ≤ 1000) :
    pitch (press k) = a :=
  le_antisymm (pitch_le_iff.mpr (lowPass_iff.mpr ⟨lo, fun _ => h.below⟩)) <|
    le_of_not_gt fun e => e.not_ge (h.above.le (pitch_below le_rfl (e.trans_le hi)))

variable [Clock] {b : Hy Beam}

private lemma norm_plus_one (h : Note b d) : Rings (‖b.k‖ + 1) d :=
  let ⟨_, f, g⟩ := h.coarse
  rings_of_freq f g

lemma note_rings (h : Note b d) (hi : 430 < d) : Rings ‖b.k‖ d := by
  have z := norm_plus_one h
  have s := one.below.lt z.above ((by norm_num : (0:ℝ)<430).trans hi)
  exact z.of_same (by ugrow [s])

lemma note_pitch (h : Note b d) : pitch (press b.k) = max 430 d := by
  rcases lt_or_ge 430 d with e|e
  · exact ((note_rings h e).pitch_eq e.le h.cap).trans (max_eq_right e.le).symm
  · have v : Below ‖b.k‖ 430 :=
      ((norm_plus_one h).below.mono e).of_le (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (le_add_of_nonneg_right one_pos.le)))
    rw [press_eq_zero.mpr v, pitch_zero, max_eq_left e]

end

/-! ## Two-wave geometry

`Q` is the principal quadratic form;
`P` a linear form controlling size on the characteristic set.
Only the YY-standard part of the symbol is assumed good.
-/

open scoped Matrix.Norms.Elementwise
sb_fix_matrix

local notation "ly" => Budget.level YY
variable {g : Hy (Mat 4 4)}

def Q (m : Mat 4 4) (v : V 4) : ℝ := bil m v v
def P (m : Mat 4 4) (v : V 4) : ℝ := bil m (Pi.single 0 1) v
def Temp (g : Hy (Mat 4 4)) := Warm WJ.GoodA g

section
open SmoothBranching.Extensions
omit [Scale]

private lemma unit' (v : V 4) :
    ∃ u : V 4, v = ‖v‖ • u ∧ u ∈ Metric.sphere (0 : V 4) 1 := by
  by_cases h : v = 0
  · obtain ⟨u, hu⟩ := NormedSpace.sphere_nonempty (x := (0 : V 4)) |>.mpr zero_le_one
    exact ⟨u, by rw [h, norm_zero, zero_smul], hu⟩
  · have n := norm_ne_zero_iff.mpr h
    refine ⟨_, (smul_inv_smul₀ n v).symm, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ n]

private lemma unit (k : Hy (V 4)) :
    ∃ u : Hy (V 4), Ev (k = ‖k‖ • u) ∧ Warm (· ∈ Metric.sphere (0 : V 4) 1) u := by
  obtain ⟨u, h⟩ := ev_exists.mp (.of_forall (unit' k))
  exact ⟨u, h.left, Warm.of_compact (.const _) (.of_forall (by intro; exact isCompact_sphere ..)) h.right⟩

private lemma warm_cont {E : Type} [NormedAddCommGroup E] {x : Hy E}
    {p : E → Prop} (h : Warm p x) (f : E → ℝ) (c : Continuous f)
    {q : ℝ → Prop} (s : ∀ u, p u → q (f u)) : Warm q (f x) :=
  h.image (.const _) (.of_forall fun u hu => ⟨s u hu, c.continuousAt⟩)

lemma Temp.bilinear (h : Temp g) (k p : Hy (V 4)) :
    bil g k p ≲[ly] ‖k‖ * ‖p‖ := by
  obtain ⟨u, eu, hu⟩ := unit k
  obtain ⟨v, ev, hv⟩ := unit p
  have c := (warm_cont (q := fun _ => True) (h.prodMk (hu.prodMk hv))
    (fun w => bil w.1 w.2.1 w.2.2)
    (continuous_fst.bil continuous_snd.fst continuous_snd.snd)
    (fun _ _ => trivial)).lim
  have lim : bil g u v ≲[ly] 1 := by
    change ‖bil g u v‖ ≲[ly] 1 at c; ugrow [c]
  refine .trans (.of_ev_eq ?_) (.mul_right .rfl lim)
  filter_upwards [eu, ev] with _ e f
  conv_lhs => rw [e, f, bil_smul_left, bil_smul_right, ← mul_assoc]

lemma Temp.Pbound (h : Temp g) (k : Hy (V 4)) : P g k ≲[ly] ‖k‖ :=
  (h.bilinear ..).trans (.mul_left (.const _) .rfl)

/-- A YY-close value whose standard part is nonzero is bounded below. -/
private lemma warm_nz {z : Hy ℝ} (h : Warm (· ≠ 0) z) : 1 ≲[ly] z := by
  have lim := h.limited (.const Inv.inv)
    (.of_forall fun _ n => continuousAt_inv₀ n)
  have nz := h.of_isOpen (.const _) (.of_forall isOpen_ne)
  change ‖z⁻¹‖ ≲[ly] 1 at lim
  ugrow [lim, nz]

private def size (m : Mat 4 4) (v : V 4) := |Q m v| + P m v ^ 2

private lemma size_nz {m : Mat 4 4} {v : V 4} (hm : WJ.GoodA m)
    (hv : v ∈ Metric.sphere (0 : V 4) 1) :
    size m v ≠ 0 := by
  rw [Metric.mem_sphere, dist_zero_right] at hv
  by_cases p : P m v = 0
  · have q : 0 < Q m v :=
      hm.1.perp_pos (by rw [bil_single, hm.2]; exact neg_neg_of_pos one_pos) p
        (norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero))
    exact (add_pos_of_pos_of_nonneg (abs_pos.mpr q.ne') (sq_nonneg _)).ne'
  exact (add_pos_of_nonneg_of_pos (abs_nonneg _) (sq_pos_of_ne_zero p)).ne'

private lemma size_smul (m : Mat 4 4) (v : V 4) (c : ℝ) :
    size m (c • v) = c ^ 2 * size m v := by
  unfold size Q P
  rw [bil_smul_smul, abs_mul, abs_of_nonneg (sq_nonneg _),
    bil_smul_right, mul_pow, mul_add]

lemma Temp.extract (h : Temp g) (k : Hy (V 4)) :
    ‖k‖ ^ 2 ≲[ly] |Q g k| + P g k ^ 2 := by
  obtain ⟨u, eu, hu⟩ := unit k
  have c : Continuous (fun w : Mat 4 4 × V 4 => size w.1 w.2) :=
    (continuous_fst.bil continuous_snd continuous_snd).abs.add
      ((continuous_fst.bil continuous_const continuous_snd).pow 2)
  have nz : 1 ≲[ly] size g u := warm_nz <|
    warm_cont (h.prodMk hu) (fun w => size w.1 w.2) c
      (fun _ hx => size_nz hx.1 hx.2)
  have e : Ev (size g k = ‖k‖ ^ 2 * size g u) :=
    eu.mono fun e => (congrArg _ e).trans (size_smul ..)
  show _ ≲[ly] size g k
  ugrow [e, nz]

end

lemma Below.lim_mul {x y : Hy ℝ} (h : Below x a) (hy : y ≲[oct] 1) :
    Below (y*x) a :=
  hy.mul_left h

lemma Below.abs {x : Hy ℝ} (h : Below x a) : Below |x| a := h.upper.abs

lemma Below.sub {x y : Hy ℝ} (h : Below x a) (g : Below y a) : Below (x-y) a :=
  h.upper.sub g

/-- Characteristic with room for a soft error. -/
structure Sound (g : Hy (Mat 4 4)) (k : Hy (V 4)) (a : ℝ) : Prop where
  high : 430 < a
  size : Rings ‖k‖ a
  cone : Below (Q g k) (a + 430)

/-- All representatives are characteristic. -/
def Chord (g : Hy (Mat 4 4)) (q : Key) : Prop :=
  ∀ {k : Hy (V 4)}, press k = q → Sound g k (pitch q)

lemma Chord.high (h : Chord g q) : 430 < pitch q :=
  let ⟨_, e⟩ := press_exists q
  (h e).high

/-- All representatives elliptic (at the top coarse frequency, on the
keys of interest). -/
def Clear (g : Hy (Mat 4 4)) (q : Key) : Prop :=
  ∀ {k : Hy (V 4)}, press k = q → ∀ {m : ℝ}, m < 2000 → ¬Below (Q g k) m

lemma Sound.neg (h : Sound g k a) : Sound g (-k) a :=
  ⟨h.high, h.size.norm_neg, h.cone.of_eq (.of_forall (bil_neg_neg ..))⟩

variable [Fact Scale.Ok]

lemma Rings.dirErr (h : Rings ‖k‖ a) (e : Below ‖k-p‖ d) :
    Below (dirErr k p) (d-a) :=
  let b : Below (2 * ‖k-p‖) d := e.lim_mul (.const _)
  (b.of_le (.of_le (.of_forall (mul_nonneg (dirErr_nonneg ..) (norm_nonneg _)))
    (.of_forall (dirErr_le k p)))).cancel h.above

lemma Temp.below_bil (t : Temp g) (h : Below ‖k‖ a) (hp : Below ‖p‖ d) :
    Below (bil g k p) (a+d) :=
  (h.mul hp).of_le ((t.bilinear ..).mono level_le_oct)

lemma Temp.below_Q (t : Temp g) (h : Below ‖k‖ a) :
    Below (Q g k) (a+a) :=
  t.below_bil h h

lemma Temp.diff (t : Temp g) (h : Below ‖k‖ a) (e : Below ‖p-k‖ d)
    (small : d ≤ a) :
    Below (Q g p - Q g k) (a+d) := by
  have hp : Below ‖p‖ a := by simpa only [sub_add_cancel] using (e.mono small).norm_add h
  have h₁ := t.below_bil hp e
  have h₂ := t.below_bil e h
  rw [add_comm] at h₂
  exact (h₁.add h₂).of_eq (.of_forall (by
    intro; rw [bil_sub_right, bil_sub_left, sub_add_sub_cancel]; rfl))

lemma Sound.noise (h : Sound g k a) (t : Temp g) (e : Below ‖p-k‖ 430) :
    Sound g p a :=
  ⟨h.high, h.size.noise e h.high,
    by simpa only [sub_add_cancel] using (t.diff h.size.below e h.high.le).add h.cone⟩

lemma Sound.chord (h : Sound g k a) (t : Temp g) (cap : a ≤ 1000) :
    Chord g (press k) := by
  intro p e
  rw [h.size.pitch_eq h.high.le cap]
  exact h.noise t (mute_of_eq e)

lemma Clear.pitch_eq (h : Clear g q) (t : Temp g) :
    pitch q = 1000 := by
  obtain ⟨k, rfl⟩ := press_exists q
  refine (pitch_upper _).antisymm (le_of_not_gt fun e => ?_)
  exact h rfl (by rarith [e]) (t.below_Q (pitch_below le_rfl e))

lemma Clear.symb (h : Clear g q) (e : press k = q) :
    hh ^ (-(1.990 : ℝ)) ≲[sub] Q g k :=
  ((rpow _).below.lt_sub (above_not_below (h e (show (1995:ℝ) < _ by norm_num)))
    (by norm_num)).bound

lemma Sound.rings_P (h : Sound g k a) (t : Temp g) :
    Rings (P g k) a := by
  have weak : P g k ≲[oct] ‖k‖ := (t.Pbound _).mono level_le_oct
  have flaw : Q g k ≺[oct] ‖k‖ ^ 2 := by
    simp only [sq]
    exact h.cone.lt (h.size.mul h.size).above (by rarith [h.high])
  exact h.size.of_same (by ugrow [weak, flaw, (t.extract k).mono level_le_oct])

/-! ## Angle gain

For characteristic k, p and k-p up to errors of pitch e,
bound Q on z = P(p) k − P(k) p. Since P(z) = 0, this controls z
and forces close axes. No choice of sheets of the cone is needed.
-/

omit [Scale] [Fact Scale.Ok] in
private lemma cross_eq (m : Mat 4 4) (u v : V 4) (c f : ℝ) :
    Q m (c • u - f • v) =
      c * c * Q m u + f * f * Q m v +
        c * f * (Q m (u-v) - Q m u - Q m v) := by
  unfold Q
  simp only [bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right]
  ring

variable {e : ℝ}

/-- `a` is pitch of k, `d` is pitch of p. -/
private lemma Sound.cross (h : Sound g k a) (hp : Sound g p d)
    (t : Temp g) (ad : a ≤ d) (lo : 430 ≤ e)
    (err : Below (Q g (k-p)) (d+e)) :
    Below ‖P g p • k - P g k • p‖ ((a+d)+(e-a)/2) := by
  have err' := (err.sub (h.cone.mono (by rarith [lo, ad]))).sub
    (hp.cone.mono (by rarith [lo]))
  have s := (h.rings_P t).below
  have r := (hp.rings_P t).below
  let z : Hy (V 4) := P g p • k - P g k • p
  have band : Below (Q g z) ((a+d)+(d+e)) := by
    refine ((Below.add ?_ ?_).add ((r.mul s).mul err' |>.mono (by rarith))).of_eq
      (.of_forall (cross_eq ..))
    · exact ((r.mul r).mul h.cone).mono (by rarith [lo])
    · exact ((s.mul s).mul hp.cone).mono (by rarith [lo, ad])
  have e0 : Ev (P g z = 0) :=
    .of_forall (by
      intro
      unfold z P
      rw [bil_sub_right, bil_smul_right, bil_smul_right, mul_comm, sub_self])
  have z0 : Below (P g z ^ 2) ((a+d)+(d+e)) :=
    Below.zero.of_eq (e0.mono fun c => by rw [c]; norm_num)
  exact ((band.abs.add z0).of_le ((t.extract z).mono level_le_oct)).unsq.mono (by rarith)

omit [Fact Scale.Ok] in
lemma Below.amp {x : Hy ℝ} (h : Below x a) (c : ℝ) :
    Below (c*x) a :=
  h.lim_mul (.const _)

omit [Scale] [Fact Scale.Ok] in
lemma axis_smul {c : ℝ} (n : c ≠ 0) (u v : V 4) :
    axisErr (c • u) v = axisErr u v := by
  have pos {s : ℝ} (hs : 0 < s) : axisErr (s • u) v = axisErr u v := by
    rw [axisErr, norm_smul_of_nonneg hs.le, mul_inv_rev,
      mul_smul, inv_smul_smul₀ hs.ne']
    rfl
  rcases lt_or_gt_of_ne n with n|p
  · rw [← pos (neg_pos.mpr n), neg_smul, axisErr_neg_left]
  exact pos p

omit [Scale] [Fact Scale.Ok] in
private lemma axis_mul_bound {c f : ℝ} (pc : c ≠ 0) (pf : f ≠ 0) (u v : V 4) :
    axisErr u v * (|c| * ‖u‖) ≤ 2 * ‖c • u - f • v‖ := by
  rw [← axis_smul pc, axisErr_comm, ← axis_smul pf, axisErr_comm,
    ← Real.norm_eq_abs, ← norm_smul]
  exact (mul_le_mul_of_nonneg_right (axisErr_le_dirErr ..) (norm_nonneg _)).trans
    (dirErr_le ..)

lemma Sound.angle (h : Sound g k a) (hp : Sound g p d)
    (t : Temp g) (ad : a ≤ d) (lo : 430 ≤ e)
    (err : Below (Q g (k-p)) (d+e)) :
    Below (axisErr k p) ((e-a)/2) := by
  have z := (h.cross hp t ad lo err).amp 2
  have pn := (hp.rings_P t).above
  have kn := (h.rings_P t).above
  have pabs : Above |P g p| d :=
    pn.of_ge (.of_abs_le (.of_forall (by intro; rw [abs_abs])))
  refine ((z.of_le (.of_le ?_ ?_)).cancel (pabs.mul h.size.above)).mono (by rarith)
  · exact .of_forall (mul_nonneg (axisErr_nonneg ..) (by positivity))
  · filter_upwards [pn.nz, kn.nz] with _ n m using axis_mul_bound n m k p

/-! ## Consequences of angle gain -/

private lemma cone_perturb (t : Temp g)
    (h : Chord g q ∨ q = 0)
    (band : Below ‖k‖ d)
    (key : pitch (press k - q) ≤ e)
    (lo : 430 ≤ e) (hi : e < 1000) (ed : e ≤ d) :
    Below (Q g k) (d+e) := by
  rcases h with h|rfl
  · obtain ⟨p, rfl⟩ := press_exists q
    rw [← press_sub] at key
    have noise := pitch_below key hi
    have bp : Below ‖p‖ d := by
      simpa only [sub_sub_cancel] using band.norm_sub (noise.mono ed)
    have s := h rfl
    have cp := s.cone.mono (add_le_add (s.size.above.le bp) lo)
    simpa only [sub_add_cancel] using (t.diff bp noise ed).add cp
  · rw [sub_zero] at key
    exact t.below_bil band (pitch_below key hi)

lemma angle_of_third (t : Temp g) (h : Chord g (press k))
    (hp : Chord g (press p)) (third : Chord g q ∨ q = 0)
    (ad : pitch (press k) ≤ pitch (press p))
    (key : pitch (press k - (press p + q)) ≤ e)
    (small : e < pitch (press k)) :
    Below (axisErr k p) ((e - pitch (press k))/2) :=
  let sk := h rfl
  let sp := hp rfl
  let lo := (pitch_lower _).trans key
  sk.angle sp t ad lo <|
    cone_perturb t third ((sk.size.below.mono ad).norm_sub sp.size.below)
      (by rw [press_sub, ← sub_add_eq_sub_sub]; exact key)
      lo (small.trans_le (pitch_upper _)) (small.le.trans ad)

lemma clear_sub (t : Temp g) (h : Sound g k 1000) (hp : Sound g p 1000)
    (apart : ¬axisErr k p ≺[ly] 1) :
    Clear g (press k - press p) := by
  intro v e m lt bad
  rw [← press_sub] at e
  have err : Below (Q g (k-p)) (1000 + max 430 (m-1000)) := by
    have d := t.diff (h.size.below.norm_sub hp.size.below)
      (mute_of_eq e) (by norm_num)
    have lo : (430:ℝ) ≤ max 430 (m-1000) := le_max_left ..
    have hi := le_max_right (430:ℝ) (m-1000)
    simpa only [sub_sub_cancel] using (bad.mono (show m ≤ 1000 + max 430 (m-1000)
      by rarith [hi])).sub (d.mono (by rarith [lo]))
  have sm : max 430 (m-1000) < 1000 := max_lt (by norm_num) (by rarith [lt])
  exact apart ((h.angle hp t le_rfl (le_max_left ..) err).lt_level
    one.above (by rarith [sm]))

lemma clear_add (t : Temp g) (h : Sound g k 1000) (hp : Sound g p 1000)
    (apart : ¬axisErr k p ≺[ly] 1) :
    Clear g (press k + press p) := by
  have e : Clear g (press k - press (-p)) := clear_sub t h hp.neg (by simpa only [axisErr_neg] using apart)
  rw [← press_sub] at e
  rw [← press_add]
  simp only [sub_neg_eq_add] at e
  exact @e

variable [Clock] [Drum] {b : Hy Beam}

lemma cone_of_note (t : Temp (lc 0 b.x).1)
    (nb : Note b d) (hi : 430 < d) (cone : NearCone b) :
    Chord (lc 0 b.x).1 (press b.k) := by
  refine Sound.chord (a := d) ⟨hi, note_rings nb hi, ?_⟩ t nb.cap
  exact (((rpow _).below.mul (norm_plus_one nb).below).of_le
    ((show beamSym b ≲[sub] _ from cone).mono sub_le_oct)).mono (by rarith)

end

section

/-! ## Scenes

What about the rest of a certificate's footprint, e.g., the pin
license that it carries? A scene, at a given spacetime point modulo
Ev-equality, gives the predicates. We require them for *every*
representative of the key; for licenses we can also infer them by
checking on one, given the appropriate frequency lower bound.
-/

open Ultra Param Cal Geo Event Code

variable [Scale]

abbrev Ref := Hy (V 4) → Prop

def point (x : Hy (V 4)) : Ref := fun (y : Hy (V 4)) => Ev (y = x)

omit [Scale] in
lemma here {x : Hy (V 4)} : point x x := Ev.of_forall rfl

omit [Scale] in
lemma point_congr {x y : Hy (V 4)} (e : Ev (x = y)) : point x = point y :=
  funext fun _ => propext (ev_iff.mp (e.mono fun e => by dsimp only; rw [e]))

structure Rep (r : Ref) (q : Key) (b : Hy Beam) : Prop where
  pos : r b.x
  key : press b.k = q

lemma rep (b : Hy Beam) : Rep (point b.x) (press b.k) b := ⟨here, rfl⟩

lemma rep_exists (x : Hy (V 4)) (q : Key) : ∃ b : Hy Beam, Rep (point x) q b :=
  let ⟨k,e⟩ := press_exists q
  ⟨⟨x,k⟩, here, e⟩

variable [Device] [Drum]

def air (x : Hy (V 4)) : Hy (Mat 4 4) := (lc 0 x).1

def Musical (r : Ref) (q : Key) :=
  ∀ {x : Hy (V 4)}, r x → Chord (air x) q

def Bright (r : Ref) (q : Key) :=
  ∀ {x : Hy (V 4)}, r x → Clear (air x) q

variable [Built] [Badges] [Ribbons]

def Ahead (α : ℝ) (r : Ref) (q : Key) (v : ℝ) :=
  ∀ {b : Hy Beam}, Rep r q b → ∃ w : Hy ℝ, Fire α w b ∧ Price0 w v

def Destination (b : Hy Beam) (v : ℝ) :=
  (Horizon b ∧ v = 1000) ∨ ∃ w : Hy ℝ, Catch 0.001 w b ∧ Price0 w v

structure Target (r : Ref) (q : Key) (v : ℝ) : Prop where
  tone : Musical r q
  high : 488 ≤ pitch q
  goal {b : Hy Beam} : Rep r q b → Destination b v

def Mark (r : Ref) (s : Bank) (u : Bool) (q : Key) (j : Fin 4) :=
  ∃ (g : Hy Gate) (i : Hy ℤ), StampOn s.shelf g i ∧
    ∀ {b : Hy Beam}, Rep r q b → Hot (inFace g i j) (b.polar (armPol u j))

def ArmPred (r : Ref) (s : Bank) (q : Key) (j : Fin 4) :=
  ∃ u, Mark r s u q j

def arm (r : Ref) (s : Bank) (q : Key) : Fin 4 :=
  Classical.epsilon (ArmPred r s q)

def Out (r : Ref) (u : Bool) (q : Key) :=
  ∃ (g : Hy Gate) (i : Hy ℤ), StampOn .logic g i ∧
    ∀ {b : Hy Beam}, Rep r q b → Hot (outFace g i) (b.polar u)

def stage (r : Ref) : Scene Key where
  freq := pitch
  char := Musical r
  target := Target r
  fast := Ahead 0.30 r
  slow := Ahead 0.20 r
  marked := fun s u q => Mark r s u q (arm r s q)
  arm := arm r
  output := Out r
  ell := Bright r

/-! ## Representative comparison -/

variable [Fact Scale.Ok]
variable {x : Hy (V 4)} {b c : Hy Beam} {q : Key} {e v : ℝ}

section
omit [Built] [Badges] [Ribbons]

omit [Fact Scale.Ok] in
lemma musical (h : Chord (air x) q) : Musical (point x) q := by
  intro y hx _ k
  exact ⟨(h k).high, (h k).size, (h k).cone.of_eq
    ((show Ev (y = x) from hx).mono fun e => by dsimp only [air]; rw [e])⟩

omit [Fact Scale.Ok] in
lemma bright (h : Clear (air x) q) : Bright (point x) q := by
  intro y hx _ k _ p g
  exact h k p (g.of_eq
    ((show Ev (y = x) from hx).mono fun e => by dsimp only [air]; rw [e]))

omit [Device] [Drum] in
lemma Below.to_sub {z : Hy ℝ} {d : ℝ} (h : Below z e) (small : e < -1000 * d) :
    z ≲[CPU.sub] hh ^ d :=
  (h.lt_sub (rpow d).above small).bound

omit [Device] [Drum] [Fact Scale.Ok] in
lemma Rep.gap_eq {q' : Key} (h : Rep (point x) q b) (g : Rep (point x) q' c) :
    Ev (b.gap c = axisErr b.k c.k) := by
  filter_upwards [show Ev (b.x = x) from h.pos, show Ev (c.x = x) from g.pos] with _ u v
  rw [Beam.gap, u, v, sub_self, norm_zero, zero_add]

lemma Musical.gap (m : Musical (point x) q)
    (h : Rep (point x) q b) (g : Rep (point x) q c) :
    Below (b.gap c) (430 - pitch q) :=
  let n := mute_of_eq (h.key.trans g.key.symm)
  let d := (m here h.key).size.dirErr n
  (d.of_le (.of_le (.of_forall (axisErr_nonneg ..))
    (.of_forall (axisErr_le_dirErr ..)))).of_eq (h.gap_eq g)

lemma Musical.nz (m : Musical (point x) q) (h : Rep (point x) q b) :
    Ev (b.k ≠ 0) :=
  (m here h.key).size.above.norm_nz

end

lemma ahead (m : Musical (point x) q)
    (hi : 430 - pitch q < -1000 * e)
    (h : Rep (point x) q b) {w : Hy ℝ} (f : Fire e w b) (p : Price0 w v) :
    Ahead e (point x) q v :=
  fun g => ⟨_, f.transfer ((m.gap h g).to_sub hi) (m.nz g), p⟩

lemma Ahead.weaken {r : Ref} {d : ℝ} (h : Ahead e r q v) (de : d ≤ e) :
    Ahead d r q v :=
  fun g => let ⟨_, f, p⟩ := h g
           ⟨_, f.of_le scaleOk (.of_forall de), p⟩

variable [PermitAPI]

lemma Destination.transfer (h : Destination b v) (lt : e < -1)
    (band : Below (b.gap c) e) (nz : Ev (c.k ≠ 0)) :
    Destination c v := by
  rcases h with ⟨hor, p⟩|⟨_, f, p⟩
  · exact .inl ⟨PermitAPI.transfer hor
      (band.lt_level one.above (lt.trans (by norm_num))) nz, p⟩
  · exact .inr ⟨_, f.transfer (band.to_sub (by linarith only [lt])) nz, p⟩

lemma target (m : Musical (point x) q) (hi : 488 ≤ pitch q)
    (h : Rep (point x) q b) (g : Destination b v) :
    Target (point x) q v :=
  ⟨m, hi, fun k => g.transfer (by rarith [hi]) (m.gap h k) (m.nz k)⟩

/-! ## Ordering and transport -/

lemma ordered {s : ℝ} (hx : InCh x)
    (h : Ahead 0.30 (point x) q s) (g : Target (point x) q v) : v ≤ s := by
  obtain ⟨p, rfl⟩ := press_exists q
  have b := rep ⟨x,p⟩
  obtain ⟨w, f, price⟩ := h.weaken (d := 0.001) (by norm_num) b
  rcases g.goal b with ⟨hor, -⟩|⟨_, t, s⟩
  · exact (PermitAPI.not_red (b := ⟨x,p⟩) hx.alive f hor).elim
  · exact s.le price (PermitAPI.order (b := ⟨x,p⟩) hx.alive f t)

private lemma forward (h : Ahead e (point b.x) (press b.k) v)
    (p : 0.001 ≤ e) (hb : InCh b.x) (ray : RayRel e b c)
    (m : Musical (point c.x) (press c.k))
    (hi : 430 - pitch (press c.k) < -1000 * e) :
    Ahead e (point c.x) (press c.k) v :=
  let ⟨_, f, price⟩ := h (rep b)
  ahead m hi (rep c) (PermitAPI.push (b := b) hb.alive (.of_forall p) ray f) price

omit [Fact Scale.Ok] in
private lemma backward (h : Destination c v)
    (hb : InCh b.x) (ray : RayRel 0.001 b c) :
    Destination b v := by
  rcases h with ⟨hor, p⟩|⟨_, t, p⟩
  · exact .inl ⟨PermitAPI.red_ray (b := b) hb.alive ray hor, p⟩
  · exact .inr ⟨_, PermitAPI.pull (b := b) hb.alive (.of_forall le_rfl) ray t, p⟩

lemma shift (hb : InCh b.x)
    (mb : Musical (point b.x) (press b.k)) (mc : Musical (point c.x) (press c.k))
    (pb : pitch (press b.k) = e) (pc : pitch (press c.k) = e)
    (ray : RayRel 0.001 b c)
    (rslow : 948 ≤ e → RayRel 0.20 b c)
    (rfast : e = 1000 → RayRel 0.30 b c) :
    Shift (stage (point b.x)) (stage (point c.x)) (press b.k) (press c.k) where
  start := mb
  stop := mc
  freq := pc.trans pb.symm
  fast f _ h :=
    let ft := pb.symm.trans f
    forward h (by norm_num) hb (rfast ft) mc (by linarith only [pc, ft])
  slow f _ h :=
    let ft := f.trans_eq pb
    forward h (by norm_num) hb (rslow ft) mc (by linarith only [pc, ft])
  target _ h :=
    let h : Target (point c.x) (press c.k) _ := h
    target mb (h.high.trans_eq (pc.trans pb.symm))
      (rep b) (backward (h.goal (rep c)) hb ray)

/-! ## Aim and alignment -/

variable {k p : Key}

omit [PermitAPI] [Built] [Badges] [Ribbons] in
private lemma gap_third
    (t : Temp (air x)) (mk : Musical (point x) k) (mp : Musical (point x) p)
    (third : Musical (point x) q ∨ q = 0)
    (ad : pitch k ≤ pitch p) (key : pitch (k - (p + q)) ≤ e)
    (small : e < pitch k)
    (h : Rep (point x) k b) (g : Rep (point x) p c) :
    Below (b.gap c) ((e - pitch k)/2) := by
  obtain rfl := h.key
  obtain rfl := g.key
  exact (angle_of_third t (mk here) (mp here)
    (third.imp_left fun q => q here) ad key small).of_eq (h.gap_eq g)

lemma aim (t : Temp (air x))
    (m : Target (point x) k v) (mp : Musical (point x) p)
    (third : Musical (point x) q ∨ q = 0)
    (ad : pitch k ≤ pitch p)
    (key : pitch (k - (p + q)) ≤ pitch k - 20) :
    Target (point x) p v :=
  let ⟨_, h⟩ := rep_exists x k
  ⟨mp, m.high.trans ad, fun g =>
    let gap := gap_third t m.tone mp third ad key (by rarith []) h g
    (m.goal h).transfer (by rarith []) gap (mp.nz g)⟩

omit [PermitAPI] in
lemma align (t : Temp (air x))
    (m : Musical (point x) (p+q)) (mp : Musical (point x) p)
    (third : Musical (point x) q)
    (hi : 948 ≤ pitch (p+q)) (pp : pitch p = 1000)
    (fast : Ahead 0.30 (point x) p v) :
    Ahead 0.20 (point x) (p+q) v := by
  obtain ⟨_, h⟩ := rep_exists x p
  obtain ⟨_, f, price⟩ := fast.weaken (d := 0.20) (by norm_num) h
  intro c g
  have gap := gap_third t m mp (.inl third)
    ((pitch_upper _).trans_eq pp.symm)
    (e := 430) (by rw [sub_self, pitch_zero])
    (by rarith [hi]) g h
  exact ⟨_, f.transfer ((gap.of_eq (.of_forall (Beam.gap_comm ..))).to_sub
    (by linarith only [hi])) (m.nz g), price⟩

end

/-!
# Incidence rule for event certificates (Ck6)

When an event of at most four qualified inputs targets a pin or the
red horizon, apply the incidence exclusion to actual frequency vectors,
using their exact sum as target representative. Thus we're at a
reservation. At full pitches we map the terms to the corresponding
arm colors. To check signs and ellipticity in this step we use the
profile of the gate planes.

See `kit_sound` at the end. The gate profiles and compatibility
with the red target are hypotheses (`Tuned`) at this stage.
-/

section
open scoped Ultra.UPar

open Ultra Param Cal Event Geo Code
open scoped FastInstances FastInstances.Normed

local notation "ly" => Budget.level YY

/-! ## Gate planes

`r i` input covectors, `w` target direction.
All YY-limited, with a unique relation up to scalar, stably:
∑ sign i • r i - hook • w.
We state the estimates we use directly.
-/

def hook : Bank → ℝ
  | .logic => 1
  | .write => 0

def fault (r : Fin 4 → V 4) (w : V 4) (c : V 4) (z : ℝ) : V 4 :=
  (∑ i, c i • r i) - z • w

structure Profile (b : Bank) (r : Hy (Fin 4 → V 4)) (w : Hy (V 4)) : Prop where
  rods (i : Fin 4) : ‖r i‖ ≲[ly] 1
  pole : ‖w‖ ≲[ly] 1
  row (c : Hy (V 4)) (z : Hy ℝ) (i : Fin 4) :
    c i - Hb.sign i * c 0 ≲[ly] ‖fault r w c z‖
  top (c : Hy (V 4)) (z : Hy ℝ) :
    z - hook b * c 0 ≲[ly] ‖fault r w c z‖

def Axis (u v : Hy (V 4)) := axisErr u v ≺[ly] 1

def rods [Ribbons] : Hy (Gate → ℤ → Fin 4 → V 4) :=
  fun g j i => (inFace g j i).stamp.k

structure Tuned [Scale] [Device] [Built] [Ribbons] [Drum] [Badges] : Prop where
  temp {x : Hy (V 4)} : InCh x → Temp (air x)
  logic {g : Hy Gate} {j : Hy ℤ} : StampOn .logic g j →
    ∃ w : Hy (V 4), Profile .logic (rods g j) w ∧
      Ev (∃ t : ℝ, 0 < t ∧ (outFace g j).stamp.k = t • w)
  writing {g : Hy Gate} {j : Hy ℤ} : StampOn .write g j →
    ∃ w : Hy (V 4), Profile .write (rods g j) w ∧
      ∀ k : Hy Beam, Mic 0 (Ribbons.mark g j) k.x → Horizon k → Axis k.k w

/-! ## Orientations -/

def flip (u : Bool) (v : V 4) := if u then v else -v
def Struck (u : Bool) (k p : Hy (V 4)) :=
  Ev (dirErr (flip u k) p = axisErr k p)

lemma norm_flip (u : Bool) (v : V 4) : ‖flip u v‖ = ‖v‖ := by
  cases u
  · exact norm_neg _
  · rfl

lemma axis_flip_left (u : Bool) (v w : V 4) : axisErr (flip u v) w = axisErr v w := by
  cases u
  · exact axisErr_neg_left ..
  · rfl

lemma dir_flip_move (u : Bool) (v w : V 4) :
    dirErr (flip u v) w = dirErr v (flip u w) := by
  cases u
  · exact (by simpa only [neg_neg] using dirErr_neg_neg v (-w) :
      dirErr (-v) w = dirErr v (-w))
  · rfl

lemma dir_flip (u : Bool) (v w : V 4) :
    dirErr (flip u v) (flip u w) = dirErr v w := by
  cases u
  · exact dirErr_neg_neg ..
  · rfl

lemma polar_k (b : Beam) (u : Bool) : (b.polar u).k = flip u b.k := b.polar_k u
lemma polar_x (b : Beam) (u : Bool) : (b.polar u).x = b.x := by cases u <;> rfl

section
variable {k p q : Hy (V 4)} {u : Bool}

lemma strike (k p : Hy (V 4)) : ∃ u : Bool, Struck u k p := by
  rcases ev_or.mp (.of_forall (axisErr_cases k p)) with h|h
  · exact ⟨true, h.mono Eq.symm⟩
  · exact ⟨false, h.mono fun e => (dir_flip_move ..).trans e.symm⟩

lemma Struck.smul (h : Struck u k p) (e : Ev (∃ t : ℝ, 0 < t ∧ q = t • p)) :
    Struck u k q := by
  unfold Struck at *
  filter_upwards [h, e] with _ h ⟨t, pos, eq⟩
  rw [eq, dirErr_symm, dirErr_smul pos, dirErr_symm, h]
  conv_rhs => rw [axisErr_comm, axis_smul pos.ne', axisErr_comm]

lemma Axis.small (h : Axis k p) : axisErr k p ≺[ly] 1 := h

lemma Axis.of_eq (h : Axis k p) {v w : Hy (V 4)} (e : Ev (axisErr v w = axisErr k p)) :
    Axis v w :=
  fun bad => h (bad.trans (.of_ev_eq e))

lemma Axis.symm (h : Axis k p) : Axis p k :=
  h.of_eq (.of_forall (axisErr_comm ..))

lemma Axis.trans (h : Axis k p) (g : Axis p q) : Axis k q := by
  have e : axisErr k q ≲[ly] axisErr k p + axisErr p q :=
    .of_le (.of_forall (axisErr_nonneg ..)) (.of_forall (axisErr_triangle ..))
  unfold Axis at *
  ugrow [e, h, g]

lemma Axis.of_dir (h : dirErr k p ≺[ly] 1) : Axis k p :=
  fun bad => h (bad.trans (.of_le (.of_forall (axisErr_nonneg ..))
    (.of_forall (axisErr_le_dirErr ..))))

lemma Struck.small (h : Struck u k p) (a : Axis k p) :
    dirErr (flip u k) p ≺[ly] 1 :=
  fun bad => a (bad.trans (.of_ev_eq h))

lemma Axis.of_smul (h : Axis k p) (e : Ev (∃ t : ℝ, 0 < t ∧ p = t • q)) :
    Axis k q :=
  (h.symm.of_eq (e.mono fun ⟨_, pos, eq⟩ => by rw [eq, axis_smul pos.ne'])).symm

end

/-! A vector close in direction to a limited one has a scalar
coefficient in front of that vector up to little-o of coefficient.
This statement needs no lower bound on the limited vector, just nonzero. -/

def weight (u : Bool) (k p : V 4) :=
  (if u then ‖k‖ else - ‖k‖) * ‖p‖⁻¹

lemma abs_weight (u : Bool) (k p : V 4) : |weight u k p| = ‖k‖ * ‖p‖⁻¹ := by
  cases u <;> simp [weight, abs_mul]

lemma weight_residual (u : Bool) (k p : V 4) :
    ‖weight u k p • p - k‖ = ‖k‖ * dirErr (flip u k) p := by
  by_cases n : k = 0
  · simp [n, weight]
  rw [dir_flip_move, dirErr, norm_flip,
      ← norm_smul_of_nonneg (norm_nonneg k),
      smul_sub, smul_inv_smul₀ (norm_ne_zero_iff.mpr n), smul_smul, norm_sub_rev]
  cases u
  · change ‖k - (- ‖k‖ * ‖p‖⁻¹) • p‖ = ‖k - (‖k‖ * ‖p‖⁻¹) • (-p)‖
    rw [neg_mul, neg_smul, smul_neg]
  · rfl

def Tint (x : Hy ℝ) (u : Bool) := Ev (if u then 0 < x else x < 0)

lemma hue {k p : Hy (V 4)} (u : Bool) (n : Ev (k ≠ 0)) (m : Ev (p ≠ 0)) :
    Tint (weight u k p) u := by
  unfold Tint
  filter_upwards [n,m] with _ n m
  have x := norm_pos_iff.mpr n
  have y := inv_pos.mpr (norm_pos_iff.mpr m)
  cases u
  · exact mul_neg_of_neg_of_pos (neg_neg_of_pos x) y
  · exact mul_pos x y

lemma Tint.pattern {x : Hy ℝ} {u : Bool} (h : Tint x u) (i : Fin 4) :
    Tint (Hb.sign i * x) (armPol u i) := by
  unfold Tint at *
  dsimp only [armPol, Hb.sign]
  change Ev (if (if i < 2 then u else !u) then _ else _)
  by_cases e : i.val < 2
  · simpa only [ite_eq_left e, ite_eq_left (show i < 2 from e), one_mul]
  · simp only [ite_eq_right e, ite_eq_right (show ¬i < 2 from e), neg_mul, one_mul]
    cases u <;> simpa using h

lemma Tint.same {x y : Hy ℝ} {u v : Bool} (h : Tint x u) (g : Tint y v)
    (a : x-y ≺[ly] y) : u = v := by
  unfold Tint at h g
  by_contra e
  refine a (.of_abs_le ?_)
  filter_upwards [h, g] with _ h g
  cases u <;> cases v
  · exact (e rfl).elim
  · rw [abs_of_pos (show 0 < y from g), abs_sub_comm]
    rw [sub_eq_add_neg]
    exact (le_add_of_nonneg_right (neg_pos.mpr (show x < 0 from h)).le).trans (le_abs_self _)
  · rw [abs_of_neg (show y < 0 from g), sub_eq_add_neg]
    exact (le_add_of_nonneg_left (show 0 < x from h).le).trans (le_abs_self _)
  · exact (e rfl).elim

lemma Struck.residual {k p : Hy (V 4)} {u : Bool} (h : Struck u k p)
    (a : Axis k p) (n : Ev (k ≠ 0)) (m : Ev (p ≠ 0)) (lim : ‖p‖ ≲[ly] 1) :
    ‖weight u k p • p - k‖ ≺[ly] weight u k p := by
  have e : Ev (|weight u k p| = ‖k‖ * ‖p‖⁻¹) := .of_forall (abs_weight ..)
  have f : Ev (‖weight u k p • p - k‖ = ‖k‖ * dirErr (flip u k) p) :=
    .of_forall (weight_residual ..)
  ugrow [h.small a, lim, e, f, n.mono (norm_ne_zero_iff.mpr ·), m.mono (norm_ne_zero_iff.mpr ·)]

lemma scale_sign (i : Fin 4) (x : Hy ℝ) : Hb.sign i * x ≐[ly] x := by
  have e : Ev (|Hb.sign i * x| = |x|) :=
    .of_forall (by intro; unfold Hb.sign; split <;> simp)
  exact ⟨.of_abs_le (e.mono Eq.le), .of_abs_le (e.mono Eq.ge)⟩

namespace Profile
variable {b : Bank} {r : Hy (Fin 4 → V 4)} {w : Hy (V 4)}
  (h : Profile b r w)
include h

lemma all_rows (c : Hy (V 4)) (z : Hy ℝ)
    (a : c 0 ≲[ly] ‖fault r w c z‖) (i : Fin 4) :
    c i ≲[ly] ‖fault r w c z‖ := by
  simpa only [sub_add_cancel] using (h.row c z i).add ((scale_sign i _).1.trans a)

lemma all_top (c : Hy (V 4)) (z : Hy ℝ)
    (a : c 0 ≲[ly] ‖fault r w c z‖) :
    z ≲[ly] ‖fault r w c z‖ := by
  simpa only [sub_add_cancel] using (h.top c z).add (.mul_left (.const (hook b)) a)

lemma solo (i : Fin 4) (x z : Hy ℝ) :
    x ≲[ly] ‖x • r i - z • w‖ ∧ z ≲[ly] ‖x • r i - z • w‖ := by
  let c : Hy (V 4) := Pi.single i x
  have f : Ev (‖fault r w c z‖ = ‖x • r i - z • w‖) :=
    .of_forall (by
      intro
      rw [fault, Finset.sum_eq_single i _ (by simp)]
      · rw [show c i = x from Pi.single_eq_same ..]
      · intro j _ n
        rw [show c j = 0 from Pi.single_eq_of_ne n _, zero_smul])
  obtain ⟨j,n⟩ := exists_ne i
  have e := h.row c z j
  have cj : Ev (c j = 0) := .of_forall (Pi.single_eq_of_ne n _)
  have a : c 0 ≲[ly] ‖fault r w c z‖ := by ugrow [scale_sign j (c 0), cj, e]
  have ci : Ev (x = c i) := .of_forall (by intro; simp only [c, Pi.single_eq_same])
  exact ⟨.trans (.of_ev_eq ci) ((h.all_rows c z a i).trans (.of_ev_eq f)),
    (h.all_top c z a).trans (.of_ev_eq f)⟩

lemma rod_nz (i : Fin 4) : Ev (r i ≠ 0) := by
  simpa using ((h.solo i 1 0).1.nz (.of_forall one_ne_zero))

lemma pole_nz : Ev (w ≠ 0) := by
  simpa using ((h.solo 0 0 1).2.nz (.of_forall one_ne_zero))

lemma apart (i : Fin 4) : ¬ Axis w (r i) := by
  intro a
  obtain ⟨u,s⟩ := strike w (r i)
  refine s.residual a h.pole_nz (h.rod_nz i) (h.rods i) ?_
  simpa only [one_smul] using (h.solo i (weight u w (r i)) 1).1

end Profile

private lemma vec_sum_strict (x : Hy (Fin 4 → V 4)) {m : Hy ℝ} (nz : Ev (m ≠ 0))
    (h : ∀ i : Fin 4, ‖x i‖ ≺[ly] m) (S : Finset (Fin 4)) :
    ‖∑ i ∈ S, x i‖ ≺[ly] m := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, norm_zero]; ugrow [nz]
  | @insert i S n ih =>
    simp only [Finset.sum_insert n]
    vgrow [h i, ih]

namespace Profile
variable {b : Bank} {r : Hy (Fin 4 → V 4)} {w : Hy (V 4)}
  (h : Profile b r w)
variable {x : Hy (Fin 4 → V 4)} {k : Hy (V 4)}
include h

private lemma small_fault
    (sum : Ev (∑ i, x i = k))
    (c : Hy (V 4)) (z : Hy ℝ)
    (e : ∀ i : Fin 4, ‖c i • r i - x i‖ ≺[ly] c i)
    (d : ‖z • w - k‖ ≺[ly] z) :
    ‖fault r w c z‖ ≺[ly] c 0 := by
  intro bad
  let F : Hy ℝ := ‖fault r w c z‖
  have zf : z ≲[ly] F := h.all_top c z bad
  have sf := vec_sum_strict (fun i => c i • r i - x i) (zf.nz d.nz)
    (fun i n => e i ((h.all_rows c z bad i).trans n)) Finset.univ
  have tf : ‖z • w - k‖ ≺[ly] F := fun g => d (zf.trans g)
  have impossible : ‖(∑ i, (c i • r i - x i)) - (z • w - k)‖ ≺[ly] F := by vgrow [sf, tf]
  refine impossible (.of_ev_eq ?_)
  filter_upwards [sum] with _ eq
  rw [Finset.sum_sub_distrib, eq, sub_sub_sub_cancel_right]
  rfl

/-- Given the meeting of the planes, the actual orientations line up. -/
lemma chord_sign
    (sum : Ev (∑ i, x i = k))
    (nx : ∀ i : Fin 4, Ev (x i ≠ 0)) (nk : Ev (k ≠ 0))
    (a : ∀ i : Fin 4, Axis (x i) (r i)) (d : Axis k w) :
    ∃ u : Bool, (∀ i : Fin 4, Struck (armPol u i) (x i) (r i)) ∧
      (b = .logic → Struck u k w) := by
  choose ux sx using fun i : Fin 4 => strike (x i) (r i)
  obtain ⟨uk,sk⟩ := strike k w
  let c : Hy (V 4) := fun i => weight (ux i) (x i) (r i)
  let z : Hy ℝ := weight uk k w
  have gap := h.small_fault sum c z
    (fun i => (sx i).residual (a i) (nx i) (h.rod_nz i) (h.rods i))
    (sk.residual d nk h.pole_nz h.pole)
  have tc (i : Fin 4) : Tint (c i) (ux i) := hue _ (nx i) (h.rod_nz i)
  refine ⟨ux 0, fun i => ?_, ?_⟩
  · have e := (tc i).same ((tc 0).pattern i) (fun bad =>
      gap ((scale_sign i _).2.trans (bad.trans (h.row c z i))))
    rw [← e]
    exact sx i
  · rintro rfl
    have top := h.top c z
    simp only [hook, one_mul] at top
    have tk : Tint z uk := hue _ nk h.pole_nz
    rw [← tk.same (tc 0) (fun bad => gap (bad.trans top))]
    exact sk

end Profile

/-! ## Recognizing colors -/

private lemma dir_trans {B : Budget} {x y z : Hy (V 4)} {m : Hy ℝ}
    (h : dirErr x y ≲[B] m) (g : dirErr y z ≲[B] m) :
    dirErr x z ≲[B] m :=
  .trans (.of_le (.of_forall (dirErr_nonneg ..)) (.of_forall (dirErr_triangle ..))) (h.add g)

private lemma marker_std : Std YY (2 * σ0) := by upar
private lemma marker_pos : Ev (0 < 2 * σ0) := by upar

variable [Scale] [Fact Scale.Ok] {b : Hy Beam} {f : Hy Face} {u : Bool}

def NearMark (b : Hy Beam) (f : Hy Face) :=
  Mic 0 f.center b.x ∧ Axis b.k f.stamp.k

private lemma small {x p : Hy ℝ}
    (h : x ≲[sub] hh ^ p) (s : Std YY p) (pos : Ev (0 < p)) :
    x ≺[ly] 1 :=
  fun bad => scaleOk.strict_rpow s pos ((bad.mono level_le_sub).trans h)

private lemma nearMark {p : Hy ℝ}
    (m : Mic p f.center (b.polar u).x)
    (h : dirErr (b.polar u).k f.stamp.k ≲[sub] hh ^ p)
    (s : Std YY p) (pos : Ev (0 < p)) :
    NearMark b f :=
  ⟨by simpa only [polar_x] using m.zero,
    by simpa only [polar_k, Axis, axis_flip_left] using Axis.of_dir (small h s pos)⟩

lemma nearHot (h : Hot f (b.polar u)) : NearMark b f :=
  nearMark h.2.1 h.2.2 marker_std marker_pos

lemma nearMatches (h : Matches f (b.polar u)) : NearMark b f :=
  nearMark h.2.1 h.2.2 (by upar) (by upar)

omit [Fact Scale.Ok] in
lemma NearMark.gap (h : NearMark b f) : b.gap f.stamp ≺[ly] 1 := by
  change ‖b.x - f.center‖ + axisErr b.k f.stamp.k ≺[ly] 1
  ugrow [h.1.tiny, h.2.small]

structure Placed (b : Hy Beam) (f : Hy Face) : Prop where
  loc : Mic (2 * σ0) f.center b.x
  dir : axisErr b.k f.stamp.k ≲[sub] hh ^ (2 * σ0)

lemma placed (h : OnBeam (0.2 * σpin) b f.stamp) : Placed b f :=
  let m := (h.of_le scaleOk (show Ev (2 * σ0 ≤ _) by upar)).2
  ⟨.of_pos marker_std marker_pos
    (.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (b.pos_le_gap f.stamp))) m),
    .trans (.of_le (.of_forall (axisErr_nonneg ..))
      (.of_forall (le_add_of_nonneg_left (norm_nonneg _)))) m⟩

lemma Placed.axis (h : Placed b f) : Axis b.k f.stamp.k :=
  small h.dir marker_std marker_pos

lemma Placed.near (h : Placed b f) : NearMark b f :=
  ⟨h.loc.zero, h.axis⟩

lemma Placed.hot (h : Placed b f)
    (s : Struck u b.k f.stamp.k) (r : Rings ‖b.k‖ 1000)
    {c : Hy Beam} (q : Rep (point b.x) (press b.k) c) :
    Hot f (c.polar u) := by
  have noise := mute_of_eq q.key
  have rc := r.noise noise (by norm_num)
  unfold Hot
  simp only [polar_k, polar_x, norm_flip]
  refine ⟨((rpow _).below.lt_sub rc.above (by norm_num)).bound,
    h.loc.trans (Mic.of_eq q.pos).symm,
    dir_trans ?_ (.trans (.of_ev_eq s) h.dir)⟩
  simp only [dir_flip]
  exact ((rc.dirErr noise).to_sub (d := 0.1) (by norm_num)).trans
    (scaleOk.rpow_le (by upar))

variable [Device] [Built] [Ribbons] [StampOK]
  {g : Hy Gate} {j : Hy ℤ} {x : Hy (V 4)} {q : Key} {i : Fin 4} {s : Bank}

omit [Fact Scale.Ok] in
lemma NearMark.loc (h : NearMark b (inFace g j i)) (t : Stamp g j) :
    Mic 0 (Ribbons.mark g j) b.x :=
  (Mic.of_eq (t.inCenter _)).symm.trans h.1

omit [Fact Scale.Ok] in
lemma arm_unique {i' : Fin 4} (t : Stamp g j)
    (a : Axis (inFace g j i).stamp.k (inFace g j i').stamp.k) :
    i = i' := by
  obtain ⟨u,e⟩ := strike (inFace g j i).stamp.k (inFace g j i').stamp.k
  exact (t.direction (v := u) (v' := true)
    (by simp only [polar_k]; exact e.small a)).1

lemma Mark.label (h : Mark (point x) s u q i) : arm (point x) s q = i := by
  have h' : ArmPred (point x) s q (arm (point x) s q) :=
    Classical.epsilon_spec ⟨i, u, h⟩
  obtain ⟨b,r⟩ := rep_exists x q
  obtain ⟨g,j,t,m⟩ := h
  obtain ⟨_,g',j',t',n⟩ := h'
  have M := nearHot (m r)
  have N := nearHot (n r)
  have e := t'.apart t.toStamp
    ((N.loc t'.toStamp).trans (M.loc t.toStamp).symm)
  refine arm_unique t.toStamp ((N.2.symm.trans M.2).of_eq ?_)
  filter_upwards [e] with _ ⟨e,f⟩
  rw [e,f]

end

section
open Event Multiset

/-! ## Bookkeeping for the reserved multiset -/

variable {K : Type} {n : ℕ}

def tray (f : Fin n → K) := Finset.univ.val.map f

lemma tray_card (f : Fin n → K) : (tray f).card = n :=
  (card_map ..).trans (Fintype.card_fin n)

lemma tray_mem {f : Fin n → K} {k : K} :
    k ∈ tray f ↔ ∃ i, f i = k :=
  mem_map.trans (by simp)

lemma tray_exists (X : Multiset K) :
    ∃ n, ∃ f : Fin n → K, tray f = X :=
  ⟨_, X.toList.get, by rw [tray, Fin.univ_val_map, List.ofFn_get, coe_toList]⟩

lemma tray_comp {m : ℕ} (f : Fin n → K) (e : Fin m ≃ Fin n) :
    tray (f ∘ e) = tray f := by
  have h : Finset.univ.map e.toEmbedding = Finset.univ := by ext; simp
  rw [tray, ← map_map, tray, show Finset.univ.val.map e = Finset.univ.val
    from congrArg Finset.val h]

lemma lined [AddCommGroup K] (s : Scene K) (b : Bank) (u : Bool) (f : Fin 4 → K)
    (m : ∀ i, s.marked b u (f i))
    (a : ∀ i, s.arm b (f i) = i)
    (pair : ∀ i j, i ≠ j → s.ell (f i + f j))
    (triple : ∀ i, s.ell ((tray f).sum - f i)) :
    Lined s b u (tray f) := by
  refine ⟨fun _ hp => ?_, ?_, ?_⟩
  · obtain ⟨i,rfl⟩ := tray_mem.mp hp
    exact m i
  · rw [tray, map_map, show s.arm b ∘ f = id from funext a, map_id]
    exact le_rfl
  · intro Y hy lo hi
    rcases lo.eq_or_lt with e|e
    · have nd : Y.Nodup := nodup_of_le hy (Finset.univ.nodup.map (Function.LeftInverse.injective a))
      obtain ⟨x,y,rfl⟩ := card_eq_two.mp e.symm
      obtain ⟨i,rfl⟩ := tray_mem.mp (mem_of_le hy (show x ∈ _ by simp))
      obtain ⟨j,rfl⟩ := tray_mem.mp (mem_of_le hy (show y ∈ _ by simp))
      have n : i ≠ j := by rintro rfl; simp at nd
      simpa using pair i j n
    · obtain ⟨Z,sz⟩ := Multiset.le_iff_exists_add.mp hy
      have card := tray_card f
      rw [sz, card_add] at card
      obtain ⟨z,rfl⟩ := card_eq_one.mp (by omega : Z.card = 1)
      obtain ⟨i,rfl⟩ := tray_mem.mp (show z ∈ tray f by rw [sz]; simp)
      have h := triple i
      rwa [sz, sum_add, sum_singleton, add_sub_cancel_right] at h

end

section

open Ultra Param Cal Event Geo Code

/-- A choice of actual representative for each input key. -/
abbrev Deck (n : ℕ) := Fin n → Hy (V 4)

variable {n : ℕ}

def total (ξ : Deck n) : Hy (V 4) := ∑ i, (ξ i : V 4)

variable [Scale]

def keys (ξ : Deck n) := tray (fun i => press (ξ i))

lemma total_press (ξ : Deck n) : press (total ξ) = (keys ξ).sum := press_sum ξ

lemma keys_mem (ξ : Deck n) (i : Fin n) : press (ξ i) ∈ keys ξ :=
  tray_mem.mpr ⟨i, rfl⟩

lemma deck_exists (X : Multiset Key) :
    ∃ n, ∃ ξ : Deck n, keys ξ = X := by
  obtain ⟨m,f,rfl⟩ := tray_exists X
  choose ξ e using fun i => press_exists (f i)
  exact ⟨m, ξ, congrArg tray (funext e)⟩

variable {x : Hy (V 4)} {ξ : Deck n}

lemma total_rep :
    Rep (point x) (keys ξ).sum ⟨x, total ξ⟩ := ⟨here, total_press _⟩

/-! ## Applying the gate permit -/

variable [Fact Scale.Ok]

def mode (q : Key) : ℝ := if pitch q < 976 then 0.30 else 0.20

omit [Fact Scale.Ok] in
lemma range_mode (q : Key) : 0.09 ≤ mode q ∧ mode q ≤ 0.32 := by
  unfold mode; split <;> norm_num

lemma suppress {k p : Hy (V 4)} {q : Key}
    (target : Above ‖k‖ (pitch q)) (hi : 732 ≤ pitch q)
    (input : Below ‖p‖ 1000) :
    hh ^ (mode q - 0.02) * ‖p‖ ≺[sub] ‖k‖ := by
  apply ((rpow _).below.mul input).lt_sub target
  unfold mode
  split
  · exact lt_of_lt_of_le (by norm_num) hi
  · rename_i e
    exact lt_of_lt_of_le (by norm_num) (le_of_not_gt e)

variable [Device] [Drum] [Built] [Badges] [Ribbons]
  {v : ℝ}

structure Ripe (x : Hy (V 4)) (X : Multiset Key) (v : ℝ) : Prop where
  ch : InCh x
  target : Target (point x) X.sum v
  high : 732 ≤ pitch X.sum
  few : X.card ≤ 4
  tone (p) : p ∈ X → Musical (point x) p
  award (p) : p ∈ X → Qualified (stage (point x)) p (pitch X.sum) v

namespace Ripe
variable (h : Ripe x (keys ξ) v)
include h

omit [Fact Scale.Ok] in
lemma out_sound :
    Sound (air x) (total ξ) (pitch (keys ξ).sum) :=
  h.target.tone here (total_press _)

omit [Fact Scale.Ok] in
lemma in_sound (i : Fin n) :
    Sound (air x) (ξ i) (pitch (press (ξ i))) :=
  h.tone _ (keys_mem ..) here rfl

omit [Fact Scale.Ok] in
lemma goal : Destination ⟨x,total ξ⟩ v :=
  h.target.goal total_rep

omit [Fact Scale.Ok] in
private lemma fire (i : Fin n) :
    ∃ w : Hy ℝ, Fire (mode (keys ξ).sum) w ⟨x,ξ i⟩ ∧
      ∃ a, Price0 w a ∧ a < v ∧ a ≤ 512 := by
  obtain ⟨a, lo, hi, slow, fast⟩ := h.award _ (keys_mem _ i)
  have f : Ahead (mode (keys ξ).sum) (point x) (press (ξ i)) a := by
    unfold mode; split
    · exact fast ‹_›
    · exact slow
  obtain ⟨w,g,p⟩ := f (rep ⟨x,ξ i⟩)
  exact ⟨w,g,a,p,lo,hi⟩

lemma reserved [GatePermitAPI] :
    Reserved x (total ξ) ξ := by
  choose w f g using h.fire
  choose a p lo hi using g
  refine GatePermitAPI.incidence ξ w h.ch.alive
    ((tray_card _).ge.trans h.few)
    (.const _) (.of_forall (range_mode _)) f ?_ ?_ ?_ ?_
  · intro i
    carith [p i, hi i]
  · rcases h.goal with e|⟨u,c,t⟩
    · exact .inl e.1
    · exact .inr ⟨u,c,fun i => (p i).ev_lt t (lo i)⟩
  · simp only [total, sub_self, norm_zero]
    exact Below.zero.lt_level h.out_sound.size.above (sub_lt_self _ one_pos)
  · intro i
    exact suppress h.out_sound.size.above h.high
      ((h.in_sound i).size.below.mono (pitch_upper _))

end Ripe

/-- Reindexed to the four marked arms. -/
structure Encore (x : Hy (V 4)) (ξ : Deck 4) (v : ℝ) (s : Bank)
    (g : Hy Gate) (j : Hy ℤ) : Prop extends Ripe x (keys ξ) v where
  stamp : StampOn s.shelf g j
  arms (i : Fin 4) : Placed ⟨x, ξ i⟩ (inFace g j i)
  red : Horizon ⟨x, total ξ⟩ ↔ s = .write
  final : s = .logic → Placed ⟨x, total ξ⟩ (outFace g j)

lemma Ripe.encore [GatePermitAPI] {X : Multiset Key} (h : Ripe x X v) :
    ∃ (ζ : Deck 4) (s : Bank) (g : Hy Gate) (j : Hy ℤ),
      keys ζ = X ∧ Encore x ζ v s g j := by
  obtain ⟨n,f,rfl⟩ := deck_exists X
  obtain ⟨g,j,slot,t,a,b,c⟩ := h.reserved
  let p : Deck 4 := fun i => f (slot.symm i)
  have k : keys p = keys f := tray_comp (fun i => press (f i)) slot.symm
  have sum : @Eq (Hy (V 4)) (total p) (total f) := by
    funext _; exact slot.symm.sum_comp (fun i => (f i : V 4))
  have ripe : Ripe x (keys p) v := k.symm ▸ h
  have arms (i : Fin 4) : Placed ⟨x, p i⟩ (inFace g j i) := by
    simpa only [Equiv.apply_symm_apply] using placed (a (slot.symm i))
  rw [← sum] at b c
  by_cases w : Ev (g.kind = .write)
  · exact ⟨p, .write, g, j, k, ripe, ⟨t, w.mono fun e => ite_eq_left e⟩, arms,
      iff_of_true (b.mpr w) rfl, by intro; contradiction⟩
  · have e := ev_not.mpr w
    exact ⟨p, .logic, g, j, k, ripe, ⟨t, e.mono fun e => ite_eq_right e⟩, arms,
      iff_of_false (mt b.mp w) (by nofun), fun _ => placed (c e)⟩

namespace Encore
variable {ζ : Deck 4} {s : Bank} {g : Hy Gate} {j : Hy ℤ}
  (h : Encore x ζ v s g j)
include h

/-! ### Voltage conclusions -/

omit [Fact Scale.Ok] in
lemma upper [BuiltOK] : v ≤ 4 * s.price := by
  rcases h.goal with ⟨hor,rfl⟩|⟨w,c,p⟩
  · rw [h.red.mp hor]; norm_num [Bank.price]
  · exact (p.le price0_aG c.price.2.right).trans
      (by cases s <;> norm_num [Bank.price])

lemma lower [GatePermitAPI] (p : Key) (m : p ∈ keys ζ) (a : ℝ)
    (f : Ahead 0.20 (point x) p a) :
    s.price ≤ a := by
  obtain ⟨i,rfl⟩ := tray_mem.mp m
  obtain ⟨w,fire,t⟩ := f.weaken (d := 0.001) (by norm_num) (rep ⟨x,ζ i⟩)
  have e := GatePermitAPI.in_price h.stamp.toStamp fire (h.arms i).near.gap
  have sh := h.stamp.shelf
  cases s with
  | logic =>
    refine price0_a.le t ?_
    filter_upwards [e,sh] with _ lo sl
    have ne : g.Emits := fun p => by simp [Gate.shelf, p, Bank.shelf] at sl
    rw [Levels.target, ite_eq_left ne] at lo
    exact lo
  | write =>
    refine price0_aW.le t ?_
    filter_upwards [e,sh] with _ lo sl
    have ne : ¬g.Emits := fun p => by
      rw [Gate.shelf, ite_eq_right p] at sl; contradiction
    rw [Levels.target, ite_eq_right ne] at lo
    exact lo

/-! ### Coloring at full pitch -/

variable [StampOK]

private lemma profile (t : Tuned) :
    ∃ w : Hy (V 4), Profile s (rods g j) w ∧ Axis (total ζ) w ∧
      (s = .logic → Ev (∃ c : ℝ, 0 < c ∧ (outFace g j).stamp.k = c • w)) := by
  cases s with
  | logic =>
    obtain ⟨w,p,mul⟩ := t.logic h.stamp
    exact ⟨w,p,(h.final rfl).axis.of_smul mul,fun _ => mul⟩
  | write =>
    obtain ⟨w,p,shape⟩ := t.writing h.stamp
    have e := (h.arms 0).near.loc h.stamp.toStamp
    exact ⟨w,p,shape ⟨x,total ζ⟩ e (h.red.mpr rfl),by intro; contradiction⟩

private lemma separate {i z : Fin 4} (n : i ≠ z) :
    ¬ Axis (ζ i) (ζ z) :=
  fun a => n (arm_unique h.stamp.toStamp
    ((h.arms i).axis.symm.trans (a.trans (h.arms z).axis)))

lemma colored (t : Tuned)
    (top : pitch (keys ζ).sum = 1000)
    (all : ∀ p ∈ keys ζ, pitch p = 1000) :
    ∃ u, Lined (stage (point x)) s u (keys ζ) ∧
      (s = .logic → Out (point x) u (keys ζ).sum) := by
  have temp := t.temp h.ch
  obtain ⟨w,b,d,dir⟩ := h.profile t
  have k := h.out_sound
  rw [top] at k
  have a (i : Fin 4) : Sound (air x) (ζ i) 1000 := by
    rw [← all _ (keys_mem _ i)]
    exact h.in_sound i
  obtain ⟨u,inputs,out⟩ := b.chord_sign (x := fun i => ζ i) (.of_forall rfl)
    (fun i => (a i).size.above.norm_nz) k.size.above.norm_nz
    (fun i => (h.arms i).axis) d
  have m (i : Fin 4) : Mark (point x) s u (press (ζ i)) i :=
    ⟨g,j,h.stamp,fun q => (h.arms i).hot (inputs i) (a i).size q⟩
  refine ⟨u, lined _ _ _ _ ?_ (fun i => (m i).label) ?_ ?_, ?_⟩
  · intro i
    change Mark (point x) s u (press (ζ i)) (arm _ _ _)
    rw [(m i).label]
    exact m i
  · exact fun i z n => bright (clear_add temp (a i) (a z) (h.separate n))
  · intro i
    change Bright (point x) ((keys ζ).sum - press (ζ i))
    rw [← total_press]
    refine bright (clear_sub temp k (a i) (fun bad : Axis (total ζ) (ζ i) => ?_))
    exact b.apart i (d.symm.trans (bad.trans (h.arms i).axis))
  · rintro rfl
    rw [← total_press]
    exact ⟨g,j,h.stamp,
      fun q => (h.final rfl).hot ((out rfl).smul (dir rfl)) k.size q⟩

end Encore

lemma stage_rules [BuiltOK] [PermitAPI] [GatePermitAPI] [StampOK]
    (t : Tuned) (ch : InCh x) : Rules (stage (point x)) where
  upper := pitch_upper
  lower := pitch_strict
  at_zero := pitch_zero
  triangle := pitch_add
  targeting h := h.high
  ordered _ := ordered ch
  slow _ h := Ahead.weaken h (by norm_num)
  aim := aim (t.temp ch)
  align := align (t.temp ch)
  incidence {X v} h hi few bill := by
    have e : Ripe x X v :=
      ⟨ch, h, hi, few, fun p hp => (bill p hp).1, fun p hp => (bill p hp).2.2⟩
    obtain ⟨_,s,_,_,rfl,r⟩ := e.encore
    exact ⟨tray_card _,s,r.upper, r.lower, r.colored t⟩

end

/-! ## Construction of the kit -/

open Ultra Param Cal Event Geo Code
variable [Device] [Drum] [Built] [Badges] [Ribbons]

@[instance_reducible] def kit : EventKit where
  Key := Key
  group := inferInstance
  tone := press
  scene x := stage (point x)

section
variable [Scale] {b c : Hy Beam} {d v : ℝ}

omit [Drum] [Built] [Badges] [Ribbons] in
lemma freq (n : Note b d) : pitch (press b.k) = max 430 d :=
  haveI := n.ch.alive.ok.fact
  note_pitch n

omit [Drum] [Built] [Badges] [Ribbons] in
lemma freq_eq (n : Note b d) (hi : 430 < d) : pitch (press b.k) = d :=
  (freq n).trans (max_eq_right hi.le)

lemma note_char (n : Note b d) (t : Tuned) (hi : 430 < d) (cone : NearCone b) :
    Musical (point b.x) (press b.k) :=
  haveI := n.ch.alive.ok.fact
  musical (cone_of_note (t.temp n.ch) n hi cone)

lemma note_ell (n : Note b d) (t : Tuned)
    (h : Bright (point b.x) (press b.k)) :
    d = 1000 ∧ hh ^ (-(1.990 : ℝ)) ≲[sub] beamSym b := by
  have := n.ch.alive.ok.fact
  have e : max 430 d = 1000 := (freq n).symm.trans (Clear.pitch_eq (h here) (t.temp n.ch))
  refine ⟨?_, Clear.symb (h here) rfl⟩
  rcases max_choice 430 d with f|f
  · rarith [e,f]
  · exact f.symm.trans e

variable [PermitAPI]

lemma note_target (n : Note b d) (t : Tuned) (high : 488 ≤ d) (cone : NearCone b)
    (h : Destination b v) : Target (point b.x) (press b.k) v :=
  haveI := n.ch.alive.ok.fact
  let hi : 430 < d := by rarith [high]
  target (note_char n t hi cone) (high.trans_eq (freq_eq n hi).symm) (rep b) h

lemma note_shift (n : Note b d) (nc : Note c d) (t : Tuned)
    (hi : 430 < d) (cone : NearCone b) (cone' : NearCone c)
    (r : RayRel 0.001 b c)
    (s : 948 ≤ d → RayRel 0.20 b c) (f : d = 1000 → RayRel 0.30 b c) :
    Shift (stage (point b.x)) (stage (point c.x)) (press b.k) (press c.k) :=
  haveI := n.ch.alive.ok.fact
  shift n.ch (note_char n t hi cone) (note_char nc t hi cone')
    (freq_eq n hi) (freq_eq nc hi) r s f

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Clef.kit
attribute [local instance] kit

lemma kit_sound [BuiltOK] [PermitAPI] [GatePermitAPI] [StampOK]
    (t : ∀ [Scale], Tuned) :
    EventKitOK where
  tone_congr := press_congr
  scene_congr e := congrArg stage (point_congr e)
  tone_add := press_add
  tone_close := press_close
  rules hx :=
    haveI := hx.alive.ok.fact
    stage_rules t hx
  freq := freq
  char n := note_char n t
  fast n cone f v :=
    haveI := n.ch.alive.ok.fact
    let hi : (430:ℝ) < 1000 := by norm_num
    ahead (note_char n t hi cone) (by rw [freq_eq n hi]; norm_num) (rep _) f v
  caught n hi cone c v := note_target n t hi cone (.inr ⟨_,c,v⟩)
  horizon n hi cone h := note_target n t hi cone (.inl ⟨h,rfl⟩)
  ell n := note_ell n t
  shift n nc := note_shift n nc t
  marked _ h :=
    let ⟨g,j,e,m⟩ := h
    ⟨g,j,e,m (rep _)⟩
  output _ h :=
    let ⟨g,j,e,m⟩ := h
    ⟨g,j,e,m (rep _)⟩
  matched_price g m f :=
    haveI := g.ok.fact
    GatePermitAPI.in_price g (f.of_le g.ok (.of_forall (by norm_num))) (nearMatches m).gap
  matched_not_red g m :=
    haveI := g.ok.fact
    GatePermitAPI.out_nonred g (nearMatches m).gap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Clef
