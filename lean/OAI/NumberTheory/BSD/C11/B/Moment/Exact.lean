module
public import OAI.NumberTheory.StrongArtin.Mark.LawMore
public import OAI.NumberTheory.BSD.C05.Wdot
public import OAI.NumberTheory.BSD.C11.B.Initial.Table
public import OAI.NumberTheory.BSD.C11.B.Correct
public import OAI.NumberTheory.BSD.C11.B.Mix
public import OAI.NumberTheory.BSD.C05.Initial.PermForm
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.StrongArtin.Marked.Law

open BSD

variable {I E F : Type*} (μ : Law I)

section
variable [AddCommGroup E] [Module ℝ E]

/-- Centering. -/
def demean : (I → E) →ₗ[ℝ] (I → E) where
  toFun f i := f i - μ.avg f
  map_add' f g := by
    ext i
    change f i + g i - μ.avg (fun i => f i + g i) = _ - _ + (_ - _)
    rw [avg_add]; abel
  map_smul' a f := by
    ext i
    exact (congrArg (_ - ·) (μ.avg_smul a f)).trans (smul_sub a (f i) (μ.avg f)).symm

lemma demean_apply (f : I → E) (i : I) : μ.demean f i = f i - μ.avg f := rfl

lemma demean_const (c : E) : μ.demean (fun _ => c) = 0 :=
  funext fun _ => by rw [demean_apply, avg_const, sub_self]; rfl

@[simp] lemma avg_demean (f : I → E) : μ.avg (μ.demean f) = 0 :=
  (μ.avg_sub f (fun _ => μ.avg f)).trans (by simp)

@[simp] lemma demean_demean (f : I → E) : μ.demean (μ.demean f) = μ.demean f :=
  funext fun _ => by rw [demean_apply, avg_demean, sub_zero]

lemma demean_congr {f g : I → E} (c : E) (h : ∀ i, f i = g i + c) :
    μ.demean f = μ.demean g := by
  rw [show f = g + (fun _ => c) from funext h, map_add, demean_const, add_zero]

lemma demean_map_linear [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (f : I → E) (i : I) :
    μ.demean (fun j => L (f j)) i = L (μ.demean f i) := by
  rw [demean_apply, avg_map_linear, demean_apply, map_sub]

end

section
variable [Fintype I] (f g : I → ℝ)

lemma wdot_weight :
    wdot μ.weight f g = μ.avg (fun i => f i * g i) := by
  simp [wdot, avg_univ, mul_assoc]

lemma wdot_demean_right :
    wdot μ.weight g (μ.demean f) = wdot μ.weight g f - μ.avg g * μ.avg f := by
  simp [wdot_weight, demean_apply, mul_sub]

lemma wdot_demean_left :
    wdot μ.weight (μ.demean f) g = wdot μ.weight f g - μ.avg f * μ.avg g := by
  simp [wdot_weight, demean_apply, sub_mul]

lemma wdot_demean :
    wdot μ.weight (μ.demean f) (μ.demean g) = wdot μ.weight f g - μ.avg f * μ.avg g := by
  rw [wdot_demean_left, wdot_demean_right, avg_demean, mul_zero, sub_zero]

lemma wnorm_sq_weight : wnorm μ.weight f ^ 2 = μ.avg (fun i => f i ^ 2) := by
  rw [wnorm_sq μ.weight_nonneg, wdot_weight]
  simp only [sq]

lemma wnorm_weight : wnorm μ.weight f = μ.rms f := by
  simp [wnorm, wdot_weight, rms, ← sq]

lemma wnorm_sq_demean :
    wnorm μ.weight (μ.demean f) ^ 2 = wnorm μ.weight f ^ 2 - μ.avg f ^ 2 := by
  rw [wnorm_sq μ.weight_nonneg, wdot_demean, wnorm_sq μ.weight_nonneg, sq]

lemma wnorm_demean_le :
    wnorm μ.weight (μ.demean f) ≤ wnorm μ.weight f :=
  le_of_sq_le_sq ((μ.wnorm_sq_demean f).trans_le (sub_le_self _ (sq_nonneg _))) (wnorm_nonneg ..)

end

end OAI.NumberTheory.StrongArtin.Marked.Law

namespace OAI.NumberTheory.BSD.C11.Table

open QHerm C10 GFrame
open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace

variable (T : Table) (q : QHerm Bool)

section Input
variable (S : Finset T.P) (x y : T.P → ℝ) (r : T.Row) (z u : Pair T.P)

/-- Normalized bilinear charge restricted to a subset of the left positions. -/
def rawB : (T.P → ℝ) →ₗ[ℝ] (T.P → ℝ) →ₗ[ℝ] (T.Row → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun x y r => (∑ p ∈ S, x p * y (T.π r p)) / √T.count)
    (by intros; ext; simp [add_mul, Finset.sum_add_distrib, add_div])
    (by intros; ext; simp [mul_assoc, ← Finset.mul_sum, mul_div_assoc])
    (by intros; ext; simp [mul_add, Finset.sum_add_distrib, add_div])
    (by
      intros
      ext
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_div_assoc, Finset.mul_sum, mul_left_comm])

lemma rawB_apply : T.rawB S x y r = (∑ p ∈ S, x p * y (T.π r p)) / √T.count := rfl

lemma rawB_univ : T.rawB Finset.univ x y r = Sep.permBilin (T.π r) x y := rfl

def cenB : (T.P → ℝ) →ₗ[ℝ] (T.P → ℝ) →ₗ[ℝ] (T.Row → ℝ) :=
  (T.rawB S).compr₂ T.sched.wt.demean

lemma cenB_eq : T.cenB S x y = T.sched.wt.demean (T.rawB S x y) := rfl

lemma cenB_add_compl : T.cenB S x y + T.cenB Sᶜ x y = T.cenB Finset.univ x y := by
  simp only [cenB_eq, ← map_add]
  congr 1
  ext
  simp only [Pi.add_apply, rawB_apply, ← add_div, Finset.sum_add_sum_compl]

/-- Score on the pair. -/
def cenPair : T.Row → ℝ := T.cenB S z.1 z.2

/-- Polarization. -/
def cenPol : T.Row → ℝ := (2:ℝ)⁻¹ • (T.cenB S z.1 u.2 + T.cenB S u.1 z.2)

lemma cenPol_self : T.cenPol S z z = T.cenPair S z := by
  ext
  simp only [cenPol, cenPair, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  ring

/-- Active left positions. -/
def act : Finset T.P := Finset.univ.map T.fst

lemma card_act : T.act.card = Fintype.card T.A := by simp [act]

lemma rawB_act : T.rawB T.act x y r =
    (∑ i, x (T.fst i) * y (T.snd (T.sched.mate r i))) / √T.count := by
  simp only [rawB_apply, act, Finset.sum_map, π_fst]

/-- Centered bilinear charge. -/
def c : (T.P → ℝ) →ₗ[ℝ] (T.P → ℝ) →ₗ[ℝ] (T.Row → ℝ) := T.cenB Finset.univ

def cpair : T.Row → ℝ := T.c z.1 z.2

def cpol : T.Row → ℝ := (2:ℝ)⁻¹ • (T.c z.1 u.2 + T.c u.1 z.2)

lemma c_eq : T.c x y = T.sched.wt.demean (fun s => Sep.permBilin (T.π s) x y) := rfl

lemma c_apply : T.c x y r =
    Sep.permBilin (T.π r) x y - T.sched.wt.avg (fun s => Sep.permBilin (T.π s) x y) := rfl

lemma avg_c : T.sched.wt.avg (T.c x y) = 0 := T.sched.wt.avg_demean _

end Input

/-- Centered variation-block slope. -/
def rh (z : Pair T.P) (r : T.Row) : ℝ :=
  (T.sched.mu q r - T.sched.center q).eval (T.hprobe q z)

variable (z u : Pair T.P) (r : T.Row)

lemma avg_rh : T.sched.wt.avg (T.rh q z) = 0 := by
  let L := (innerSL ℝ (rankOne (T.hprobe q z))).toLinearMap
  have : T.rh q z = fun i => L (T.sched.wt.demean (T.sched.mu q) i) := funext fun i =>
    (rankOne_inner _ _).symm
  rw [this, StrongArtin.Marked.Law.avg_map_linear, StrongArtin.Marked.Law.avg_demean, map_zero]

/-- Probe in matched order. -/
def mProbe : QCol T.Ax := (T.hprobe q z).submatrix (T.sched.reordering r) id

lemma mProbe_false (i : T.A) :
    T.mProbe q z r (i,false) () = (T.scale q * z.1 (T.fst i)) • (1 : ℍ) := rfl

lemma mProbe_true (i : T.A) :
    T.mProbe q z r (i,true) () =
      (T.scale q * z.2 (T.snd (T.sched.mate r i))) • direction q true := rfl

private theorem cross_phase (ha : 0 < amplitude q) (X Y : ℝ) :
    star ((T.scale q * X) • (1 : ℍ)) * q false true *
      ((T.scale q * Y) • direction q true) =
    ((2⁻¹ * ((X * Y) / √T.count) : ℝ) : ℍ) := by
  rw [star_smul, star_one, star_trivial, smul_mul_assoc, one_mul, smul_mul_assoc,
    mul_smul_comm, alignment q ha, Quaternion.smul_coe, Quaternion.smul_coe]
  congr 1
  calc
    _ = T.scale q ^ 2 * (X*Y) * amplitude q := by ring
    _ = _ := by rw [T.scale_sq]; field_simp

private def part (b c : Bool) : ℍ :=
  ∑ i, star (T.mProbe q z r (i,b) ()) * q b c * T.mProbe q u r (i,c) ()

private def fixed (b : Bool) : ℍ :=
  ∑ i, star (T.hprobe q z (i,b) ()) * q b b * T.hprobe q u (i,b) ()

private theorem part_same (b : Bool) : part T q z u r b b = fixed T q z u b := by
  cases b
  · rfl
  · unfold fixed
    rw [← Equiv.sum_comp (T.sched.mate r)]
    rfl

private theorem part_flip (b c : Bool) :
    part T q z u r b c = star (part T q u z r c b) := by
  simp [part, mul_assoc, star_apply]

private theorem part_cross (ha : 0 < amplitude q) :
    part T q z u r false true = ((2⁻¹ * T.rawB T.act z.1 u.2 r : ℝ) : ℍ) := by
  simp only [part, mProbe_false, mProbe_true, T.cross_phase q ha]
  rw [rawB_act, Finset.sum_div, Finset.mul_sum]
  exact (map_sum (Algebra.linearMap ℝ ℍ) _ _).symm

private theorem phase (ha : 0 < amplitude q) :
    (T.sched.mu q r).mix (T.hprobe q z) (T.hprobe q u) =
      ((2⁻¹ * (T.rawB T.act z.1 u.2 r + T.rawB T.act u.1 z.2 r) : ℝ) : ℍ) +
      (fixed T q z u true + fixed T q z u false) := by
  simp only [Schedule.mu, mix_blocks]
  simp only [mix_eq_sum, Fintype.sum_bool]
  simp only [Finset.sum_add_distrib]
  change part T q z u r true true + part T q z u r true false +
    (part T q z u r false true + part T q z u r false false) = _
  rw [part_same, part_same, part_flip, part_cross T q _ _ r ha,
    part_cross T q _ _ r ha, Quaternion.star_coe, mul_add, Quaternion.coe_add]
  abel

/-- Mixed entry is *real* and exactly the restricted score polarization. -/
lemma mix_hprobe (ha : 0 < amplitude q) :
    (T.sched.mu q r - T.sched.center q).mix (T.hprobe q z) (T.hprobe q u) =
    T.cenPol T.act z u r := by
  let g : T.Row → ℝ := (2:ℝ)⁻¹ • (T.rawB T.act z.1 u.2 + T.rawB T.act u.1 z.2)
  have he := T.sched.wt.demean_congr
    (f := fun i => mixLinear (T.hprobe q z) (T.hprobe q u) (T.sched.mu q i))
    (g := fun i => Algebra.linearMap ℝ ℍ (g i)) _
    (fun i => phase T q z u i ha)
  have he' := congrFun he r
  rw [T.sched.wt.demean_map_linear, T.sched.wt.demean_map_linear] at he'
  have hg : T.sched.wt.demean g = T.cenPol T.act z u := by
    simp only [g, map_smul, map_add]
    rfl
  rw [hg] at he'
  exact he'

lemma rh_eq (ha : 0 < amplitude q) : T.rh q z = T.cenPair T.act z := by
  ext i
  apply Quaternion.coe_injective
  rw [rh, ← mix_self, T.mix_hprobe q _ _ _ ha, cenPol_self]

/-- Diagonal side error, without scale factor. -/
def clash : ℝ :=
  (∑ i, (z.1 (T.fst i)^2 + z.2 (T.snd (T.sched.mate r i))^2) *
    (u.1 (T.fst i)^2 + u.2 (T.snd (T.sched.mate r i))^2)) / T.count

/-- Fourth moment sum on active pairs. -/
def fourth : ℝ :=
  (∑ i, (z.1 (T.fst i)^4 + z.2 (T.snd (T.sched.mate r i))^4)) / T.count

lemma clash_nonneg : 0 ≤ T.clash z u r := by
  unfold clash
  have := T.count_pos
  positivity

private theorem clash_aux (a b c d : ℝ) :
    (a^2 + b^2) * (c^2 + d^2) ≤ a^4 + b^4 + (c^4 + d^4) := by
  cash only [sq_nonneg (a^2 - b^2), sq_nonneg (c^2 - d^2),
    sq_nonneg ((a^2 + b^2) - (c^2 + d^2))]

lemma clash_le : T.clash z u r ≤ T.fourth z r + T.fourth u r := by
  rw [fourth, fourth, ← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => clash_aux ..) T.count_pos.le

/-- Penalty multiplied by a bounded factor and ε in the correction. -/
def debitUnit : ℝ :=
  T.sched.wt.avg (T.clash z u) +
  wnorm T.sched.wt.weight (T.rawB T.act z.1 u.2) ^ 2 +
  wnorm T.sched.wt.weight (T.rawB T.act u.1 z.2) ^ 2

lemma debitUnit_nonneg : 0 ≤ T.debitUnit z u :=
  add_nonneg (add_nonneg (T.sched.wt.avg_nonneg fun i _ => T.clash_nonneg z u i)
    (sq_nonneg _)) (sq_nonneg _)

open Tally

private theorem pair_norm (ha : 0 < amplitude q) (i : T.A) :
    (∑ b, ‖T.mProbe q z r (i,b) ()‖ ^ 2) =
      T.scale q ^ 2 * (z.1 (T.fst i)^2 + z.2 (T.snd (T.sched.mate r i))^2) := by
  simp only [Fintype.sum_bool, mProbe_false, mProbe_true, norm_smul, norm_one,
    direction_norm q ha, Real.norm_eq_abs, mul_one, sq_abs]
  ring

private theorem diag_mProbe (ha : 0 < amplitude q) :
    diagCost (rankOne (T.mProbe q z r)) (rankOne (T.mProbe q u r)) =
      (T.scale q ^ 4 * T.count) * T.clash z u r := by
  simp only [diagCost_rankOne, pair_norm T q _ r ha]
  rw [clash, mul_assoc, mul_div_cancel₀ _ T.count_pos.ne', Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_mul_mul_comm]; ring

private theorem cross_mProbe (ha : 0 < amplitude q) :
    square false true (rankOne (T.mProbe q z r)) (rankOne (T.mProbe q u r)) =
      (T.scale q ^ 4 * T.count) * T.rawB T.act z.1 u.2 r ^ 2 := by
  rw [square_factor _ _ _ _ _ _ _ _ (T.mProbe_false q z r) (T.mProbe_true q u r)]
  rw [norm_one, direction_norm q ha, one_pow, mul_one, mul_one, rawB_act,
    div_pow, Real.sq_sqrt T.count_pos.le, mul_assoc, mul_div_cancel₀ _ T.count_pos.ne']
  simp only [mul_mul_mul_comm (T.scale q) _ (T.scale q), ← Finset.mul_sum]
  ring

private theorem debit_mProbe (ha : 0 < amplitude q) :
    debit (rankOne (T.mProbe q z r)) (rankOne (T.mProbe q u r)) =
      (T.scale q ^ 4 * T.count) *
        (T.clash z u r + T.rawB T.act z.1 u.2 r ^ 2 + T.rawB T.act u.1 z.2 r ^ 2) := by
  rw [debit_apply, square_symm true false, diag_mProbe T q z u r ha,
    cross_mProbe T q z u r ha, cross_mProbe T q u z r ha, mul_add, mul_add]

lemma scale_four_mul_count :
    T.scale q ^ 4 * T.count = ((2 * amplitude q)⁻¹)^2 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, scale_sq, mul_inv, mul_pow,
    inv_pow (√T.count), Real.sq_sqrt T.count_pos.le, mul_assoc,
    inv_mul_cancel₀ T.count_pos.ne', mul_one]

open StrongArtin.Marked.Law

lemma correct_hprobe (ha : 0 < amplitude q) (a δ : ℝ) :
    T.sched.correct a δ q (rankOne (T.hprobe q z)) (rankOne (T.hprobe q u)) =
      wdot T.sched.wt.weight (T.cenPair T.act z) (T.cenPair T.act u) -
      a⁻¹ * wnorm T.sched.wt.weight (T.cenPol T.act z u) ^ 2 -
      δ * (((2 * amplitude q)⁻¹)^2 * T.debitUnit z u) := by
  rw [Schedule.correct_apply, debitUnit, wdot_weight, wnorm_sq_weight,
    wnorm_sq_weight, wnorm_sq_weight, ← avg_add, ← avg_add, ← avg_const_mul,
    ← avg_const_mul, ← avg_const_mul, ← avg_sub, ← avg_sub]
  refine T.sched.wt.avg_congr fun i _ => ?_
  rw [contract_rankOne, ← norm_mix, T.mix_hprobe q _ _ _ ha,
    Quaternion.norm_coe, Real.norm_eq_abs, sq_abs]
  rw [← T.rh_eq q z ha, ← T.rh_eq q u ha, ← T.scale_four_mul_count,
    ← debit_mProbe T q _ _ _ ha]
  rfl

section ErrorEstimates
local notation "W" => T.sched.wt.weight

/-- Sum controlling score coordinates and polarization. -/
def envelope (S : Finset T.P) : ℝ :=
  wnorm W (T.rawB S z.1 z.2) ^ 2 +
  wnorm W (T.rawB S u.1 u.2) ^ 2 +
  wnorm W (T.rawB S z.1 u.2) ^ 2 +
  wnorm W (T.rawB S u.1 z.2) ^ 2

lemma envelope_nonneg (S : Finset T.P) : 0 ≤ T.envelope z u S := by
  unfold envelope
  positivity

lemma envelope_bounds (S : Finset T.P) :
    wnorm W (T.cenPair S z) ≤ √(T.envelope z u S) ∧
    wnorm W (T.cenPair S u) ≤ √(T.envelope z u S) ∧
    wnorm W (T.cenPol S z u) ≤ √(T.envelope z u S) := by
  have h (x y) (h : wnorm W (T.rawB S x y) ^ 2 ≤ T.envelope z u S) :
      wnorm W (T.cenB S x y) ≤ √(T.envelope z u S) :=
    (T.sched.wt.wnorm_demean_le _).trans (Real.le_sqrt_of_sq_le h)
  refine ⟨h _ _ (by unfold envelope; cash), h _ _ (by unfold envelope; cash), ?_⟩
  rw [cenPol, wnorm_smul T.sched.wt.weight_nonneg]
  cash only [wnorm_add_le T.sched.wt.weight_nonneg (T.cenB S z.1 u.2) (T.cenB S u.1 z.2),
    h z.1 u.2 (by unfold envelope; cash), h u.1 z.2 (by unfold envelope; cash)]

lemma cenPair_diff :
    T.cenPair T.act z - T.cenPair Finset.univ z = -T.cenPair T.actᶜ z := by
  simp only [cenPair, ← cenB_add_compl T T.act, sub_add_cancel_left]

lemma cenPol_diff :
    T.cenPol T.act z u - T.cenPol Finset.univ z u = -T.cenPol T.actᶜ z u := by
  simp only [cenPol, ← cenB_add_compl T T.act, ← smul_sub, ← smul_neg]
  congr 1
  abel

private lemma dot_bound {X Y : T.Row → ℝ} {A B : ℝ}
    (hx : wnorm W X ≤ A) (hy : wnorm W Y ≤ B) : |wdot W X Y| ≤ A * B :=
  (abs_wdot_le T.sched.wt.weight_nonneg X Y).trans
    (mul_le_mul hx hy (wnorm_nonneg ..) ((wnorm_nonneg ..).trans hx))

def errRh : ℝ :=
  wnorm W (T.rh q z - T.cpair z)^2

def errMixed : ℝ :=
  |wdot W (T.rh q z) (T.cpair u) - wdot W (T.cpair z) (T.cpair u)|

def errEuler (a δ : ℝ) : ℝ :=
  |T.sched.correct a δ q (rankOne (T.hprobe q z)) (rankOne (T.hprobe q u)) -
    (wdot W (T.cpair z) (T.cpair u) - a⁻¹ * wnorm W (T.cpol z u)^2)|

lemma errRh_le (ha : 0 < amplitude q) :
    T.errRh q z ≤ T.envelope z u (T.actᶜ) := by
  rw [errRh, T.rh_eq q _ ha, show T.cpair z = T.cenPair Finset.univ z from rfl,
    cenPair_diff, wnorm_neg, ← Real.le_sqrt (wnorm_nonneg ..) (T.envelope_nonneg ..)]
  exact (T.envelope_bounds ..).1

lemma errMixed_le (ha : 0 < amplitude q) :
    T.errMixed q z u ≤ √(T.envelope z u (T.actᶜ)) * √(T.envelope z u Finset.univ) := by
  rw [errMixed, ← wdot_sub_left, T.rh_eq q _ ha,
    show T.cpair z = T.cenPair Finset.univ z from rfl, cenPair_diff, wdot_neg_left, abs_neg]
  exact dot_bound T (T.envelope_bounds ..).1 (T.envelope_bounds ..).2.1

private lemma dot_diff {x y X Y : T.Row → ℝ} {E D B : ℝ}
    (dx : wnorm W (x - X) ≤ E) (dy : wnorm W (y - Y) ≤ E)
    (hx : wnorm W x ≤ D) (hy : wnorm W Y ≤ B) :
    |wdot W x y - wdot W X Y| ≤ E * D + E * B := by
  have := add_le_add (dot_bound T hx dy) (dot_bound T dx hy)
  rw [wdot_sub_left, wdot_sub_right, mul_comm D] at this
  exact (abs_sub_le _ _ _).trans this

private lemma linear_err {x y X Y e a δ D m : ℝ} (hx : |x - X| ≤ e) (hy : |y - Y| ≤ e)
    (hD : 0 ≤ D) (hm : 1/40 ≤ m) (ha : 1 ≤ a) (hd : 0 ≤ δ) :
    |x - a⁻¹ * y - δ * (((2 * m)⁻¹)^2 * D) - (X - a⁻¹ * Y)| ≤ 2 * e + δ * 400 * D := by
  rw [show x - a⁻¹ * y - δ * (((2*m)⁻¹)^2 * D) - (X - a⁻¹ * Y) =
    (x-X) - a⁻¹ * (y-Y) - δ * (((2*m)⁻¹)^2 * D) by ring]
  have h1 : |a⁻¹ * (y-Y)| ≤ e := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by cash only [ha])).trans hy
  have h2 : ((2*m)⁻¹)^2 ≤ 400 := by cash only [hm]
  have h3 : |δ * (((2*m)⁻¹)^2 * D)| ≤ δ * 400 * D := by
    rw [abs_of_nonneg (by positivity), ← mul_assoc]
    gcongr
  rw [two_mul e]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hx h1)) h3)

lemma errEuler_le (hm : 1/40 ≤ amplitude q) {a δ : ℝ} (ha : 1 ≤ a) (hd : 0 ≤ δ) :
    T.errEuler q z u a δ ≤
      2 * (√(T.envelope z u (T.actᶜ)) * √(T.envelope z u T.act) +
           √(T.envelope z u (T.actᶜ)) * √(T.envelope z u Finset.univ)) +
      δ * 400 * T.debitUnit z u := by
  rw [errEuler, T.correct_hprobe q _ _ (by cash only [hm]),
    show T.cpair = T.cenPair Finset.univ from rfl,
    show T.cpol = T.cenPol Finset.univ from rfl]
  refine linear_err ?_ ?_ (T.debitUnit_nonneg ..) hm ha hd
  · refine dot_diff T ?_ ?_ (T.envelope_bounds ..).1 (T.envelope_bounds ..).2.1
    · rw [cenPair_diff, wnorm_neg]
      exact (T.envelope_bounds ..).1
    · rw [cenPair_diff, wnorm_neg]
      exact (T.envelope_bounds ..).2.1
  · simp only [wnorm_sq T.sched.wt.weight_nonneg]
    refine dot_diff T ?_ ?_ (T.envelope_bounds ..).2.2 (T.envelope_bounds ..).2.2
    all_goals
      rw [cenPol_diff, wnorm_neg]
      exact (T.envelope_bounds ..).2.2

end ErrorEstimates

end OAI.NumberTheory.BSD.C11.Table
