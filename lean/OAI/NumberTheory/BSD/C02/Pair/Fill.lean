module

public import OAI.NumberTheory.BSD.C02.Pair.API
import OAI.NumberTheory.BSD.C02.Pair.Rectangle
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Speed and completion of PairAPI

On safe pairs the speed bound is equivalent to both factors being
generators. This follows by the rectangle estimate, splitting of the
first-order limit, and the fact that both one-sided speed errors have
a sign. Now ordinary paired tensors are generators, and GL changes
preserve generators since GL-transformed origins are paired.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Bilateral

open Filter Topology

universe u

variable {I : Type u} {K S : Type} [Field K] {a : Atmos I K} {C D : Catalog S}
variable {L : Panel a C} {R : Panel a D} (B : Bilateral L R)
variable {A A' : Row I} {w w' : Rack C} {r r' : Rack D}
variable {x : L.T w A} {y : R.T r A} {j : ℝ}

def err (j : ℝ) (x : L.T w A) (y : R.T r A) : ℝ :=
  j * (B.exposure j x y - B.d x y)

def Brisk (x : L.T w A) (y : R.T r A) : Prop :=
  ∃ k : ℝ, ∀ᶠ j in atTop, B.err j x y ≤ k

variable {B}

lemma Speed.brisk (h : B.Speed y) : B.Brisk (L.o 1 A) y := h

lemma Brisk.speed (h : B.Brisk (L.o 1 A) y) : B.Speed y := h

lemma Brisk.congr {x' : L.T w' A'} {y' : R.T r' A'} (h : B.Brisk x y)
    (he : ∀ {j : ℝ}, 0 < j → B.q j x' y' = B.q j x y) :
    B.Brisk x' y' := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  filter_upwards [hk, eventually_gt_atTop 0] with j h hj
  rw [err, d_congr he, exposure_congr (he hj)]
  exact h

variable (B)

lemma brisk_of_zero (h : ∀ {j : ℝ}, 0 < j → B.q j x y = 0) :
    B.Brisk x y := by
  refine ⟨0, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with j hj
  rw [err, d_zero_of_q B h, exposure_zero (h hj), sub_self, mul_zero]

variable [CharZero K] [a.Air] [B.Sound]

/-! ## Arithmetic of the speed error -/

section

variable {B}

lemma Admissible.err_nonneg (h : B.Admissible x y) (hj : 0 < j) :
    0 ≤ B.err j x y :=
  mul_nonneg hj.le (sub_nonneg.mpr (h.le_D hj))

lemma Brisk.ten {x' : L.T w' A'} {y' : R.T r' A'}
    (h : B.Admissible x y) (h' : B.Admissible x' y')
    (e : B.Brisk x y) (e' : B.Brisk x' y') :
    B.Brisk (L.ten x x') (R.ten y y') := by
  obtain ⟨k, hk⟩ := e
  obtain ⟨k', hk'⟩ := e'
  obtain ⟨b, hb⟩ := exists_gt (B.d x y * B.d x' y')
  refine ⟨k + k' + b, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hk, hk',
    (h.tendsto.mul h'.tendsto).eventually (ge_mem_nhds hb)] with j hj hk hk' hb
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add hk hk') hb)
  rw [err, h.d_ten h', h.aff.exposure_ten h'.aff hj]
  unfold err exposure
  ring

lemma Brisk.sum {x' : L.T w A'} {y' : R.T r A'} (m : Row.Match a.U A A')
    (h : B.Admissible x y) (h' : B.Admissible x' y')
    (e : B.Brisk x y) (e' : B.Brisk x' y') : B.Brisk (L.sum x x') (R.sum y y') := by
  obtain ⟨k, hk⟩ := e
  obtain ⟨k', hk'⟩ := e'
  refine ⟨Row.prop a.U A A' * k + Row.prop a.U A' A * k', ?_⟩
  filter_upwards [eventually_gt_atTop 0, hk, hk'] with j hj hk hk'
  refine le_trans (le_of_eq ?_) (add_le_add
    (mul_le_mul_of_nonneg_left hk (Row.prop_pos ..).le)
    (mul_le_mul_of_nonneg_left hk' (Row.prop_pos ..).le))
  rw [err, h.d_sum m h', h.aff.exposure_sum m h'.aff hj]
  unfold err
  ring

end

/-! ## Splitting -/

lemma err_box_bound (hx : B.op.Safe x) (hy : B.Safe y) :
    ∃ k : ℝ, ∀ᶠ j in atTop,
      |B.err j x y - (B.op.err j (R.o 1 A) x + B.err j (L.o 1 A) y)| ≤ k := by
  obtain ⟨k, hk⟩ := B.box_bounded hx (B.op.safe_o w A) hy (B.safe_o r A)
  refine ⟨k, ?_⟩
  filter_upwards [hk, eventually_gt_atTop 0] with j h hj
  conv_lhs at h => lhs; rw [← abs_of_pos hj]
  rw [← abs_mul] at h
  apply le_trans _ h
  apply le_of_eq
  congr 1
  conv_rhs =>
    rw [box, exposure_zero (B.origin hj ..), exposure_congr (B.q_o hj x r),
      exposure_congr (B.q_o_left hj w y)]
  unfold err
  rw [B.d_split hx hy, B.op.d_origin, B.d_origin, B.op_exposure]
  ring

lemma brisk_gen (hx : B.op.Gen x) (hy : B.Gen y) : B.Brisk x y := by
  obtain ⟨k, hk⟩ := hx.speed.brisk
  obtain ⟨k', hk'⟩ := hy.speed.brisk
  obtain ⟨b, hb⟩ := B.err_box_bound hx.toSafe hy.toSafe
  refine ⟨k + k' + b, ?_⟩
  filter_upwards [hk, hk', hb] with j h h' hh
  cash only [h, h', hh]

variable {B}

lemma Brisk.gen (hx : B.op.Safe x) (hy : B.Safe y) (e : B.Brisk x y) : B.Gen y := by
  refine ⟨hy, Brisk.speed ?_⟩
  obtain ⟨k, hk⟩ := e
  obtain ⟨b, hb⟩ := B.err_box_bound hx hy
  refine ⟨k + b, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hk, hb] with j hj h hh
  cash only [h, hh, (B.op.safe_good hx).adm.err_nonneg hj]

lemma Pair.gen {x : L.T 1 A} {y : R.T 1 A} (h : B.Pair x y) : B.Gen y :=
  (B.brisk_of_zero (fun hj => h.q_zero _ hj)).gen h.op.safe h.safe

/-! ## Closure -/

namespace Gen

lemma good (hy : B.Gen y) : B.Good y := B.safe_good hy.toSafe

lemma via (hy : B.Gen y) (e : Rack.Iso r r') : B.Gen (R.via e y) :=
  ⟨hy.toSafe.via e, hy.speed.brisk.congr (fun hj => B.right.via hj ..)⟩

lemma pad {y : R.T 1 A} (hy : B.Gen y) (r) : B.Gen (R.pad r y) :=
  ⟨hy.toSafe.pad r, hy.speed.brisk.congr (fun hj => B.q_pad hj ..)⟩

lemma act (hy : B.Gen y) (g : Change a A A') : B.Gen (R.act g y) := by
  have hx := ((B.op.pair_o A').act g.transpose).gen
  exact ⟨hy.toSafe.act g, (B.brisk_gen hx hy).congr (fun hj => B.q_act hj ..)⟩

lemma ten {y' : R.T r' A'} (hy : B.Gen y) (hy' : B.Gen y') :
    B.Gen (R.ten y y') :=
  ⟨hy.toSafe.ten hy'.toSafe, (hy.speed.brisk.ten hy.good.adm hy'.good.adm
    hy'.speed.brisk).congr (fun hj => B.q_origin_ten hj _)⟩

lemma sum {y' : R.T r A'} (m : Row.Match a.U A A') (hy : B.Gen y) (hy' : B.Gen y') :
    B.Gen (R.sum y y') := by
  have h := hy.speed.brisk.sum m hy.good.adm hy'.good.adm hy'.speed.brisk
  rw [Panel.sum_o] at h
  exact ⟨hy.toSafe.sum m hy'.toSafe, h⟩

end Gen

variable (B)

lemma gen_o (r A) : B.Gen (R.o r A) :=
  ⟨B.safe_o .., B.brisk_of_zero (fun hj => B.origin hj ..)⟩

lemma gen_stable : Paint.Stable B.paint.Gen where
  o := B.gen_o
  via e _ h := Gen.via h e
  act g _ h := Gen.act h g
  ten := Gen.ten
  sum m := Gen.sum m

/-! ## Criterion for first-order comparison -/

lemma brisk_of_charge (h : B.Admissible x y) (b : ℝ)
    (hb : ∃ k : ℝ, ∀ᶠ j in atTop, |B.charge j x y - b| ≤ k / j) :
    B.Brisk x y ∧ B.d x y = b := by
  obtain ⟨k, hk⟩ := hb
  have he : B.d x y = b :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto
      (h.trend.tendsto_charge.sub_const b).abs (tendsto_const_nhds.div_atTop tendsto_id) hk))
  refine ⟨⟨k + (|b|+1)^2, ?_⟩, he⟩
  filter_upwards [hk, eventually_ge_atTop k, eventually_ge_atTop (|b|+1)]
    with j hc hj hj'
  have p : 0 < j := by cash only [hj']
  have ha : |B.charge j x y| ≤ |b| + 1 := by cash only [hc, p, hj]
  rw [err, he, exposure, h.trend.Qr_eq p]
  have hu := exp_upper p (ha.trans hj')
  have hs : B.charge j x y ^ 2 ≤ (|b|+1)^2 := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
  cash only [p, hc, hs, mul_le_mul_of_nonneg_left hu p.le]

lemma derive_gen {A r} {y : R.T r A} {s t : ℝ} :
    B.Mild y →
    R.shift (R.o r A) s ≤ y → y ≤ R.shift (R.o r A) t →
    ∀ d : ℝ, (∃ k : ℝ, ∀ᶠ j in atTop, |B.charge j (L.o 1 A) y - d| ≤ k / j) →
    B.Gen y ∧ B.v y = d := by
  intro hm hs ht d hd
  have hy := B.safe_of_between hm hs ht
  obtain ⟨hb, he⟩ := B.brisk_of_charge (B.safe_good hy).adm d hd
  exact ⟨⟨hy, hb⟩, he⟩

/-! ## Alignment -/

lemma pair_aligned {A} {x : L.T 1 A} {y : R.T 1 A} :
    B.Pair x y → B.Aligned x y :=
  fun h => ⟨h.op.gen, h.gen, h.q_zero⟩

lemma aligned_o (w r A) :
    B.Aligned (L.o w A) (R.o r A) :=
  ⟨B.op.gen_o .., B.gen_o .., fun _ hj => B.origin hj ..⟩

lemma aligned_v {A w r} {x : L.T w A} {y : R.T r A} :
    B.Aligned x y → B.op.v x + B.v y = 0 :=
  fun h => (B.d_split h.left.toSafe h.right.toSafe).symm.trans
    (B.d_zero_of_q (fun hj => h.q_zero _ hj))

lemma aligned_via {A w r r'} (e : Rack.Iso r r') {x : L.T w A} {y : R.T r A} :
    B.Aligned x y → B.Aligned x (R.via e y) :=
  fun h => ⟨h.left, h.right.via e,
    fun _ hj => (B.right.via hj ..).trans (h.q_zero _ hj)⟩

lemma aligned_pad {A w} (r) {x : L.T w A} {y : R.T 1 A} :
    B.Aligned x y → B.Aligned x (R.pad r y) :=
  fun h => ⟨h.left, h.right.pad r,
    fun _ hj => (B.q_pad hj ..).trans (h.q_zero _ hj)⟩

lemma aligned_act {A A' w r} (g : Change a A A') {x : L.T w A} {y : R.T r A} :
    B.Aligned x y → B.Aligned (L.act g.symm.transpose x) (R.act g y) :=
  fun h => ⟨h.left.act _, h.right.act _,
    fun _ hj => (B.q_act_act hj ..).trans (h.q_zero _ hj)⟩

lemma aligned_shift {A w r} {x : L.T w A} {y : R.T r A} :
    B.Aligned x y → ∀ s, B.Aligned (L.shift x (-s)) (R.shift y s) := by
  intro h s
  have e := B.aligned_act (Change.token a A s) h
  rw [Change.transpose_symm, Change.transpose_token, Panel.act_token_symm] at e
  exact e

lemma aligned_ten {A w r A' w' r'}
    {x : L.T w A} {x' : L.T w' A'} {y : R.T r A} {y' : R.T r' A'} :
    B.Aligned x y → B.Aligned x' y' → B.Aligned (L.ten x x') (R.ten y y') :=
  fun h h' => ⟨h.left.ten h'.left, h.right.ten h'.right,
    fun _ hj => B.ten_q_zero hj (h.q_zero _ hj) (h'.q_zero _ hj)⟩

lemma aligned_sum {A A' w r} (m : Row.Match a.U A A')
    {x : L.T w A} {x' : L.T w A'} {y : R.T r A} {y' : R.T r A'} :
    B.Aligned x y → B.Aligned x' y' → B.Aligned (L.sum x x') (R.sum y y') :=
  fun h h' => ⟨h.left.sum m h'.left, h.right.sum m h'.right,
    fun _ hj => B.sum_q_zero hj m (h.q_zero _ hj) (h'.q_zero _ hj)⟩

omit [CharZero K] [a.Air] [B.Sound] in
lemma aligned_Qr {A w r} {x : L.T w A} {y : R.T r A} :
    B.Aligned x y → ∀ {j : ℝ}, 0 < j → B.Qr j x y = 1 := by
  intro h j hj
  rw [Qr, (B.Q_eq_one hj).mpr (h.q_zero _ hj), ENNReal.toReal_one]

/-! ## Remaining estimates -/

lemma trend {A w r} {x : L.T w A} {y : R.T r A} :
    B.op.Gen x → B.Gen y →
    B.Trend x y (B.op.v x + B.v y) := by
  intro hx hy
  rw [← B.d_split hx.toSafe hy.toSafe]
  exact (B.adm hx.toSafe hy.toSafe).trend

lemma speed {A w r} {x : L.T w A} {y : R.T r A} :
    B.op.Gen x → B.Gen y →
    ∃ k : ℝ, ∀ᶠ j in atTop, j * (B.exposure j x y - (B.op.v x + B.v y)) ≤ k := by
  intro hx hy
  rw [← B.d_split hx.toSafe hy.toSafe]
  exact B.brisk_gen hx hy

lemma Qr_ten {j : ℝ} {A w r A' w' r'} (hj : 0 < j)
    {x : L.T w A} {x' : L.T w' A'} {y : R.T r A} {y' : R.T r' A'} :
    B.op.Gen x → B.Gen y → B.op.Gen x' → B.Gen y' →
    B.Qr j (L.ten x x') (R.ten y y') = B.Qr j x y * B.Qr j x' y' :=
  fun hx hy hx' hy' =>
    (B.aff hx.toSafe hy.toSafe).Qr_ten (B.aff hx'.toSafe hy'.toSafe) hj

lemma fold {A w r} {x : L.T w A} {y z : R.T r A} :
    B.Aligned x y → B.Gen z →
    ∀ {j : ℝ}, 0 < j → ∀ t : ℝ,
    B.v (y ⊔ R.shift z (-t)) - B.v y ≤ j * Real.exp (-t / j) * B.Qr j x z := by
  intro h hz j hj t
  have sx := h.left.toSafe
  have sy := h.right.toSafe
  have sz := hz.toSafe.shift (-t)
  have hu := ((B.adm sx (sy.sup sz)).le_D hj).trans
    (B.exposure_fold hj (B.aff sx sy) (B.aff sx sz))
  rw [B.d_split sx (sy.sup sz), exposure_zero (h.q_zero _ hj), B.Qr_shift hj] at hu
  cash only [hu, B.aligned_v h]

/-! ## Assembly -/

lemma paint_valid : B.paint.Valid where
  stbGen := B.gen_stable
  stbGood := B.good_stable
  good_of_gen := Gen.good
  good_fst m _ h := (Good.projections h m).1
  tail hx hy := B.tail_integrable hx.toSafe hy.toSafe
  v_o := B.v_o
  v_mono := v_mono
  v_shift := Good.v_shift
  v_act g _ h := Good.v_act h g
  v_via e _ _ := v_via e
  v_ten := Good.v_ten
  v_sum m := Good.v_sum m
  face m := value_face m

lemma all_effects : B.Effects where
  valid := B.paint_valid
  good_trend := Good.trend
  safe_good := B.safe_good
  safe_of_between := B.safe_of_between
  derive_gen := B.derive_gen
  pair_aligned := B.pair_aligned
  aligned_o := B.aligned_o
  aligned_v := B.aligned_v
  aligned_shift := B.aligned_shift
  aligned_via := B.aligned_via
  aligned_pad := B.aligned_pad
  aligned_act := B.aligned_act
  aligned_ten := B.aligned_ten
  aligned_sum := B.aligned_sum
  aligned_Qr := B.aligned_Qr
  trend := B.trend
  speed := B.speed
  fold := B.fold
  tail_exp hy hz := B.tail_exp hy.toSafe hz.toSafe
  rectangle hx hx' hy hy' := B.rectangle_safe hx.toSafe hx'.toSafe hy.toSafe hy'.toSafe
  q_pad := B.q_pad
  Qr_pad := B.Qr_pad
  Qr_shift := B.Qr_shift
  Qr_via := B.Qr_via
  Qr_ten := B.Qr_ten
  cost_bot := B.cost_bot
  cost_mono := B.cost_mono
  cost_shift := B.cost_shift
  cost_via := B.cost_via
  cost_pad := B.cost_pad
  cost_ten := B.cost_ten
  cost_spectator := B.cost_spectator
  cost_sum := B.cost_sum
  cost_grade := B.cost_grade
  cost_dim := B.cost_dim
  cost_fold := B.cost_fold
  cost_post_le := B.cost_post_le
  cost_post := B.cost_post
  cost_act := B.cost_act
  cost_perm := B.cost_perm
  cost_inl := B.cost_inl
  cost_inr := B.cost_inr
  cost_ne_top := B.cost_ne_top
  cost_limit := B.cost_limit

end OAI.NumberTheory.BSD.C02.Bilateral

namespace OAI.NumberTheory.BSD.C02

public theorem pairAPI : PairAPI where
  effects B _ := B.all_effects

end OAI.NumberTheory.BSD.C02
