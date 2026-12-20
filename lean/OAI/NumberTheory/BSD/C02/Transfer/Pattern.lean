module

public import OAI.NumberTheory.BSD.C02.Extremal.API
public import OAI.NumberTheory.BSD.C02.Transfer.Assembly
public import OAI.NumberTheory.BSD.C02.Assign.Core
import OAI.NumberTheory.BSD.C02.Transfer.Seat
import OAI.NumberTheory.HeckeWeil.AR.Busemann
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.BSD.C02.Mark.Motion
import OAI.NumberTheory.BSD.C02.Compare.PathOps
import OAI.NumberTheory.BSD.C02.PriceSpace.Algebra
import OAI.NumberTheory.BSD.C02.Backup.Web

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Transfer

open HeckeWeil.AR Filter MeasureTheory

variable {I : Type 1} {K : Type} [Field K] [CharZero K]
variable {cv : Canvas I K} [cv.toAtmos.Air] {D : Catalog Arena2} {A : Row I}
variable (d : Desk) (g : ℝ → ℝ → ℝ) (c : Coda cv D) (R : Rack D)
variable (r : Tits (c.W R A)) (y : Mist cv.U K R.slot A)

/-- At a fixed positive time L the left generator x is aligned through both
layouts (empty, where its partner has the expected size; and full, where
its partner represents the ray point). Its ordinary charge against the
origin is specified. The target charge is specified in the low prices. -/
structure Plays (L : ℝ) (x : c.kit.L.P.T 1 A) : Prop where
  match_full : ∃ m, c.B.Aligned x m ∧ c.rep m = r L
  match_one : ∃ m : c.kit.R.P.T 1 A, c.B.Aligned x m ∧ size (c.rep m) = size (r L)
  ordinary {J} : 0 < J → c.B.q (J * L) x (c.kit.R.P.o 1 A) = ↑(L * d.f J)
  low {J} : 0 < J → c.kit.low (J * L) x (c.emit R y) = ↑(d.q g J L)

/-- Input data for the space with both prices, fixing desk and adjustment g. -/
structure Playback : Prop where
  nonneg : 0 ≤ d.B
  large₁ : 16 * d.B^2 ≤ d.K
  large₂ : 512 * Fintype.card R.Pos * d.B^2 ≤ d.K
  plays {L} : 0 < L → ∃ x, Plays d g c R r y L x
  mgf_origin {J L} : 0 < J → 0 < L →
    (∫ z, Real.exp (z/(L*J)) ∂displ (r L) 0) = Real.exp ((L*d.f J)/(L*J))
  speed : size (r 1) = d.v
  len_ray : len (r 1) = -d.m
  len_y : len (c.point R y) = d.a
  compare : y.Compare cv.toAtmos d.B
  convex {J} : 0 < J → ConvexOn ℝ (Set.Ioi 0) (g J)

variable {d g c R r y}

namespace Playback

variable {J L : ℝ} {x : c.kit.L.P.T 1 A} (h : Playback d g c R r y)
include h

lemma bound : size (c.point R y) ≤ d.B := by
  obtain ⟨hl, hu⟩ := c.point_bounds R h.compare
  have e := dist_sq_le_of_le (s := d.B+d.B) hl (by rwa [shift_shift, neg_add_cancel_left])
  rw [dist_sq_shift, dist_comm, len_shift, len_zero, WAlgebra.rate_one] at e
  unfold size
  cash only [e, h.nonneg]

lemma order : 0 ≤ shift (c.point R y) d.B :=
  le_shift_iff.mpr (c.point_bounds R h.compare).1

lemma g_le (hJ : 0 < J) (hL : 0 < L) : g J L ≤ d.B := by
  obtain ⟨x, hx⟩ := h.plays hL
  have hz : c.emit R y ≤ c.kit.R.P.shift (c.kit.R.P.o R A) d.B := by
    rw [← c.kit.R.emit_origin]
    exact c.kit.R.emit_center_le R h.compare.1
      (.of_forall fun _ => Format.supp_atom ..) h.compare.2.1
  have e := c.kit.low_mono (mul_pos hJ hL) x hz
  rw [c.kit.low_shift (mul_pos hJ hL), c.kit.low_origin (mul_pos hJ hL),
    hx.low hJ, hx.ordinary hJ, ← EReal.coe_add, EReal.coe_le_coe_iff, Desk.q] at e
  exact le_of_add_le_add_left e

lemma gen : c.Gen R y := c.gen_compare R h.compare

lemma value : c.B.v (c.emit R y) = d.a := (c.len_point h.gen).symm.trans h.len_y

lemma coarse (hJ : 0 < J) :
    d.q g J 1 ≤ d.f (J/2) + d.a + d.K/J := by
  obtain ⟨x, hx⟩ := h.plays zero_lt_one
  have ho : c.B.q (J/2) x (c.kit.R.P.o 1 A) = ↑(d.f (J/2)) := by
    simpa only [mul_one, one_mul] using hx.ordinary (half_pos hJ)
  have hg : c.kit.low J x (c.emit R y) = ↑(d.q g J 1) := by
    simpa only [mul_one] using hx.low hJ
  have hb := (c.kit.low_compare (half_pos hJ) R h.nonneg h.compare).2
  have ee := (c.kit.low_split hJ x (c.emit R y)
    (by rw [ho]; exact (EReal.coe_lt_top _).ne) (hb.trans_lt (EReal.coe_lt_top _)).ne).trans
    (add_le_add le_rfl hb)
  rw [hg, ho, h.value, ← EReal.coe_add, EReal.coe_le_coe_iff] at ee
  cash only [ee, h.large₁, hJ]

variable [PairAPI]

lemma value_left (hL : 0 < L) (hx : Plays d g c R r y L x) :
    c.B.op.v x = L*d.m := by
  obtain ⟨m, hm, hem⟩ := hx.match_full
  have e : c.B.v m = len (c.rep m) := (c.recov.len_rep hm.right).symm
  rw [hem, r.len_apply hL.le, h.len_ray] at e
  cash only [e, c.B.effects.aligned_v hm]

lemma trend (hL : 0 < L) (hx : Plays d g c R r y L x) :
    c.B.Trend x (c.emit R y) (L*d.m + d.a) := by
  obtain ⟨m, hm, _⟩ := hx.match_full
  rw [← h.value_left hL hx, ← h.value]
  exact c.B.effects.trend hm.left h.gen

lemma low_le (hL : 0 < L) (hx : Plays d g c R r y L x) (hJ : 0 < J) :
    d.q g J L ≤ c.B.charge (J*L) x (c.emit R y) := by
  rw [← EReal.coe_le_coe_iff, ← hx.low hJ,
    (h.trend hL hx).coe_charge (mul_pos hJ hL)]
  exact c.kit.low_le (mul_pos hJ hL) ..

lemma high_le (hL : 0 < L) (hx : Plays d g c R r y L x) (hJ : 0 < J) :
    c.B.charge (J*L) x (c.emit R y) ≤ d.q g J L + d.K/(J*L) := by
  refine le_trans ?_ (add_le_add le_rfl
    (div_le_div_of_nonneg_right h.large₂ (mul_pos hJ hL).le))
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, ← hx.low hJ,
    (h.trend hL hx).coe_charge (mul_pos hJ hL)]
  exact c.kit.q_gap_compare (mul_pos hJ hL) R h.nonneg h.compare x

omit h [PairAPI] in
lemma ordinary (hx : Plays d g c R r y L x) (hJ : 0 < J) :
    c.B.charge (J*L) x (c.kit.R.P.o 1 A) = L*d.f J := by
  rw [Bilateral.charge, hx.ordinary hJ, EReal.toReal_coe]

omit h [PairAPI] in
lemma joint_jet {r' : Rack D} {z : c.kit.R.P.T r' A} {H}
    (hgen : c.B.Trend x z (c.B.op.v x + c.B.v z)) (hp : 0 < H) :
    jet H (c.B.charge H x z) (c.B.op.v x + c.B.v z) = c.B.jet H x z := by
  rw [jet, Bilateral.jet, Bilateral.exposure, hgen.Qr_eq hp]
  field_simp

omit h [PairAPI] in
lemma jet_mono {H z q q' : ℝ} (hp : 0 < H) (hq : q ≤ q') : jet H q z ≤ jet H q' z := by
  unfold jet
  gcongr

variable [MomentAPI]

lemma seat : Seat d g r (c.point R y) where
  rate_eq := WAlgebra.rate_one ..
  len_ray := h.len_ray
  speed := h.speed
  len_y := h.len_y
  bound := h.bound
  order := h.order
  g_le := h.g_le
  convex := h.convex
  coarse := h.coarse
  mgf_origin := h.mgf_origin
  mgf {J L} hJ hL := by
    obtain ⟨x, hx⟩ := h.plays hL
    obtain ⟨m, hm, em⟩ := hx.match_full
    have hp := mul_pos hJ hL
    rw [mul_comm L, c.point_def, ← em]
    obtain ⟨i, e⟩ := (c.B.moment c.recov).mgf hm h.gen hp
    rw [(h.trend hL hx).Qr_eq hp] at e
    exact ⟨i, e.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (h.high_le hL hx hJ) hp.le))⟩
  second_origin := by
    -- Origin paired: `jet_lim` for two aligned pairs.
    refine ⟨1, fun L hL => ?_⟩
    obtain ⟨x, hx⟩ := h.plays hL
    obtain ⟨m, hm, em⟩ := hx.match_one
    have ho := c.B.effects.aligned_o 1 1 A
    have hv : c.B.v (c.kit.R.P.o 1 A) = 0 := by
      refine (c.recov.len_rep ho.right).symm.trans ?_
      rw [c.recov.rep_o, len_zero]
    have t := (c.B.moment c.recov).jet_lim hm ho
    rw [c.recov.rep_o] at t
    filter_upwards [(t.comp (tendsto_id.atTop_mul_const' hL)).eventually
        (Metric.ball_mem_nhds _ zero_lt_one), eventually_gt_atTop 0] with J hlim hJ
    rw [mul_comm L, ← ordinary hx hJ, ← h.value_left hL hx,
      ← add_zero (c.B.op.v x), ← hv, joint_jet (c.B.effects.trend hm.left ho.right) (mul_pos hJ hL),
      dist_origin, ← em, ← dist_origin, ← Real.dist_eq]
    exact (Metric.mem_ball.mp hlim).le
  second := by
    -- Full layout: `jet_bound` for one aligned pair. Price of the left
    -- origin against the target contributes C at jet order; crucially
    -- C may depend on target but does *not* depend on L.
    have ho := c.B.effects.aligned_o 1 R A
    obtain ⟨C, hC⟩ := c.B.effects.speed ho.left h.gen
    refine ⟨1 + C, fun L hL => ?_⟩
    obtain ⟨x, hx⟩ := h.plays hL
    obtain ⟨m, hm, em⟩ := hx.match_full
    have e := (c.B.moment c.recov).jet_bound hm h.gen 1 zero_lt_one
    filter_upwards [(tendsto_id.atTop_mul_const' hL).eventually (hC.and e),
      eventually_gt_atTop 0] with J ⟨hC, hb⟩ hJ
    have hp := mul_pos hJ hL
    rw [mul_comm L, ← h.value_left hL hx, ← h.value, ← em, c.point_def, ← add_assoc]
    refine (jet_mono hp (h.low_le hL hx hJ)).trans ?_
    rw [joint_jet (c.B.effects.trend hm.left h.gen) hp]
    exact (sub_le_iff_le_add.mp hb).trans (add_le_add le_rfl hC)

end Playback
end OAI.NumberTheory.BSD.C02.Transfer

end

/-!
## Convexity along script dilations

Fix the right tensor. Move the left tensor by dilation and translation to
the new wall (thus all its sites are scaled by the dilation factor). Its
scores are also scaled. Contract the tensors along their row. Since the
entries do not depend on the dilation parameter, joint convexity applies,
including after arbitrary tests closing up extra legs; so we have convexity
for the marked prices.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Transfer

open Filter
open HeckeWeil.T (Price)

variable {I : Type*} {K : Type} [Field K]

def pos (J L : ℝ) (s : Arena2) := L • s + wall (J * L)

@[implicit_reducible] def slide (F : Format Arena2) (J L : ℝ) : Format Arena2 :=
  (F.rescore (L • F.score) (F.valid.smul L)).map (pos J L)

/-- Time-L row contraction. -/
@[implicit_reducible] def swept {D : Catalog Arena2} {A : Row I} (R : Rack D)
    (x : Stream K 1 A) (y : Stream K R.slot A) (J L : ℝ) :=
  Stream.pairTile R (J * L) (fun i => (x i).dilate L) y

variable [Price.ScoreRules]

lemma probe (cv : Canvas I K) {D : Catalog Arena2} {A : Row I} (R : Rack D)
    (x : Stream K 1 A) (y : Stream K R.slot A) (J : ℝ)
    (i : I) (G : Format Arena2) (m : G → (R → K) →ₗ[K] K) :
    ∃ t : ((x i).fmt × (y i).fmt × G) → K, ∀ L, cv.probe i G m (swept R x y J L) =
      (slide (x i).fmt J L * ((y i).fmt * G)).cost (cv.price i) t := by
  refine ⟨fun z => m z.2.2 (Spray.contract 0 (x i) (y i) (z.1, z.2.1)), fun L => ?_⟩
  have := (cv.tariff i).full_of_nonarch (cv.toAtmos.na i)
  change ((swept R x y J L).fmt i * G).cost (cv.price i)
    (fun z => m z.2 ((swept R x y J L).data i z.1)) = _
  apply Format.Match.cost_eq
  refine Format.Match.of_equiv (Equiv.prodAssoc ..) ?_ ?_ (fun _ => rfl)
  · intro s a b
    rw [Format.rel_mul, Format.rel_mul]
    rw [Format.rel_mul, ← and_assoc]
    refine and_congr (and_congr ?_ Iff.rfl) Iff.rfl
    constructor
    · intro h t ht u hu
      subst t
      exact h u ht
    · intro h u hu
      exact h _ hu _ rfl
  · exact fun _ => (add_assoc ..).symm

omit [Price.ScoreRules] in
lemma pos_mix (a b J L N : ℝ) :
    pos J (a*L+b*N) = a • pos J L + b • pos J N := by
  ext1 s
  simp only [pos, Pi.add_apply, Pi.smul_apply]
  rw [show J*(a*L+b*N) = a • (J*L) + b • (J*N) by simp only [smul_eq_mul]; ring,
    map_add, map_smul, map_smul, smul_add, smul_add, add_smul, mul_smul, mul_smul]
  exact add_add_add_comm ..

variable {cv : Canvas I K}

lemma slide_convex (cv : Canvas I K) :
  ∀ (i : I) (J L N : ℝ) (F G : Format Arena2)
    (t : F × G → K) {a b : ℝ}, 0 ≤ a → 0 ≤ b → a+b = 1 →
    (slide F J (a*L+b*N) * G).cost (cv.price i) t ≤ Cost.mixB a b
      ((slide F J L * G).cost (cv.price i) t)
      ((slide F J N * G).cost (cv.price i) t) := by
  intro i J L N F G t a b ha hb hab
  have hw : (a*L+b*N) • F.score = a • L • F.score + b • N • F.score := by
    rw [add_smul, mul_smul, mul_smul]
  unfold slide
  rw [pos_mix]
  refine Eq.trans_le ?_ (Format.cost_joint_mul (cv.price i) (cv.toAtmos.na i) F
    (F.valid.smul L) (F.valid.smul N) (pos J L) (pos J N) ha hb hab G t)
  have e := congrArg (fun w : F → ℝ => (cv.price i).score
    ((F.map (a • pos J L + b • pos J N) * G).view)
    (fun z => w z.1 + G.score z.2) t) hw
  exact e

variable {D : Catalog Arena2} {A : Row I} {p : Ink cv D}

lemma swept_mix (hp : p.Sound)
    (R : Rack D) (x : Stream K 1 A) (y : Stream K R.slot A) (J L N : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    p.val (swept R x y J (a*L+b*N)) ≤
      Cost.mixB a b (p.val (swept R x y J L)) (p.val (swept R x y J N)) := by
  rw [← add_zero (Cost.mixB ..), ← WithBot.coe_zero, ← map_zero (Cost.mk cv.U)]
  apply hp.test ha hb hab
  filter_upwards with i G m
  obtain ⟨t, h⟩ := probe cv R x y J i G m
  rw [Pi.zero_apply, WithBot.coe_zero, add_zero, h, h, h]
  exact slide_convex cv i J L N (x i).fmt ((y i).fmt * G) t ha hb hab

lemma swept_convex (hp : p.Sound)
    (R : Rack D) (x : Stream K 1 A) (y : Stream K R.slot A) (J : ℝ)
    (s t : Cost cv.U) (g : ℝ → ℝ)
    (h : ∀ L, 0 < L →
      p.val (Stream.pairTile R (J * L) (fun i => (x i).dilate L) y) =
      ↑(L • s + t + Cost.real cv.U (g L))) :
    ConvexOn ℝ (Set.Ioi 0) g := by
  change ∀ L, 0 < L → p.val (swept R x y J L) = _ at h
  refine ⟨convex_Ioi _, fun L hL N hN a b ha hb hab => ?_⟩
  have e := swept_mix hp R x y J L N ha hb hab
  have hpos : 0 < a*L+b*N := convex_Ioi (0 : ℝ) hL hN ha hb hab
  rw [h _ hpos, h _ hL, h _ hN, Cost.mixB_coe, WithBot.coe_le_coe] at e
  rw [← Cost.real_le_real (U := cv.U), map_add, map_smul, map_smul]
  apply le_of_add_le_add_left
  refine e.trans_eq ?_
  rw [smul_add, smul_add b, add_add_add_comm]
  congr 1
  rw [smul_add, smul_add b, add_add_add_comm, ← add_smul a b t,
    hab, one_smul, add_smul, mul_smul, mul_smul]

omit [Price.ScoreRules] in
lemma row_lin (u : Ultrafilter I) (A : Row I) (J L : ℝ) :
    Row.subtract u (J*L) A = L • Row.subtract u J A := by
  rw [Row.subtract, Row.subtract, ← map_smul]
  congr 1
  funext i
  rw [Pi.smul_apply, smul_eq_mul, mul_comm J L, mul_assoc]

lemma convex_of_adjusted (hp : p.Sound)
    (R : Rack D) (x : Stream K 1 A) (y : Stream K R.slot A) (J f : ℝ) (g : ℝ → ℝ)
    (h : ∀ L, 0 < L →
      p.val (Stream.pairTile R (J * L) (fun i => (x i).dilate L) y) =
      ↑(Row.subtract cv.U (J * L) A + Cost.real cv.U (L*f) +
        p.fee R + Cost.real cv.U (g L))) :
    ConvexOn ℝ (Set.Ioi 0) g := by
  apply swept_convex hp R x y J (Row.subtract cv.U J A + Cost.real cv.U f) (p.fee R)
  intro L hL
  rw [h _ hL, smul_add, row_lin, ← map_smul, smul_eq_mul]

omit [Price.ScoreRules] in
lemma prize_adjusted
    (p : Ink cv D) (R : Rack D) (x : Stream K 1 A) (y : Stream K R.slot A)
    (H z e : ℝ)
    (h : p.val (Stream.pairTile R H x y) =
      ↑(Row.subtract cv.U H A + Cost.real cv.U z +
        p.fee R + Cost.real cv.U e)) :
    Cost.stB (p.prize R H x y) = (z + e : ℝ) := by
  rw [Cost.stB_eq_iff, Ink.prize, h, ← WithBot.coe_add, map_add]
  congr 1
  abel

omit [Price.ScoreRules] in
lemma debit_adjusted {I : Type*} (u : Ultrafilter I) (val : I → WithBot ℝ)
    (cost : I → ℝ) (z : ℝ)
    (h : Cost.stB (Cost.mkB u (fun i => val i + ↑(-cost i))) = z) :
    Cost.mk u (fun i => (val i).unbotD 0) = Cost.mk u cost + Cost.real u z := by
  rw [Cost.stB_eq_iff, Cost.mkB_add, Cost.mkB_coe] at h
  have hne : Cost.mkB u val ≠ ⊥ := by
    intro he
    rw [he, WithBot.bot_add] at h
    exact WithBot.coe_ne_bot h.symm
  obtain ⟨v, hv⟩ := Cost.mkB_exists_coe hne
  change Cost.mkB u val + ↑(Cost.mk u (-cost)) = _ at h
  rw [Cost.mkB_congr hv, Cost.mkB_coe, map_neg, ← WithBot.coe_add,
    WithBot.coe_eq_coe, ← sub_eq_add_neg, sub_eq_iff_eq_add'] at h
  rw [← h]
  apply Cost.mk_congr
  filter_upwards [hv] with i hi
  rw [hi]
  rfl

end OAI.NumberTheory.BSD.C02.Transfer

end

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Transfer

open HeckeWeil.AR Filter Topology MeasureTheory RankCircuits

variable {D : Catalog Arena2}

section pad

variable {I : Type 1} {K : Type} [Field K] [CharZero K]
variable (r : Rack D) {A : Row I}

lemma pad_displ (W : RowWeb I D) (x : W 1 A) : displ (W.pad r x) 0 = displ x 0 := by
  rw [← W.pad_zero]
  unfold displ
  have e (y : W 1 A) : call (W.pad r x) (W.pad r y) = call x y := by
    funext s
    rw [call, gap, ← W.pad_shift, ← W.pad_inf, W.len_pad, W.len_pad]
    rfl
  rw [e]

variable {cv : Canvas I K} [cv.toAtmos.Air] (c : Coda cv D)

lemma pad_rep {x : c.kit.R.P.T 1 A} (hx : c.B.Gen x) :
    c.rep (c.kit.R.P.pad r x) = c.W.toRowWeb.pad r (c.rep x) := by
  have ho := c.stable.o r 1
  have ht := c.stable.ten hx ho
  let e := Rack.Iso.leftUnit r
  change _ = c.W.via e (c.W.perm A.prodUnit (c.W.ten (c.rep x) (0 : c.W r 1)))
  rw [WOps.via_perm]
  unfold Coda.rep
  rw [← c.recov.rep_o, ← c.recov.rep_ten hx ho, ← c.recov.rep_via e ht]
  exact c.recov.rep_act (.perm _ A.prodUnit) (c.stable.via e ht)

end pad

variable {B : Bench} {R : Run B} {P : Album B} {r : Rack D}

def desk (μ : Measure ℝ) (a b : ℝ) (r : Rack D) : Desk where
  m := ∫ z, z ∂μ
  f := voice μ
  v := Real.sqrt (∫ z, z^2 ∂μ)
  a := a
  B := b
  K := max (16 * b^2) (512 * Fintype.card r.Pos * b^2)

section one

variable {I : Type 1} {v : B.V} {l : Gear} {μ : Measure ℝ}
variable (T : Trial R v l I) (c : Coda T.cv D)
variable (p : Pattern P r) (h : p.duo.Performs R μ)

def ticks (h : p.duo.Performs R μ) : Tits (c.W r (p.row ∘ T.time)) where
  path L := c.W.toRowWeb.pad r (T.path c p.duo L)
  isRay := by
    intro _ _ h₁ h₂
    rw [RowWeb.dist_pad, RowWeb.dist_pad]
    exact h.ray T c h₁ h₂
  nonpos := by intro s hs; rw [T.path_nonpos _ _ hs, RowWeb.pad_zero]

include c h

/-- Recover voucher subtraction: ordinary charge against origin is
exactly known by the Duo realization. -/
lemma cost {J L} (hJ : 0 < J) (hL : 0 < L) :
    (p.voucher T J L).cost =
      Row.subtract T.cv.U (J*L) (p.row ∘ T.time) +
      Cost.real T.cv.U (L * voice μ J) := by
  have eq := c.kit.q_ordinary (mul_pos hJ hL) (h.lm T hL) (.origin ..)
  erw [c.kit.R.emit_origin 1, h.q T c hL hJ] at eq
  exact debit_adjusted T.cv.U
    (fun i =>
      let x := (T.left p.duo L) i
      let y := Spray.origin (B.K v) 1 ((p.row ∘ T.time) i)
      T.cv.score i (Spray.field (J*L) x y) (Spit.contract (J*L) x y))
    _ _ eq.symm

lemma playback [HeckeWeil.T.Price.ScoreRules] [PairAPI]
    (g : ℝ → ℝ → ℝ)
    (outer : ∀ {J L}, 0 < J → 0 < L →
      c.lo.val (p.voucher T J L).tile =
        ↑((p.voucher T J L).cost + c.lo.fee r + Cost.real T.cv.U (g J L)))
    (a b : ℝ) (ha : len (c.point r (T.reed p.reed)) = a)
    (hb : 0 ≤ b) (he : ∀ t i, |(p.reed t).score i| ≤ b) :
    Playback (desk μ a b r) g c r (ticks T c p h) (T.reedMist p.reed) := by
  have hval {J L} (hJ : 0 < J) (hL : 0 < L) :
      c.lo.val (Stream.pairTile r (J*L) (T.left p.duo L) (T.reed p.reed)) =
        ↑(Row.subtract T.cv.U (J*L) (p.row ∘ T.time) +
          Cost.real T.cv.U (L * voice μ J) + c.lo.fee r + Cost.real T.cv.U (g J L)) := by
    rw [← cost T c p h hJ hL]
    exact outer hJ hL
  have tick L : ticks T c p h L = c.W.toRowWeb.pad r (T.path c p.duo L) := rfl
  refine ⟨hb, le_max_left .., le_max_right .., ?_, ?_, ?_, ?_, ha, T.reedMist_compare _ he, ?_⟩
  · intro L hL
    have hm := h.align T c hL
    refine ⟨_, ⟨_, c.B.effects.aligned_pad r hm, ?_⟩, ⟨_, hm, ?_⟩, fun hJ => h.q T c hL hJ, ?_⟩
    · rw [pad_rep r c hm.right, tick, h.path_eq T c hL]
    · rw [tick, RowWeb.size_pad, h.path_eq T c hL]
    · intro J hJ
      rw [c.kit.low_emit (mul_pos hJ hL)]
      exact prize_adjusted c.lo r _ _ _ _ _ (hval hJ hL)
  · intro J L hJ hL
    rw [tick, pad_displ]
    exact h.mgf T c hL hJ
  · rw [tick, RowWeb.size_pad, h.size, max_eq_left zero_le_one, one_mul]
    rfl
  · rw [tick, RowWeb.len_pad, h.len, max_eq_left zero_le_one, one_mul]
    rfl
  · intro J hJ
    exact convex_of_adjusted c.cal.sound r
      (fun i => p.duo.left v l (T.time i)) (T.reed p.reed) J (voice μ J) (g J)
      fun _ hL => hval hJ hL

end one

variable {reg : Registry D} {k : Casting R reg} {s : Stack R D}

public theorem pattern_compare [HeckeWeil.T.Price.ScoreRules] [PairAPI] [MomentAPI]
    (comp : P.Comp R) (valid : P.Valid R)
    (hs : k.Crowned s) (step : k.Stepped P)
    (p : Pattern P r)
    (common : ∀ ω ω', len ((s ω).point r ((leafTrial ω).reed p.reed)) =
      len ((s ω').point r ((leafTrial ω').reed p.reed))) :
    (tree R).Compare (fun ω =>
      -rayPair (fun t => (s ω).W.toRowWeb.pad r ((leafTrial ω).path (s ω) p.duo t))
        ((s ω).point r ((leafTrial ω).reed p.reed))) p.fee := by
  obtain ⟨_, _, _, e⟩ := step p
  obtain ⟨μ, h⟩ := valid p.plays
  obtain ⟨v⟩ := (inferInstance : Nonempty B.V)
  obtain ⟨w⟩ := ((tree R).mean 0 v).nonempty
  let ω₀ : Leaf R := ⟨0, v, w⟩
  let a := len ((s ω₀).point r ((leafTrial ω₀).reed p.reed))
  obtain ⟨b, hb⟩ := p.neat.scores
  apply e.compare (desk μ a (max b 0) r)
  intro ω
  exact (Playback.seat (playback _ (s ω) p h _ (Casting.outer_price hs comp p ω)
    _ _ (common ω ω₀) (le_max_right ..) (fun t i => le_max_of_le_left (hb t i)))).reads

end OAI.NumberTheory.BSD.C02.Transfer
