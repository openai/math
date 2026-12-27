module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Stock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Gen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Tits

/-!
# Mixed fee comparison

The Busemann quantities on a mixture are themselves mixtures,
by evaluating at finite time with the CAT estimate.
Consequently a sitewise comparison transmits to the mixed rays,
including comparison to every shaded mixture. After amplifying the
tester this means the fully asymptotic pairings agree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync


open H2 Approx Row CAT
open _root_.Filter Filter Topology CategoryTheory MonoidalCategory
open BSD.P2.Count (Scale)
open scoped NumberField
set_option maxHeartbeats 40000

variable {F : Type} [Field F] [NumberField F] [BSD.Places F]

section Fee

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0 X] [CompleteSpace X]
  {x : ℝ → X} {p : ℝ} (h : Ray x p) (hz : x 0 = 0)
include h hz

def pre {X : Type*} [MetricSpace X] [Zero X] (x : ℝ → X) (y : X) (t : ℝ) :=
  (2*t)⁻¹ * (dist (x t) 0 ^ 2 - dist (x t) y ^ 2)

lemma pre_eq {t} (ht : 0 ≤ t) (y) : pre x y t = -h.dir.q 0 y t := by
  rw [pre, Direction.q,h.dir_speed,← hz,h.dir_flow ht,
      dist_comm _ (x 0), h.dist_zero ht, dist_comm y]
  ring

lemma pre_lim (y) : Tendsto (pre x y) atTop (𝓝 (-h.dir.bus 0 y)) :=
  (h.dir.q_lim 0 y).neg.congr' ((eventually_ge_atTop _).mono fun _ ht => (pre_eq h hz ht _).symm)

lemma fee_eq (y) : fee x y = -h.dir.bus 0 y := by
  refine ((pre_lim h hz y).congr' ?_).limUnder_eq
  exact .of_forall fun t => (div_eq_inv_mul ..).symm


lemma fee_abs (y) : |fee x y| ≤ p * dist y 0 := by
  rw [fee_eq h hz,abs_neg,dist_comm]
  simpa using h.dir.bus_abs 0 y

lemma pre_le {t} (ht : 0 < t) (y) : pre x y t ≤ fee x y := by
  rw [pre_eq h hz ht.le,fee_eq h hz]
  exact neg_le_neg (h.dir.bus_le_q _ _ ht)

lemma le_pre {t} (ht : 0 < t) (y) :
    fee x y ≤ pre x y t + (2*t)⁻¹ * dist y 0 ^ 2 := by
  rw [pre_eq h hz ht.le,fee_eq h hz,← div_eq_inv_mul]
  linarith only [h.dir.q_le 0 y ht]

end Fee

namespace Stock
variable {D : Stock F} {A : G F} {x y : D.Path A} {p : ℝ}

lemma of_gen (h : Gen x p) : D.Stem x where
  one := h.bounded
  rays := h.straight.mono fun _ ⟨_,h⟩ v r => ⟨(h v r).1,(h v r).2.1⟩
  tight _ ht _ he := h.tight ht he

def invoice (D : Stock F) (m : D.pot.Ink) (x y : D.Path A) (t : ℝ) :=
  fee (D.route m x) (D.route m y t)

def bill (D : Stock F) (x y : D.Path A) (t : ℝ) (n : ℕ) (w : D.Ω) :=
  fee (x w.1 ⟨n,w.2⟩) (y w.1 ⟨n,w.2⟩ t)

namespace Stem

variable (h : D.Stem x) (k : D.Stem y) (m : D.pot.Ink) {t : ℝ} (ht : 0 ≤ t)

def dir := (h.ray m).dir

lemma dir_flow (ht : 0 ≤ t) : (h.dir m).flow 0 t = D.route m x t := by
  rw [← h.zero m,dir,Ray.dir_flow _ ht]

lemma invoice_dir (t) : D.invoice m x y t = -(h.dir m).bus 0 (D.route m y t) :=
  fee_eq (h.ray m) (h.zero m) _

include h k ht

lemma bill_lim :
    Tendsto (fun i : D.I => m i (D.bill x y t i.1)) D.u (𝓝 (D.invoice m x y t)) := by
  let cost (s) (i : D.I) (w : D.Ω) :=
    pre (x w.1 ⟨i.1,w.2⟩) (y w.1 ⟨i.1,w.2⟩ t) s
  let cost' (s) := pre (D.route m x) (D.route m y t) s
  have fixed {s} (hs : 0 < s) : Tendsto (fun i => m i (cost s i)) D.u (𝓝 (cost' s)) := by
    have a := (h.has m hs.le).sung
    refine (((a.dist_lim has_zero.sung).sub (a.dist_lim (k.has m ht).sung)).const_mul _).congr' ?_
    exact .of_forall fun i => by dsimp only; rw [← Ash.sub, ← Ash.cmul]; rfl
  have lim : Tendsto cost' atTop (𝓝 (D.invoice m x y t)) := by
    rw [h.invoice_dir]
    exact pre_lim (h.ray m) (h.zero m) _
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨s,hs,g⟩ := ((eventually_gt_atTop (0 : ℝ)).and (lim.eventually (lt_mem_nhds hb))).exists
    filter_upwards [D.fst_lim.eventually h.rays,
      (fixed hs).eventually (lt_mem_nhds g)] with i hi l
    exact lt_of_lt_of_le l (Ash.mono _ fun w => pre_le (hi ..).2 (hi ..).1 hs _)
  · intro b hb
    have lim2 := lim.add ((tendsto_inv_atTop_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))).mul_const
        (dist (D.route m y t) 0 ^ 2))
    rw [zero_mul,add_zero] at lim2
    obtain ⟨s,hs,g⟩ := ((eventually_gt_atTop (0 : ℝ)).and (lim2.eventually (gt_mem_nhds hb))).exists
    have fixed2 := (fixed hs).add (((k.has m ht).sung.dist_lim has_zero.sung).const_mul (2*s)⁻¹)
    filter_upwards [D.fst_lim.eventually h.rays,
      fixed2.eventually (gt_mem_nhds g)] with i hi l
    refine lt_of_le_of_lt ?_ l
    rw [← Ash.cmul,← Ash.add]
    exact Ash.mono _ fun w => le_pre (hi ..).2 (hi ..).1 hs _

lemma local_bill_lim (v : D.Spot) :
    Tendsto (fun i : D.I => sampleMean v.val (fun r => D.bill x y t i.1 ⟨v,r⟩))
      D.u (𝓝 (D.invoice (D.drop v) x y t)) := by
  have dom : ∀ᶠ n in D.σ.f, Dom (fun r => D.bill x y t n ⟨v,r⟩) := by
    obtain ⟨a,ha⟩ := h.one
    obtain ⟨b,hb⟩ := k.safe ht
    filter_upwards [h.rays,ha,hb] with n g l r
    exact ⟨a * b, fun z => (fee_abs (g v z).2 (g v z).1 _).trans
      (mul_le_mul (l ..) (r ..) dist_nonneg (dist_nonneg.trans (l v z)))⟩
  have lim := (D.rule_close v _ dom).add (h.bill_lim k (D.drop v) ht)
  rw [zero_add] at lim
  exact lim.congr fun i => sub_add_cancel _ _

lemma invoice_sum :
    ∑ v : D.Spot, wf v.val * D.invoice (D.drop v) x y t =
      D.water * D.invoice D.broth x y t :=
  tendsto_nhds_unique_of_eventuallyEq
    (tendsto_finsetSum _ fun _ _ => (h.bill_lim k _ ht).const_mul _)
    ((h.bill_lim k _ ht).const_mul _)
    (.of_forall fun i => (D.broth_eq i _).symm)

omit ht

lemma comparison {c : ℝ} (hc : 0 < c) (e : Follows x y p) :
    D.water * D.invoice D.broth x y 1 - p ≤ D.water * (D.invoice m x y c / c) := by
  rw [← h.invoice_sum k zero_le_one, ← mul_div_assoc, ← div_mul_eq_mul_div]
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [sub_le_iff_le_add',add_comm (_ * _),← add_assoc]
  refine le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ fun _ _ => (h.local_bill_lim k zero_le_one _).const_mul _)
    (((h.bill_lim k m hc.le).const_mul _).const_add _) ?_
  filter_upwards [D.fst_lim.eventually (e c hc ε hε)] with i hi
  rw [← (m i).const (p+ε),← Ash.cmul,← Ash.add]
  exact Ash.ge _ fun w => hi w.1 w.2

lemma slope :
    Tendsto (fun c => D.invoice m x y c / c) atTop (𝓝 (pair (k.dir m) (h.dir m))) := by
  have l := ((h.dir m).bus_slope (k.dir m) 0).neg
  rw [neg_neg] at l
  refine l.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with c hc
  rw [h.invoice_dir, k.dir_flow m hc, neg_div]

lemma budget (e : Follows x y p) :
    D.water * D.invoice D.broth x y 1 - p ≤ D.water * pair (k.dir m) (h.dir m) := by
  refine ge_of_tendsto ((h.slope k m).const_mul _) ?_
  filter_upwards [eventually_gt_atTop _] with c hc
  exact h.comparison k m hc e


lemma agrees (gx : Gen x p) (gy : Tester y) :
    pair (k.dir m) (h.dir m) ≥ pair (k.dir D.broth) (h.dir D.broth) := by
  apply le_of_mul_le_mul_left _ D.water_pos
  have lim := ((h.slope k D.broth).const_mul D.water).sub
    (tendsto_const_nhds (x := p) |>.div_atTop tendsto_id)
  rw [sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim ((h.slope k m).const_mul _) ?_
  filter_upwards [eventually_gt_atTop _] with c hc
  have tester := gy.dil hc.le
  have bound := h.comparison (of_gen (.tester tester)) m zero_lt_one (gx.follows (small _) tester)
  rw [div_one] at bound
  change D.water * D.invoice D.broth x y (c*1) - p ≤ D.water * D.invoice m x y (c*1) at bound
  rw [mul_one] at bound
  rw [id_eq,← mul_div_assoc,← sub_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right bound hc.le

lemma sync (gx : Gen x p) (gy : Tester y) (s : D.Color) :
    pair (k.dir s.ink) (h.dir s.ink) = pair (k.dir D.broth) (h.dir D.broth) := by
  obtain ⟨r,c,hc,e⟩ := s.complement
  have avg {t} (ht : 0 ≤ t) : D.invoice s.ink x y t + c * D.invoice r.ink x y t =
      (c+1) * D.invoice D.broth x y t :=
    tendsto_nhds_unique_of_eventuallyEq
      ((h.bill_lim k _ ht).add ((h.bill_lim k _ ht).const_mul _))
      ((h.bill_lim k _ ht).const_mul _)
      (.of_forall fun i => e i _)
  have eq := tendsto_nhds_unique_of_eventuallyEq
    ((h.slope k s.ink).add ((h.slope k r.ink).const_mul c))
    ((h.slope k D.broth).const_mul (c+1)) (by
      filter_upwards [eventually_ge_atTop _] with t ht
      rw [← mul_div_assoc,← add_div,avg ht,mul_div_assoc])
  linarith only [eq,h.agrees k s.ink gx gy,
    mul_le_mul_of_nonneg_left (h.agrees k r.ink gx gy) hc.le]

end Stem
end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync
