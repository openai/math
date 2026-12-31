module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.CollierHours
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticBlitBeaker
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Signs.Cool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Lace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Blit.Albert
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Realizing joint and missing responses

`Tailor`: scaled sign synthesis for issuance. Scale nominally per leg,
which prices both the forward launches and the exit factors used for debts.
`Press`: exact command verification using the test kernels.
See `Albert` for the statement, Geons F.D8.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Blit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 2048 -- curried prices etc.

noncomputable section

section

open Signs ZoomCalc Place
open scoped Classical ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [Zoom]

namespace Tailor
variable {b : Book}

abbrev p (b : Book) : ℝ := 100 * b.i 1

omit [Forecast] [Zoom] in
lemma geom [Lace] (k : Kind) :
    Nonempty (Geometry dims.sees (dims.part (k := k)) dims.hit) := by
  obtain ⟨x, mark, i, h, b⟩ := dims.address k
  exact ⟨⟨dims.part_hit, fun _ _ => dims.sees_sep, dims.not_sees, dims.triple, dims.zoning,
    x, mark, i, h, fun k e => congrFun (b k) e⟩⟩

omit [Forecast] [Zoom] in
lemma card : Fintype.card Part = Rung.order := ZMod.card dims.order

lemma pos (hb : 0 < b.f) : 0 < p b := by eprice [hb]

lemma fit (hb : 0 < b.f) : fee (p b) (Fintype.card Part) ≤ b.i 2 := by
  rw [card]
  unfold fee
  eprice [hb]

abbrev rate (b : Book) (r : Ray b.page) : ℝ :=
  b.pay r.node.date.val (1 + (if r.Fragile then 0.19 else 0.39) / Rung.order)

abbrev target (b : Book) (r : Ray b.page) : ℝ :=
  b.pay r.node.date.val (1 + (if r.Fragile then 0.18 else 0.38) / Rung.order)

lemma earn (hb : 0 < b.f) (r : Ray b.page) :
    target b r ≤ rate b r + -fee (p b) (Fintype.card Part) := by
  unfold target rate
  split <;> eprice [fit hb, hb, Rung.seed_le b.page r.node.date.val]

abbrev rebate (b : Book) (j : ℕ) : ℝ :=
  b.pay j (-(1 + 0.004))

lemma save (hb : 0 < b.f) (r : Ray b.page) :
    rebate b r.node.date.val ≤ -rate b r + -fee (p b) (Fintype.card Part) := by
  unfold rate
  split <;> eprice [fit hb, hb, Rung.seed_le b.page r.node.date.val]

lemma paid (hb : 0 < b.f) (j : ℕ) :
    b.pay j (Rung.order - 1 + 0.38) ≤ rebate b j +
      (b.pay j (Rung.order + 0.392) - b.f * b.page.v 222.3) := by
  have h : (b.page.v 222.3 : ℝ) ≤ 0.008 * Rung.fee b.page j := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Rung.seed_le _ _) (by norm_num))
    eprice []
  unfold rebate Book.pay Book.bill
  linarith only [mul_le_mul_of_nonneg_left h hb.le]

variable (b) (n : Node b.page)

lemma paid_sum (hb : 0 < b.f) (e : Edge n.kind) :
    ∑ i, rate b (n.ray (dims.hit e i)) ≤ stipend b n e := by
  let x : ℝ := if n.Fragile ∧ dims.Feature e then 0.192 else 0.392
  let j := n.date.val
  have hp : 0 < b.bill j := mul_pos hb (Rung.fee_pos _ _)
  have hm : (0 : ℝ) < Rung.order := by eprice []
  apply le_trans (b := ∑ _ : Part, b.pay j (1 + x / Rung.order))
  · refine Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (add_le_add le_rfl
        (div_le_div_of_nonneg_right ?_ hm.le)) hp.le
    unfold x
    split_ifs with h k k
    · norm_num
    · norm_num
    · exact (h ⟨k.1, e, k.2, dims.on_hit e i⟩).elim
    · norm_num
  apply le_of_eq
  rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]
  change ↑Rung.order * ((1 + x / _) * b.bill j) = (↑Rung.order + x) * b.bill j
  rw [← mul_assoc, mul_add, mul_one, mul_div_cancel₀ _ hm.ne']

def stamp (i : Leg n.kind) : KC := mon (rate b (n.ray i))

lemma exact_stamp (i : Leg n.kind) : ExactPrice (rate b (n.ray i)) (stamp b n i) :=
  (ExactPrice.mon _).ofK

lemma ne (i : Leg n.kind) : stamp b n i ≠ 0 := (exact_stamp b n i).ne_zero

open Finset Function

def product (e : Edge n.kind) := ∏ i, stamp b n (dims.hit e i)

lemma ne_product (e) : product b n e ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ _ => ne _ _ _)

lemma rebate_product (hb : 0 < b.f) (e) :
    Price (-stipend b n e) (product b n e)⁻¹ := by
  unfold product
  rw [← prod_inv_distrib]
  refine Price.mono (Price.prod fun _ _ => (exact_stamp ..).inv.price) ?_
  rw [sum_neg_distrib]
  exact neg_le_neg (paid_sum b n hb e)

variable {b} {a : Atlas b} {A : Tablet}

lemma frost (f : Tags b → KC)
    (h : ∀ k t, Delicious (fun y => f (update t k y))) :
    Frost f := by
  intro k t q
  obtain ⟨P, h⟩ := h k t q
  refine ⟨P.natDegree + 1, P.coeff, fun x => ?_⟩
  simpa only [Polynomial.eval_eq_sum_range] using h x trivial

/-! ## Sign synthesis and scaling
Have a coefficient table W for each edge. See `cut`: need its
prices by the stipend for that edge; then can pay individual launch
rates. Synthesize the renormalized table `cheap` with these factors
removed. Even for missing products (one missing scaling factor),
rescaling works by including inverse launch scaling in the exit. -/

variable (W : Edge n.kind → Session a × Tags b → (Part → A) → KC)

def cheap (s : Session a) (e : Edge n.kind) (v : Part → A) (t : Tags b) :=
  (product b n e)⁻¹ * W e (s, t) v

structure Cut where
  positive : 0 < b.f
  play (s) : Play dims.sees dims.part dims.hit (p b) b.cup (cheap n W s)
  lift_a (i) : Lifts (fun z : Session a × Tags b => (play z.1).a i z.2)
  lift_exit (i) : Lifts (fun z : Session a × Tags b => (play z.1).exit i z.2)
  lift_σ : Lifts (fun z : Session a × Tags b => (play z.1).σ z.2)

lemma cut [Lace] [GenericTheory] (hb : 0 < b.f) (hA : Nonempty A)
    (card : Price (-p b) (tabCard A))
    (lift : ∀ e, Lifts (uncurry (W e)))
    (price : ∀ e, Price (stipend b n e) (W e))
    (slow : ∀ e s t k v, Delicious (fun y => W e (s, update t k y) v)) :
    Nonempty (Cut n W) := by
  obtain ⟨g⟩ := geom n.kind
  refine (synthesize g (pos hb) rfl
    ((b.flows_cup hb).low.mono (neg_le_neg (fit hb))) card (cheap n W) ?_ ?_ ?_).elim
      (fun play h => ⟨⟨hb, play, h.1, h.2.1, h.2.2⟩⟩)
  · intro e
    exact (LiftsOn.const _).mul ((lift e).comp (.pair (.pair LiftsOn.id.fst
      LiftsOn.id.snd.snd) LiftsOn.id.snd.fst) (Set.mapsTo_univ ..))
  · intro s e v t
    refine ((rebate_product b n hb e).mul (price e (s, t) v)).mono ?_
    simpa using neg_nonpos.mpr (pos hb).le
  · exact fun s e v => frost _ fun k t => Delicious.mul (.const _) (slow _ _ _ _ _)

namespace Cut

variable {n W} (c : Cut n W)

def L (s : Session a) (t : Tags b) (i : Leg n.kind) : KC :=
  stamp b n i * (c.play s).a i t

set_option linter.dupNamespace false in
def D (s : Session a) (t : Tags b) (i : Leg n.kind) : KC :=
  (stamp b n i)⁻¹ * (c.play s).exit i t

def pick (s : Session a) (t : Tags b) : Part → A := (c.play s).σ t

def select (s : Session a) (t : Tags b) (i : Leg n.kind) := c.pick s t (dims.part i)

lemma priceL (s t i) : Price (target b (n.ray i)) (c.L s t i) :=
  ((exact_stamp b n i).price.mul ((c.play s).a_price i t)).mono (earn c.positive _)

lemma priceD (s t i) : Price (rebate b n.date.val) (c.D s t i) :=
  ((exact_stamp b n i).inv.price.mul ((c.play s).exit_price i t)).mono
    (save c.positive (n.ray i))

lemma liftL (i) : Lifts (fun z : Session a × Tags b => c.L z.1 z.2 i) :=
  (LiftsOn.const _).mul (c.lift_a i)

lemma liftD (i) : Lifts (fun z : Session a × Tags b => c.D z.1 z.2 i) :=
  (LiftsOn.const _).mul (c.lift_exit i)

lemma liftSelect (i) : Lifts (fun z : Session a × Tags b => c.select z.1 z.2 i) :=
  c.lift_σ.apply (dims.part i)

lemma dep (s t t' i) (h : Agree (dims.sees (dims.part i)) t t') :
    c.L s t i = c.L s t' i ∧ c.D s t i = c.D s t' i ∧ c.select s t i = c.select s t' i := by
  unfold L D select pick
  rw [(c.play s).a_dep _ _ _ h, (c.play s).exit_dep _ _ _ h, (c.play s).σ_dep _ _ _ h]
  trivial

lemma select_hit (s t e i) :
    c.select s t (dims.hit e i) = c.pick s t i := by
  unfold select
  rw [dims.part_hit]

lemma full (s e) (f : (Part → A) → Tags b → KC) (hf : Smooth f) :
    ∫ᶻ t, (∏ i, c.L s t (dims.hit e i)) * f (c.pick s t) t ∂tabZ _ =
    ∫ᶻ v, W e (s, 0) v * f v 0 ∂tabZ _ := by
  simp_rw [L, pick, prod_mul_distrib, mul_assoc]
  rw [← product, integralZ_const_mul_c, (c.play s).full e f hf, ← integralZ_const_mul_c]
  simp_rw [cheap, mul_assoc, mul_inv_cancel_left₀ (ne_product b n e)]

lemma trace (s i) (f : A → Tags b → KC) (hf : Smooth f) :
    ∫ᶻ t, if Visible (dims.sees (dims.part i)) t then
      c.D s t i * c.L s t i * f (c.select s t i) t else 0 ∂tabZ _ =
    ∫ᶻ j, f j 0 ∂tabZ _ := by
  rw [← (c.play s).trace i f hf]
  congr 1
  funext t
  unfold D L select pick test
  split
  · rw [one_mul]
    field_simp [ne]
  · rw [zero_mul]

lemma missing (s e i) (hei : dims.On e i) (y) (hy : Visible (dims.sees (dims.part i)) y)
    (f : (Part → A) → Tags b → KC) (hf : Smooth f) :
    ∫ᶻ t, if Agree (dims.sees (dims.part i)) t y then
      (∏ j ∈ univ.erase (dims.part i), c.L s t (dims.hit e j)) * f (c.pick s t) t else 0 ∂tabZ _ =
    c.D s y i * ∫ᶻ v, if v (dims.part i) = c.select s y i then
      W e (s, y) v * f v y else 0 ∂tabZ _ := by
  apply mul_left_cancel₀ (ne b n i)
  unfold D
  rw [mul_assoc _ ((c.play s).exit _ _), mul_inv_cancel_left₀ (ne _ _ _)]
  have h := congrArg (product b n e * ·) ((c.play s).missing e _ y hy f hf)
  refine Eq.trans ?_ (h.trans ?_)
  · rw [← integralZ_const_mul_c, ← integralZ_const_mul_c]
    congr 1
    funext t
    unfold test L pick
    split
    · unfold product
      rw [one_mul, ← mul_prod_erase univ _ (mem_univ (dims.part i)), hei, prod_mul_distrib]
      simp only [mul_assoc]
    · simp
  · rw [hei, mul_left_comm, ← integralZ_const_mul_c]
    congr 2
    funext v
    unfold test cheap select pick
    split
    · rw [one_mul, mul_assoc, mul_inv_cancel_left₀ (ne_product _ _ _)]
    · simp

end Cut
end Tailor

open Engine Engine.Aurora Engine.Kiln WageMac

variable [E.Size] [Socket] {b : Book}

/-! ## Implementing the award -/

/-- Homogeneity, and regularity of the three test kernels
on an award. Consequences of the transaction rules. -/
structure Press (o : Office b) (u : Packet b.page) {n : Node b.page} {α : Tablet}
    (w : Award o.a n α) (s : Session o.a) : Prop where
  miss (t e f p) (l : Place.Part → KC) : (∀ j, Tender b n.date.val (f j)) →
    Trade.WM o u n s t e (l • f) p =
      (∏ j ∈ Finset.univ.erase p, l j) • Trade.WM o u n s t e f p
  full (t e f) (l : Place.Part → KC) : (∀ j, Tender b n.date.val (f j)) →
    Trade.WS o u n s t e (l • f) =
      (∏ j, l j) • Trade.WS o u n s t e f
  debt (t i d) (c : KC) : Draft o.toJar n s d →
    Trade.DM o u n s t i (c • d) = c • Trade.DM o u n s t i d
  carry (t i d f) (c l : KC) : Draft o.toJar n s d → Tender b n.date.val f →
    Trade.KS o u n s t i (c • d) (l • f) = (c * l) • Trade.KS o u n s t i d f
  M (e p z a) : Smooth (fun v t => Trade.WM o u n s t e (w.line e (s, t) v) p z a)
  W (e a z i j) : Smooth (fun v t => Trade.WS o u n s t e (w.line e (s, t) v) a z i j)
  S (i a z j k) : Smooth (fun v t => Trade.KS o u n s t i (w.D i (s, t) v)
    (w.L i (s, t) v) a z j k)

namespace Press

omit [Size] [Socket] in
lemma tender {j f} (h : Tender b j f) (c : KC) : Tender b j (c • f) :=
  ⟨LiftsOn.csmul (.const _) h.lift, h.shape.smul c⟩

variable {o : Office b} {n : Node b.page} {α : Tablet} {w : Award o.a n α}
  {d : WageMac.Desk o n} {x : Pairing o.a n} {U : Set (Session o.a)}
  {u : Packet b.page} {s : Session o.a}

def take (p : Place.Part) (t : Tags b) : Tags b := fun k => if dims.sees p k then t k else 0

omit [Size] [Socket] in
lemma lift_take (p : Place.Part) : Lifts (take (b := b) p) := by
  refine LiftsOn.pi fun k => ?_
  unfold take
  split
  · exact LiftsOn.id.apply k
  · exact LiftsOn.const _

omit [Size] [Socket] in
lemma take_of {p t} (h : LocalTag (b := b) p t) : take p t = t :=
  funext fun k => ite_eq_left_iff.mpr (fun a => (h k a).symm)

/- Desk commands: launch and debt, selecting by tags. -/

variable (w) (c : Tailor.Cut n w.W)

def launch : Cmd o.a n :=
  fun s t i => c.L s t i • w.L i (s, t) (c.select s t i)

def owe : Debt o.a n :=
  fun s t i => c.D s t i • w.D i (s, take (dims.part i) t) (c.select s t i)

variable {w}

omit [Socket] in
lemma launch_eq (t e) :
    (fun i => launch w c s t (dims.hit e i)) =
      (fun i => c.L s t (dims.hit e i)) • w.line e (s, t) (c.pick s t) := by
  funext i
  simp only [launch, c.select_hit]
  rfl

variable (r : Prize d U x w) (g : Press o u w s)

include r g

/-! ### Checking the conditioning
For the missing identity condition on a view (represented by y).
Extract all the legs' L factors from the trade except the tested leg i,
giving exactly a sign-synthesis kernel. Thus we recover D times the missing
response at y, with sample in this leg's part pinned to the selection here.
But that's exactly what we owe: this *same* sample was selected to implement
the debt even when using other edges on i. -/

lemma missing (i y) (hy : LocalTag (dims.part i) y)
    (e) (hei : dims.On e i) :
    (fun z => ∫ᶻ t, if MeetTag (dims.part i) t y then
        Trade.WM o u n s t e (fun p => launch w c s t (dims.hit e p)) (dims.part i) z
      else 0 ∂tabZ _) =
    c.D s y i • (fun z => ∫ᶻ v, if v (dims.part i) = c.select s y i then
        w.W e (s, y) v • Trade.WM o u n s y e (w.line e (s, y) v) (dims.part i) z
      else 0 ∂tabZ _) := by
  have hm t := g.miss t e (w.line e (s, t) (c.pick s t)) (dims.part i)
    (fun j => c.L s t (dims.hit e j)) (fun _ => r.fitL ..)
  simp_rw [launch_eq, hm]
  funext z a
  simp only [Pi.smul_apply, integralZ_apply, ite_apply, Pi.zero_apply]
  exact c.missing s e i hei y hy _ (g.M e (dims.part i) z a)

variable (h : Redeems d U x w u)

include h in
lemma arrears_zero (z : d.miss u x = 0) (i y) (hy : LocalTag (dims.part i) y) :
    arrears o u n (launch w c) (owe w c) s i y = 0 := by
  unfold arrears owe
  rw [take_of hy, g.debt _ _ _ _ (r.fitD ..),
    Finset.sum_congr rfl (fun e he => missing c r g i y hy e (Finset.mem_filter.mp he).2),
    ← Finset.smul_sum, ← smul_add]
  by_cases p : s ∈ U
  · rw [h.miss z s p, smul_zero]
  have v := g.debt y i (w.D i (s, y) (c.select s y i)) 0 (r.fitD ..)
  rw [zero_smul, zero_smul] at v
  rw [r.maskD _ _ _ p, Pi.zero_apply, v, zero_add, Finset.sum_eq_zero, smul_zero]
  intro e _
  funext z'
  simp [r.maskW e _ _ p]

/-! ### Checking the payout
Full products recovered by the full synthesis law.
Launch and debt products recovered by the trace law. -/

omit [Socket] r g in
lemma money {β R} [Reps β R] [Tabular β] (f : β → Packet b.page) (a z j k) :
    packetSum f a z j k = ∫ᶻ t, f t a z j k ∂tabZ _ :=
  map_integralZ _ (fun t => f t a z)
    { toFun := fun M => M j k
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

lemma stress (e) :
    (packetSum fun t => Trade.WS o u n s t e (fun p => launch w c s t (dims.hit e p))) =
    packetSum fun v => w.W e (s, 0) v • Trade.WS o u n s 0 e (w.line e (s, 0) v) := by
  have hm t := g.full t e (w.line e (s, t) (c.pick s t))
    (fun j => c.L s t (dims.hit e j)) (fun _ => r.fitL ..)
  simp_rw [launch_eq, hm]
  funext a z i j
  rw [money, money]
  exact c.full s e _ (g.W e a z i j)

lemma salary (i) :
    (packetSum fun t =>
      if LocalTag (dims.part i) t then
        Trade.KS o u n s t i (owe w c s t i) (launch w c s t i)
      else 0) =
    packetSum fun v => Trade.KS o u n s 0 i (w.D i (s, 0) v) (w.L i (s, 0) v) := by
  funext a z j k
  rw [money, money]
  refine Eq.trans ?_ (c.trace s i _ (g.S i a z j k))
  congr 1
  funext t
  rw [← show LocalTag (dims.part i) t = Visible (dims.sees (dims.part i)) t from rfl]
  split
  · next ht =>
      unfold owe launch
      rw [take_of ht, g.carry _ _ _ _ _ _ (r.fitD ..) (r.fitL ..)]
      rfl
  · rfl

omit g
include h

lemma income (bask : Basket o.g n U)
    (off : ∀ s ∉ U, d.pay u x (s, 0) = 0)
    (press : Session.Eligible o.g n s → Press o u w s) :
    collect o u n (launch w c) (owe w c) s = d.pay u x (s, 0) := by
  unfold collect
  split
  case isFalse hy => exact (off s (fun hs => hy (bask.eligible hs))).symm
  rename_i hy
  have g := press hy
  simp_rw [stress c r g, salary c r g]
  by_cases hs : s ∈ U
  · rw [h.pay s _ hs]
  have z (i v) :
      Trade.KS o u n s 0 i (w.D i (s, 0) v) (w.L i (s, 0) v) = 0 := by
    have t := g.carry 0 i (w.D i (s, 0) v) (w.L i (s, 0) v) 0 1 (r.fitD ..) (r.fitL ..)
    rw [r.maskD _ _ _ hs] at t ⊢
    simpa using t
  simp_rw [z, r.maskW _ _ _ hs, Pi.zero_apply, zero_smul]
  rw [off s hs]
  have nul {β R} [Reps β R] [Tabular β] :
      (packetSum fun _ : β => (0 : Packet b.page)) = 0 := by
    funext a x; simp [packetSum]
  simp [nul]

lemma clear (bask : Basket o.g n U)
    (x₂ : Price (b.pay n.date.val (Rung.order + 0.392)) x.2)
    (z : d.miss u x = 0)
    (press : ∀ s, Session.Eligible o.g n s → Press o u w s) :
    Clear o u n (launch w c) (owe w c) where
  box := by
    refine ⟨U, bask, fun s hs => ⟨?_, ?_⟩⟩
    · funext t i
      simp [launch, r.maskL _ _ _ hs]
    · funext t i
      simp [owe, r.maskD _ _ _ hs]
  liftL i := by
    have st : Lifts (fun z : Session o.a × Tags b × KV 4 => (z.1, z.2.1)) :=
      LiftsOn.id.fst.pair LiftsOn.id.snd.fst
    exact ((c.liftL i).comp st (Set.mapsTo_univ ..)).csmul ((r.liftL i).comp
      (st.pair (((c.liftSelect i).comp st (Set.mapsTo_univ ..)).pair LiftsOn.id.snd.snd))
      (Set.mapsTo_univ ..))
  liftD i := by
    have st : Lifts (fun z : Session o.a × Tags b × Booth => (z.1, z.2.1)) :=
      LiftsOn.id.fst.pair LiftsOn.id.snd.fst
    have v := st.fst.pair ((lift_take (dims.part i)).comp st.snd (Set.mapsTo_univ ..))
    exact ((c.liftD i).comp st (Set.mapsTo_univ ..)).csmul ((r.liftD i).comp
      (v.pair (((c.liftSelect i).comp st (Set.mapsTo_univ ..)).pair LiftsOn.id.snd.snd))
      (Set.mapsTo_univ ..))

  seeL i s t t' m := by
    have v := c.dep s _ _ i m
    unfold launch
    rw [v.1, r.seeL _ _ _ _ m, v.2.2]
  seeD i s t t' m := by
    have v := c.dep s _ _ i m
    have a : take (dims.part i) t = take (dims.part i) t' := by
      funext k
      unfold take
      split
      · exact m k ‹_›
      · rfl
    unfold owe
    rw [v.2.1, a, v.2.2]
  fitL i s t _ :=
    ⟨tender (r.fitL ..) _,
      ((c.priceL s t i).smul (r.priceL i (s, t) (c.select s t i))).mono
        (le_of_eq (add_zero _).symm)⟩
  fitD i s t _ :=
    ⟨(r.fitD ..).smul _,
      ((c.priceD s t i).smul (r.priceD x₂ i (s, take (dims.part i) t) (c.select s t i))).mono
        (Tailor.paid c.positive _)⟩
  even s i y hs hy := arrears_zero c r (press s hs) h z i y hy

end Press

theorem tips [Lace] [GenericTheory] {o : Office b} (hp : 0 < b.f)
    (press : ∀ {n : Node b.page} {u} {d : WageMac.Desk o n} {x U α} {w : Award o.a n α} {s},
      Prize d U x w → Incumbent o n.date.val u → Admitted o.toJar n s → Press o u w s) :
    Tips o := by
  intro n pos k d cp U bask u live x ok wage x₂ z
  obtain ⟨_, w, r, h⟩ := cp.award bask ok {u} (by simpa)
  obtain ⟨c⟩ := Tailor.cut n _ hp r.ne r.card r.liftW (fun e => r.priceW (wage e)) r.slowW
  have work (s) (hs : Session.Eligible o.g n s) : Press o u w s :=
    press r live ⟨pos, ⟨rfl, k⟩, hs⟩
  have pays := h u (by simp)
  exact ⟨_, _, Press.clear c r pays bask x₂ z work,
    fun s => Press.income c r pays bask (fun _ hs => cp.mask bask ok live _ hs 0) (work s)⟩

/-! ## Issuing against kiln data -/

open Function Engine.Kiln.Trade Finset

omit [E.Size] [Socket] in
lemma factors {j} {A : Type} [MulAction KC A] (W : (Place.Part → Spark) → A)
    {f : Place.Part → Spark} (hf : ∀ i, Tender b j (f i))
    (l a : Place.Part → KC)
    (h : ∀ {g}, (∀ i, Tender b j (g i)) → ∀ i,
      W (update g i (l i • g i)) = a i • W g) :
    W (l • f) = (∏ i, a i) • W f := by
  let F (I : Finset Place.Part) i := if i ∈ I then l i • f i else f i
  have ok I i : Tender b j (F I i) := by
    unfold F
    split
    · exact Press.tender (hf i) _
    · exact hf i
  suffices ∀ I, W (F I) = (∏ i ∈ I, a i) • W f by
    rw [show l • f = F univ by funext i; simp [F]]
    exact this _
  intro I
  induction I using Finset.induction_on with
  | empty => simp [F]
  | @insert i I hi ih =>
    have e : F (insert i I) = update (F I) i (l i • F I i) := by
      funext k
      by_cases he : k = i <;> simp [he, hi, F]
    rw [e, h (ok _), prod_insert hi, ih, mul_smul]

variable {o : Office b} {n : Node b.page} {u : Packet b.page} {s : Session o.a}

lemma factorsMiss {t} (h : Collier.Roster o u n s t) {f} (hf : ∀ i, Tender b n.date.val (f i))
    (e p) (l : Place.Part → KC) :
    WM o u n s t e (l • f) p =
      (∏ i ∈ univ.erase p, l i) • WM o u n s t e f p := by
  rw [show univ.erase p = univ.filter (· ≠ p) by ext; simp, prod_filter]
  refine factors (fun g => WM o u n s t e g p) hf _ _ ?_
  intro g ok i
  split
  · simpa only [update_eq_self] using (h.wm e ok (Ne.symm ‹i ≠ p›)).smul (ok i) (l i)
  · next ne =>
      have := not_not.mp ne
      subst i
      rw [one_smul]
      exact h.skip _ ok (Press.tender (ok p) _) _

variable {α : Tablet} {w : Award o.a n α} {d : WageMac.Desk o n}
    {x : Pairing o.a n} {U : Set (Session o.a)}

variable (h : Hours o) (r : Prize d U x w) (hu : Incumbent o n.date.val u)
  (hs : Admitted o.toJar n s)
include h r hu hs

lemma productTests (e) :
    (∀ a z i j, Smooth (fun v t => WS o u n s t e (w.line e (s, t) v) a z i j)) ∧
    (∀ p z a, Smooth (fun v t => WM o u n s t e (w.line e (s, t) v) p z a)) := by
  let T := Tablet.of ((Place.Part → α) × Tags b)
  have win := h.window T hu (fun _ => hs) (.const _) LiftsOn.id.snd
  have L : Lifts (id : T × KV 4 → _) := LiftsOn.id
  have walk := win.w e (f := fun y => w.line e (s, y.2) y.1) (fun _ _ => r.fitL ..)
    (fun i => (r.liftL _).comp
      (((LiftsOn.const s).pair LiftsOn.id.fst.snd).pair
        ((L.fst.fst.apply i).pair L.snd))
      (Set.mapsTo_univ ..))
  have shine := fun t k v => (h.shine hu hs t k).w e
    (f := fun y => w.line e (s, update t k y) v)
    (fun _ _ => r.fitL ..) (fun i => r.slowL _ s t k (v i))
  constructor
  · intro a z i j
    exact ⟨(walk.1.comp (LiftsOn.id.pair (.const (a, z))) (Set.mapsTo_univ ..)).entry i j,
      fun v => Tailor.frost _ fun k t => (shine t k v).1 a z i j⟩
  · intro p z a
    exact ⟨((walk.2 p).comp (LiftsOn.id.pair (.const z)) (Set.mapsTo_univ ..)).apply a,
      fun v => Tailor.frost _ fun k t => (shine t k v).2 p z a⟩

lemma carryTest (i a z j k) :
    Smooth (fun v t => KS o u n s t i (w.D i (s, t) v) (w.L i (s, t) v) a z j k) := by
  let T := Tablet.of (α × Tags b)
  have win := h.window T hu (fun _ => hs) (.const _) LiftsOn.id.snd
  have walk := (win.k i (d := fun y => w.D i (s, y.2) y.1) (fun _ => r.fitD ..)
    ((r.liftD i).comp (((LiftsOn.const s).pair LiftsOn.id.fst.snd).pair
        (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)) (Set.mapsTo_univ ..))).2
      (f := fun y => w.L i (s, y.2) y.1) (fun _ => r.fitL ..)
      ((r.liftL i).comp (((LiftsOn.const s).pair LiftsOn.id.fst.snd).pair
        (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)) (Set.mapsTo_univ ..))
  refine ⟨(walk.comp (LiftsOn.id.pair (.const (a, z))) (Set.mapsTo_univ ..)).entry j k,
    fun v => Tailor.frost _ fun q t => ?_⟩
  exact ((h.shine hu hs t q).k i (d := fun y => w.D i (s, update t q y) v)
    (fun _ => r.fitD ..) (r.slowD i s t q v)).2 (f := fun y => w.L i (s, update t q y) v)
      (fun _ => r.fitL ..) (r.slowL i s t q v) a z j k

lemma pressing : Press o u w s where
  miss t e _ p l hf := factorsMiss (h.shift hu hs t) hf e p l
  full t e _ l hf := factors _ hf l l (fun ok i => by
    simpa only [update_eq_self] using ((h.shift hu hs t).ws e ok i).smul (ok i) (l i))
  debt t i _ c hg := ((h.shift hu hs t).dm i).smul hg c
  carry t i g f c l hg hf := by
    calc
      _ = c • KS o u n s t i g (l • f) :=
        ((h.shift hu hs t).ksDebt i (Press.tender hf l)).smul hg c
      _ = _ := by rw [((h.shift hu hs t).ks i hg).smul hf l, mul_smul]
  M e := (productTests h r hu hs e).2
  W e := (productTests h r hu hs e).1
  S := carryTest h r hu hs

end

open ZoomCalc Place Engine Engine.Kiln

public theorem issue
    [Request] [Design] [Forecast] [E.Size] [Socket] [Charter] [Lace] [GenericTheory]
    [KilnLaw] :
    Albert where
  tip {_ i _ _} h :=
    tips (by show 0 < i.y.f; eprice [i.y.pos]) (fun r => pressing (KilnLaw.hours h) r)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Elastic.Blit.issue

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Blit
