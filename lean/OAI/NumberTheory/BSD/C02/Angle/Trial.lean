module
public import OAI.NumberTheory.BSD.C02.Angle.Wallet
public import OAI.NumberTheory.BSD.C02.Angle.Tug
public import OAI.NumberTheory.BSD.C02.Packet.API

import OAI.NumberTheory.BSD.C02.Courier.Ledger
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Packet trials

Charge the middle-box substitution on the packet clock.
Stack the independent occurrences (lanes not independent).
`Table` is the input to a trial. Besides a bundle per
occurrence we have a fresh configuration, on its own alphabet,
with symbols for all occurrences × lanes. See the `sandwich`
inequality.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Angle

open Packet Mill Filter Topology
open scoped NumberField FastToll

variable {K : NF} {L : Slot} {v : K.Pl}

/-! ### Copies -/

private def tape (a : Slip K) (v : K.Pl) (n : Tick) : Toll v.1 (a.Ω n) :=
  enc v.2 (a.cfg n)

private lemma tape_safe [Chime.API] (a : Slip K) (n) :
    (tape a v n).Safe :=
  enc_safe _ (a.valid n)

section
variable {r : Request K}

private def tuple (Y : Batch L r) (x : Y.X) (j) := Y.y j x

private def copy (Y : Batch L r) (v : K.Pl) (n : Tick) (t : ℝ) :
    Toll v.1 (Y.Ω n) :=
  Bell.record v.1 (tuple Y ∘ Y.port n) (scene.core t)

private lemma copy_eq (Y : Batch L r) (n : Tick) (t : ℝ) :
    copy Y v n t = Bell.record v.1 (Y.port n) (scene.core t) :=
  Bell.record_congr _ _ fun _ _ => Y.inj.eq_iff

private lemma copy_tendsto (Y : Batch L r) (M : Bell.Market v.1)
    (h : Y.Priced (offer v.2 M)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => M.cost (tape Y.toSlip v n * copy Y v n t) -
      M.cost (tape Y.toSlip v n)) endF (𝓝 (t * Y.e)) := by
  simpa only [copy_eq, tape, offer, enc_add, enc_record] using h.copy ht

private lemma with_copy_safe [Chime.API] (Y : Batch L r) (n : Tick) (t : ℝ) :
    (tape Y.toSlip v n * copy Y v n t).Safe :=
  (tape_safe ..).grow (Bell.upper_record ..) (Bell.one_le_record _ _ _)

end

/-! ### Clock payments -/

section
variable {p : Nat.Primes} {α : Tick → Type}
variable {x y : ∀ n, Toll p (α n)} {c : ℝ}

private def Soon (x y : ∀ n, Toll p (α n)) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in endF, Buys (x n) (y n) (c+ε)

private lemma soon_prod {ι : Type} [Fintype ι] {y : ι → ∀ n, Toll p (α n)}
    {c : ι → ℝ} (h : ∀ i, Soon x (y i) (c i)) :
    Soon x (fun n => ∏ i, y i n) (∑ i, c i) := by
  intro ε he
  filter_upwards [eventually_all.mpr (fun i => h i (ε / (Fintype.card ι + 1))
    (by positivity))] with n hn
  apply (Buys.prod fun i _ => hn i).mono
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  cash

private lemma soon_buy [Timbre] [RunFacts] [∀ n, Finite (α n)]
    {Y : ∀ n, Cart p (α n)}
    (h : ∀ ε : ℝ, 0 < ε → ∃ D : ∀ n, Cart p (α n),
      Soon x (fun n => (D n).run) 0 ∧
      ∀ n, (D n).Pays (Y n) (c + ε)) :
    Soon x (fun n => (Y n).run) c := by
  intro ε he
  obtain ⟨D,b,p⟩ := h (ε/2) (half_pos he)
  filter_upwards [b (ε/2) (half_pos he)] with n hn
  exact (hn.trans (D n).one_le_run (p n).mul_le).mono (by cash)

private lemma soon_free [Timbre] {a : Slip K} {A : Cart v.1 a.X}
    (h : cartFree a v A) :
    Soon (tape a v) (fun n => (A.pull (a.port n)).run) 0 := by
  intro ε he
  rw [zero_add]
  exact h ε he

end

private lemma add_free [Timbre] [RunFacts] {a : Slip K} (A B : Cart v.1 a.X)
    (hA : cartFree a v A) (hB : cartFree a v B) :
    cartFree a v (A+B) := by
  intro ε he
  filter_upwards [soon_free hA (ε/2) (half_pos he), soon_free hB (ε/2) (half_pos he)]
    with n ha hb
  rw [Cart.pull_add, Cart.run_add]
  exact ((ha.join hb).mono (by cash)).le

section
variable [Timbre] [RunFacts] [CourierAPI] [Charge]

private lemma copy_soon {r : Request K} (Y : Batch L r) (clear : Cleared r v)
    (S : Slice r.band) (tag : Y.Tagged cartFree S.B) :
    Soon (tape Y.toSlip v) (fun n => copy Y v n 1)
      (Fintype.card L * quoteCap r S) := by
  let C (j : L) := hold v.1 (vert 1) (Y.y j)
  have one (j : L) : Soon (tape Y.toSlip v)
      (fun n => ((C j).pull (Y.port n)).run) (quoteCap r S) := by
    refine soon_buy (fun ε he => ?_)
    obtain ⟨T,free,pay⟩ := buy_copy clear S zero_le_one add_free tag j he
    rw [one_mul] at pay
    exact ⟨_, soon_free free, fun n => pay.pull (Y.port n)⟩
  have total := soon_prod one
  simp only [C, Cart.pull_hold, Cart.run_hold, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at total
  have eq n : copy Y v n 1 = ∏ j, Bell.record v.1
      (Y.y j ∘ Y.port n) (scene.core 1) := Bell.record_pi ..
  simp_rw [eq]
  exact total

public theorem rate_bound [Chime.API] {c : Constants} (PF : Rot.PF K)
    (lib : Library c PF.cold.offer PF.finQuote cartFree) :
    RateBound cartFree lib.Cap := by
  intro L r b ready v clear
  let M := PF.market v (PF.whole v)
  have lim := copy_tendsto b.x M ((lib.cert ready.cap).finPriced v) zero_le_one
  rw [one_mul] at lim
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card L : ℝ) by positivity)
  rw [b.x.card_mul_rate]
  refine le_of_forall_pos_le_add (fun ε he => le_of_tendsto lim ?_)
  filter_upwards [copy_soon b.x clear _ ready.tagged ε he] with n pay
  exact (sub_le_iff_le_add'.mpr (M.cost_bound (with_copy_safe ..) (tape_safe ..) pay.le))

end

variable {ι : Type} [Fintype ι]

@[expose] public section

structure Table (K : NF) (ι : Type) (L : Slot) where
  fresh : Slot
  req : ι → Request K
  m : ι → Midbox
  b (i) : Bundle L (req i)
  /-- Fresh symbols. -/
  x (i) : fresh → L → 𝓞 (req i).F
  base : Plan K fresh
  valid : base.Valid
  final : base.Final
  serves (i) : (m i).Served (b i).slice (b i).t
  fits (i j) : BoxFits (req i).basis.basis (req i).side (fun z => x i z j)

end

namespace Table

variable (T : Table K ι L)

@[expose] public section

abbrev batch (i) := (T.b i).x
abbrev stack := Slip.stack (fun i => (T.batch i).toSlip)

abbrev request : Test K T.stack.X where
  Y := T.fresh
  base := T.base
  extra := ∑ i, Config.record (scene.core (T.b i).t)
    (fun z j => T.x i z.2 j + (T.batch i).y j (z.1 i))
  valid := T.valid
  finalBase := T.final
  finalExtra := by simp

lemma request_charge :
    T.request.charge = (∑ σ, Config.charge σ T.base) / K.deg := by
  simp [Test.charge, Test.total, request]

variable (v : K.Pl) (d : ℝ)

def blank : Toll v.1 T.fresh :=
  enc v.2 (Config.scale d T.base)

def anchors (i) (j : L) :=
  ((T.m i).dil d).holds v.1 (fun z => T.x i z j)

def Holds [Timbre] : Prop :=
  ∀ i j, (T.blank v d).Absorbs (T.anchors v d i j).run

def testCart (i) (j : L) :=
  ((T.m i).dil d).test (T.req i) v (fun z => T.x i z j)

def book [Timbre] : Toll v.1 T.fresh :=
  ∏ i, ∏ j, (T.testCart v d i j).run

/-- The base with all tests added. -/
def marked [Timbre] : Toll v.1 T.fresh :=
  T.blank v d * T.book v d

def length (i) := d * (T.b i).t

end

private abbrev dom (n) := T.stack.Ω n × T.fresh

private def y (n : Tick) (i) (z : T.stack.Ω n) :=
  tuple (T.batch i) ((T.batch i).port n (z i))

private def wired (v : K.Pl) (d : ℝ) (B : Toll v.1 T.fresh)
    (n : Tick) : Toll v.1 (T.dom n) :=
  sideBy (tape T.stack v n) B * Tug.wires v.1 (Tug.fuse (T.y n) T.x) (T.length d)

private lemma enc_trial [Chime.API] {d : ℝ} (hd : 0 < d) (n : Tick) :
    enc v.2 (T.stack.trial T.request d n) =
      T.wired v d (T.blank v d) n := by
  rw [Slip.trial_eq, Mill.Config.prod, enc_add, enc_add, enc_pull, enc_pull]
  unfold wired
  congr 1
  simp only [request, map_sum, Config.scale_record, Config.pull_record,
    scene.smul_core hd.le, enc_sum, enc_record]
  rfl

/-! ### Across the stack -/

variable [Chime.API]

private lemma tape_stack (n) :
    tape T.stack v n =
      ∏ i, Bell.pull v.1 (fun z => z i) (tape (T.batch i).toSlip v n) := by
  unfold tape
  rw [Slip.stack_cfg, enc_sum]
  exact Finset.prod_congr rfl fun _ _ => enc_pull ..

omit [Chime.API] in
private lemma wires_stack (n) (t : ι → ℝ) :
    Tug.wires v.1 (T.y n) t =
      ∏ i, Bell.pull v.1 (fun z => z i) (copy (T.batch i) v n (t i)) := by
  simp only [copy, Bell.pull_record]
  rfl

private lemma absorbs_y (n) :
    (tape T.stack v n).Absorbs (Tug.wires v.1 (T.y n) 0) := by
  rw [tape_stack, wires_stack]
  refine .prod fun i _ => absorbs_factor i (absorbs_pull ?_ _)
  rw [copy_eq]
  exact enc_holds _ ((T.batch i).holds n)

private lemma wires_tendsto (M : Bell.Market v.1)
    (h : ∀ i, (T.batch i).Priced (offer v.2 M))
    {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) :
    Tendsto (fun n => M.cost (tape T.stack v n * Tug.wires v.1 (T.y n) t) -
      M.cost (tape T.stack v n)) endF (𝓝 (∑ i, t i * (T.batch i).e)) := by
  refine (tendsto_finsetSum Finset.univ (fun i _ =>
    copy_tendsto (T.batch i) M (h i) (ht i))).congr fun n => ?_
  rw [Finset.sum_sub_distrib, tape_stack, wires_stack, ← Finset.prod_mul_distrib]
  simp only [← map_mul]
  rw [M.cost_pi _ (fun _ => with_copy_safe ..), M.cost_pi _ (fun _ => tape_safe ..)]

private def access (n : Tick) (i) (z : T.dom n) : (T.batch i).X :=
  (T.batch i).port n (z.1 i)

private def row (i) (j : L) (n : Tick) (z : T.dom n) := T.x i z.2 j

variable [Timbre] [RunFacts]
variable {d : ℝ}

private lemma tag_buys (i) {A : Cart v.1 (T.batch i).X}
    (free : cartFree (T.batch i).toSlip v A) {ε} (he : 0 < ε) :
    ∀ᶠ n in endF, Buys (Bell.pull v.1 Prod.fst (tape T.stack v n))
      (A.pull (T.access n i)).run ε := by
  have s := soon_free free ε he
  rw [zero_add] at s
  filter_upwards [s] with n b
  have use : Buys (tape T.stack v n)
      (A.pull (fun z => (T.batch i).port n (z i))).run ε := by
    rw [tape_stack]
    apply buys_factor i
    simpa only [Cart.run_pull, Bell.pull_pull] using!
      b.pull (fun z : T.stack.Ω n => z i)
  simpa only [Cart.run_pull, Bell.pull_pull] using!
    use.pull (@Prod.fst _ T.fresh)

private def rings (v : K.Pl) (d : ℝ) (i) (j : L) (n : Tick) :=
  hold v.1 (vert (T.length d i))
    (T.row i j n + (T.batch i).y j ∘ T.access n i)

omit [Chime.API] in
private lemma fused_eq (n) :
    Tug.wires v.1 (Tug.fuse (T.y n) T.x) (T.length d)
      = ∏ i, ∏ j, (T.rings v d i j n).run := by
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [rings, Cart.run_hold]
  exact Bell.record_pi ..

private def post (v : K.Pl) (d : ℝ) (i) (j : L) (n : Tick) :=
  ((T.m i).dil d).test (T.req i) v (T.row i j n)

omit [Chime.API] in
private lemma post_eq (i) (j : L) (n : Tick) :
    (T.post v d i j n).run =
      Bell.pull v.1 Prod.snd (T.testCart v d i j).run := by
  rw [← Cart.run_pull, testCart, Midbox.test, Cart.pull_branch]
  rfl

omit [Chime.API] in
private lemma pulled_book (n) :
    Bell.pull v.1 Prod.snd (T.book v d)
      = ∏ i, ∏ j, (T.post v d i j n).run := by
  simp only [book, map_prod, post_eq]

private def peg (v : K.Pl) (d : ℝ) (i) (j : L) (n : Tick) :=
  ((T.m i).dil d).holds v.1 (T.row i j n)

omit [Chime.API] in
private lemma absorbs_peg (holds : T.Holds v d) (i) (j) (n) :
    (Bell.pull v.1 Prod.snd (T.blank v d)).Absorbs (T.peg v d i j n).run := by
  have z := absorbs_pull (holds i j) (@Prod.snd (T.stack.Ω n) _)
  rw [← Cart.run_pull, anchors, Midbox.holds,
    Cart.pull_add, Cart.pull_add, Cart.pull_hold, Cart.pull_hold, Cart.pull_hold] at z
  exact z

omit [Chime.API] in
private lemma absorbs_x (holds : T.Holds v d) :
    (T.marked v d).Absorbs (Tug.wires v.1 T.x 0) := by
  refine .mul_right (.prod fun i _ => ?_) _
  rw [show Bell.record _ (T.x i) _ = _ from
    Bell.record_pi v.1 _ (fun j z => T.x i z j)]
  refine .prod fun j _ => (holds i j).mono ?_
  have one : (T.anchors v d i j).Gives (hold v.1 0 (fun z => T.x i z j)) := .right
  have z := one.le
  rw [Cart.run_hold] at z
  exact z

variable [Charge]

private lemma soon_post (hd : 0 < d) (holds : T.Holds v d) (i) (j)
    (tag : (T.batch i).Tagged cartFree (T.b i).slice.B) :
    Soon (T.wired v d (T.blank v d))
      (fun n => (T.post v d i j n).run) 0 := by
  obtain ⟨A,free,use⟩ := recover_test v ((T.serves i).dil hd) tag j
  refine soon_buy (fun ε he =>
    ⟨fun n => T.peg v d i j n + T.rings v d i j n + A.pull (T.access n i), ?_,
      fun n => (use _ _).pays.mono (by simpa using he.le)⟩)
  intro δ hd'
  filter_upwards [T.tag_buys i free hd'] with n h
  rw [Cart.run_add, Cart.run_add]
  refine .join (.zero (.mul ?_ ?_)) ((h.left _).left _)
  · exact ((T.absorbs_peg holds i j n).mul_left _).mul_right _
  · rw [wired, fused_eq]
    exact (absorbs_factor i (absorbs_factor j
      (T.rings v d i j n).stock.absorbs)).mul_left _

variable [CourierAPI]

private lemma soon_ring (hd : 0 < d) (holds : T.Holds v d) (i) (j)
    (tag : (T.batch i).Tagged cartFree (T.b i).slice.B)
    (clear : Cleared (T.req i) v) :
    Soon (fun n => sideBy (tape T.stack v n) (T.marked v d))
      (fun n => (T.rings v d i j n).run)
      (T.length d i * quoteCap (T.req i) (T.b i).slice) := by
  apply soon_buy
  intro ε he
  obtain ⟨A,free,use⟩ := buy_sum clear ((T.serves i).dil hd) add_free tag j he
  refine ⟨fun n => T.peg v d i j n + T.post v d i j n + A.pull (T.access n i), ?_,
    fun n => use (T.access n i) (T.row i j n) fun k => ?_⟩
  · intro δ hd'
    filter_upwards [T.tag_buys i free hd'] with n h
    rw [Cart.run_add, Cart.run_add]
    refine .join (.zero (.mul ?_ ?_)) (h.left _)
    · rw [marked, sideBy_right]
      exact ((T.absorbs_peg holds i j n).mul_left _).mul_right _
    · rw [marked, sideBy_right, T.pulled_book n]
      exact (absorbs_factor i (absorbs_factor j
        (T.post v d i j n).stock.absorbs)).mul_left _
  · obtain ⟨c,h⟩ := T.fits i j k
    exact ⟨c, fun z => h z.2⟩

/-! ### Hot sandwich -/

omit [Charge] [CourierAPI] [Timbre] [RunFacts] [Fintype ι] in
private lemma blank_safe (hd : 0 < d) : (T.blank v d).Safe :=
  enc_safe _ (T.valid.scale hd.le)

omit [Chime.API] [Charge] [CourierAPI] in
private lemma book_pos : 1 ≤ T.book v d :=
  Finset.one_le_prod fun _ _ => Finset.one_le_prod fun _ _ => Cart.one_le_run _

omit [Charge] in
private lemma marked_safe (hd : 0 < d) : (T.marked v d).Safe :=
  (T.blank_safe hd).grow (.prod fun _ _ => .prod fun _ _ => CourierAPI.upper _)
    T.book_pos

omit [Charge] [CourierAPI] [Timbre] [RunFacts] in
private lemma wired_safe {B : Toll v.1 T.fresh} (h : B.Safe) (n) :
    (T.wired v d B n).Safe :=
  Tug.safe_wires ((tape_safe ..).times h) _ _

omit [Charge] [CourierAPI] [Chime.API] [RunFacts] in
private lemma wired_marked (n) :
    T.wired v d (T.marked v d) n =
      T.wired v d (T.blank v d) n * Bell.pull v.1 Prod.snd (T.book v d) := by
  rw [wired, marked, sideBy_right, mul_right_comm]; rfl

private abbrev tagged := ∀ i, (T.batch i).Tagged cartFree (T.b i).slice.B

private lemma eventually_lower (hd : 0 < d) (M : Bell.Market v.1)
    (tag : T.tagged) (holds : T.Holds v d) {ε} (he : 0 < ε) :
    ∀ᶠ n in endF,
      M.cost (T.wired v d (T.marked v d) n) ≤ M.cost (T.wired v d (T.blank v d) n) + ε := by
  have soon := soon_prod (fun i => soon_prod (fun j => T.soon_post hd holds i j (tag i)))
  simp only [Finset.sum_const_zero] at soon
  filter_upwards [soon ε he] with n h
  apply M.cost_bound (T.wired_safe (T.marked_safe hd) n)
    (T.wired_safe (T.blank_safe hd) n)
  rw [wired_marked, T.pulled_book n]
  rw [zero_add] at h
  exact h.le

private lemma eventually_upper (hd : 0 < d) (M : Bell.Market v.1)
    (tag : T.tagged) (holds : T.Holds v d)
    (clear : ∀ i, Cleared (T.req i) v) {ε} (he : 0 < ε) :
    ∀ᶠ n in endF,
      M.cost (T.wired v d (T.blank v d) n) - M.cost (tape T.stack v n) ≤
      M.cost (T.marked v d) +
        (∑ i, Fintype.card L * (T.length d i * quoteCap (T.req i) (T.b i).slice)) + ε := by
  have soon := soon_prod (fun i => soon_prod
    (fun j => T.soon_ring hd holds i j (tag i) (clear i)))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at soon
  filter_upwards [soon ε he] with n h
  rw [sub_le_iff_le_add', add_assoc (M.cost (T.marked v d)), ← add_assoc,
    ← show M.cost (sideBy _ _) = _ from
      M.cost_times (tape_safe T.stack n) (T.marked_safe hd)]
  apply M.cost_bound (T.wired_safe (T.blank_safe hd) n)
    ((tape_safe ..).times (T.marked_safe hd))
  apply le_trans (b := T.wired v d (T.marked v d) n)
  · rw [wired_marked]
    apply le_mul_of_one_le_right'
    rw [← map_one (Bell.pull _ _)]
    exact (Bell.pull _ _).monotone' T.book_pos
  · rw [wired, fused_eq]
    exact h.le

omit [Timbre] [Charge] [RunFacts] [CourierAPI] in
private lemma tendsto_price (hd : 0 < d) (M : Bell.Market v.1)
    (priced : T.stack.Priced (offer v.2 M)) :
    Tendsto
      (fun n => M.cost (T.wired v d (T.blank v d) n) - M.cost (tape T.stack v n))
      endF (𝓝 (T.stack.price (offer v.2 M) T.request d)) := by
  refine (priced.limit T.request hd.le).congr fun n => ?_
  rw [← T.enc_trial hd]
  rfl

/-- Packet expense comparison at one hot price (with the given certificates).
At full-stack level before dividing by lanes. -/
public theorem sandwich (hd : 0 < d) (M : Bell.Market v.1)
    (tag : ∀ i, (T.batch i).Tagged cartFree (T.b i).slice.B)
    (holds : T.Holds v d)
    (clear : ∀ i, Cleared (T.req i) v)
    (priced : T.stack.Priced (offer v.2 M))
    (each : ∀ i, (T.batch i).Priced (offer v.2 M)) :
    T.stack.price (offer v.2 M) T.request d ∈ Set.Icc
      (M.cost (T.marked v d) + ∑ i, T.length d i * (T.batch i).e)
      (M.cost (T.marked v d) +
        ∑ i, Fintype.card L * (T.length d i * quoteCap (T.req i) (T.b i).slice)) := by
  have lim := T.tendsto_price hd M priced
  refine ⟨?_, le_of_forall_pos_le_add (fun ε he =>
    le_of_tendsto lim (T.eventually_upper hd M tag holds clear he))⟩
  let fee := Tug.moveBound T.x (T.length d)
  have rhs := (((show Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const (1+fee))).const_add
    (T.stack.price (offer v.2 M) T.request d)
  rw [zero_mul, add_zero] at rhs
  apply ge_of_tendsto rhs
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with b hb
  have wires := T.wires_tendsto M each (t := fun i => b * T.length d i)
    (fun i => mul_nonneg hb.1.le (mul_nonneg hd.le (T.serves i).nonneg))
  simp only [mul_assoc b, ← Finset.mul_sum] at wires
  have quotient := wires.div_const b
  rw [mul_div_cancel_left₀ _ hb.1.ne'] at quotient
  apply le_of_tendsto_of_tendsto (quotient.const_add _) (lim.add_const _)
  filter_upwards [T.eventually_lower hd M tag holds hb.1] with n h
  have bd := Tug.bound M (tape_safe ..) (T.marked_safe hd)
    (T.absorbs_y n) (T.absorbs_x holds) (T.length d) hb
  rw [← wired] at bd
  rw [mul_add, mul_one]
  cash only [bd, h]


/-- Arithmetic expense inequality at middle patterns.
Compare a split peak at scale `d` (normalize its cost by `d`) to
all measured costs. -/
public theorem arithmetic [Chime.Result] {c : Constants}
    (PF : Rot.PF K) (lib : Library c PF.cold.offer PF.finQuote cartFree)
    (S : Finset K.Pl) (hd : 0 < d) (hv : v ∈ S)
    {p : PF.Stake v} (hp : PF.Part v p)
    (ready : ∀ i, (T.b i).Ready cartFree lib.Cap)
    (holds : ∀ v' {d'}, 0 < d' → T.Holds v' d')
    (clear : ∀ v' ∈ S, ∀ i, Cleared (T.req i) v') :
    ∑ w ∈ S, K.wt w *
      ((PF.market v p).cost (T.marked v d) / d -
        (PF.market w (PF.whole w)).cost (T.marked w 1)) ≤
      T.request.charge +
        Fintype.card L * ∑ i, (T.b i).expense (∑ w ∈ S, K.wt w) := by
  have tag i := (ready i).tagged
  have cert := lib.cert (a := T.stack) (lib.stack (fun i => (ready i).cap))
  have each i := lib.cert (a := (T.batch i).toSlip) (ready i).cap
  have part := Chime.Result.part PF v hp
  have peak := ((T.sandwich hd (PF.market v p) tag (holds v hd)
    (clear v hv) (cert.partPriced v part)
    (fun i => (each i).partPriced v part)).1.trans (cert.part_le v part _ hd.le))
  rw [cert.scale _ hd.le] at peak
  simp only [length, mul_assoc, ← Finset.mul_sum] at peak
  let loss :=
    (∑ i, Fintype.card L * ((T.b i).t * quoteCap (T.req i) (T.b i).slice)) -
    ∑ i, (T.b i).t * (T.batch i).e
  apply le_trans _ (le_trans
    (add_le_add_left (cert.pf S T.request zero_le_one)
      ((∑ w ∈ S, K.wt w) * loss)) _)
  · rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w hw => ?_
    have add : T.stack.price (PF.finQuote w) T.request 1 ≤ _ :=
      (T.sandwich zero_lt_one (PF.market w (PF.whole w)) tag (holds w zero_lt_one)
        (clear w hw) (cert.finPriced w) (fun i => (each i).finPriced w)).2
    simp only [length, one_mul] at add
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (K.wt_pos w).le
    cash only [add, peak, hd]
  · rw [add_comm T.stack.h, add_assoc]
    apply le_of_eq
    congr 1
    rw [Slip.stack_h]
    unfold loss
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Batch.card_mul_rate, ← Batch.card_mul_weight]
    unfold Bundle.expense batch
    ring

end Table

end OAI.NumberTheory.BSD.C02.Angle
