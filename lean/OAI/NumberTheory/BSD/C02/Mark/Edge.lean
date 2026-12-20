module

public import OAI.NumberTheory.BSD.C02.Mark.Registry

/-!
# Extension along a comparison edge

For each request we offer to pay its voucher cost, plus in real terms
* the (common) fee,
* mean adjusted price in parent samples,
* toll.

**Also** offer all pad caps. This is legal by comparison for products,
exactly because each pad cap pays at least rent + rate and the rate is
common. The resulting price is again tracked and its fee is exactly the
one used in making the offer.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Registry
open Saturation
open HeckeWeil.T (Price)
open RankCircuits (Mean)
open scoped Classical

variable {I : Type 1} {K : Type} [Field K] {C : Canvas I K} {D : Catalog Arena2}
  {R S : Rack D} {reg : Registry D} {a : ℝ}
  {J L : Type} [Fintype J] [DecidableEq J] {r : J → Rack D}
  [Fintype L] [DecidableEq L] {s : L → Rack D}

def cap (v : Voucher C R) (x : ℝ) : WithBot (Cost C.U) :=
  ↑(v.cost + Cost.real C.U x)

theorem cap_le_cap {v : Voucher C R} {x y : ℝ} :
    cap v x ≤ cap v y ↔ x ≤ y := by
  rw [cap, cap, WithBot.coe_le_coe, add_le_add_iff_left, Cost.real_le_real]

theorem cap_prod (v : Voucher C R) (w : Voucher C S) (x y : ℝ) :
    cap (v.prod w) (x + y) = cap v x + cap w y := by
  simp only [cap, Voucher.prod]
  rw [← WithBot.coe_add, map_add, add_add_add_comm]

theorem cap_pi (v : ∀ j, Voucher C (r j)) (x : J → ℝ) :
    cap (Voucher.pi v) (∑ j, x j) = ∑ j, cap (v j) (x j) := by
  simp only [cap, Voucher.pi]
  rw [← WithBot.coe_sum, map_sum, Finset.sum_add_distrib]

theorem valid_iff (v : Voucher C R) (B : ℝ) :
    v.Valid B ↔ v.tile.Near C.U ∧
      cap v (-B) ≤ (C.orig D).val v.tile ∧
      (C.orig D).val v.tile ≤ cap v B := by
  rw [Voucher.Valid, cap, cap, map_neg, sub_eq_add_neg]

theorem valid_prod [Price.ScoreRules]
    {v : Voucher C R} {w : Voucher C S} {B B' : ℝ}
    (hv : v.Valid B) (hw : w.Valid B') :
    (v.prod w).Valid (B + B') := by
  rw [valid_iff] at hv hw ⊢
  rw [neg_add, cap_prod, cap_prod]
  simp only [Voucher.prod, (C.orig_sound D).prod]
  exact ⟨hv.1.prod hw.1, add_le_add hv.2.1 hw.2.1, add_le_add hv.2.2 hw.2.2⟩

theorem valid_pi [Price.ScoreRules]
    {v : ∀ j, Voucher C (r j)} {B : J → ℝ}
    (hv : ∀ j, (v j).Valid (B j)) :
    (Voucher.pi v).Valid (∑ j, B j) := by
  simp only [valid_iff] at hv ⊢
  rw [← Finset.sum_neg_distrib, cap_pi, cap_pi]
  simp only [Voucher.pi, (C.orig_sound D).pi]
  exact ⟨Tile.Near.pi (fun j => (hv j).1), Finset.sum_le_sum (fun j _ => (hv j).2.1),
    Finset.sum_le_sum (fun j _ => (hv j).2.2)⟩

namespace Track

variable {q : Ink C D} (h : reg.Track a q)
include h

theorem cap_adjust (v : Voucher C R) {B : ℝ} (hv : v.Valid B) :
    cap v (reg.fee a R + v.adjust q) = q.val v.tile := by
  rw [cap, h.adjust v hv, h.fee, map_add, add_assoc]

theorem cap_park (x : Park R) :
    cap (x.voucher C) (reg.rate a x) = q.val (x.tile I K) := by
  rw [h.park, map_add]
  rfl

theorem phi_cap (v : Voucher C R) {B : ℝ} (hv : v.Valid B) (z : ℝ) :
    v.phi a ≤ z ↔ (C.orig D).d a v.tile ≤ cap v z := by
  rw [h.phi v hv]
  exact cap_le_cap.symm

end Track

def pile (v : ∀ j, Voucher C (r j)) (x : ∀ l, Park (s l)) :
    Voucher C (Rack.pi r * Rack.pi s) :=
  (Voucher.pi v).prod (Voucher.pi fun l => (x l).voucher C)

section

variable [Price.ScoreRules] [HeckeWeil.T.WidthRules]
  (v : ∀ j, Voucher C (r j)) {B : J → ℝ}
  (hv : ∀ j, (v j).Valid (B j)) (x : ∀ l, Park (s l))
include hv

theorem pile_valid :
    (pile v x).Valid ((∑ j, B j) + ∑ l, ((s l).drag + (x l).margin)) :=
  valid_prod (valid_pi hv) (valid_pi fun l => (x l).valid C)

theorem Track.pile_bound {q : Ink C D} (h : reg.Track a q) :
    (pile v x).phi a ≤
      (∑ j, (reg.fee a (r j) + (v j).adjust q)) + ∑ l, reg.rate a (x l) := by
  rw [h.phi_cap _ (pile_valid v hv x)]
  refine (h.cover _).trans_eq ?_
  rw [pile, cap_prod, cap_pi, cap_pi]
  simp only [fun j => h.cap_adjust _ (hv j), h.cap_park]
  simp only [Voucher.prod, Voucher.pi, Park.voucher,
    h.sharp.prod, h.sharp.toSound.pi]

end

variable {M : Type 1} {avg : Mean M}
  {Ip : M → Type 1} {Kp : M → Type} [∀ m, Field (Kp m)]
  {parent : ∀ m, Canvas (Ip m) (Kp m)}
  {P : Backdrop} {seed : Pin.Family D}

namespace Edge

structure Request (e : Edge D a avg parent C) where
  R : Rack D
  v : Voucher C R
  vp : ∀ m, Voucher (parent m) R
  toll : ℝ
  ask : e.ask v vp toll

variable {e : Edge D a avg parent C} (p : ∀ m, Ink (parent m) D)

/-- Offered residual. -/
def bid (reg : Registry D) (w : Request e) : ℝ :=
  reg.fee a w.R + (avg.avg (fun m => (w.vp m).adjust (p m)) + w.toll)

def book (reg : Registry D) (e : Edge D a avg parent C) : Book C.U (Market C D) :=
  spanBook (fun w : Request e => token C w.v.tile) (fun w => cap w.v (bid p reg w))

theorem book_mem (reg : Registry D) (w : Request e) :
    (token C w.v.tile,cap w.v (bid p reg w)) ∈ book p reg e :=
  span_mem _ _ w

theorem within (reg : Registry D) (e : Edge D a avg parent C) :
    Within (district C D) (book p reg e) := by
  refine within_span fun w => ?_
  obtain ⟨_,h,_⟩ := e.valid w.ask
  exact district_mem h.1

variable [Price.ScoreRules] [HeckeWeil.T.WidthRules]

theorem pile_bid (hp : ∀ m, reg.Track a (p m))
    (f : J → Request e) (x : ∀ l, Park (s l)) :
    (pile (fun j => (f j).v) x).phi a ≤
      (∑ j, bid p reg (f j)) + ∑ l, reg.rate a (x l) := by
  choose B _ hv using fun j => e.valid (f j).ask
  refine (e.compare _ _ _ (fun j => (f j).ask) x).trans ?_
  let u (j : J) (m : M) := reg.fee a (f j).R + ((f j).vp m).adjust (p m)
  let z := ∑ l, reg.rate a (x l)
  have cmp : avg.avg (fun m => (pile (fun j => (f j).vp m) x).phi a) ≤
      avg.avg (fun m => (∑ j, u j m) + z) := by
    refine avg.mono ?_ ?_ (fun m => (hp m).pile_bound _ (fun j => hv j m) x)
    · exact ⟨_, fun m => (hp m).phi_bd _ (pile_valid _ (fun j => hv j m) x)⟩
    · have b (j) : Mean.Bounded (u j) :=
        .add (.const _) ⟨_, fun m => (hp m).adjust_bd _ (hv j m)⟩
      exact .add (.sum fun j _ => b j) (.const z)
  refine (add_le_add cmp le_rfl).trans_eq ?_
  rw [avg.add, avg.const, avg.sum, add_right_comm, ← Finset.sum_add_distrib]
  exact congrArg (· + z) (Finset.sum_congr rfl fun j _ => by
    simp only [u, avg.add, avg.const, bid, add_assoc])

theorem legal [CharZero K]
    (b : Beacon P seed) (ha : 0 < a) (e : Edge D a avg parent C)
    (hp : ∀ m, b.reg.Track a (p m))
    {q : Ink C D} (hq : b.Works a q) :
    Legal (Beacon.front ha).lower (book p b.reg e ⊔ b.book a C) := by
  refine legal_span_sup fun J L _ _ _ _ f g => ?_
  rw [← token_pi, ← token_pi, ← token_prod, Front.lower_token]
  choose B hv _ using fun j => e.valid (f j).ask
  let x (l : L) := (g l).val.x
  have h := (hq.track.phi_cap _ (pile_valid _ hv x) _).mp (pile_bid p hp f x)
  rw [pile, cap_prod, cap_pi, cap_pi] at h
  refine h.trans (add_le_add le_rfl (Finset.sum_le_sum fun l _ => ?_))
  rw [hq.track.cap_park]
  exact hq.pay (g l).property

end Edge

variable [Price.ScoreRules] [HeckeWeil.T.WidthAPI] [Ink.WitnessAPI]

theorem Beacon.life (b : Beacon P seed) : b.reg.Life P seed where
  start {a} ha {I K _ _ C} hC := b.start ha hC
  contact {a} ha {I K _ _ C} hC {p} hp := b.hit ha hC hp
  step {a} ha {M avg Ip Kp _ parent I K _ _ C} hC e p hp := by
    obtain ⟨q₀,h₀⟩ := b.works ha hC
    obtain ⟨q,hq,pay⟩ := b.extend ha hC le_sup_right (e.legal p b ha hp h₀)
      ((e.within p b.reg).sup (b.within a C))
    refine ⟨q,hq.track,?_⟩
    intro R v vp toll ask
    let w : Edge.Request e := ⟨R,v,vp,toll,ask⟩
    have h : q.val v.tile ≤ cap v (Edge.bid p b.reg w) :=
      pay (AddSubmonoid.mem_sup_left (Edge.book_mem p b.reg w))
    obtain ⟨_,hv,_⟩ := e.valid ask
    rw [← hq.track.cap_adjust v hv, cap_le_cap] at h
    exact (add_le_add_iff_left (b.reg.fee a R)).mp h

theorem transferAPI : TransferAPI where
  create P _ seed := (Beacon.nonempty P seed).elim fun b => ⟨b.reg,b.life⟩

end OAI.NumberTheory.BSD.C02.Registry
