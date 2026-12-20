module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.TicketBid
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.DigitMove
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.ShearRight
import OAI.NumberTheory.HeckeWeil.T.Basic.Norm

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

omit [CharZero K] in
lemma tiny_push {R : Type} [Finite R] (C : Tariff K) {c : ℝ} (hc : 0 ≤ c) :
    Gen.Pushes C (Gen.wire K R 0) (Gen.wire K R 0) c := by
  have center : (Gen.wire K R 0).Centered := by
    intro x hx
    exact .inl (View.supp_atom 0 R hx)
  refine ⟨center, center, (1 : Matrix R R K), ?_, ?_⟩
  · intro y x
    change R at y x
    change C.scalar ((1 : Matrix R R K) y x) ≤ ↑(c - 0 + 0)
    rw [Matrix.one_apply]
    split <;> simp [hc]
  · let := Fintype.ofFinite R
    intro r y
    change R at y
    change (∑ᶠ x : R, (1 : Matrix R R K) y x * _) = _
    simp [finsum_eq_sum_of_fintype,Matrix.one_apply]

lemma Ticket.zero_cost (S : Setup K I) (D : Decor τ) (L : Layout τ) :
    ∃ t : Ticket D K I, t.L = L ∧ t.Valid S 0 := by
  refine ⟨⟨L, Rows.unit I, 1, origin K _, origin K _⟩, rfl,
    zero_lt_one, caged_origin, live_origin, fun c hc => ?_⟩
  exact Eventually.of_forall fun _ => ⟨tiny_push _ hc.le,tiny_push _ hc.le⟩

lemma Caged.pile_pi {ι : Type} [Fintype ι] {L : ι → Layout τ}
    {g : ∀ j, I → Card K D (L j)} (p : ∀ j, Caged S.u (g j)) :
    (Caged.pi p).pile = ∏ j, (p j).pile := by
  have h := congrArg Pile.erase (Scroll.pile_pi (fun j => Scroll.plain (p j)))
  rw [map_prod] at h
  exact h

lemma Bid.pile_prod {ι : Type} (t : Finset ι) (b : ι → Bid s D) :
    (∏ i ∈ t, b i).pile = ∏ i ∈ t, (b i).pile := by
  induction t using Finset.induction_on <;> simp_all

lemma Bid.val_prod {ι : Type} (t : Finset ι) (b : ι → Bid s D) :
    (∏ i ∈ t, b i).val = ∑ i ∈ t, (b i).val := by
  induction t using Finset.induction_on <;> simp_all

namespace Hand

lemma admissible_fin [ScoreAPI] {E : Hand s D} {a : ℝ}
    {α : Type*} (b : α → Bid s D)
    (h : ∀ {n} (x : Fin n → α), E.Safe a (∏ i, b (x i))) :
    E.Admissible a (Set.range b) := by
  rw [admissible_range]
  intro l; rw [← l.ofFn_get,List.map_ofFn,List.prod_ofFn]
  exact h _

/-- Price ready for use and shortening. -/
structure Sealed (E : Hand s D) (A : ℝ) (t : Layout τ → ℝ) : Prop where
  pos : 0 < A
  relay : E.Relay A
  picker : E.Picker
  tax (L : Layout τ) : E.tax L = Money.cast s.u (t L)

structure Cut (S : Setup K I) (D : Decor τ) where
  t : Ticket D K I
  b : ℝ
  c : ℝ
  valid : t.Valid S b
  nn : 0 ≤ b
  lt : b < c

def cutBid (E : Hand s D) (a : ℝ) (t : Layout τ → ℝ) (q : Cut S D) : Bid s D :=
  q.t.bid s (q.t.adjusted E + t q.t.L + cutLoss q.t.L q.c a)

variable [ScoreAPI] [WidthAPI] [GetsAPI] {E F : Hand s D}
  {t : Layout τ → ℝ} {A a : ℝ}

lemma Sealed.price_ticket (e : E.Sealed A t) {q : Ticket D K I} {b : ℝ}
    (valid : q.Valid S b) :
    E.price (q.pile S) = ↑(q.baseCash s + Money.cast s.u (q.adjusted E + t q.L)) := by
  rw [valid.price, e.tax, map_add]

omit [WidthAPI] [GetsAPI] in
lemma floor_change (E : Hand s D) {g : I → Card K D L} (p : Caged S.u g)
    {c : ℝ} (h : ∀ᶠ i in S.u, Gen.Cheaper (S.C i) (D.mark a (g i)) (D.mark A (g i))
      (rent a L - rent A L + c)) :
    E.floor a p.pile ≤ E.floor A p.pile + ↑(Money.cast s.u c) := by
  have q := E.cheaper (p.mark a) (p.mark A) (c := fun _ => rent a L - rent A L + c) h
  rw [floor_mark, floor_mark]
  refine (add_le_add q le_rfl).trans ?_
  rw [Spec.mkMoney_const,map_add,map_sub,
    add_assoc, add_assoc (E.val _), ← WithBot.coe_add, ← WithBot.coe_add]
  exact le_of_eq (congrArg (fun x : Money s.u => _ + (↑x : WithBot (Money s.u))) (by abel))

lemma Sealed.cut_admissible [DigitMove] (e : E.Sealed A t) (ha : 0 < a) (h : a ≤ A) :
    E.Admissible a (Set.range (E.cutBid a t)) := by
  apply admissible_fin
  intro n q
  have p := Caged.pi (fun j => (q j).valid.card_caged)
  let c j := cutLoss (q j).t.L (q j).c a
  have le : E.floor a p.pile ≤ E.floor A p.pile + ↑(Money.cast s.u (∑ j, c j)) := by
    apply E.floor_change
    filter_upwards [eventually_all.mpr fun j => (q j).valid.close _ (q j).lt] with i hi
    exact DigitMove.bound (S.na i) (fun j => (q j).t.H) (fun j => (q j).t.x i)
      (fun j => (q j).nn.trans (q j).lt.le) hi ha h
  have eq : p.pile = ∏ j, (q j).t.pile S := by
    rw [Caged.pile_pi (fun j => (q j).valid.card_caged)]
    exact Finset.prod_congr rfl fun j _ => (q j).valid.pile_eq.symm
  rw [floor_relay e.pos e.relay, eq, price_prod, map_sum, WithBot.coe_sum,
    ← Finset.sum_add_distrib] at le
  rw [Safe,Bid.pile_prod,Bid.val_prod, WithBot.coe_sum]
  refine le.trans (Finset.sum_le_sum fun j _ => ?_)
  rw [e.price_ticket (q j).valid, ← WithBot.coe_add]
  simp [cutBid, Ticket.bid, map_add, c, add_assoc]

def Below (E F : Hand s D) : Prop := ∀ x, E.price x ≤ F.price x

omit [WidthAPI] [GetsAPI] in
lemma Below.tax (h : Below E F) (L : Layout τ) : E.tax L ≤ F.tax L := by
  rw [← WithBot.coe_le_coe, ← price_wire, ← price_wire]
  exact h _

def CutUpper (E F : Hand s D) (a : ℝ) : Prop :=
  ∀ {q : Ticket D K I} {b}, 0 ≤ b → q.Valid S b →
    q.adjusted F ≤ q.adjusted E + cutLoss q.L b a

lemma Sealed.shorten [DigitMove] [FanBound] (e : E.Sealed A t) (ha : 0 < a) (h : a ≤ A) :
    ∃ F, Sealed F a t ∧ Below E F ∧ CutUpper E F a := by
  have fund : ∀ m, Set.range (E.cutBid a t) ⊆ m → Full E a m → Funded m := by
    intro m sub full L
    obtain ⟨q,rfl,p⟩ := Ticket.zero_cost S D L
    exact p.fund full (sub (Set.mem_range_self (f := E.cutBid a t)
      ⟨q,0,1,p,le_rfl,zero_lt_one⟩))
  obtain ⟨F,step,ok⟩ := (e.cut_admissible ha h).extend
    (stage_of_relay ha h e.relay e.picker) fund
  have le : Below E F := step.le
  have cmp (q : Ticket D K I) (b : ℝ) (hb : 0 ≤ b) (p : q.Valid S b) :
      Money.cast s.u (q.adjusted F) + F.tax q.L ≤
        Money.cast s.u (q.adjusted E + t q.L + cutLoss q.L b a) := by
    have cont : Continuous (fun c => cutLoss q.L c a) := by unfold cutLoss; fun_prop
    apply Money.le_of_eps
    intro ε hε
    obtain ⟨c,hc,ch⟩ := ((show ∀ᶠ c in 𝓝[>] b, b < c from self_mem_nhdsWithin).and
      ((cont.tendsto b).mono_left nhdsWithin_le_nhds |>.eventually
        (gt_mem_nhds (lt_add_of_pos_right _ hε)))).exists
    have pay := ok _ (Set.mem_range_self (f := E.cutBid a t) ⟨q,b,c,p,hb,hc⟩)
    change F.price (q.pile S) ≤ ↑(q.baseCash s + Money.cast s.u (q.adjusted E + t q.L + cutLoss q.L c a)) at pay
    rw [p.price,WithBot.coe_le_coe,add_le_add_iff_left] at pay
    refine pay.trans ?_
    rw [← map_add,Money.cast_le,add_assoc (q.adjusted E + t q.L)]
    exact add_le_add le_rfl ch.le
  have tax (L) : F.tax L = Money.cast s.u (t L) := by
    refine le_antisymm ?_ ((e.tax L).ge.trans (le.tax _))
    obtain ⟨q,rfl,p⟩ := Ticket.zero_cost S D L
    have zero (G : Hand s D) : q.adjusted G = 0 := by simpa using p.abs_adjusted G
    simpa [zero,cutLoss] using cmp q 0 le_rfl p
  refine ⟨F, ⟨ha,step.relay,step.picker,tax⟩, le, ?_⟩
  intro q b hb p
  have c := cmp q b hb p
  rwa [tax, ← map_add, Money.cast_le, add_right_comm (q.adjusted E),
    add_le_add_iff_right] at c

omit [WidthAPI] [GetsAPI] in
lemma Below.card (h : Below E F) {g : I → Card K D L} (hg : Caged S.u g) : E.val g ≤ F.val g :=
  h hg.pile

lemma Below.adjusted (h : Below E F) (tax : ∀ L, E.tax L = F.tax L)
    {q : Ticket D K I} {b} (p : q.Valid S b) : q.adjusted E ≤ q.adjusted F := by
  have le := h (q.pile S)
  rwa [p.price,p.price,WithBot.coe_le_coe,tax,add_le_add_iff_left,
    add_le_add_iff_right,Money.cast_le] at le

end Hand

/-- Hands for use at each separation, with cost controlled against a reference hand. -/
structure Wrap (E : Hand s D) where
  hand : ℝ → Hand s D
  direct {J : ℝ} : 0 < J → (hand J).Direct J
  anti {J H : ℝ} : 0 < J → J ≤ H →
    ∀ {L : Layout τ} {g : I → Card K D L}, Caged S.u g →
      (hand H).val g ≤ (hand J).val g
  tax (J : ℝ) (L : Layout τ) : (hand J).tax L = E.tax L
  adj {J : ℝ} (hJ : 0 < J) {q : Ticket D K I} {b : ℝ}
    (hb : 0 ≤ b) (p : q.Valid S b) :
    q.adjusted E ≤ q.adjusted (hand J) ∧
    q.adjusted (hand J) ≤ q.adjusted E + 4 * cutLoss q.L b J

namespace Wrap

variable [ScoreAPI] [WidthAPI] [GetsAPI] [Shear.Estimate] {E : Hand s D}
  {J H : ℝ}

lemma center (w : Wrap E) (hJ : 0 < J) (h : J ≤ H) (g : Reed S D) :
    g.adj (w.hand J) J ≤ g.adj (w.hand H) H + speed g.lay g.b / J := by
  have p := (w.adj hJ g.nonneg (g.valid hJ)).2
  have q := (w.adj (hJ.trans_le h) g.nonneg (g.valid (hJ.trans_le h))).1
  have shear := (g.shear E hJ h).2
  have e : 4 * cutLoss g.lay g.b J + 8*g.b^2/J ≤ speed g.lay g.b/J := by
    unfold cutLoss speed
    rw [← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hJ.le
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg
      (α := ℝ) (Nat.card g.lay.idx))]) (sq_nonneg _)
  change g.adj (w.hand J) J ≤ g.adj E J + 4 * cutLoss g.lay g.b J at p
  change g.adj E H ≤ g.adj (w.hand H) H at q
  linarith

def ribbon (w : Wrap E) : Ribbon s D where
  hand := w.hand
  direct := w.direct
  anti := w.anti
  tax_eq J H L := (w.tax J L).trans (w.tax H L).symm
  center := by
    intro J H L R _ _ y b hJ h hb p
    let g : Reed S D := ⟨L, ⟨R⟩, y, b, hb, p⟩
    change (w.hand J).q J (origin K g.rows) g.y ≤
      (w.hand H).q H (origin K g.rows) g.y + _
    rw [g.q _ hJ, g.q _ (hJ.trans_le h), ← WithBot.coe_add, WithBot.coe_le_coe,
      ← map_add, Money.cast_le]
    exact w.center hJ h g

end Wrap

namespace Hand

variable {E : Hand s D} {A : ℝ} {t : Layout τ → ℝ}

def half (A : ℝ) (n : ℕ) := A / 2^n

lemma half_pos (h : 0 < A) (n : ℕ) : 0 < half A n := by unfold half; positivity

lemma half_succ (n : ℕ) : half A (n+1) = half A n / 2 := by
  rw [half, pow_succ, ← div_div, half]

lemma indices (A : ℝ) :
    ∃ k : ℝ → ℕ,
      (∀ J H, 0 < J → J ≤ H → k H ≤ k J) ∧
      ∀ J, 0 < J → half A (k J) ≤ J ∧ (k J = 0 ∨ J ≤ 2 * half A (k J)) := by
  have t : Tendsto (half A) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have p (J : ℝ) (hJ : 0 < J) : ∃ n, half A n ≤ J :=
    (t.eventually (ge_mem_nhds hJ)).exists
  refine ⟨fun J => if hJ : 0 < J then Nat.find (p J hJ) else 0, ?_, ?_⟩
  · intro J H hJ le
    dsimp
    rw [dite_eq_left hJ,dite_eq_left (hJ.trans_le le)]
    exact Nat.find_min' _ ((Nat.find_spec (p J hJ)).trans le)
  · intro J hJ
    dsimp
    rw [dite_eq_left hJ]
    refine ⟨Nat.find_spec (p J hJ), ?_⟩
    cases e : Nat.find (p J hJ)
    · exact .inl rfl
    · right; rw [half_succ, mul_div_cancel₀ _ (by norm_num)]
      exact (not_le.mp (Nat.find_min (p J hJ) (by omega))).le

variable [ScoreAPI] [WidthAPI] [GetsAPI] [DigitMove] [FanBound]

lemma Sealed.chain (e : E.Sealed A t) :
    ∃ F : ℕ → Hand s D, F 0 = E ∧ (∀ n, Sealed (F n) (half A n) t) ∧
      ∀ n, Below (F n) (F (n+1)) ∧ CutUpper (F n) (F (n+1)) (half A (n+1)) := by
  let X (n : ℕ) := {G : Hand s D // G.Sealed (half A n) t}
  have step (n : ℕ) (x : X n) : ∃ y : X (n+1),
      Below x.val y.val ∧ CutUpper x.val y.val (half A (n+1)) := by
    obtain ⟨y,p,q⟩ := x.property.shorten (half_pos e.pos (n+1))
      (by rw [half_succ]; linarith [half_pos e.pos n])
    exact ⟨⟨y,p⟩,q⟩
  choose f hf using step
  let g := Nat.rec (motive := X) ⟨E,by simpa [half]⟩ f
  exact ⟨fun n => (g n).val, rfl, fun n => (g n).property, fun n => hf n _⟩

lemma Sealed.wrap [SliceAPI] (e : E.Sealed A t) : Nonempty (Wrap E) := by
  obtain ⟨F,zero,ready,link⟩ := e.chain
  obtain ⟨k,anti,scale⟩ := indices A
  have mono {n m : ℕ} (le : n ≤ m) : Below (F n) (F m) :=
    fun x => monotone_nat_of_le_succ (f := fun n => (F n).price x) (fun n => (link n).1 x) le
  have tax (n : ℕ) (L) := ((ready n).tax L).trans (e.tax L).symm
  refine ⟨⟨fun J => F (k J), ?_, ?_, fun J => tax (k J), ?_⟩⟩
  · exact fun hJ => SliceAPI.direct (half_pos e.pos _) (scale _ hJ).1
      (ready _).relay (ready _).picker
  · exact fun hJ h _ _ p => (mono (anti _ _ hJ h)).card p
  · intro J hJ q b hb p
    have le : Below E (F (k J)) := zero ▸ mono (Nat.zero_le _)
    refine ⟨le.adjusted (fun L => (tax _ L).symm) p, ?_⟩
    have est (n : ℕ) : q.adjusted (F n) ≤ q.adjusted E + 2 * cutLoss q.L b (half A n) := by
      induction n with
      | zero =>
        rw [zero]
        exact le_add_of_nonneg_right (by unfold cutLoss; have := half_pos e.pos 0; positivity)
      | succ n ih =>
        refine ((link n).2 hb p).trans ((add_le_add ih le_rfl).trans ?_)
        rw [half_succ]
        unfold cutLoss; exact le_of_eq (by rw [div_div_eq_mul_div]; ring)
    change q.adjusted (F (k J)) ≤ _
    rcases (scale J hJ).2 with h|h
    · rw [h, zero]
      exact le_add_of_nonneg_right (by unfold cutLoss; positivity)
    · refine (est _).trans (add_le_add le_rfl ?_)
      calc
        _ = 4 * cutLoss q.L b (2 * half A (k J)) := by
          unfold cutLoss; rw [← div_div]; ring
        _ ≤ _ := by
          unfold cutLoss
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) hJ h) (by positivity)

end Hand
end OAI.NumberTheory.BSD.RADCOM.Stamp
