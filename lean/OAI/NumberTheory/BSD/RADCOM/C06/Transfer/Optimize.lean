module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Seed
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Rounds
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Pricing
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.API
import OAI.NumberTheory.BSD.RADCOM.C03.NeutralScale
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.MachineMarker
import OAI.NumberTheory.BSD.RADCOM.C06.PP.Cost

/-!
# Convex optimization over states and the hybrid competitors

Competitors may forget all the state except one window, where they
supply a hybrid marker. They do not pay for PP tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet Filter

theorem State.Windows.cash_nonneg [PacketRF.Pricing]
    {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {d : State W P E} {c : ℝ} (h : d.Windows c) (M : Meter W) :
    0 ≤ d.cash M
  | .price s _ hr => (h.basic s).price_nonneg hr
  | .pp t => (d.play M).cost_nonneg t
  | .dummy => le_rfl

namespace Optimize

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
  {E : Curve} {b : Blocks} {M : Meter W} {T : Tower}

/-- Hybrid competitor's ticket. -/
def ticket (b : Blocks) (M : Meter W) (q : PacketRF W P E) : Cash E M.Q
  | .price s r _ => if s = b.s then q.price s r else 0
  | .pp .. | .dummy => 0

theorem ticket_price (q : PacketRF W P E) (b : Blocks) (M : Meter W) {r : PRTest E}
    (hr : r.Valid b.s) :
    ticket b M q (.price b.s r hr) = q.price b.s r := by simp [ticket]

theorem cases_ticket (P : GoodSet) [W.RRegular P] (b : Blocks) (M : Meter W)
    (j : CashIdx E M.Q) :
    (∃ (r : PRTest E) (hr : r.Valid b.s), j = .price b.s r hr) ∨
      ∀ q : PacketRF W P E, ticket b M q j = 0 := by
  cases j with
  | price s r hr =>
    by_cases e : s = b.s
    · subst s
      exact .inl ⟨r,hr,rfl⟩
    · right; simp [ticket, e]
  | pp | dummy => right; intro; rfl

section
variable (P E)

/-- Competitor set. -/
def pool (T : Tower) (b : Blocks) (M : Meter W) : Set (Cash E M.Q) :=
  { x | ∃ (q : PacketRF W P E) (m : MarkMap T (W.R P)),
    q.Basic b.s 1 ∧ b.Hybrid q m ∧ ticket b M q = x }

end

theorem compact [UPTheory] {C : Controls E} (H : Facility W P C)
    {c : ℕ → CashIdx E M.Q} (hc : C.Covered c) :
    Optimization.Compact c (pool P E T b M) := by
  intro ι U _ x hx hb
  choose q m hq hm e using hx
  obtain ⟨L,hL⟩ := H.simple U
  have xp (i) {r : PRTest E} (hr : r.Valid b.s) :
      x i (.price b.s r hr) = (q i).price b.s r := by rw [← e, ticket_price]
  have ctrl : Controlled C U b.s q (fun _ => 1) 1 :=
    ⟨.of_forall hq, tendsto_const_nhds, fun _ hr => by
      obtain ⟨t,ht⟩ := hc.bdd hb hr
      exact ⟨t, ht.mono fun i hi => (xp i (C.valid hr)).symm.trans_le hi⟩⟩
  have res := hL.result ctrl
  refine ⟨_, ⟨_, _, res.basic, hL.markedOn ctrl b.closed (.of_forall hm), rfl⟩, ?_⟩
  intro j t ht
  rcases cases_ticket P b M j with ⟨r,hr,rfl⟩ | zero
  · rw [ticket_price]
    exact res.price hr (ht.mono fun i hi => (xp i hr).symm.trans_le hi)
  · obtain ⟨i,hi⟩ := ht.exists
    rw [← e, zero] at hi
    rw [zero]
    exact hi

theorem convex [PacketRF.Transport] [T.Laws] [W.Scaled] {x y : Cash E M.Q} {a d : ℝ}
    (hx : x ∈ pool P E T b M) (hy : y ∈ pool P E T b M)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (he : a + d = 1) :
    a • x + d • y ∈ pool P E T b M := by
  obtain ⟨q,m,hq,hm,rfl⟩ := hx
  obtain ⟨r,n,hr,hn,rfl⟩ := hy
  obtain ⟨A,rfl⟩ := W.N.exists_rk_eq ha
  obtain ⟨D,rfl⟩ := W.N.exists_rk_eq hd
  have qa := hq.right A
  have rd := hr.right D
  have h := qa.plus rd
  rw [one_mul, one_mul, he] at h
  refine ⟨_, _, h, (hm.right b.closed hq.typed A).plus
    (hn.right b.closed hr.typed D) b.closed qa rd, ?_⟩
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases cases_ticket P b M j with ⟨p,hp,rfl⟩ | zero
  · rw [ticket_price, ticket_price, ticket_price, qa.price_plus rd hp,
      hq.price_right A hp, hr.price_right D hp, mul_comm A.rk, mul_comm D.rk]
  · simp [zero]

theorem dominates [UPTheory] [CashCompact] [PacketRF.Transport] [PacketRF.Pricing]
    [T.Laws] [W.Scaled] {C : Controls E} (H : Facility W P C)
    (hp : PromoAt T W P E b M) :
    ∀ x ∈ attainable W P E M, ∃ y ∈ pool P E T b M, y ≤ x := by
  obtain ⟨c,hc⟩ := C.exists_covered M.Q
  have nn : ∀ x ∈ attainable W P E M, 0 ≤ x := by
    rintro _ ⟨d,hd,rfl⟩
    exact hd.cash_nonneg M
  refine Optimization.dominates (CashCompact.compact M H hc) nn (compact H hc)
    (fun _ _ _ _ => convex) ?_
  intro x hx
  obtain ⟨d,hd,rfl⟩ := hx.mem
  obtain ⟨q,m,hq,hm,h⟩ := hp d hd hx
  refine ⟨_, ⟨q,m,hq,hm,rfl⟩, fun j => ?_⟩
  rcases cases_ticket P b M j with ⟨r,hr,rfl⟩ | zero
  · rw [ticket_price]
    exact h r hr
  · rw [zero]
    exact hd.cash_nonneg M j

end Optimize

theorem optimize [UPTheory] [MachineTheory] [Seed] [CashCompact]
    [PacketRF.Transport] [PacketRF.Pricing] : Optimize where
  optimize := by
    intro T _ W _ _ _ _ _ _ P _ E K b M q good hp init
    obtain ⟨C,H⟩ := MachineTheory.facility W P E good
    obtain ⟨d,hd,hf⟩ := Seed.start H init
    obtain ⟨_, ⟨r,m,hr,hm,rfl⟩, h⟩ :=
      Optimize.dominates H hp _ ⟨d,hd,rfl⟩
    exact ⟨r, m, ⟨hr, (hf b.s).K_nonneg, fun _ hv =>
      (Optimize.ticket_price r b M hv).symm.trans_le
        ((h _).trans ((hf b.s).priceBound hv))⟩, hm⟩

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
