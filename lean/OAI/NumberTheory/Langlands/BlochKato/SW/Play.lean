module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Trade

/-!
# A wager pays

Local plays: a family of strikes eligible on a measurable part, and
one wager, give recoverable earnings from a desk. Its value at the
spot can be calculated just from spot limits of the replies, pulls and
cost. We only need reactions at fixed rays.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Lab Filter MeasureTheory
open scoped Classical Topology

variable {K P I : Type} {X : K → Type} [∀ k, MeasurableSpace (X k)] {U : UFrame K} {μ : ∀ k, Measure (X k)}
  {A : K → Lab finiteKit} {L : K → I → Lab finiteKit}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Play (A : K → Lab finiteKit) (L : K → I → Lab finiteKit)
    (X : K → Type) (P : Type) where
  N : ℝ
  r : Press P I
  active : ∀ k, Set (X k)
  S : ∀ k, X k → Strike (A k) (L k)

namespace Play

variable (p : Play A L X P) (D : Desk U μ A V)
variable [Fintype I]

structure Valid : Prop where
  active (k) : MeasurableSet (p.active k)
  uniform : Strike.Uniform p.S
  rate : ∀ᶠ k in U.f, ∀ i, D.rate k (L k (p.r.i i)) = p.N
  fit (k x) : x ∈ p.active k → p.r.Valid (p.S k x)
  base (k x) : x ∈ p.active k → (p.S k x).base = D.base k x
  mul (k x) : x ∈ p.active k → (p.S k x).mul = D.mul k x

def target (z : ℝ) (k : K) (x : X k) :=
  if x ∈ p.active k then p.r.tone (p.S k x) z else 0

def Answers (R : ℝ → ∀ k, X k → V) :=
  ∀ z, 0 < z → Calm (R z) ∧ D.Rated z (p.target z) (R z)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
lemma Valid.soft {p : Play A L X P} {D : Desk U μ A V} (h : p.Valid D)
    {z} (hz : 0 < z) : Soft (p.target z) :=
  (h.uniform.tone p.r hz).ite Soft.zero h.active

variable [Fintype P]
  (w : Wager p.r.toHammer V) (R : ℝ → ∀ k, X k → V)

def cost (k : K) (x : X k) := p.r.twice (p.S k x) p.N

def amount (k : K) (x : X k) (i : Bool) :=
  p.r.f.mul (p.r.f.z i) •
    (R (p.r.f.ray i) k x - D.pull (p.r.f.ray i) k x)

def payout (k : K) (x : X k) :=
  if x ∈ p.active k then w.pay (p.amount D R k x) - p.cost k x / 2 else 0

variable {m : Mesh} (b : p.r.f.Both m)

def trade : D.Trade m where
  active := p.active
  twice k x := if x ∈ p.active k then p.cost k x else 0
  target j := p.target j.val
  reply j := R j.val
  bid j k x := if x ∈ p.active k then w.bid b j else 0

variable {p D w R b}

lemma trade_bill (hw : w.Valid) :
    (p.trade D w R b).bill = p.payout D w R := by
  funext k x
  simp only [Desk.Trade.bill, trade, payout]
  by_cases h : x ∈ p.active k
  · simp only [ite_eq_left h]
    rw [hw.bid_payoff]
    rfl
  · simp only [ite_eq_right h]; erw [Bid.payoff_zero]; simp

lemma Valid.payout (h : p.Valid D) (hw : w.Valid) (hr : p.Answers D R) :
    D.Gains (p.payout D w R) := by
  filter_upwards [mem_meshes p.r.f] with m b
  refine ⟨p.trade D w R b, ?_, trade_bill hw⟩
  refine ⟨h.active, (h.uniform.twice p.r p.N).ite (.const _) h.active,
    fun j => h.soft j.pos, fun j => (hr _ j.pos).1,
    fun j => (Calm.const (w.bid b j)).ite (Calm.const _) h.active, ?_,
    fun j => (hr _ j.pos).2, ?_⟩
  · intro k x hx
    change x ∉ p.active k at hx
    simp [trade, hx]
  · filter_upwards [h.rate] with k hk x hx
    change x ∈ p.active k at hx
    simp only [trade, target, ite_eq_left hx]
    rw [← h.base k x hx, ← h.mul k x hx]
    exact (h.fit k x hx).can b _ _ hk

/-- Wager pays at an active dot. Replies and pulls supplied as oriented limits. -/
lemma Valid.hits (h : p.Valid D) (hw : w.Valid) (hr : p.Answers D R)
    (a : U.Spot μ) (ha : ∀ᶠ z in a.f, z.2 ∈ p.active z.1)
    {c} (hc : Tendsto (fun z => p.cost z.1 z.2) a.f (𝓝 c))
    {r s : Bool → V}
    (hr' : ∀ i, Tendsto
      (fun z => p.r.f.mul (p.r.f.z i) • R (p.r.f.ray i) z.1 z.2)
      a.f (𝓝 (r i)))
    (hs : ∀ i, Tendsto
      (fun z => p.r.f.mul (p.r.f.z i) • D.pull (p.r.f.ray i) z.1 z.2)
      a.f (𝓝 (s i)))
    {x : ℝ} (pay : x ≤ w.pay (r - s) - c / 2) :
    D.Hits a x := by
  have d : Tendsto (fun z => p.amount D R z.1 z.2) a.f (𝓝 (r - s)) := by
    refine tendsto_pi_nhds.mpr (fun i => ?_)
    simpa [amount, smul_sub] using (hr' i).sub (hs i)
  have k := (w.continuous_pay.continuousAt.tendsto.comp d).sub (hc.div_const 2)
  refine ⟨_, h.payout hw hr, ?_⟩
  apply le_trans pay
  apply le_of_eq
  symm
  exact a.eval_eq (k.congr' (ha.mono fun z hz => (ite_eq_left hz).symm))

end Play

end OAI.NumberTheory.Langlands.BlochKato.SW
