module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err.Input
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickBill

/-!
# Listening to the white estimates

Generic high-probability readout interface in the statistical construction
(V.D7). We work from a rule `Hears` for obtaining realization at
`Sample`s (a macro record, parameter batch, parameter in the batch,
and dice) in some filter. Later we establish this rule by Wick estimates.

On deterministic white mask budgets (orders as in `Ledger`), one can
read out whole waves; or **pay** for a recipe, dyad by dyad, after offsets
and cuts (from cancellation and angular division).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Render Ultra Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

-- Internal steps use common package hypotheses.

set_option linter.unusedSectionVars false

variable [Freq] [Later] [PacketAPI] [SliceFeeAPI] [BridgeAPI] {P I : Hy Type}

local notation "N" => Freq.N

/-! ## Masks at exponent prices -/

/-- Mask cost at frequency `α` and price `b` (soft exponents). -/
def MC (m : Family (Mask I)) (x : Bool) (r : Prop) (α : ℝ)
    (f : Family (P → I → Tensor)) (b : ℝ) : Prop :=
  MBill m x r (Npow α) f (Npow b)

abbrev White (r : Prop) (α : ℝ) (f : Family (P → I → Tensor)) (b : ℝ) :=
  MC (mask false) true r α f b

/-- Mask cost on wave and equation. -/
structure MW (d : Hy Core) (m : Family (Mask I)) (x : Bool) (α : ℝ)
    (f : Family (P → I → Tensor)) (b : ℝ) : Prop where
  wave : MC m x True α f (b - α)
  eqn : MC m x True α (fun t k => L d (f t k)) b

/-! ## Coverage criterion -/

/-- Readout surcharge for payment of white estimates.
No surcharge for degree zero (use slices directly). -/
def surcharge : ℕ → ℝ → ℝ
  | 0, _ => 0
  | _+1, α => 1.5 * α

/-- Pay directly. -/
def Met (n : ℕ) (α : ℝ) (f : Family (P → I → Tensor)) (b : ℝ) : Prop :=
  ∃ a, White True α f a ∧ a + surcharge n α + sExp * α ≤ b

/-- Pay directly or with a cut `g` (leaving `h`). -/
def Settled (n : ℕ) (α : ℝ) (f g h : Family (P → I → Tensor)) (b : ℝ) : Prop :=
  Met n α f b ∨

  ∃ a, White True α f a ∧ a + surcharge n α - dExp * α ≤ b ∧
    (0 < α → ∃ c, White True α g (c - α) ∧ White True α h c ∧
      c + surcharge n α + sExp * α ≤ b)

/-- Dyad payment criterion on all of the source `c`, with offsets on `s`. -/
structure Covered (d : Hy Core) (n : ℕ) (c : Family (P → Current I))
    (s : Hy (Finset ℕ)) (b : ℝ) : Prop where
  subset : Ev (s ⊆ blocks N)
  rough : ∃ a, White False 1 (fun t => (c t).raw) a
  meet {i : Hy ℕ} : Ev (i ∈ s) → Met n (level i) (fun t => (c t).due i) b
  settle {i : Hy ℕ} : Dyad i → ¬ Ev (i ∈ s) → rate i ≤ 1 →
    Settled n (rate i)
      (fun t k => lp i ((c t).raw k))
      (fun t => (c t).cut i)
      (fun t => (c t).back d i) b

theorem Dyad.zero : Dyad 0 := Ev.of_forall (Finset.mem_range.mpr (Nat.zero_lt_succ _))

/-! ## Readout rule -/

structure Sample (P : Hy Type) where
  d : Hy Core
  U : Family (P → Parts)
  t : Family P
  g : Family Dice

abbrev Sample.u (x : Sample P) : Hy Parts := x.U x.t

variable {n : ℕ}

abbrev Slots (I : Hy Type) (n : ℕ) :=
  Family (I ≃ (Fin n → NoiseSlot))

variable [∀ [UIdx], Fintype I]

/-- At this sample the readout estimates all follow from white budgets. -/
structure OnAir (x : Sample P) (σ : Slots I n) (f : Family (Parts → I → Tensor)) : Prop where
  crest {r : Prop} {α a : ℝ} :
    White r α (fun t => f (x.U t)) a →
    Crest r α (wickEval σ x.g (f x.u)) (a + 1.5 * α)
  strip {r : Prop} {α a : ℝ} :
    White r α (fun t => f (x.U t)) a →
    Strip r α (wickEval σ x.g (f x.u)) (a + surcharge n α)

/-- For any recipe that respects the exact echo law, we can eventually read it
at samples. We also allow indexing by two auxiliary dyads. -/
def Hears (μ : Filter (Sample P)) (e : Family (Engine NoiseSlot)) : Prop :=
  ∀ {I : Hy Type} [∀ [UIdx], Fintype I] [∀ [UIdx], Nonempty I] {n : ℕ} (σ : Slots I n)
    (f : Family (Core → ℕ → ℕ → Parts → I → Tensor)),
    (∀ [UIdx] d i j m k, e.Law d m k → Links k (f d i j)) →
    ∀ᶠ x in μ, ∀ ⦃i : Hy ℕ⦄, Dyad i → ∀ ⦃j : Hy ℕ⦄, Dyad j →
      OnAir x σ (f x.d i j)

variable {x : Sample P} {σ : Slots I n} {f : Family (Parts → I → Tensor)} {α a b : ℝ}

theorem OnAir.atPrice (h : OnAir x σ f) {r : Prop}
    (hf : White r α (fun t => f (x.U t)) a) (le : a + 1.5 * α ≤ b) :
    Crest r α (wickEval σ x.g (f x.u)) b :=
  (h.crest hf).mono le

theorem OnAir.pay (h : OnAir x σ f) (le : α ≤ 1)
    (hf : Met n α (fun t => f (x.U t)) b) :
    Paid x.d 1 (wickEval σ x.g (f x.u)) b :=
  let ⟨_, cost, fee⟩ := hf
  (h.strip cost).pay le fee

theorem OnAir.settle {g z : Family (Parts → I → Tensor)}
    (hf : OnAir x σ f) (hg : OnAir x σ g) (hz : OnAir x σ z)
    (le : α ≤ 1)
    (hs : Settled n α (fun t => f (x.U t)) (fun t => g (x.U t)) (fun t => z (x.U t)) b)
    (eqn : Ev (∀ u k, z u k = f u k - L x.d (g u k))) :
    Paid x.d 1 (wickEval σ x.g (f x.u)) b := by
  rcases hs with h | ⟨a, cost, fee, rest⟩
  · exact hf.pay le h
  by_cases pos : 0 < α
  · obtain ⟨c, cut, back, cheap⟩ := rest pos
    refine (hf.strip cost).improved pos le ((hg.strip cut).mono ?_)
      ((hz.strip back).congr ?_) ⟨fee,cheap⟩
    · fees
    · filter_upwards [eqn] with _ he
      change _ = _ - L x.d _
      rw [map_wickEval, ← wick_sub]
      exact congrArg _ (funext (he _))
  · exact (hf.strip cost).pay le (by fees [fee, pos])

def Audible (x : Sample P) (σ : Slots I n) (c : Family (Parts → Current I)) : Prop :=
  ∀ ⦃s : Hy (Finset ℕ)⦄ ⦃b : ℝ⦄, Covered x.d n (fun t => c (x.U t)) s b →
    Paid x.d 1 ((c x.u).read σ s x.g) b

theorem audible {c : Family (Parts → Current I)}
    (h : OnAir x σ (fun u => (c u).raw))
    (hd : ∀ ⦃i : Hy ℕ⦄, Dyad i → OnAir x σ (fun u => (c u).due i))
    (hl : ∀ ⦃i : Hy ℕ⦄, Dyad i → OnAir x σ (fun u k => lp i ((c u).raw k)))
    (hc : ∀ ⦃i : Hy ℕ⦄, Dyad i → OnAir x σ (fun u => (c u).cut i))
    (hb : ∀ ⦃i : Hy ℕ⦄, Dyad i → OnAir x σ (fun u => (c u).back x.d i)) :
    Audible x σ c := by
  intro s b book
  obtain ⟨_, rough⟩ := book.rough
  refine .reconstruct (h.strip rough) (by fees) le_rfl book.subset ?_ ?_
  · intro i hi
    have dy := (book.subset.and hi).mono fun h => h.1 h.2
    refine ((hd dy).pay (min_le_right ..) (book.meet hi)).congr ?_
    exact .of_forall (by intro; rw [map_wickEval, ← wick_add]; rfl)
  · exact fun _ hi he le =>
      ((hl hi).settle (hc hi) (hb hi) le (book.settle hi he le) (.of_forall (fun _ _ => rfl))).congr
        (.of_forall (wick_map ..))

def LoudWave (x : Sample P) (σ : Slots I n) (f : Family (Parts → I → Tensor)) : Prop :=
  ∀ ⦃a b : ℝ⦄, MW x.d (mask false) true 1 (fun t => f (x.U t)) a → a + 1.5 ≤ b →
    HardWave x.d (wickEval σ x.g (f x.u)) b

namespace Hears

variable [∀ [UIdx], Nonempty I]
  {μ : Filter (Sample P)} {e : Family (Engine NoiseSlot)}
  (h : Hears μ e) (σ : Slots I n)

include h

theorem many (f : Family (Core → ℕ → Parts → I → Tensor))
    (law : ∀ [UIdx] d i m k, e.Law d m k → Links k (f d i)) :
    ∀ᶠ x in μ, ∀ ⦃i : Hy ℕ⦄, Dyad i → OnAir x σ (f x.d i) :=
  (h σ (fun d i _ => f d i) (fun d i _ => law d i)).mono fun _ hx _ hi => hx hi .zero

theorem one (f : Family (Core → Parts → I → Tensor))
    (law : ∀ [UIdx] d m k, e.Law d m k → Links k (f d)) :
    ∀ᶠ x in μ, OnAir x σ (f x.d) :=
  (h.many σ (fun d _ => f d) (fun d _ => law d)).mono fun _ hx => hx .zero

theorem wave (f : Family (Core → Parts → I → Tensor))
    (law : ∀ [UIdx] d m k, e.Law d m k → Links k (f d)) :
    ∀ᶠ x in μ, LoudWave x σ (f x.d) := by
  filter_upwards [h.one σ f law, h.one σ (fun d u i => L d (f d u i))
    (fun d m k l => (law d m k l).lhs l.echo_L)] with x hf hl

  intro _ _ cost le
  exact ⟨hf.atPrice cost.wave (by fees [le]),
    (hl.atPrice cost.eqn (by fees [le])).congr (.of_forall (wick_map ..))⟩

theorem currents (c : Family (Core → ℕ → Parts → Current I))
    (law : ∀ [UIdx] d i m k, e.Law d m k → Current.Sync k (c d i)) :
    ∀ᶠ x in μ, ∀ ⦃i : Hy ℕ⦄, Dyad i → Audible x σ (c x.d i) := by
  filter_upwards [
    h.many σ (fun d i u => (c d i u).raw)
      (fun d i _ _ l => (law d i _ _ l).raw),
    h σ (fun d i j u => (c d i u).due j)
      (fun d i j _ _ l => (law d i _ _ l).due j),
    h σ (fun d i j u k => lp j ((c d i u).raw k))
      (fun d i j _ _ l => (law d i _ _ l).raw.lp j),
    h σ (fun d i j u => (c d i u).cut j)
      (fun d i j _ _ l => (law d i _ _ l).cut j),
    h σ (fun d i j u => (c d i u).back d j)
      (fun d i j _ _ l => (law d i _ _ l).back l.echo_L j)]
    with x hr hd hl hc hb
  exact fun _ hi => audible (hr hi) (hd hi) (hl hi) (hc hi) (hb hi)

theorem current (c : Family (Core → Parts → Current I))
    (law : ∀ [UIdx] d m k, e.Law d m k → Current.Sync k (c d)) :
    ∀ᶠ x in μ, Audible x σ (c x.d) :=
  (h.currents σ (fun d _ => c d) (fun d _ => law d)).mono fun _ hx => hx .zero

end Hears

/-! ## Certificates for the construction -/

/-- Price sufficient for an interaction with A when there is
still noise after contractions. -/
def soloRate (α : ℝ) := -2.53 + 0.30 * α

/-- Price sufficient for a full contraction against A. -/
def finalRate := -1 - gap / 2

def criticalRate : ℕ → ℝ → ℝ
  | 0, _ => finalRate
  | _+1, α => soloRate α

/-- A deterministic fusion (angular payment) rule for the critical interactions,
with or without contractions, at a batch. -/
def Fusion (d : Hy Core) (δ : ℝ) (e : Family (Engine NoiseSlot))
    (U : Family (P → Parts)) : Prop :=
  ∀ {J I C : Hy Type}
    [∀ [UIdx], Fintype J] [∀ [UIdx], Nonempty J] [Modest J]
    [∀ [UIdx], Fintype I] [∀ [UIdx], Nonempty I] [Modest I]
    [∀ [UIdx], Fintype C] [∀ [UIdx], Nonempty C] [Modest C]
    {w : Family (Wire NoiseSlot J I C)} {m : Family (Mask J)}
    {n : ℕ} {q : Hy ℝ} {α a : ℝ} {f : Family (P → J → Tensor)},
    Ev (w.Oriented (mask false) m (mask false) true true) →
    HasOrder q α → Zone α → MW d m true α f a → a ≤ criticalRate n α →
    Covered d n (fun t => e.interaction N d (U t) w q (f t)) ∅ (target δ)

/-- White wave and equation. -/
abbrev Lead (d : Hy Core) (α : ℝ) (f : Family (P → I → Tensor)) (a : ℝ) :=
  MW d (mask false) true α f a

local notation "K" => NoiseSlot

/-- First chaos, with white and all-out bounds. -/
structure Solo (d : Hy Core) (α : ℝ) (f : Family (P → K → Tensor)) (a b : ℝ) : Prop where
  white : Lead d α f a
  last : MW d (mask true) true α f b

/-- Second chaos, allowing one outgoing noise label. -/
def Duo (d : Hy Core) (α : ℝ) (f : Family (P → K × K → Tensor)) (a : ℝ) :=
  ∀ b c : Bool, (b ≠ true ∨ c ≠ true) → MW d (mask2 b c) true α f a

/-- Third chaos, first label pointing in (others arbitrary). -/
def Trio (d : Hy Core) (α : ℝ) (f : Family (P → K × K × K → Tensor)) (a : ℝ) :=
  ∀ b c : Bool, MW d (mask3 false b c) true α f a

abbrev Turned (d : Hy Core) (α : ℝ) (f : Family (P → K × K × K → Tensor)) (a : ℝ) :=
  MW d (mask3 true false false) true α f a

/-- All the mask prices and payments needed for readout at a batch. -/
structure Concert (d : Hy Core) (δ : ℝ) (e : Family (Engine K))
    (U : Family (P → Parts)) : Prop where
  A : Lead d 1 (fun t => e.A N d (U t)) (-1.5)
  jump : Lead d 1 (fun t k => e.A N d (U t) k - e.A N d 0 k) (-1.5 - δ)
  Z {i : Hy ℕ} : Active i →
    White True (level i) (fun t => e.Z N d (U t) i) (-1.5 - level i - level i)

  zLong {i : Hy ℕ} : Upper i →
    Duo d (level i) (fun t => e.zLong N d (U t) i) (-1.5 - level i)
  H3 : Trio d 1 (fun t => e.H3 N d (U t)) (-1.5 - 0.73)
  H1 : Solo d 1 (fun t => e.H1 N d (U t)) (-2.5 - gap / 2) (-1 - gap / 2)
  V3 {i : Hy ℕ} : Active i →
    Trio d (level i) (fun t => e.V3 N d (U t) i) (-2.5 + 3 * gap)
  V3_turn {i : Hy ℕ} : Active i →
    Turned d (level i) (fun t => e.V3 N d (U t) i) (-2.5 + 3 * gap)
  V1 {i : Hy ℕ} : Active i →
    Solo d (level i) (fun t => e.V1 N d (U t) i) (-2.5 + 3 * gap) (-1 - theta / 8)
  W5 : Lead d 1 (fun t => e.W5 N d (U t)) (-1.5 - 1.19)
  W3 : Lead d 1 (fun t => e.W3 N d (U t)) (-1.5 - 1.19)
  W1 : Lead d 1 (fun t => e.W1 N d (U t)) (-1.5 - 1.19)
  payA : Met 1 1 (fun t => e.seedBill N d (U t)) (target δ)
  payZ : Covered d 2 (fun t => e.zCurrent N d (U t)) (active N) (target δ)
  payH3 : Met 3 1 (fun t => e.hBill3 N d (U t)) (target δ)
  payH1 : Met 1 1 (fun t => e.hBill1 N d (U t)) (target δ)
  payV3 : Covered d 3 (fun t => e.vCurrent3 N d (U t)) (active N) (target δ)

  payV1 : Covered d 1 (fun t => e.vCurrent1 N d (U t)) (active N) (target δ)
  payW5 : Met 5 1 (fun t => e.wBill5 N d (U t)) (target δ)
  payW3 : Met 3 1 (fun t => e.wBill3 N d (U t)) (target δ)
  payW1 : Met 1 1 (fun t => e.wBill1 N d (U t)) (target δ)
  fusion : Fusion d δ e U

/-! ## Critical payments, generically -/

/-- A recipe depending on one more dyad. -/
abbrev Recipe (J : Hy Type) := Family (Core → ℕ → Parts → J → Tensor)

def Behaves (e : Family (Engine K)) {J : Hy Type} (f : Recipe J) : Prop :=
  ∀ [UIdx] d i m k, e.Law d m k → Links k (f d i)

abbrev Sample.fields (x : Sample P) (e : Family (Engine K)) : Hy Scene :=
  e.scene N x.d x.u x.g

namespace Hears

variable {μ : Filter (Sample P)} {e : Family (Engine NoiseSlot)}
    (h : Hears μ e)

include h

theorem contract {J C : Hy Type}
    [∀ [UIdx], Fintype J] [∀ [UIdx], Nonempty J] [Modest J]
    [∀ [UIdx], Nonempty I] [Modest I]
    [∀ [UIdx], Fintype C] [∀ [UIdx], Nonempty C] [Modest C]
    (q : Hy (ℕ → ℝ)) {f : Recipe J} (hf : Behaves e f)
    (σ : Slots I n)
    (w : Family (Wire K J I C)) (m : Family (Mask J))
    (hw : Ev (w.Oriented (mask false) m (mask false) true true)) :
    ∀ᶠ x in μ, ∀ ⦃δ : ℝ⦄, Concert x.d δ e x.U →
      ∀ ⦃i : Hy ℕ⦄, Dyad i → ∀ ⦃α a : ℝ⦄, HasOrder (q i) α → Zone α →
        MW x.d m true α (fun t => f x.d i (x.U t)) a → a ≤ criticalRate n α →
        Paid x.d 1
          ((e.interaction N x.d x.u w (q i) (f x.d i x.u)).read σ ∅ x.g)
          (target δ) := by
  filter_upwards [
    h.currents σ (fun d i u => e.interaction N d u w (q i) (f d i u))
      (fun d i _ _ l => l.interaction N _ _ (hf d i _ _ l))]
    with x hc
  exact fun _ book _ hi _ _ ord zone wave le =>
    hc hi (book.fusion hw ord zone wave le)

variable [WickTheory]

theorem solo (q : Hy (ℕ → ℝ)) (f : Recipe K) (hf : Behaves e f) :
    ∀ᶠ x in μ, ∀ ⦃δ : ℝ⦄, Concert x.d δ e x.U →
      ∀ ⦃i : Hy ℕ⦄, Dyad i → ∀ ⦃α a b : ℝ⦄, HasOrder (q i) α → Zone α →
        Solo x.d α (fun t => f x.d i (x.U t)) a b →
        a ≤ soloRate α → b ≤ finalRate →
        Paid x.d 1 (Q x.d (x.fields e).A (wick1 x.g (f x.d i x.u))) (target δ) := by
  filter_upwards [
    h.contract q hf slots2 Wire.zip (mask false) (.of_forall (Wire.zip_oriented ..)),
    h.contract q hf Engine.slots0 Wire.pair (mask true)
      (.of_forall (Wire.pair_oriented false _ _ _ (fun h => (h rfl).elim)))]
    with x zip pair
  exact fun _ book _ hi _ _ _ ord zone price wa wb =>
    ((zip book hi ord zone price.white wa).add
      (pair book hi ord zone price.last wb)).congr
      (.of_forall (e.critical1 ..).symm)

theorem duo (q : Hy (ℕ → ℝ)) (f : Recipe (K × K)) (hf : Behaves e f) :
    ∀ᶠ x in μ, ∀ ⦃δ : ℝ⦄, Concert x.d δ e x.U →
      ∀ ⦃i : Hy ℕ⦄, Dyad i → ∀ ⦃α a : ℝ⦄, HasOrder (q i) α → Zone α →
        Duo x.d α (fun t => f x.d i (x.U t)) a → a ≤ soloRate α →
        Paid x.d 1 (Q x.d (x.fields e).A (wick2 x.g (f x.d i x.u))) (target δ) := by
  filter_upwards [
    h.contract q hf slots3 Wire.zip (mask false) (.of_forall (Wire.zip_oriented ..)),
    h.contract q hf slots1 (wire12₁ true) (mask2 true false)
      (.of_forall (wire12₁_oriented true true)),
    h.contract q hf slots1 (wire12₁ false) (mask2 false true)
      (.of_forall (wire12₁_oriented false true))]
    with x zip l r
  exact fun _ book _ hi _ _ ord zone price le =>
    ((zip book hi ord zone (price false false (by decide)) le).add
      ((l book hi ord zone (price _ _ (by decide)) le).add
       (r book hi ord zone (price _ _ (by decide)) le))).congr
      (.of_forall (e.critical2 ..).symm)

theorem trio (q : Hy (ℕ → ℝ)) (f : Recipe (K × K × K)) (hf : Behaves e f) :
    ∀ᶠ x in μ, ∀ ⦃δ : ℝ⦄, Concert x.d δ e x.U →
      ∀ ⦃i : Hy ℕ⦄, Dyad i → ∀ ⦃α a : ℝ⦄, HasOrder (q i) α → Zone α →
        Trio x.d α (fun t => f x.d i (x.U t)) a → a ≤ soloRate α →
        (Paid x.d 1 (e.head N x.d x.u x.g (f x.d i x.u)) (target δ) ∨
          Turned x.d α (fun t => f x.d i (x.U t)) a) →
        Paid x.d 1 (Q x.d (x.fields e).A (wick3 x.g (f x.d i x.u))) (target δ) := by
  filter_upwards [
    h.contract q hf slots4 Wire.zip (mask false) (.of_forall (Wire.zip_oriented ..)),
    h.contract q hf slots2 wire13₂head (mask3 true false false)
      (.of_forall wire13₂head_oriented),
    h.contract q hf slots2 (wire13₂rest true) (mask3 false true false)
      (.of_forall (wire13₂rest_oriented true)),
    h.contract q hf slots2 (wire13₂rest false) (mask3 false false true)
      (.of_forall (wire13₂rest_oriented false))]
    with x zip head l r
  intro δ book i hi α a ord zone price le turn
  have tail := (zip book hi ord zone (price false false) le).add
    ((l book hi ord zone (price _ _) le).add (r book hi ord zone (price _ _) le))

  have debt : Paid x.d 1 (e.head N x.d x.u x.g (f x.d i x.u)) (target δ) :=
    turn.elim id fun turn =>
      (head book hi ord zone turn le).congr (.of_forall (e.head_eq ..).symm)
  exact (tail.add debt).congr (.of_forall (sub_eq_iff_eq_add.mp (e.critical3 ..)).symm)

/-! ## Critical payments -/

variable (δ : ℝ)

theorem crossZ :
    ∀ᶠ x in μ, Concert x.d δ e x.U →
      Paid x.d 1 (Q x.d (x.fields e).A
        ((x.fields e).Z N - (x.fields e).r N - (x.fields e).J)) (target δ) := by
  filter_upwards [h.duo (width N) (fun d i u => e.zLong N d u i)
    (fun _ i _ _ l => links (l.zLong N i))] with x hx
  exact fun book => .quadSum Few.upper (.of_forall (e.high_long ..).symm)
    fun _ (hi : Upper _) => hx book hi.active.dyad hi.active.order hi.active.zone
      (book.zLong hi) (by fees [hi.ge] unfolding [soloRate])

theorem crossH :
    ∀ᶠ x in μ, Concert x.d δ e x.U →
      Paid x.d 1 (e.head N x.d x.u x.g (e.H3 N x.d x.u)) (target δ) →
      Paid x.d 1 (Q x.d (x.fields e).A (x.fields e).H) (target δ) := by
  filter_upwards [
    h.solo (fun _ => N) (fun d _ u => e.H1 N d u) (fun _ _ _ _ l => links (l.H1 N)),
    h.trio (fun _ => N) (fun d _ u => e.H3 N d u) (fun _ _ _ _ l => links (l.H3 N))]
    with x h1 h3
  intro book head
  have h1 := h1 book .zero Freq.order .one book.H1 (by fees unfolding [soloRate]) le_rfl
  have h3 := h3 book .zero Freq.order .one book.H3 (by fees unfolding [soloRate]) (.inl head)
  exact (h1.add h3).congr (.of_forall (map_add ..).symm)

theorem crossV :
    ∀ᶠ x in μ, Concert x.d δ e x.U →
      Paid x.d 1 (Q x.d (x.fields e).A ((x.fields e).V N)) (target δ) := by
  filter_upwards [
    h.solo (width N) (fun d i u => e.V1 N d u i) (fun _ i _ _ l => links (l.V1 N i)),
    h.trio (width N) (fun d i u => e.V3 N d u i) (fun _ i _ _ l => links (l.V3 N i))]
    with x h1 h3
  intro book
  refine .quadSum (F := (x.fields e).v) Few.active (.of_forall rfl) fun i (hi : Active i) => ?_
  have price : -2.5 + 3 * gap ≤ soloRate (level i) := by fees [hi.zone] unfolding [soloRate]
  have h1 := h1 book hi.dyad hi.order hi.zone (book.V1 hi) price (by fees unfolding [finalRate])
  have h3 := h3 book hi.dyad hi.order hi.zone (book.V3 hi) price (.inr (book.V3_turn hi))
  exact (h1.add h3).congr (.of_forall (map_add ..).symm)

/-! ## Regular payments and amplitudes -/

omit [WickTheory] in
theorem readA :
    ∀ᶠ x in μ, Concert x.d δ e x.U →
      HardWave x.d (x.fields e).A 0 ∧
      Crest True 1 ((x.fields e).A - (e.scene N x.d 0 x.g).A) (-1 - δ) ∧
      Paid x.d 1 ((x.fields e).debtA N x.d x.u) (target δ) := by
  filter_upwards [
    h.wave slots1 (e.A N) (fun _ _ _ l => links (l.A N)),
    h.one slots1 (fun d u k => e.A N d u k - e.A N d 0 k)
      (fun _ _ _ l => (links (l.A N)).diff_zero),
    h.one slots1 (e.seedBill N) (fun _ _ _ l => l.seedBill N)]
    with x voice jump pay
  exact fun book => ⟨voice book.A (by fees),
    (jump.atPrice book.jump.wave (by fees)).congr (.of_forall (wick_sub ..)),
    (pay.pay le_rfl book.payA).congr (.of_forall (e.read_seedBill ..).symm)⟩

theorem readZ :
    ∀ᶠ x in μ, Concert x.d δ e x.U →
      (∀ ⦃i : Hy ℕ⦄, Active i →
        Crest True (level i) ((x.fields e).z i) (-1.5 - 0.5 * level i)) ∧
      Paid x.d 1 ((x.fields e).debtZ N x.d x.u) (target δ) := by
  filter_upwards [
    h.many slots2 (fun d i u => e.Z N d u i) (fun _ i _ _ l => links (l.Z N i)),
    h.current slots2 (e.zCurrent N) (fun _ _ _ l => l.zCurrent N)]
    with x voice pay
  exact fun book =>
    ⟨fun _ hi => (voice hi.dyad).atPrice (book.Z hi) (by fees),
     (pay book.payZ).congr (.of_forall (e.read_zCurrent ..).symm)⟩

theorem readH :
    ∀ᶠ x in μ, Concert x.d δ e x.U →
      HardWave x.d (x.fields e).H (-0.73) ∧
      Paid x.d 1 ((x.fields e).debtH N x.d x.u) (target δ) := by
  filter_upwards [
    h.wave slots1 (e.H1 N) (fun _ _ _ l => links (l.H1 N)),
    h.wave slots3 (e.H3 N) (fun _ _ _ l => links (l.H3 N)),
    h.one slots1 (e.hBill1 N) (fun _ _ _ l => l.hBill1 N),
    h.one slots3 (e.hBill3 N) (fun _ _ _ l => l.hBill3 N)]
    with x v1 v3 p1 p3
  exact fun book =>
    ⟨.add (v1 book.H1.white (by fees)) (v3 (book.H3 false false) (by fees)),
     ((p1.pay le_rfl book.payH1).add (p3.pay le_rfl book.payH3)).congr
       (.of_forall (e.read_hBill ..).symm)⟩

theorem readV :
    ∀ᶠ x in μ, Concert x.d δ e x.U →
      (∀ ⦃i : Hy ℕ⦄, Active i → Crest True (level i) ((x.fields e).v i) (-1.99)) ∧
      Paid x.d 1 ((x.fields e).debtV N x.d x.u) (target δ) := by
  filter_upwards [
    h.many slots1 (fun d i u => e.V1 N d u i) (fun _ i _ _ l => links (l.V1 N i)),
    h.many slots3 (fun d i u => e.V3 N d u i) (fun _ i _ _ l => links (l.V3 N i)),
    h.current slots1 (e.vCurrent1 N) (fun _ _ _ l => l.vCurrent1 N),
    h.current slots3 (e.vCurrent3 N) (fun _ _ _ l => l.vCurrent3 N)]
    with x v1 v3 p1 p3

  exact fun book =>
    ⟨fun _ hi =>
       .add ((v1 hi.dyad).atPrice (book.V1 hi).white.wave (by fees [hi.zone]))
            ((v3 hi.dyad).atPrice (book.V3 hi false false).wave (by fees [hi.zone])),
     ((p1 book.payV1).add (p3 book.payV3)).congr (.of_forall (e.read_vCurrent ..).symm)⟩

theorem readW :
    ∀ᶠ x in μ, Concert x.d δ e x.U →
      HardWave x.d (x.fields e).W (-1.19) ∧
      Paid x.d 1 ((x.fields e).debtW N x.d x.u) (target δ) := by
  filter_upwards [
    h.wave slots1 (e.W1 N) (fun _ _ _ l => links (l.W1 N)),
    h.wave slots3 (e.W3 N) (fun _ _ _ l => links (l.W3 N)),
    h.wave slots5 (e.W5 N) (fun _ _ _ l => links (l.W5 N)),
    h.one slots1 (e.wBill1 N) (fun _ _ _ l => l.wBill1 N),
    h.one slots3 (e.wBill3 N) (fun _ _ _ l => l.wBill3 N),
    h.one slots5 (e.wBill5 N) (fun _ _ _ l => l.wBill5 N)]
    with x v1 v3 v5 p1 p3 p5
  exact fun book =>
    ⟨.add (.add (v1 book.W1 (by fees)) (v3 book.W3 (by fees))) (v5 book.W5 (by fees)),
     (((p1.pay le_rfl book.payW1).add (p3.pay le_rfl book.payW3)).add
        (p5.pay le_rfl book.payW5)).congr (.of_forall (e.read_wBill ..).symm)⟩

end Hears

/-- Two special payments from launch: mean; and head (derivative of part of mean),
assuming estimates for the realized Z. No probability here. -/
structure Spotlight (ag δ : ℝ) (d : Hy Core) (e : Family (Engine K)) (u : Hy Parts) : Prop where
  mean (g : Family Dice) : CLow N (fog N ag d u) →
    Paid d 1 (fog N ag d u + (e.scene N d u g).M) (target δ)
  head (g : Family Dice) :
    (∀ ⦃i : Hy ℕ⦄, Active i →
      Crest True (level i) ((e.scene N d u g).z i) (-1.5 - 0.5 * level i)) →
    Paid d 1 (e.head N d u g (e.H3 N d u)) (target δ)

/-- High-probability conclusion from deterministic certificates. -/
theorem Hears.readout [WickTheory]
    {μ : Filter (Sample P)} {e : Family (Engine K)}
    (h : Hears μ e)
    {ag δ : ℝ} (ha : GoodAg ag) (hδ : GoodDelta ag δ)
    {op : Hy Divider} (ho : Divider.Good op) :
    ∀ᶠ x in μ, Background x.d → Concert x.d δ e x.U → Spotlight ag δ x.d e x.u →
      Readout ag δ (e.master N) x.d x.u x.g := by
  filter_upwards [
    h.readA δ, h.readZ δ, h.readH δ, h.readV δ, h.readW δ,
    h.crossH δ, h.crossZ δ, h.crossV δ]
    with x a z u v w ch cz cv

  intro hd book light
  exact Engine.readout {
    A := (a book).1
    H := (u book).1
    W := (w book).1
    z hi := (z book).1 hi
    v hi := (v book).1 hi
    mean := light.mean _
    payA := (a book).2.2
    payZ := (z book).2
    payH := (u book).2
    payV := (v book).2
    payW := (w book).2
    crossH := ch book (light.head _ (z book).1)
    crossZ := cz book
    crossV := cv book
  } (a book).2.1 ha hδ hd ho
/-! ## Getting the listening rule from Wick estimates -/

variable [∀ [UIdx], Nonempty P] [∀ [UIdx], Nonempty I]
variable {D : Hy ℝ} {R : Hy ℕ}

variable [MaskTheory] [WickTheory]

theorem White.strip {r : Prop} {f : Family (P → I → Tensor)}
    (h : White r α f a) (t : Family P) (i : Family I) :
    Strip r α (f t i) a :=
  MBill.slip h t i

omit [Freq] in
private theorem wick_zero {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ (Fin 0 → J)) (g : J → ℝ) (f : I → Tensor) :
    wickEval e g f = f (e.symm Fin.elim0) := by
  rw [wickEval_apply, Fintype.sum_eq_single (e.symm Fin.elim0), wickWeight_zero, one_smul]
  exact fun i hi => (hi (e.injective (Subsingleton.elim ..))).elim

theorem OnAir.mk' (h : ∀ ⦃r : Prop⦄ ⦃α a : ℝ⦄,
    White r α (fun t => f (x.U t)) a →
    Crest r α (wickEval σ x.g (f x.u)) (a + 1.5 * α)) :
    OnAir x σ f where
  crest hf := h hf
  strip {r α a} hf := by
    cases n with
    | zero =>
      have price := hf.strip x.t (σ.symm Fin.elim0)
      exact (price.congr (.of_forall (wick_zero ..).symm)).mono (by rw [surcharge, add_zero])
    | succ _ => exact (h hf).strip

variable {G : Hy (Set Core)} {e : Family (Engine NoiseSlot)} {ag δ : ℝ}

abbrev BatchKey (P : Hy Type) : Hy Type := Core × (P → Parts)

/-- Samples in the Gaussian net filter, on the given records
and with batches satisfying echo. We do not restrict for eligibility here. -/
def audience (G : Hy (Set Core)) (R : Hy ℕ) (D : Hy ℝ) (P : Hy Type) :
    Filter (Sample P) :=
  (gaussNet K D (BatchKey P)).bind fun p =>
    principal {x | Ev (p.1.1 ∈ G) ∧ BatchLoops R p.1.2 ∧
      ∃ t : Family P, x = ⟨p.1.1,p.1.2,t,p.2⟩}

omit [∀ [UIdx], Nonempty P] in
theorem eventually_audience {B : Sample P → Prop} :
    (∀ᶠ x in audience G R D P, B x) ↔
    ∀ᶠ p in gaussNet K D (BatchKey P), Ev (p.1.1 ∈ G) → BatchLoops R p.1.2 →
      ∀ t : Family P, B ⟨p.1.1,p.1.2,t,p.2⟩ := by
  rw [audience, eventually_bind]
  simp only [eventually_principal, Set.mem_ofPred_eq]
  exact eventually_congr (.of_forall fun p =>
    ⟨fun h hg hl t => h _ ⟨hg,hl,t,rfl⟩,
     by rintro h _ ⟨hg,hl,t,rfl⟩; exact h hg hl t⟩)

def Speaker (G : Hy (Set Core)) (R : Hy ℕ) (e : Family (Engine K)) : Prop :=
  ∃ n : ℕ, Ev (∀ d ∈ G, ∀ j : ℤ, (R : ℤ) ∣ j → e.Law d n j)

theorem Speaker.hears (sp : Speaker G R e) (hG : Regime G R)
    (hd : Real.log N ≲ max 1 D) (hs : max 1 D ≲ₛ 1) :
    Hears (audience G R D P) e := by
  obtain ⟨n, sp⟩ := sp
  have net : NetSize D (blocks N) :=
    .of_poly hd (blocks_card.mono subpow_le_poly)
  intro I _ _ m σ f law
  refine eventually_audience.mpr ?_
  let g : Family (((BatchKey P × ℕ) × ℕ) → P → I → Tensor) :=
    fun r t => f r.1.1.1 r.1.2 r.2 (r.1.1.2 t)
  filter_upwards [gaussNet.more net (gaussNet.more net
    (gaussNet.mbill hd hs (hG.huge.pos.mono Nat.cast_pos.mp) (hG.small.1.mono subpow_le_poly)
      (card_poly _) σ g))] with p hp
  intro hg hl t i hi j hj
  apply OnAir.mk'
  intro r α a cost
  refine .of_stamp (hp i hi j hj ?_ cost t) (Npow.order _)
    (((Npow.order a).mul ((Npow.order α).rpow 1.5)).congr (by fees))
  intro k s
  obtain ⟨s', hs⟩ : ∃ s' : Family P,
      Ev (p.1.2 s' = scroll (k * R) (p.1.2 s)) :=
    ev_exists'.mp (Ev.mono hl (fun h => h _ (dvd_mul_left _ _) s))
  refine ⟨s', fun u => ?_⟩
  filter_upwards [sp, hg, hs] with _ sp hg hs
  change f _ _ _ (p.1.2 s') u = _
  rw [hs]
  exact law _ _ _ _ _ (sp _ hg _ (dvd_mul_left _ _)) u _

/-- The needed net readout, from echo law and deterministic certificates. -/
theorem Speaker.readout
    (sp : Speaker G R e) (hG : Regime G R)
    (ha : GoodAg ag) (hδ : GoodDelta ag δ) {op : Hy Divider} (ho : Divider.Good op)
    (concert : ∀ ⦃d : Hy Core⦄ ⦃U : Family (P → Parts)⦄, Ev (d ∈ G) →
      Batch d δ U → Concert d δ e U)
    (spotlight : ∀ ⦃d : Hy Core⦄ ⦃u : Hy Parts⦄, Ev (d ∈ G) →
      CanUse d δ u → Spotlight ag δ d e u)
    (hd : Real.log N ≲ max 1 D) (hs : D ≲ₛ 1) :
    ∀ᶠ p in gaussNet K D (BatchKey P),
      Ev (p.1.1 ∈ G) → Batch p.1.1 δ p.1.2 → BatchLoops R p.1.2 →
      ∀ t : Family P, Readout ag δ (e.master N) p.1.1 (p.1.2 t) p.2 := by
  have hp := Hears.readout (sp.hears (P := P) hG hd (.max (.refl _) hs)) ha hδ ho
  filter_upwards [eventually_audience.mp hp] with p hp
  intro hg hb hl t
  exact hp hg hl t (hG.background hg) (concert hg hb) (spotlight hg (hb t))

/-! ## Reduction to batch estimates -/

variable {y : Plan}

structure Ensemble (d : Hy Core) (δ : ℝ) (e : Family (Engine K)) (U : Family (P → Parts)) : Prop where
  concert : Concert d δ e U
  horizontal : Horizontal d δ ((e.troupe d).wave 0) (fun t => e.master N d (U t))
  motion (a x : Bool) : a ≠ x →
    MBill (mask a) x True N (fun t k => move d (Parts.w N (U t)) (e.A N d (U t) k))
      (Npow (-1.5) / N)

theorem Setup.quiet (h : Setup y δ e)
    (impl : ∀ {T₀ : Hy Type} [∀ [UIdx], Nonempty T₀]
      {d : Hy Core} {U : Family (T₀ → Parts)}, Run y δ e d U → Ensemble d δ e U) :
    Quiet y.G y.R y.ag δ (fun d => (e.troupe d).wave) (e.master N) where
  polynomial := h.polynomial
  echo := h.echo
  origin := h.origin
  nudge := by
    intro d d' u g
    exact h.nudge
  horizontal := by
    intro T _ d U hd hu
    exact (impl ⟨⟨h, hd⟩, hu⟩).horizontal
  motion := by
    intro T _ d U hd hu
    exact (impl ⟨⟨h, hd⟩, hu⟩).motion
  readout := by
    intro T _ D
    refine Speaker.readout h.law h.reg h.ag h.pos h.angle ?_ ?_
    · exact fun _ _ hd hu => (impl ⟨⟨h, hd⟩, hu⟩).concert
    · intro d u hd hu
      have v : Visit y δ e d u := ⟨⟨h, hd⟩, hu⟩
      exact ⟨v.mean, v.head⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err
