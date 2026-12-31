module

public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Track
public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Price.PriceLemma
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Thin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Market
import OAI.NumberTheory.Langlands.BlochKato.Convolution.Receipt.Darboux
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Market.MarketSlope
import OAI.Analysis.Langlands.Age.Profile
import OAI.Analysis.Langlands.Age.Pitch
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank

/-!
# Aggregating prices to first order

Purely numerical part of the convolution argument. The geometry will supply

* `Outside`: the loss when projecting off a triangle to a smaller packet,
* `Inside`: local price lower bounds on strips near each location.

Use `Receipt.penalty` (with increasing penalties on size).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Convolution

open ArithmeticIntersections.Packet TimeGroup Set Filter _root_.MeasureTheory
open scoped Pointwise Topology NNReal ENNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] {S : Space}

namespace Mix

variable (M : Mix G S)

/-- Price on the product constraint, as a function of widths. -/
def cost (d e : ℝ) : ℝ :=
  M.L.pay d * (e - M.R.t) + (d - M.L.t) * M.R.pay e

/-- Size of the product constraint, as a function of widths. -/
def bulk (d e : ℝ) : ℝ :=
  M.L.t * e + d * M.R.t - M.L.t * M.R.t

def rate (n : ℝ≥0) : ℝ := ↑n + M.C

end Mix

/-- Cut on which price vanishes and above which there's a uniform
price floor. We'll use neutrality for any cut of zero height supported
away from all marker factors. -/
structure Neutral (M : Mix G S) (X : Cut S) : Prop where
  zero : M.p X = 0
  bid (n) : Price.Bid M.p (M.rate n) X X 0

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem Mix.neutral {M : Mix G S} {h : S.Gauge} (p : Price.Sound M.p h M.u M.C)
    {X} (hx : Apart M.u X) (hx' : h.Flat X) : Neutral M X where
  zero := p.neutral hx hx'
  bid n := p.zero_bid (le_add_of_nonneg_left n.coe_nonneg) hx hx'

/-- Data at width pair (d,e): denominator, product constraint,
triangles. -/
structure Ledger (G : Type) [TopologicalSpace G] [MeasurableSpace G] (S : Space) where
  O : Cut S
  W : Cut S
  tri : Profile G → Cut S

namespace Ledger

open Analysis.Langlands

variable (L : Ledger G S) (M : Mix G S)

def offer (n : ℝ≥0) (f : Profile G) (a : ℝ) : Prop :=
  Price.Bid M.p (M.rate n) L.O (L.W ⊓ L.tri f) a

structure Ready : Prop where
  price : Price.Core M.p
  left : 0 < M.L.d
  right : 0 < M.R.d
  nonneg (k) : 0 ≤ M.size k
  denom : Neutral M L.O
  pair : L.O ≤ L.W
  cost : M.p L.W = M.cost M.L.d M.R.d
  bulk : L.W.rk - L.O.rk = M.bulk M.L.d M.R.d
  tri (f) : L.O ≤ L.tri f
  neutral (f) : Neutral M (L.tri f)
  mono : Monotone L.tri
  sup {f g : Profile G} : f.Jordan → g.Jordan → L.tri (f ⊔ g) = L.tri f ⊔ L.tri g
  market : ∃ N, Market N ∧
    ∀ f, (L.tri f).rk - L.O.rk = N f M.L.d M.R.d

/-- Outside triangle (effective null f), the product constraint
descends to the constraint at reduced widths. -/
def Loss (f : Age G) (d e : ℝ) : Prop :=
  ∃ T, (∀ r : Profile G, (∀ z, r z ≤ f z) → L.tri r ≤ T) ∧
    M.p T = 0 ∧ M.p (L.W ⊔ T) = M.cost d e ∧
    (L.W ⊔ T).rk - T.rk = M.bulk d e

def Outside (U : Age G) : Prop :=
  ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, L.Loss M ((t : ℝ) • U)
    (M.L.d - t * Age.V U) (M.R.d - t * Age.H U)

def LocalBid (k : TimeGroup G) (n : ℝ≥0) (a : ℝ) : Prop :=
  ∀ᶠ s in thin k, L.offer M n s.profile (s.mass * ((n : ℝ) * M.size k + a))

structure Inside (k : TimeGroup G) (v : ℝ) : Prop where
  weak (n : ℝ≥0) : ∀ a < 0, L.LocalBid M k n a
  strong : ∀ a < v + M.C * M.size k, ∀ᶠ n in atTop, L.LocalBid M k n a

variable {L M} {U : Age G}

private theorem Ready.law (h : L.Ready M) (n : ℝ≥0) : Receipt.Law (L.offer M n) where
  zero f := (h.denom.bid n).mono (le_inf h.pair (h.tri f))
  down hb hab := Price.Bid.down hb hab
  mono hfg ha := Price.Bid.mono ha (inf_le_inf le_rfl (h.mono hfg))
  overlap := by
    let d : Profile G →+ ℝ := {
      toFun := fun f => M.rate n * (M.L.d * f.mass + M.R.d * f.moment)
      map_zero' := by simp
      map_add' := by intro f g; rw [Profile.mass_add, Profile.moment_add]; ring
    }
    refine ⟨fun f => M.rate n * ((L.tri f).rk - L.O.rk), d, ?_, ?_⟩
    · intro f g hf hg a b ha hb
      have h0 := (h.neutral (f ⊔ g)).bid n
      unfold offer
      dsimp only
      rw [h.sup hf hg] at h0 ⊢
      refine (h.price.bid_sup (h.neutral f).zero (h.neutral g).zero h0 ha hb).down ?_
      rw [Cut.rk_sup]
      exact le_of_eq (by ring)
    · intro f hf
      obtain ⟨_, hm, ht⟩ := h.market
      simp_rw [ht, mul_div_assoc]
      exact (hm.tendsto_zero hf h.left h.right).const_mul _

private theorem Ready.ceiling (h : L.Ready M) {f d e} (hl : L.Loss M f d e)
    {r : Profile G} (hr : ∀ z, r z ≤ f z) {n a} (ha : L.offer M n r a) :
    a ≤ M.cost M.L.d M.R.d - M.cost d e +
      M.rate n * (M.bulk M.L.d M.R.d - M.bulk d e) := by
  obtain ⟨T, ht, h0, hc, hrk⟩ := hl
  have hs := h.price.submod L.W T
  rw [hc, h.cost, h0, add_zero] at hs
  have hh := (add_le_add le_rfl (ha (inf_le_inf le_rfl (ht _ hr)))).trans hs
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hh
  rw [← h.bulk, ← hrk, Cut.rk_sup]
  linarith only [hh]

variable (M U)

private def liftFee (T : Track G S) : ℝ :=
  (T.d - T.t) * (M.L.μ + M.R.μ) + M.C * T.t

private def charge : ℝ := Age.H U * M.L.t + Age.V U * M.R.t

private def budget : ℝ :=
  Age.H U * M.L.b + Age.V U * M.R.b +
    (Age.H U * liftFee M M.L + Age.V U * liftFee M M.R)

variable {M U}

private theorem Ready.cap (h : L.Ready M) (ho : L.Outside M U)
    (n : ℝ≥0) {r : Profile G} (hr : ∀ z, r z ≤ U z) :
    Receipt.Cap (L.offer M n) r ((n : ℝ) * charge M U + budget M U) := by
  let c := Age.V U * Age.H U * (M.L.μ + M.R.μ)
  have ht : Tendsto (fun t : ℝ≥0 => t * c) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const c
  intro a b ha hb
  rw [← sub_zero ((n : ℝ) * charge M U + budget M U)]
  apply le_of_tendsto_of_tendsto hb (tendsto_const_nhds.sub ht)
  filter_upwards [self_mem_nhdsWithin, ho, ha] with t ht hl ha
  refine (div_le_iff₀ (NNReal.coe_pos.mpr ht)).mpr ?_
  exact (h.ceiling hl (fun z => mul_le_mul_of_nonneg_left (hr z) t.coe_nonneg) ha).trans_eq (by
    dsimp only [Mix.cost, Mix.bulk, Mix.rate, Track.pay, c, charge, budget, liftFee]
    ring)

private theorem affinity (U : Age G) (f : TimeGroup G → ℝ) (a b : ℝ)
    (hf : ∀ k, f k = a + Age.u k * b) :
    Integrable (fun k => f k * U k) (kappa G) ∧
      (∫ k, f k * U k ∂kappa G) = Age.H U * a + Age.V U * b := by
  simp_rw [hf, add_mul, mul_right_comm (Age.u _) b]
  have ha := U.integrable.const_mul a
  have hb := U.integrable_u.mul_const b
  refine ⟨ha.add hb, ?_⟩
  rw [integral_add ha hb, integral_const_mul, integral_mul_const, mul_comm a]
  rfl

private theorem integral_le_pos {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have h : Integrable (fun x => max (f x) 0) μ := hf.pos_part
  apply le_trans (ENNReal.ofReal_le_ofReal (integral_mono hf h (fun _ => le_max_left _ _)))
  rw [ofReal_integral_eq_lintegral_ofReal h (.of_forall fun _ => le_max_right _ _)]
  simp

variable [T2Space G] [SecondCountableTopology G]

private theorem Ready.aggregate (h : L.Ready M) (hu : 0 ≤ U) (ho : L.Outside M U)
    {b : TimeGroup G → ℝ} (hi : ∀ k, L.Inside M k (b k - M.C * M.size k))
    (hb : Integrable (fun k => b k * U k) (kappa G)) :
    (∫ k, b k * U k ∂kappa G) ≤ budget M U := by
  have hc : Measurable M.size :=
    (measurable_const.add (Age.continuous_u.measurable.mul_const _))
  have hv (k) : 0 ≤ U k := Age.le_iff.mp hu k
  obtain ⟨hr, he⟩ := affinity U M.size _ _ (fun k => show M.size k = M.L.t + Age.u k * M.R.t from rfl)
  refine (?_ : 0 ≤ budget M U ∧
    (∫⁻ k, ENNReal.ofReal (b k * U k) ∂kappa G) ≤ ENNReal.ofReal (budget M U)).elim
    (fun h0 hi => (ENNReal.ofReal_le_ofReal_iff h0).mp ((integral_le_pos hb).trans hi))
  refine Receipt.penalty h.law U U.measurable hv (fun j => (U.trunc j).toProfile)
    ?_ ?_ M.size hc h.nonneg hr ?_ ?_ ?_
  · intro k
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |k.1.toAdd|)]
      with j hj
    rw [Age.toProfile_apply (U.compact_trunc _), Age.trunc_apply, ite_eq_left (mem_Icc.mpr (abs_le.mp hj)),
      max_eq_left (hv k)]
  · intro j
    exact Filter.Eventually.mono (U.trunc j).jordan_toProfile fun _ h =>
      h.lowerSemicontinuousAt
  · intro n j
    rw [he]
    apply h.cap ho
    intro k
    rw [Age.toProfile_apply (U.compact_trunc _), Age.trunc_apply]
    exact max_le (by split <;> [exact le_rfl; exact hv k]) (hv k)
  · intro n k a ha
    rw [← add_sub_cancel ((n : ℝ) * M.size k) a]
    exact (hi k).weak n _ (sub_neg.mpr ha)
  · exact .of_forall fun k a ha => (hi k).strong _ (by simpa using ha)

/-- Convolution estimate from the inside and outside comparisons. -/
theorem Ready.bound (h : L.Ready M) (hu : 0 ≤ U) (ho : L.Outside M U)
    {b : TimeGroup G → ℝ} (hi : ∀ k, L.Inside M k (b k + M.pay k))
    (hb : Integrable (fun k => U k * b k) (kappa G)) :
    (∫ k, U k * b k ∂kappa G) ≤ Age.H U * M.L.b + Age.V U * M.R.b := by
  let g k := M.pay k + M.C * M.size k
  obtain ⟨hg, he⟩ := affinity U g (liftFee M M.L) (liftFee M M.R)
    (by intro k; dsimp [g, Mix.pay, liftFee, Mix.size, Mix.width]; ring)
  simp_rw [mul_comm (U _) (b _)] at hb ⊢
  apply le_of_add_le_add_right (a := ∫ k, g k * U k ∂kappa G)
  rw [← integral_add hb hg]
  simp_rw [← add_mul, he]
  apply h.aggregate hu ho _ (by simp_rw [add_mul]; exact hb.add hg)
  intro k
  simpa only [g, ← add_assoc, add_sub_cancel_right] using hi k

end Ledger

end OAI.NumberTheory.Langlands.BlochKato.Convolution
