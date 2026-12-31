module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.MarketBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Raw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Pay

/-!
# Discarding rules API

Zero, erasure and a bounded-slack power domination estimate.
Also: structural isos are free; pricing with slack.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Tensor (Format)
open scoped Ac

lemma loose_of_structural {C : Ac.{0}} [Tensor C] (k : Kit C)
    {X Y : C} {e : IsoA X Y} (h : StructuralIso e) : LooseIso k e := by
  induction h with
  | refl => exact .refl
  | symm _ h => exact h.symm
  | trans _ _ h g => exact h.trans g
  | tensor _ _ h g => exact h.tensor g
  | assoc => exact .assoc
  | braid => exact .braid
  | lunit => exact k.free_lunit _
  | runit => exact k.free_runit _

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]

structure Discard (w : World I C H) : Prop where
  zero : ∀ {A B} {L} [Finite L] {F : Format (H × ℝ) L}, A.Good w.k.good →
    B.Good w.k.good → (market w).val A B F 0 0 = ⊥

  erase : ∀ {A B} {L K} [Finite L] [Finite K] {F : Format (H × ℝ) L} {f},
    Allowed w.k.good A B F 0 f → ∀ {G : Format (H × ℝ) K} (r : L → Option K),
    Erasure F G (fun i => f i ≠ 0) r →
    (market w).val A B G 0 (eraseSum r f) ≤ (market w).val A B F 0 f

  dominance : ∀ (W : Finset (H × ℝ)), ∃ c : ℝ, 0 ≤ c ∧
    ∀ {A B} {L} [Finite L] {F : Format (H × ℝ) L} {f g h},
      Allowed w.k.good A B F 0 f → Allowed w.k.good A B F 0 g → Allowed w.k.good A B F 0 h →
      A.On W → B.On W → F.On W →
      PowerDominated A B F f g h →
      (market w).val A B F 0 h ≤
        max ((market w).val A B F 0 f) ((market w).val A B F 0 g) + ↑c

/-! ## Using the slack theorem -/

abbrev Desk.porch {I H : Type} [Zero H] {L : Label I} (D : Desk (H × ℝ) L) :=
  D.pair (.leaf (0,0) ⊤)

/-- The slack pay coefficient in a market. -/
noncomputable def tariff (g : Gap H) (W : Finset (H × ℝ)) :=
  (Desk.echo W (I := Unit) .one).toll g (0,0)

lemma tariff_nonneg (g : Gap H) (W) : 0 ≤ tariff g W := Desk.wage_nonneg ..

namespace ListedMarket

variable {w : World I C H}
variable (lists : ListedMarket w)
include lists

variable {L : Type} [Finite L] {A B : Ports C}
variable {D : Desk (H × ℝ) (words w.t L)} {F : Format (H × ℝ) L}
variable {f : L → Mor A.obj B.obj} {z ε : ℝ}

lemma le_iff (hf : Allowed w.k.good A B F 0 f) (d : D.Fits F) :
    ↑z ≤ (market w).val A B F 0 f ↔
      ∀ ε u, 0 < ε → u < z → (job w A B f * D.porch.play w).Click ε u := by
  rw [← lists hf d z]
  exact ⟨fun a _ _ h k => (Player.Sim.assoc ..).click (a h k),
    fun a _ _ h k => (Player.Sim.rassoc ..).click (a _ _ h k)⟩

lemma click (hf : Allowed w.k.good A B F 0 f) (d : D.Fits F)
    (hz : ↑z < (market w).val A B F 0 f) (he : 0 < ε) :
    (job w A B f * D.porch.play w).Click ε z := by
  have : ∃ r : ℝ, z < r ∧ ↑r ≤ (market w).val A B F 0 f := by
    generalize (market w).val A B F 0 f = x at hz
    cases x with
    | bot => exact (not_lt_bot hz).elim
    | coe r => exact ⟨r,WithBot.coe_lt_coe.mp hz,le_rfl⟩
  obtain ⟨r,h,k⟩ := this
  exact (lists.le_iff hf d).mp k ε z he h

lemma pay [TableLaw w] (audit : AuditJobs w)
    (hf : Allowed w.k.good A B F 0 f) (d : D.Fits F)
    {W : Finset (H × ℝ)} (a : A.On W) (b : B.On W) (onD : D.On (· ∈ W)) (root : (0,0) ∈ W)
    (c : (job w A B f * D.porch.play w).Click ε z) :
    ↑(z - ε * tariff w.g W) ≤ (market w).val A B F 0 f :=
  (lists hf d _).mp ((audit _ A B a b f).pay root (modest_words ..) onD
    ((Player.Sim.rassoc ..).click c))

end ListedMarket

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
