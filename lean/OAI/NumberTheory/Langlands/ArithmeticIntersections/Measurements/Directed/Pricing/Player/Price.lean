module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.TablesAPI
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop

/-!
# WithBot listing and parallel price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Player

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable {w : World I C H} {L K : Label I} {P : Player w L} {Q : Player w K}

/-- The price is this (finite or bottom) value. -/
def Lists (P : Player w L) (v : WithBot ℝ) : Prop :=
  ∀ z : ℝ, P.Attain z ↔ ↑z ≤ v

def quote (P : Player w L) : WithBot ℝ :=
  sSup {v | ∃ z : ℝ, P.Attain z ∧ v = ↑z}

def Cap (P : Player w L) (x : ℝ) : Prop :=
  ∀ z, P.Attain z → z ≤ x

variable {u v : WithBot ℝ} {x y z : ℝ}

lemma Lists.le (h : P.Lists u) (bound : ∀ z : ℝ, P.Attain z → ↑z ≤ v) : u ≤ v := by
  cases u with
  | bot => exact bot_le
  | coe u => exact bound _ ((h _).mpr le_rfl)

lemma Lists.le_of (h : P.Lists u) (g : Q.Lists v) (k : ∀ z, P.Attain z → Q.Attain z) :
    u ≤ v :=
  h.le fun z hz => (g z).mp (k z hz)

lemma Lists.cap (h : P.Lists u) (k : u ≤ ↑x) : P.Cap x :=
  fun z hz => WithBot.coe_le_coe.mp (((h z).mp hz).trans k)

lemma Lists.cap_iff (h : P.Lists u) : P.Cap x ↔ u ≤ ↑x :=
  ⟨fun k => h.le (fun z hz => WithBot.coe_le_coe.mpr (k z hz)), h.cap⟩

lemma Lists.unique (h : P.Lists u) (g : P.Lists v) : u = v :=
  le_antisymm (h.le_of g fun _ => id) (g.le_of h fun _ => id)

lemma Lists.of_iff (h : P.Lists u) (e : ∀ z, Q.Attain z ↔ P.Attain z) : Q.Lists u :=
  fun z => (e z).trans (h z)

lemma Cap.mono (h : P.Cap x) (le : x ≤ y) : P.Cap y :=
  fun z hz => (h z hz).trans le

lemma Cap.lists (h : P.Cap x) : P.Lists P.quote := by
  let s : Set (WithBot ℝ) := {v | ∃ z : ℝ, P.Attain z ∧ v = ↑z}
  have b : BddAbove s := by
    refine ⟨↑x, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact WithBot.coe_le_coe.mpr (h z hz)
  intro z
  constructor
  · exact fun hz => le_csSup b ⟨z,hz,rfl⟩
  · intro e
    refine attain_of_lower fun t ht => ?_
    by_contra g
    have l : sSup s ≤ ↑t := by
      apply csSup_le'
      rintro _ ⟨_,ha,rfl⟩
      exact WithBot.coe_le_coe.mpr (le_of_not_gt fun f => g (ha.mono f.le))
    exact ht.not_ge (WithBot.coe_le_coe.mp (e.trans l))

lemma lists_of (h : P.Attain x) (g : P.Cap x) : P.Lists ↑x :=
  fun z => ⟨fun hz => WithBot.coe_le_coe.mpr (g z hz),
    fun e => h.mono (WithBot.coe_le_coe.mp e)⟩

lemma Cap.stop (h : P.Cap x) (lt : x < y) : ∃ ε > 0, ¬P.Hit ε y := by
  by_contra! g
  exact lt.not_ge (h y fun ε _ he hu => (g ε he).mono le_rfl hu.le)

/-! ## Parallel -/

variable [TableLaw w]

lemma Attain.par (a : P.Attain x) (b : Q.Attain y) :
    (P.par Q).Attain (x+y) := by
  intro ε z he hz
  obtain ⟨u,hu,g⟩ := exists_between (sub_lt_iff_lt_add.mpr hz)
  have k := TableLaw.par_lo (a (half_pos he) g)
    (b (half_pos he) (show z-u < y by linarith))
  simpa only [add_halves,add_sub_cancel] using k

lemma Attain.par_left (a : (P.par Q).Attain z) (h : Q.Cap y) : P.Attain (z-y) := by
  intro ε x he hx
  obtain ⟨b,hb,hbz⟩ := exists_between (show y < z-x by linarith)
  obtain ⟨δ,hd,hs⟩ := h.stop hb
  obtain ⟨_,v,e,g,k⟩ := TableLaw.par_hi (a (lt_min he hd) (show x+b < z by linarith))
  have hv : v < b := lt_of_not_ge fun le => hs (k.mono (min_le_right ..) le)
  exact g.mono (min_le_left ..) (by linarith)

lemma Cap.par (h : P.Cap x) (g : Q.Cap y) : (P.par Q).Cap (x+y) :=
  fun _ a => sub_le_iff_le_add.mp (h _ (a.par_left g))

lemma Lists.par (h : P.Lists u) (g : Q.Lists v) : (P.par Q).Lists (u+v) := by
  intro z
  constructor
  · intro a
    have bound (x y : ℝ) (hx : u ≤ ↑x) (hy : v ≤ ↑y) : z ≤ x+y :=
      (h.cap hx).par (g.cap hy) z a
    cases u <;> cases v
    · linarith [bound z (-1) bot_le bot_le]
    · rename_i y; linarith [bound (z-y-1) y bot_le le_rfl]
    · rename_i x; linarith [bound x (z-x-1) le_rfl bot_le]
    · exact WithBot.coe_le_coe.mpr (bound _ _ le_rfl le_rfl)
  · cases u <;> cases v <;> try simp only [WithBot.bot_add, WithBot.add_bot, le_bot_iff,
      WithBot.coe_ne_bot, IsEmpty.forall_iff]
    exact fun e => (((h _).mpr le_rfl).par ((g _).mpr le_rfl)).mono (WithBot.coe_le_coe.mp e)

end Player

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
