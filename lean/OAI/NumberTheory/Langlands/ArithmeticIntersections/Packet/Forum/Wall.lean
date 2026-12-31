module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SeatBins
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass

/-!
# Walls absorbing the sale seed
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace Forum

variable (T : Forum G ι S) (p q : Pack) (z : TimeGroup G)

/-- The product of the two active seats. -/
def pulse (j) (s t : Strip G) := T.seat p j s ⊗ᵤ T.seat q j t

/-- A cut that can absorb pulse; bins depth supplied by g. -/
structure Wall (F : Cut S) (g : MP G ι) : Prop where
  flat : ∀ᶠ j in atTop, (T.gauge j).Flat F
  apart : ∀ᶠ t in thin z, ∀ᶠ j in atTop, ∀ᶠ s in thin (1 : TimeGroup G),
    Disjoint (T.pulse p q j s t) F
  bins (i) : Bins (g i) (fun c d =>
    ∀ᶠ t in thin z, ∀ᶠ j in atTop, ∀ᶠ s in thin (1 : TimeGroup G),
      (T.horizon j i c d).cut (T.pulse p q j s t) ≤ (T.horizon j i c d).cut F)

namespace Wall

open Langlands

variable {T p q z} [NoMaxOrder ι]
variable {A B : Cut S} {f g : MP G ι}

theorem inf (x : T.Wall p q z A f) (y : T.Wall p q z B g) :
    T.Wall p q z (A ⊓ B) (f ⊓ g) where
  flat := (x.flat.and y.flat).mono fun _ h => h.1.inf h.2
  apart := x.apart.mono fun _ t => t.mono fun _ j => j.mono fun _ d => d.mono_right inf_le_left
  bins i := by
    refine ((x.bins i).and (y.bins i)).mono fun c d hd k => ?_
    filter_upwards [k.1, k.2] with t u v
    filter_upwards [eventually_gt_atTop i, x.flat, y.flat, u, v] with j e a b u' v'
    rw [(T.exact_horizon e c hd.le).cut_inf a b]
    exact (u'.and v').mono fun _ h => le_inf h.1 h.2

variable [T2Space G] [SecondCountableTopology G]

theorem budget (x : T.Wall p q z A f) {r} (h : r < f.mass) :
    ∀ᶠ t in thin z, ∀ᶠ j in atTop, ∀ᶠ s in thin (1 : TimeGroup G),
      (T.gauge j).Budget r (fun W => W.cut (T.pulse p q j s t) ≤ W.cut A) := by
  let u (k : f.support) := f k
  have m : r < ∑ k, (u k).mass := by
    rw [MP.mass_eq_sum (Finset.Subset.refl _), ← f.support.sum_attach] at h
    simpa using h
  have k : ∀ᶠ w in (thin z).curry (atTop.curry (thin (1 : TimeGroup G))),
      (T.gauge w.2.1).Budget r (fun W => W.cut (T.pulse p q w.2.1 w.2.2 w.1) ≤ W.cut A) := by
    apply T.eventually_budget_family m (i := fun _ => Subtype.val)
    · have e : ∀ᶠ j in atTop, ∀ k : f.support, k.val < j :=
        eventually_all.mpr fun k => eventually_gt_atTop _
      simp only [eventually_curry_iff]
      exact .of_forall fun _ => e.mono fun _ lt => .of_forall fun _ => ⟨lt, Subtype.val_injective⟩
    · intro k
      simp only [eventually_curry_iff]
      exact x.bins k
  simpa only [eventually_curry_iff] using k

end Wall
end Forum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
