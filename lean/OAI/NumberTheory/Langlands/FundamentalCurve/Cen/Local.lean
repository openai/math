module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Comparison
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Chamber.Perturb
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Chamber.Invariance

/-!
# Comparing two additions by a common upper profile
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter _root_.Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}
variable [T2Space G] [SecondCountableTopology G]
variable [KernelAPI]

variable [HighAPI] [ChargeTensorAPI] [FocusSlopeAPI]
  (hs : s.OptimizerLaws)
include hs

namespace Chamber

lemma change_cost {M : Source s} {Y : LProfile G} {e : ℝ} (h : Cost M Y e)
    {T : Room R} (hn : T.Neutral) (C : Chamber s T) (P : LProfile G)
    {δ : ℝ} (hd : 0 < δ) (a b : ℝ) :
    (1 - e / δ / δ) * C.eff M a b P ≤ C.eff M (a+δ) (b+(δ+δ)) (P+Y) := by
  have k := (C.absorb P).perturb hn h hd hd (a+P.moment) (b+P.mass) hs
  rw [val_absorb, add_zero, val_absorb] at k
  rw [eff, eff, LProfile.mass_add, LProfile.moment_add,
    show a+δ+(P.moment+Y.moment) = a+P.moment+Y.moment+δ by ring,
    show b+(δ+δ)+(P.mass+Y.mass) = b+P.mass+Y.mass+(δ+δ) by ring]
  exact k

end Chamber

lemma comparison (M : Source s) : Comparison M := by
  rintro T hn C P Q e δ ⟨X,Y,hX,hY,he⟩ hd a b
  rw [← Chamber.invariant hs hX hn C _ _ Q, C.eff_same M _ _ (show Same _ _ from he)]
  exact C.change_cost hs hY hn P hd a b

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
