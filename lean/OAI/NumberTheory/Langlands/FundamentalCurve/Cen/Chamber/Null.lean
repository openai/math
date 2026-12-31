module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Arrival
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Ballast
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Effective

/-!
# Exact launches give defect calculus

Adding a profile P of zero reverse cost: the change of chamber value `jump`
(in effective coordinates) is a defect. Thus to prove invariance we will
only have to verify vanishing for isolated challenges!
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

namespace Chamber

variable {T : Room R}

abbrev jump (M : Source s) (P : LProfile G) (b : ℝ) (C : Chamber s T) (a : ℝ) :=
  C.eff M a b P - C.val M a b 0

variable [HighAPI] [ChargeTensorAPI]
  (C : Chamber s T) (hn : T.Neutral)
  {M : Source s} {P : LProfile G} (h : Cost M P 0)
include hn h

lemma toll_flat (a b t : ℝ) :
    C.toll M a (b + P.mass) (float M P t) 0 P.rev =
      (M.k.mult * max t 0) * C.val M a b 0 := by
  have lhs := C.back_toll M a (b + P.mass) (float M P t) 0 P.rev hn
  have rhs := C.back hn M a b 0
  rw [LProfile.rev_zero] at rhs
  refine tendsto_nhds_unique lhs ((rhs.const_mul _).congr (fun z => ?_))
  rw [tandem_free]
  exact (Ballast.flat t z h _ _ _).symm

lemma jump_defect [FocusSlopeAPI] (hs : s.OptimizerLaws) (b : ℝ) :
    Defect (jump (T := T) M P b) := by
  rcases P.moment_nonneg.eq_or_lt with he|hp
  · have hz : jump (T := T) M P b = fun _ _ => 0 := by
      funext C a
      rw [jump, C.eff_same M a b (Same.zero he.symm)]
      simp [eff]
    rw [hz]
    exact ⟨fun _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ => by simp⟩
  choose L hL using fun n => Launch.available M P n hs hp 1
  have hw (n) : (L n).w = (L n).F.mass + P.moment := by rw [hL, one_mul, add_comm]
  refine Launch.difference hn (b + P.mass) L hw (fun C a => C.val M a b 0) ?_
  intro C a n
  rw [show (L n).u = float M P (L n).F.mass by rw [Launch.u, hw],
    C.toll_flat hn h, max_eq_left (L n).pearl.pos.le]


/-- If the second wing is empty, querying at the first sees the second
vertex purely as a flat tensor factor. -/
lemma jump_left (W : Wing s T) (b a : ℝ) :
    jump M P.rev b ⟨W,.empty,∅⟩ a = 0 := by
  let D : Chamber s T := ⟨W,.empty,∅⟩
  have eq (x : Slot s) (Q : LProfile G) (z : TimeGroup G) :
      D.opp x Q z = (W.opp z).tensor (x.kernel (Q.right z)) := by
    simp [D, opp, core, Wing.cut, tensor_cyl]
  rw [jump, sub_eq_zero, eff, LProfile.moment_rev, LProfile.mass_rev]
  refine tendsto_nhds_unique (D.query hn M _ _ _)
    ((D.query hn M a b 0).congr fun z => ?_)
  rw [eq, eq, show LProfile.right 0 z = 0 by ext; rfl, Slot.kernel_zero,
    Sb.tensor_top]
  have hf := Ballast.flat b z h T.space (W.opp z) a
  exact (cap_tRight z T.space (M.seat b).neutral.space (W.opp z) a).trans <|
    by rw [Slot.rank]; exact hf.symm

lemma jump_right (W : Wing s T) (b a : ℝ) :
    jump M P b ⟨.empty,W,∅⟩ a = 0 := by
  let D : Chamber s T := ⟨.empty,W,∅⟩
  have flip : D.flip = ⟨W,.empty,∅⟩ := by simp [D, Chamber.flip, Rim.flip]
  have hz := jump_left hn h W a b
  rw [← flip, jump, eff, LProfile.mass_rev, LProfile.moment_rev, val_flip,
    ← LProfile.rev_zero, val_flip] at hz
  exact hz

end Chamber

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
