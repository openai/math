module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Exhaust
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BarInduction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Warp naturality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {A B : Tape P L} {D E : Box L}

open Jet

lemma boxes_induction {H : Profile Unit → Prop} (hl : 0 < L)
    (h : IsClosed {f | H f}) (h0 : H 0) (hb : ∀ X : Box L, H X.profile)
    (hs : ∀ f g, H f → H g → H (f ⊔ g)) (f) : H f := by
  refine Box.cover_induction hl ?_ (fun f g _ => hs f g) f
  intro X g hg
  refine Box.bar_induction ?_ ?_ (fun f g _ _ _ => hs f g) hg
  · exact h.preimage (continuous_id'.inf continuous_const)
  · intro Y _ s hm
    by_cases hx : () ∈ s
    · have e : s = Set.univ := Set.eq_univ_of_forall (fun _ => hx)
      subst s
      exact hb Y
    · have e : s = ∅ := Set.eq_empty_of_forall_notMem (fun _ => hx)
      subst s
      rwa [Box.bar_empty]

namespace Pad

variable [Ambient R] {A' B' : Tape P L}
variable (ha : Pad A) (hb : Pad B) (ha' : Pad A') (hb' : Pad B')
variable (α : Map A A') (β : Map B B')

local notation:max "g" => Bundle.map (A.T u) (A'.T u) (α.tape u)
local notation:max "k" => jetSource (tag A)
local notation:max "k'" => jetSource (tag A')


omit [Ambient R] in
lemma box_map (hu : 0 ≤ u) (X) :
    (g).push (A.evG X u).ker ≤ (A'.evG X u).ker := by
  rw [Mor.push_le_iff,Tape.evG,Tape.evG,← Mor.ker_seq,← Bundle.map_seq,α.ev X hu,
    Bundle.map_seq _ (A.S X u)]

  exact Mor.ker_le_seq ..

include ha ha'

attribute [local instance] RankMetric.orderClosedTopology
lemma kernel_map (hu : 0 ≤ u) (f) :
    (g).push ((k).ker u f) ≤ (k').ker u f := by
  have s : Tape.IsKernel ((k).ker u) A.mult := ha.setup.label.kernel_laws ha.valid hu
  have t : Tape.IsKernel ((k').ker u) A'.mult := ha'.setup.label.kernel_laws ha'.valid hu
  induction f using boxes_induction ha.valid.pos with
  | h => exact isClosed_le ((g).continuous_push.comp s.continuous) t.continuous
  | h0 => rw [t.zero]; exact le_top
  | hb X => rw [ha.ker hu,ha'.ker hu]; exact box_map α hu X
  | hs f y hi hj =>
    rw [s.sup,t.sup]
    exact le_inf (((g).push_mono inf_le_left).trans hi) (((g).push_mono inf_le_right).trans hj)


include hb hb'

lemma warp_map (hu : 0 ≤ u) (hv : 0 ≤ v) (D) :
    ((loom A B u v).map (loom A' B' u v) (β.tape v ⊗ₐ α.tape u)).push
      (warp A B D u v) ≤ warp A' B' D u v := by
  unfold loom warp
  rw [Bundle.map_tensor]
  apply (ha'.sections.le_sections hu (hb'.code hv D).1).mpr
  refine (ha.sections.isSection hu (hb.code hv D).1).map ha.valid.mult_pos ha'.valid.mult_pos
    _ 1 zero_lt_one ?_ (Eventually.of_forall ?_)
  · intro a b
    rw [one_mul]
    exact Mor.gap_push ..
  · intro f z
    unfold KernelSource.test
    rw [hb.act hv,hb'.act hv]
    unfold Sb.boxPlus
    simp only [← Sb.tensor_top, ← Sb.top_tensor, Mor.push_sup, Sb.push_tensor]
    exact sup_le_sup (Sb.tensor_mono (box_map β hv _) le_top)
      (Sb.tensor_mono le_top (ha.kernel_map ha' α hu _))

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
