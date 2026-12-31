module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Epis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-!
# The two axes on the thin fusion quotient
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

namespace Pad

variable [Ambient R] (ha : Pad A)
include ha
variable (hb : Pad B)
include hb
local notation:max "Sh" => sheet A B
local notation:max "Q₀" => Q A B D
local notation:max "ep" => q A B D
local notation:max "J" => wall A B D
local notation:max "r₀" => m B D


lemma q_res (h : Y ≤ X) (u) (hv : D.mass < v) :
    ep X u v ≫ₐ res A B D X Y u v = (B.T v).obj ◁ₐ A.res X Y u ≫ₐ ep Y u v := by
  refine (ha.proj hb _ _ hv).descend (ha.proj hb _ _ hv) ?_
  unfold sheet
  rw [Bundle.map_tensor, Bundle.map_aid]
  exact (ha.slot.restrict (hb.code (D.mass_pos.trans hv).le D).1 h u).le

lemma q_radA (p X) {u u' : ℝ} (h : u ≤ u') (hv : D.mass < v) :
    ep X u v ≫ₐ radA A B D p X u u' v =
      (B.T v).obj ◁ₐ A.radS p X u u' ≫ₐ ep X u' v := by
  refine (ha.proj hb _ _ hv).descend (ha.proj hb _ _ hv) ?_
  unfold sheet
  rw [Bundle.map_tensor, Bundle.map_aid]
  exact (ha.slot.radix (hb.code (D.mass_pos.trans hv).le D).1 (ha.use p) h X).2.le

lemma wall_radB (p X u) (D : Box L) (hv : 0 ≤ v) (h : v ≤ w) :
    (B.radTG p v w ▷ₐ (A.S X u).gen).pull (wall A B D X u w) = wall A B D X u v := by
  have hp := hb.use p
  unfold wall
  have k := (ha.slot.natural X u).pull (hb.code (hv.trans h) D).1 (hb.valid.neutral hv)
    (u := B.radTG p v w) (Bundle.integral_map ..)
  rw [← k, ← Mor.ker_seq, hb.valid.radT_evG hp D hv h,
    (hb.valid.radSG_iso hp D h).monic.ker_seq]

lemma q_radB (p X u) (hv : D.mass < v) (h : v ≤ w) :
    ep X u v ≫ₐ radB A B D p X u v w =
      B.radT p v w ▷ₐ (A.S X u).obj ≫ₐ ep X u w := by
  refine (ha.proj hb _ _ hv).descend (ha.proj hb _ _ (hv.trans_le h)) ?_
  unfold sheet
  rw [Bundle.map_tensor, Bundle.map_aid, Mor.push_le_iff]
  exact (ha.wall_radB hb p X u D (D.mass_pos.trans hv).le h).ge

lemma wall_cross {j a b} (h : Cross p j X Y a b) (D : Box L) (u) (hv : 0 ≤ v) :
    ((A.amplify (B.T v)).cross p X Y u a b).push
        (P.sp p a b (Sh X u v) (wall A B D X u v)) =
      P.sp p a b (Sh Y u v) (wall A B D Y u v) := by
  have k := ha.slot.cross (hb.code hv D).1 (ha.use p) h u
  unfold Specialization.spTensor at k
  unfold wall sheet PrimePlaces.sp Tape.amplify
  dsimp only
  rw [Mor.seq_push, Mor.seq_push, k, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

omit ha hb in
lemma comp_desc {C : Ac} [Abel C] {X Y Z : C} {f : Mor X Y} (hf : f.Epic)
    {g : Mor X Z} (le : f.ker ≤ g.ker) : f ≫ₐ desc f g = g := by
  rw [desc, dite_eq_left (hf.exists_desc _ le)]
  exact (hf.exists_desc _ le).choose_spec

lemma q_cross {j a b} (h : Cross p j X Y a b) (u) (hv : D.mass < v) :
    (P.reduce p a b).map (ep X u v) ≫ₐ cross A B D p X Y u v a b =
      (A.amplify (B.T v)).cross p X Y u a b ≫ₐ (P.reduce p a b).map (ep Y u v) := by
  have := ha.good p
  unfold PrimePlaces.reduce
  refine comp_desc ((ha.proj hb _ _ hv).win _ _ _) ?_
  rw [Mor.ker_seq, (ha.proj hb X u hv).win_ker (P.spec p),
    (ha.proj hb Y u hv).win_ker (P.spec p), ← Mor.push_le_iff]
  exact (ha.wall_cross hb h D u (D.mass_pos.trans hv).le).le

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
