module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Crease
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.SectorTwist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Budget.BudgetDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.SatMonoReduce

/-! Vertical fees on guard cuts. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L} [Full B.R]
variable [Fintype G] {s : Shirt Y G} {ι : Type} [Fintype ι]

variable (d : s.Valid) {I K : Box L}

namespace Shirt.Valid

lemma inc_red (v : B.R.Place) (x y w) (l : K ≤ I) :
    (((v.reduce x y).map (d.inc_clean w l).lift)).Monic := by
  have e : (d.inc_clean w l).lift ≫ₐ ((Y.bolt.S I w).sat (s.active I w)).incl =
      ((Y.bolt.S K w).sat (s.active K w)).incl ≫ₐ Y.bolt.res I K w := by
    apply (d.clean K w).map_injective (Y.bolt.S I w)
    rw [Bundle.map_seq _ (d.clean I w),Bundle.map_seq _ (Y.bolt.S K w),
      Bundle.Integral.map_lift]
    erw [(d.rational I w).subbundle_map,(d.rational K w).subbundle_map]
    exact pinch_incl (d.res w l)
  have m := ((d.rational K w).satMono_incl.reduce_monic v x y).seq
    (((Y.valid 1).res_sat w l).reduce_monic v x y)
  rw [←AF.map_seq,←e,AF.map_seq] at m
  intro a b k
  exact m (by rw [Mor.seq_apply,Mor.seq_apply,k])

end Shirt.Valid

lemma rat_inf {A : B.R.Bundle} {κ : Type} [Fintype κ] (X : κ → A.Cut)
    (k : ∀ i, A.Rational (X i)) :
    A.Rational (⨅ i, X i) := by
  classical
  rw [←Finset.inf_univ_eq_iInf]
  generalize (Finset.univ : Finset κ) = u
  induction u using Finset.induction with
  | empty => rw [Finset.inf_empty]; exact A.rational_top
  | insert _ _ _ i => rw [Finset.inf_insert]; exact (k _).inf i

variable [SectorTwist]
omit [Full B.R] in
lemma SectorRay.Good.hem {S : SectorRay B G} (g : S.Good) (x) :
    S.hem (fun _ => x) = (B.prime S.r).twist x :=
  SectorTwist.const g.groups _

namespace Bobbin.Good
variable [ETape.DepthAPI] {b : Bobbin s ι} (h : b.Good)

abbrev add (h : b.Good) (w : ℝ) : w ≤ b.base + w := le_add_of_nonneg_left h.nn

abbrev rise (h : b.Good) (I : Box L) (w) := s.grow s.ray.r I (h.add w)

omit [SectorTwist] in
lemma raise (I w) :
    (b.fabric d I w).Budget (b.fabric d I (b.base+w)) (h.rise I w)
      ((B.prime s.ray.r).twist (I.upperDepth s.ray.r b.base)) := by
  simpa using (d.up s.ray.r (h.add w)).woven d h I

def ribbon (h : b.Good) (I : Box L) (w) :
    Tuck s.ray (d.clean I w) (b.fabric d I (b.base+w)) (h.rise I w) where
  floor _ := -I.upperDepth s.ray.r b.base
  bound := by
    rw [d.ray.hem,Place.twist_neg,neg_neg]
    simpa using (h.enter d I w).budget.seq (h.raise d I w)

variable [∀ i, (s.ray.v i).canSpec.Good]

lemma paid (l : K ≤ I) (w) (k : b.grid.Row) (i)
    {X : (d.clean I w).Cut} (a : X ≤ (s.inc I K w).range)
    (c : ∀ j, X ≤ (s.active I w).incl.pull (side ((b.grid.zip j).blade Y I w) (k j))) :
    (h.ribbon d I w).Pays i X (b.duration K k i - K.upperDepth s.ray.r b.base) := by
  classical
  let V := (d.clean K w)
  let U := (d.clean I w)
  let C := (s.active K w).incl
  let f j := side ((b.grid.zip j).blade Y K w) (k j)
  let Z : V.Cut := ⨅ j, C.pull (f j)
  have inc : V.Integral _ C := ⟨_,(d.rational K w).subbundle_map⟩
  have q : V.Rational Z := rat_inf _ (fun j =>
    inc.budget.rational_pull (by unfold f side; split <;> exact Y.laws.rational ..))
  have cut : X ≤ (s.inc I K w).push Z := by
    rw [←inf_eq_left.mpr a,←Mor.push_pull]
    apply Mor.push_mono
    apply le_iInf
    intro j
    apply le_trans ((s.inc I K w).pull_mono (c j))
    rw [←Mor.seq_pull, Shirt.inc,pinch_incl (d.res _ l),Mor.seq_pull]
    apply Mor.pull_mono
    unfold f side
    split <;> exact (Y.laws.res _ _ _ _ _ l).le
  let F := (s.ray.v i).twist (b.duration K k i)
  have start : q.subbundle.Integral V Z.incl := ⟨_,q.subbundle_map⟩
  have extra : q.subbundle.Budget (b.fabric d K w) Z.incl (-F) := by
    apply h.make
    refine ⟨K,le_rfl,Z.incl ≫ₐ C,F, (Mor.range_seq_le ..).trans (Sb.range_incl ..).le,?_,
      .inr ⟨k,i,rfl,?_⟩,?_⟩
    · rw [ETape.resG,(Y.valid 1).res_self,Bundle.map_aid,Mor.seq_aid]
    · intro j
      rw [Mor.range_seq,Sb.range_incl,Mor.push_le_iff]
      exact iInf_le (fun j => C.pull (f j)) j
    · rw [neg_add_cancel]
      simpa using start.budget.seq inc.budget
  let p := (V.sat Z).incl ≫ₐ (d.inc_clean w l).lift
  have mp : q.subbundle.map U p = Z.incl ≫ₐ s.inc I K w := by
    rw [Bundle.map_seq _ V,q.subbundle_map]
    exact congrArg _ (d.inc_clean w l).map_lift
  let u := K.upperDepth s.ray.r b.base
  let z := Pi.single i (b.duration K k i) - fun _ => u
  have paid : (h.ribbon d I w).Pays i (q.subbundle.map U p).range (z i) := by
    refine Tuck.of_arrow (fun j => ?_) ?_ ?_
    · refine (neg_le_neg (upper_depth s.ray.r l h.nn)).trans ?_
      unfold z
      rw [Pi.sub_apply,sub_eq_add_neg]
      apply le_add_of_nonneg_left
      by_cases k : j = i
      · subst j
        rw [Pi.single_eq_same]
        exact le_max_left ..
      · rw [Pi.single_eq_of_ne k]
    · have e : s.ray.hem (Pi.single i (b.duration K k i)) = F :=
        Twist.ext (manyPath_single ..)
      unfold z
      rw [map_sub,e,d.ray.hem,sub_eq_add_neg,neg_add,neg_neg,mp,Mor.seq_assoc,
        d.grow_inc _ l,←Mor.seq_assoc]
      simpa using (extra.seq (h.raise d _ _)).seq (d.inc _ h l).budget
    · intro x y
      rw [AF.map_seq]
      exact (q.satMono_incl.reduce_monic _ x y).seq (d.inc_red _ _ _ _ l)
  unfold z at paid
  rw [mp,Mor.range_seq,Sb.range_incl,Pi.sub_apply,Pi.single_eq_same] at paid
  exact paid.sub cut

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Good
