module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Step
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack.Leap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF

/-!
# Changing between arbitrary pools
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double
open _root_.CategoryTheory CategoryTheory Log Pack
open TwoPack

variable {C : Context} {V : Primary} {P Q R : Pool C}
open Proj.Hom

lemma Step.comp {f : (P.D V).rational ⟶ (Q.D V).rational}
    {g : (Q.D V).rational ⟶ (R.D V).rational}
    (a : Step V P Q f) (b : Step V Q R g) : Step V P R (f ≫ g) where
  jet _ _ := by rw [toFinite_comp, ← Category.assoc, a.jet, b.jet]
  period x h := by rw [toReal_comp, ← Category.assoc, a.period x h, b.period x h]

lemma Step.eq {f g : (P.D V).rational ⟶ (Q.D V).rational}
    (a : Step V P Q f) (b : Step V P Q g) : f = g :=
  toFinite_inj default <| (P.jetD V default).col_ext (fun x => by rw [a.jet, b.jet])

variable (V) {I : Type} (A B R : I → Pool C)

private lemma fresh (d : ∀ i, Disjoint (R i).supp ((A i).supp ∪ (B i).supp)) :
    ∃ f : ∀ i, ((A i).D V).rational ⟶ ((B i).D V).rational,
      C.R.W.plotAQ.Shows (.basic 0)
        (fun i => C.R.paletteAQ.live ((A i).supp ∪ (B i).supp ∪ (R i).supp)) f ∧
      ∀ i, Step V (A i) (B i) (f i) := by
  obtain ⟨f,h,g⟩ := leap C V
  let a (i) : Duo C := ⟨A i,R i,(d i).symm.mono_left Set.subset_union_left⟩
  let b (i) : Duo C := ⟨R i,B i,(d i).mono_right Set.subset_union_right⟩
  refine ⟨fun i => f (a i) ≫ f (b i),
    (h.pull a .rfl ?_).comp (h.pull b .rfl ?_), fun i => (g (a i)).comp (g (b i))⟩
  · exact fun _ => C.R.paletteAQ.live.mono
      (Set.union_subset_union Set.subset_union_left subset_rfl)
  · exact fun _ => C.R.paletteAQ.live.mono (Set.union_subset Set.subset_union_right
      (Set.subset_union_right.trans Set.subset_union_left))

lemma step_all :
    ∃ f : ∀ i, ((A i).D V).rational ⟶ ((B i).D V).rational,
      C.R.W.plotAQ.Shows (.basic 0)
        (fun i => C.R.paletteAQ.live ((A i).supp ∪ (B i).supp)) f ∧
      ∀ i, Step V (A i) (B i) (f i) := by
  choose R d using fun i => Pool.exists_disjoint C ((A i).countable_supp.union (B i).countable_supp)
  choose T k using fun i => Pool.exists_disjoint C
    (((A i).countable_supp.union (B i).countable_supp).union (R i).countable_supp)
  obtain ⟨f,h,g⟩ := fresh V A B R d
  obtain ⟨f',h',g'⟩ := fresh V A B T (fun i => (k i).mono_right Set.subset_union_left)
  obtain rfl : f = f' := funext fun i => (g i).eq (g' i)
  refine ⟨f, ⟨fun i => ?_, h.good⟩, g⟩
  have ht := ((k i).mono_right Set.subset_union_right).symm
  let s := (A i).supp ∪ (B i).supp
  have e : (s ∪ (R i).supp) ∩ (s ∪ (T i).supp) = s := by
    rw [← Set.union_inter_distrib_left, ht.inter_eq, Set.union_empty]
  unfold s at e
  rw [← e]
  change (f i).over (C.R.aqSupport (physical _)).toSubring
  rw [physical_inter, C.R.aqSupport_inter]
  exact fun _ _ => ⟨h.over i _ _, h'.over i _ _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double
