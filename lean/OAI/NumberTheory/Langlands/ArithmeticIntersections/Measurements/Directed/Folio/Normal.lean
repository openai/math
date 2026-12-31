module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.NormalCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic
import Mathlib.Data.Finset.Sort

/-!
# Schedule normalization

Process presentations as in Paper 1 Measurements D. We permit
simultaneous events grouped. One box consumes the group of
inputs (buffer) and emits the group of outputs, also transforming
memory, by an arbitrary morphism. The memory's type before
the first box is the unit; after the last box omitted.
A box can have no inputs or no outputs; in particular
memory-only maps. Use tree tensor products throughout;
`Rewire` picks specific composites of the elementary
rewirings (any are permitted).

`normal_iff`: `Runs` is equivalent to this, and we can even
get *one* schedule working for all `Runs` presentations on
the given external ports. In particular this covers taking
sums of flat entries, or tensors with many flat entries, in
a common time order.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open scoped Ac IsoA
open Pricing.Caps

variable {C : Ac.{0}} [Tensor C]

/-- Schedule: box times, and division of ports at each box,
taking the corresponding time. Times nondecreasing. -/
inductive Plan : Ports C → Ports C → ℝ → Type
  | last {P Q t} (i : Each P (· = t)) (o : Each Q (· = t)) : Plan P Q t
  | cons {P Q I J X Y t r e d}
    (tr : t ≤ r) (i : Each I (· = t)) (o : Each J (· = t))
    (inp : Rewire P (I ⊗ₚ X) e)
    (out : Rewire Q (J ⊗ₚ Y) d)
    (tail : Plan X Y r) : Plan P Q t

variable {P Q : Ports C} {t : ℝ}

namespace Plan

/-- Schedule realizes f starting at memory M. -/
def Weave {P Q : Ports C} {t : ℝ} (plan : Plan P Q t) :
    (M : C) → Mor (M ⊗ₒ P.obj) Q.obj → Prop :=
  match plan with
  | .last .. => fun _ _ => True
  | @Plan.cons _ _ _ _ I J X Y _ _ e d _ _ _ _ _ tail => fun M f =>
    ∃ (N : C) (p : Mor (M ⊗ₒ I.obj) (J.obj ⊗ₒ N)) (q : Mor (N ⊗ₒ X.obj) Y.obj),
      ((regroup e).inv ≫ₐ f ≫ₐ d.hom) = stage p q ∧ tail.Weave N q

/-- Schedule realizes f (start at unit). -/
def Does (plan : Plan P Q t) (f : Mor P.obj Q.obj) : Prop :=
  plan.Weave (tUnit C) ((tLUnit _).hom ≫ₐ f)

lemma run_mem (plan : Plan P Q t) {M : C} {f} (h : plan.Weave M f) :
    Runs (.leaf M t ⊗ₚ P) Q f := by
  induction plan generalizing M with
  | last i o =>
    refine .forward ?_
    rintro (_|k) j
    · exact (o j).ge
    · exact (i k).le.trans (o j).ge
  | @cons P Q I J X Y t r e d tr i o inp out tail ih =>
    rw [Weave] at h
    obtain ⟨N,p,q,eq,u⟩ := h
    have b : Runs (.leaf M t ⊗ₚ I) (J ⊗ₚ .leaf N r) p := by
      refine .forward ?_
      rintro (_|k) (j|_)
      · exact (o j).ge
      · exact tr
      · exact (i k).le.trans (o j).ge
      · exact (i k).le.trans tr
    have s : Runs ((.leaf M t ⊗ₚ I) ⊗ₚ X) (J ⊗ₚ Y) (stage p q) :=
      (b.tensor (.id _)).seq (.seq (.rewire (.assoc ..)) (.tensor (.id _) (ih u)))
    have a : Rewire (.leaf M t ⊗ₚ P) ((.leaf M t ⊗ₚ I) ⊗ₚ X) (regroup e) :=
      .trans (.tensor (.refl _) inp) (.symm (.assoc ..))
    rw [← eq] at s
    have post : Runs (J ⊗ₚ Y) Q d.inv := .rewire out.symm
    simpa only [Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid,IsoA.hom_inv_seq] using
      (Runs.rewire a).seq (s.seq post)

private lemma start (t : ℝ) (f : Mor P.obj Q.obj) :
    Runs (.leaf (tUnit C) t ⊗ₚ P) Q ((tLUnit _).hom ≫ₐ f) ↔ Runs P Q f := by
  have a : Runs .one (.leaf (tUnit C) t) (aid _) := .forward fun i => i.elim
  have b : Runs (.leaf (tUnit C) t) .one (aid _) := .forward fun _ i => i.elim
  constructor
  · intro h
    have u : Runs P (.one ⊗ₚ P) (tLUnit _).inv := .rewire (.symm (.lunit _))
    simpa using u.seq ((a.tensor (.id P)).seq h)
  · intro h
    simpa using (b.tensor (.id P)).seq ((Runs.rewire (.lunit _)).seq h)

lemma run (plan : Plan P Q t) {f} (h : plan.Does f) : Runs P Q f :=
  (start t _).mp (plan.run_mem h)

private lemma times {l : List ℝ} {r} (s : (t::r::l).Pairwise (· < ·))
    (h : Each P (· ∈ t::r::l)) :
    Each (splitAt r P).early (· = t) ∧ Each (splitAt r P).late (· ∈ r::l) := by
  obtain ⟨a,b⟩ := each_split r h
  have v := List.pairwise_cons.mp s
  constructor
  · intro i
    have w := (split_right r P).early i
    rcases List.mem_cons.mp (a i) with e | e
    · exact e
    rcases List.mem_cons.mp e with e | e
    · exact (w.ne e).elim
    · exact (w.asymm ((List.pairwise_cons.mp v.2).1 _ e)).elim
  · intro i
    have w := (split_right r P).late i
    rcases List.mem_cons.mp (b i) with e | e
    · rw [e] at w
      exact ((v.1 r (List.mem_cons_self ..)).not_ge w).elim
    · exact e

private lemma complete_aux (l : List ℝ) (s : (t::l).Pairwise (· < ·))
    (a : Each P (· ∈ t::l)) (b : Each Q (· ∈ t::l)) :
    ∃ plan : Plan P Q t, ∀ {M f}, Runs (.leaf M t ⊗ₚ P) Q f → plan.Weave M f := by
  induction l generalizing t P Q with
  | nil =>
    refine ⟨.last (fun i => List.mem_singleton.mp (a i))
      (fun j => List.mem_singleton.mp (b j)), ?_⟩
    intro _ _ _
    erw [Weave]
    trivial
  | cons r l ih =>
    have v := List.pairwise_cons.mp s
    have tr := v.1 r (List.mem_cons_self ..)
    obtain ⟨i,k⟩ := times s a
    obtain ⟨j,w⟩ := times s b
    obtain ⟨tail,u⟩ := ih v.2 k w
    refine ⟨.cons tr.le i j (split_right r P).rewire (split_right r Q).rewire tail, ?_⟩
    intro M f z
    obtain ⟨N,p,q,e,h⟩ := split_memory r tr z
    rw [Weave]
    exact ⟨N,p,q,e,u h⟩

private lemma complete (P Q : Ports C) :
    ∃ t, ∃ plan : Plan P Q t, ∀ f, Runs P Q f → plan.Does f := by
  let z := insert (0 : ℝ) (Finset.univ.image P.time ∪ Finset.univ.image Q.time)
  have s := z.sortedLT_sort.pairwise
  have a : Each P (· ∈ z.sort (· ≤ ·)) := by
    intro i
    simp only [z,Finset.mem_sort,Finset.mem_insert,Finset.mem_union,Finset.mem_image]
    exact Or.inr (Or.inl ⟨i,Finset.mem_univ _,rfl⟩)
  have b : Each Q (· ∈ z.sort (· ≤ ·)) := by
    intro j
    simp only [z,Finset.mem_sort,Finset.mem_insert,Finset.mem_union,Finset.mem_image]
    exact Or.inr (Or.inr ⟨j,Finset.mem_univ _,rfl⟩)
  have ne : (0 : ℝ) ∈ z.sort (· ≤ ·) := by simp [z]
  cases h : z.sort (· ≤ ·) with
  | nil => simp [h] at ne
  | cons t l =>
    rw [h] at s a b
    obtain ⟨plan,u⟩ := complete_aux l s a b
    exact ⟨t,plan,fun f w => u ((start t f).mpr w)⟩

end Plan

theorem normal_iff (P Q : Ports C) :
    ∃ t, ∃ plan : Plan P Q t, ∀ f, Runs P Q f ↔ plan.Does f := by
  obtain ⟨t,plan,v⟩ := Plan.complete P Q
  exact ⟨t,plan,fun f => ⟨v f,plan.run⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
