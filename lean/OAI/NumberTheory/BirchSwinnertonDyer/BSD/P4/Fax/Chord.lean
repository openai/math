module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Receiver

/-!
# Polar equations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 Log

variable {R : Realization} [R.World] {α I : Type} {b : Budget α} {B : α → AxBlock ℝ I}
  {U V W Z : Seen R b B}

abbrev Pred (t : Sonde R b B) (V W : Seen R b B) :=
  (T : Obj t.sense.P) → (T ⟶ V t) → (T ⟶ W t) → Prop

variable (u : Boxed U) (v : Boxed V) (w : Boxed W)
  (x : U ⟶ V) (y : U ⟶ W) (t : Sonde R b B)

def Chord (P : Pred t V W) : Prop :=
  ∃ c : Clause v w, c.Holds u x y ∧ ∀ T f g, c.Null f g → P T f g

/-- Finitely many clauses detect the second variable. -/
def Polar : Prop :=
  ∃ (K : Type) (_ : Finite K) (c : K → Clause v w),
    (∀ k, (c k).Holds u x y) ∧
    (∀ (T : Obj t.sense.P) (f : T ⟶ V t) (g : T ⟶ W t),
      (∀ k, (c k).Null f g) → g = 0)


variable {u v w x y t}

lemma Chord.right {z : Boxed Z} (cov : Coverable z)
    {d : W ⟶ Z} (l : w.Lift z d) (h : u.Lift z (y ≫ d)) :
    Chord u v w x y t (fun _ _ g => g ≫ d t = 0) := by
  refine ⟨⟨_,z,cov,0,d,v.lift_zero z,l⟩,?_,fun _ _ _ k => ?_⟩
  · simpa [Clause.Holds]
  · simpa [Clause.Null] using k

lemma Chord.eq {z : Boxed Z} (cov : Coverable z)
    {a : V ⟶ Z} {d : W ⟶ Z} (l : v.Lift z a) (r : w.Lift z d)
    (h : x ≫ a = y ≫ d) :
    Chord u v w x y t (fun _ f g => f ≫ a t = g ≫ d t) := by
  refine ⟨⟨_,z,cov,a,0-d,l,(w.lift_zero z).sub r⟩,?_,fun _ f g k => ?_⟩
  · simpa [Clause.Holds,h] using u.lift_zero z
  · change f ≫ a t + g ≫ (0 - d t) = 0 at k
    simpa [← sub_eq_add_neg,sub_eq_zero] using k


lemma Polar.of_chords {P : Pred t V W} {K : Type} [Finite K] {Q : K → Pred t V W}
    (l : Chord u v w x y t P) (r : ∀ k, Chord u v w x y t (Q k))
    (test : ∀ T f g, P T f g → (∀ k, Q k T f g) → g = 0) :
    Polar u v w x y t := by
  obtain ⟨c,hc,d⟩ := l
  choose a h e using r
  refine ⟨Option K,inferInstance,fun k => k.elim c a,?_,fun T f g n =>
    test _ f g (d _ _ _ (n none)) fun k => e k _ _ _ (n (some k))⟩
  rintro (_|k)
  · exact hc
  · exact h k

def Clause.swap (c : Clause v w) : Clause w v :=
  ⟨_,_,c.cover,c.b,c.a,c.lb,c.la⟩


lemma stereo [Subsingleton α] {l : Addr u} {i : α} {p q : Nat.Primes}
    (tx : Tuned l i v x p) (ty : Tuned l i w y p)
    (a : Polar u v w x y (.mk i q 1)) (b : Polar u w v y x (.mk i q 1)) :
    u.Lift v x := by
  obtain ⟨K,_,c,h,e⟩ := a
  obtain ⟨L,_,d,r,s⟩ := b
  refine listen l i (q := q) (Sum.elim c (fun k => (d k).swap)) tx ty ?_ ?_
  · rintro (k|k)
    · exact h k
    · exact (r k).congr (add_comm ..)
  · intro T f g n
    refine ⟨s _ g f (fun k => ?_),e _ f g (fun k => n (.inl k))⟩
    exact (add_comm ..).trans (n (.inr k))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
