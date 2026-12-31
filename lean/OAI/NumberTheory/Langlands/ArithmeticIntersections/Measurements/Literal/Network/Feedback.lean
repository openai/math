module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Reader.Law.Control
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network.Flight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network.Partition

/-!
# The memory through a cut
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network


open OC Filter
open Classical

variable {s : Scale}
variable {F : Type} [CommRing F] {p : Budget s F}
variable {A B A' B' C : Bundle s}
variable {Z X : Bundle s}

def ReturnsVia (p : Budget s F) (A B Z : Bundle s)
    (f : Block F (A ⊗ᵦ Z.opp) (B ⊗ᵦ Z)) : Prop :=
  ∃ (M : Bundle s) (g : Block F A (M ⊗ᵦ Z)) (h : Block F (M ⊗ᵦ Z) B),
    Runs p A _ g ∧ Runs p _ B h ∧
    ∀ k b z a w, f k (b,z) (a,w) = ∑ᶠ m, h k b (m,w) * g k (m,z) a

lemma sum_prod {I J : Type} [Finite I] [Finite J] (f : I × J → F) :
    ∑ᶠ z, ∑ᶠ m, f (m,z) = ∑ᶠ i, f i := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simp only [finsum_eq_sum_of_fintype,Fintype.sum_prod_type_right]

namespace ReturnsVia

variable {f : Block F (A ⊗ᵦ Z.opp) (B ⊗ᵦ Z)}

lemma returns (h : ReturnsVia p A B Z f) : Returns p A B Z f := by
  obtain ⟨_,_,_,a,b,h⟩ := h
  exact ⟨_,_,_,a.allowed,b.allowed,.of_forall h⟩

lemma feed (h : ReturnsVia p A B Z f) :
    Runs p A B (fun k b a => ∑ᶠ z, f k (b,z) (a,z)) := by
  obtain ⟨_,_,_,a,b,h⟩ := h
  refine (a.seq b).congr (.of_forall fun _ _ _ => ?_)
  simp only [h]
  exact (sum_prod _).symm

lemma pull (h : ReturnsVia p A B Z f) (i : Route A' A) (j : Route B' B) {g}
    (eq : ∀ k b z a w, g k (b,z) (a,w) = f k (j.row k b,z) (i.row k a,w)) :
    ReturnsVia p A' B' Z g := by
  obtain ⟨_,_,_,a,b,h⟩ := h
  exact ⟨_,_,_,a.pull i (.refl _),b.pull (.refl _) j,fun _ _ _ _ _ => (eq ..).trans (h ..)⟩

/-- The two layers, joined by internal signal X, with Z exposed only as
output of the first and input of the second. -/
lemma join {f g}
    (h : Runs p A ((B ⊗ᵦ Z) ⊗ᵦ X) f)
    (i : Runs p ((A' ⊗ᵦ Z.opp) ⊗ᵦ X) B' g) :
    ReturnsVia p (A ⊗ᵦ A') (B' ⊗ᵦ B) Z
      (fun k b a => ∑ᶠ x, g k b.1.1 ((a.1.2,a.2),x) * f k ((b.1.2,b.2),x) a.1.1) := by
  let M := (B ⊗ᵦ A') ⊗ᵦ X
  let d (k) (m : (M ⊗ᵦ Z).Row k) (a : (A ⊗ᵦ A').Row k) :=
    f k ((m.1.1.1,m.2),m.1.2) a.1 * if m.1.1.2 = a.2 then 1 else 0
  let u (k) (b : (B' ⊗ᵦ B).Row k) (m : (M ⊗ᵦ Z).Row k) :=
    (if b.2 = m.1.1.1 then 1 else 0) * g k b.1 ((m.1.1.2,m.2),m.1.2)
  have idrun (C : Bundle s) : Runs p C C (fun _ b a => if b = a then 1 else 0) :=
    (Free.delta C).runs.rescore C.scores C.scores
  refine ⟨M,d,u,?_,?_,?_⟩
  · let e : Iso (M ⊗ᵦ Z) (((B ⊗ᵦ Z) ⊗ᵦ X) ⊗ᵦ A') :=
      (last ..).trans ((Iso.pair (last ..) (.refl _)).trans (last ..))
    exact (h.tensor (idrun _)).pull (.refl _) e.route
  · let e : Iso (M ⊗ᵦ Z.opp) (B ⊗ᵦ (A' ⊗ᵦ Z.opp) ⊗ᵦ X) :=
      (last ..).trans ((Iso.pair (.assoc ..) (.refl _)).trans (.assoc ..))
    exact (((idrun _).tensor i).pull e.route (Iso.comm ..).route).rescore _ _
  · intro k b z a w
    refine Reader.Law.finsum_inj (fun x => ((b.2,a.2),x))
      (fun _ _ h => congrArg Prod.snd h) ?_ ?_
    · intro m hn
      by_cases hb : b.2 = m.1.1
      · have ha : m.1.2 ≠ a.2 := fun ha => hn ⟨_,Prod.ext (Prod.ext hb ha.symm) rfl⟩
        simp [d,ha]
      · simp [u,hb]
    · intro x; simp [d,u]

lemma cut {f g} (h : Runs p A (B ⊗ᵦ X) f)
    (i : Runs p (A' ⊗ᵦ X) B' g) {U V}
    (left : Route (U ⊗ᵦ Z.opp) (A ⊗ᵦ A'))
    (right : Route (V ⊗ᵦ Z) (B' ⊗ᵦ B))
    (lc : ∀ a w, left.slot (.inl a) ≠ .inr w)
    (rc : ∀ b z, right.slot (.inl b) ≠ .inr z) :
    ReturnsVia p U V Z (fun k b a =>
      ∑ᶠ x, g k (right.row k b).1 ((left.row k a).2,x) *
        f k ((right.row k b).2,x) (left.row k a).1) := by
  obtain ⟨_,_,e,r,s,le⟩ := route_split left lc
  obtain ⟨_,_,e',r',s',re⟩ := route_split right rc
  refine (join (h.pull r (s'.pair (.refl _))) (i.pull (s.pair (.refl _)) r')).pull
    e.route e'.route fun k b z a w => ?_
  rw [le,re]
  rfl

end ReturnsVia

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network
