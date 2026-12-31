module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Divisor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorMaker
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ArrowTheoryClosure

/-!
# Divisors via classes of arrows

For checking our Divisor encoding against P1 stabilization:divisor. We
exhibit a bijection at the representative level, avoiding quotients.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}

/-- Positive-width horizontal arrow. -/
structure Dart (A : Slots G ι S) where
  p : Chart G ι
  q : Chart G ι
  a : Cut S
  hp : 0 < p.width
  hq : 0 < q.width
  hz : A.Horizontal p q a

namespace Dart

/-- The manuscript qualifications for divisorhood. -/
structure Eligible (x : A.Dart) : Prop where
  good : A.Good x.p x.q x.a
  inv (u) : A.HIso x.p x.p u → u.image x.a.ker = x.a.ker
  perm (g : Sym) : A.ArrowIso x.p x.q x.a (g • x.p) (g • x.q) (g • x.a)

/-- Isomorphism and restriction steps. -/
def Step (x y : A.Dart) : Prop :=
  A.ArrowIso x.p x.q x.a y.p y.q y.a ∨
  ∃ F, y.p = x.p.cut F ∧ y.q = x.q.cut F ∧ y.a = A.res x.q F x.a

/-- Same class up to isomorphism and translation. -/
def Same (x y : A.Dart) : Prop := Relation.EqvGen Step x y

/-- Represents D. -/
abbrev Rep (x : A.Dart) (D : A.Divisor) : Prop := D.Rep x.p x.q x.a

attribute [local instance] arrowTheory

variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable (h : A.Scene) {x y : A.Dart} {D : A.Divisor}
include h

omit [T2Space G] [SecondCountableTopology G] [Uncountable ι] in
private lemma iso (r : x.Rep D) (e : A.ArrowIso x.p x.q x.a y.p y.q y.a) : y.Rep D := by
  obtain ⟨u,v,hu,hv,k⟩ := e
  have s := (r.post h.mds hv).pre h.mds hu.rev
  rwa [k,hu.iso.rev_seq_self_assoc y.hz.hom.rel] at s

private lemma congr (s : Same x y) : x.Rep D ↔ y.Rep D := by
  induction s with
  | rel x y e =>
    rcases e with e | ⟨F,p,q,a⟩
    · exact ⟨fun r => iso h r e, fun r => iso h r (e.symm x.hz y.hz)⟩
    · have t := y.hq
      rw [q,Chart.width_cut,sub_pos] at t
      rw [Rep,Rep,p,q,a]
      exact ⟨fun r => r.res h.mds t, Represents.unres h x.hz⟩
  | refl => rfl
  | symm _ _ _ k => exact k.symm
  | trans _ _ _ _ _ k l => exact k.trans l

theorem qualifies (r : x.Rep D) : Eligible x where
  good := r.good
  inv _ hu := by rw [r.ker]; exact D.image h.mds hu
  perm g := r.arrowIso h (r.smul_rep h.mobile g) rfl

theorem unique (e : Eligible x) : ∃! D, x.Rep D := by
  refine e.good.existsUnique_divisor h x.hq ⟨x.hz.hom.rel.has_ker,?_⟩
  intro g v hv
  obtain ⟨u,w,hu,hw,k⟩ := e.perm g
  have ku := ArrowIso.ker_image hu hw k x.hz (x.hz.smul h.mobile g)
  rw [Cut.smul_ker,← ku]
  have m := congrArg u.image (e.inv _ (hv.seq hu.rev))
  rwa [← Cut.image_seq,Cut.seq_assoc,hu.iso.rev_seq_self,hv.hom.rel.seq_ident] at m

omit h [T2Space G] [SecondCountableTopology G] in
theorem exists_dart (D : A.Divisor) : ∃ x, Rep x D := by
  obtain ⟨P,w⟩ := Chart.exists_width G ι (D.deg+1)
  have p : D.deg < P.width := by rw [w]; linarith
  obtain ⟨Q,a,r⟩ := D.exists_rep p
  exact ⟨⟨P,Q,a,D.nonneg.trans_lt p,r.pos,r.good.horizontal⟩,r⟩

private lemma related (s : x.Rep D) (t : y.Rep D)
    (le : y.p.width ≤ x.p.width) : Same x y := by
  obtain ⟨F,w⟩ := MP.exists_mass G ι (sub_nonneg.mpr le)
  have p : (x.p.cut F).width = y.p.width := by rw [Chart.width_cut,w]; ring
  have r := s.res h.mds (F := F) (by linarith [s.width,t.width,t.pos])
  let z : A.Dart := ⟨_,_,_,p.symm ▸ y.hp,r.pos,r.good.horizontal⟩
  exact Relation.EqvGen.trans _ z _ (.rel _ _ (.inr ⟨F,rfl,rfl,rfl⟩))
    (.rel _ _ (.inl (r.arrowIso h t p)))

theorem class_iff (r : x.Rep D) : Same x y ↔ y.Rep D := by
  refine ⟨fun e => (congr h e).mp r, fun s => ?_⟩
  rcases le_total y.p.width x.p.width with l|l
  · exact related h r s l
  · exact Relation.EqvGen.symm _ _ (related h s r l)

end Dart
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
