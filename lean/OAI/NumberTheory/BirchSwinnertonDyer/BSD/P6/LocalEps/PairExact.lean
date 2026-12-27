module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Drift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio.TrioExact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Function

structure PairExact {A B C : Type*} [Zero C] (f : A → B) (g : B → C) : Prop where
  inj : Injective f
  exact : Exact f g
  onto : Surjective g

namespace PairExact

lemma prod {A B C A' B' C' : Type*} [Zero C] [Zero C']
    {f : A → B} {g : B → C} {f' : A' → B'} {g' : B' → C'}
    (h : PairExact f g) (h' : PairExact f' g') :
    PairExact (Prod.map f f') (Prod.map g g') where
  inj _ _ e := Prod.ext (h.inj (congrArg Prod.fst e)) (h'.inj (congrArg Prod.snd e))
  onto x := by
    obtain ⟨y,u⟩ := h.onto x.1
    obtain ⟨z,v⟩ := h'.onto x.2
    exact ⟨(y,z),Prod.ext u v⟩
  exact b := by
    constructor
    · intro e
      obtain ⟨y,u⟩ := (h.exact _).mp (congrArg Prod.fst e)
      obtain ⟨z,v⟩ := (h'.exact _).mp (congrArg Prod.snd e)
      exact ⟨(y,z),Prod.ext u v⟩
    · rintro ⟨x,rfl⟩
      exact Prod.ext (h.exact.apply_apply_eq_zero _) (h'.exact.apply_apply_eq_zero _)

lemma pi {ι : Type*} {A B C : ι → Type*} [∀ i, Zero (C i)]
    {f : ∀ i, A i → B i} {g : ∀ i, B i → C i} (h : ∀ i, PairExact (f i) (g i)) :
    PairExact (fun x : ∀ i, A i => fun i => f i (x i)) (fun y i => g i (y i)) where
  inj _ _ e := funext fun i => (h i).inj (congrFun e i)
  onto x := by
    choose y hy using fun i => (h i).onto (x i)
    exact ⟨y,funext hy⟩
  exact b := by
    constructor
    · intro e
      choose y hy using fun i => ((h i).exact _).mp (congrFun e i)
      exact ⟨y,funext hy⟩
    · rintro ⟨x,rfl⟩
      exact funext fun i => (h i).exact.apply_apply_eq_zero _

lemma ses {R : Type} [CommRing R] {A B C : Trio R} {f : Trio.Hom A B} {g : Trio.Hom B C}
    (z : PairExact f.f0 g.f0) (o : PairExact f.f1 g.f1) (t : PairExact f.f2 g.f2) :
    Trio.Ses f g := ⟨z.inj,z.exact,z.onto,o.inj,o.exact,o.onto,t.inj,t.exact,t.onto⟩

lemma box {X : Type} [NormedAddCommGroup X] [NormedSpace ℚ_[p] X]
  [IsUltrametricDist X] [CompleteSpace X]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℚ_[p] Y]
  [IsUltrametricDist Y] [CompleteSpace Y]
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℚ_[p] Z]
  [IsUltrametricDist Z] [CompleteSpace Z]
    (R : Type) [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] (f : X →L[ℚ_[p]] Y) (g : Y →L[ℚ_[p]] Z)
    (h : PairExact f g) :
    PairExact (Box.right p R f) (Box.right p R g) :=
  ⟨Box.right_inj _ _ h.inj,Box.right_exact _ _ _ h.exact,Box.right_surj _ _ h.onto⟩

lemma via {A B C Y : Type*} [Zero C]
    {f : A → B} {g : B → C} (t : Y → B) (ht : Bijective t)
    (h : PairExact f g) (k : A → Y) (hk : ∀ x, t (k x) = f x) :
    PairExact k (g ∘ t) where
  inj _ _ e := h.inj (by rw [← hk,e,hk])
  onto := h.onto.comp ht.surjective
  exact y := by
    rw [comp_apply,h.exact]
    exact exists_congr fun x => by rw [← hk, ht.injective.eq_iff]

end PairExact

namespace Trio
open Module

variable {R : Type} [CommRing R] {A B : Trio R} (f : Hom A B)
  {Q : Type} [AddCommGroup Q] [Module R Q]

/-- Cokernel concentrated on the vertical edge. -/
structure Fringe (q : B.X0 →ₗ[R] Q) (t : End R Q)
    (a : A.X1 ≃ₗ[R] A.X0 × A.X2)
    (b : B.X1 ≃ₗ[R] B.X0 × B.X2) : Prop where
  pair0 : PairExact f.f0 q
  mix (x) : b (f.f1 x) = (f.f0 (a x).1, f.f2 (a x).2)
  right : Bijective f.f2
  left (x) : t (q x) = q (b (B.d0 x)).1

namespace Fringe

abbrev finalEdge (t : End R Q) : Trio R where
  X0 := Q
  X1 := Q
  X2 := PUnit
  d0 := t
  d1 := 0
  sq _ := rfl

variable {f} {q : B.X0 →ₗ[R] Q} {t : End R Q}
    {a : A.X1 ≃ₗ[R] A.X0 × A.X2}
    {b : B.X1 ≃ₗ[R] B.X0 × B.X2}
    (h : Fringe f q t a b)

def out (h : Fringe f q t a b) : Hom B (finalEdge t) where
  f0 := q
  f1 := q.comp ((LinearMap.fst ..).comp b.toLinearMap)
  f2 := 0
  comm0 := h.left
  comm1 _ := rfl

lemma ses : Ses f h.out := by
  apply PairExact.ses h.pair0
  · refine ⟨fun x y e => ?_,fun y => ?_,fun z => ?_⟩
    · have v := congrArg b e
      rw [h.mix,h.mix,Prod.mk.injEq] at v
      exact a.injective (Prod.ext (h.pair0.inj v.1) (h.right.1 v.2))
    · change q (b y).1 = 0 ↔ ∃ x, f.f1 x = y
      rw [h.pair0.exact]
      constructor
      · rintro ⟨x,hx⟩
        obtain ⟨z,hz⟩ := h.right.surjective (b y).2
        obtain ⟨v,hv⟩ := a.surjective (x,z)
        exact ⟨v,b.injective (by rw [h.mix,hv]; exact Prod.ext hx hz)⟩
      · rintro ⟨x,rfl⟩
        rw [h.mix]
        exact ⟨_,rfl⟩
    · obtain ⟨y,hy⟩ := h.pair0.onto z
      obtain ⟨u,hu⟩ := b.surjective (y,0)
      exact ⟨u,show q (b u).1 = z by rw [hu]; exact hy⟩
  · exact ⟨h.right.1,fun y => iff_of_true rfl (h.right.2 y), fun _ => ⟨0,rfl⟩⟩

include h

lemma range (z : B.Z) :
    B.q1 z ∈ LinearMap.range f.h1 ↔ ∃ x, t x = q (b z).1 := by
  change B.q1 z ∈ Set.range f.h1 ↔ _
  rw [← h.ses.exact_h1, Map.h1_q1, q1_eq_zero]
  rfl

lemma arrow {I : Type} {r : I → R}
    (ht : Ticket t (∀ i, Ticket.Fee (r i))) : Arrow f r := by
  obtain ⟨hi,l,ex,v⟩ := ht
  let C := finalEdge t
  refine ⟨C,h.out,h.ses,C.h0_subsingleton_iff.mpr hi,
    C.h2_subsingleton_iff.mpr (fun _ => ⟨0,rfl⟩),?_⟩
  let k := C.lift1 (l.comp C.Z.subtype) ex.apply_apply_eq_zero
  refine ⟨LinearEquiv.ofBijective k ⟨?_,?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z,rfl⟩ := C.q1_surjective x
    rw [q1_eq_zero]
    exact (ex _).mp hx
  · intro x
    obtain ⟨y,rfl⟩ := v x
    exact ⟨C.q1 ⟨y,rfl⟩,rfl⟩

end Fringe
end Trio
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
