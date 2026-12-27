module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Tints
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SenseTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Impl.TintsImpl

/-! # Uniqueness and transport in white coordinates -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory
open scoped Kronecker

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I J K : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}

section
variable {S} {i : I} {x y : Wrd I} {ps qs : List (Cut (STw p I))}
variable {f : S.slot x ps ⟶ S.slot y ps} {M : Matrix y.ι x.ι (Brume p)}

@[reassoc]
lemma Tints.res (hf : S.Tints i f M)
    {g : S.slot x qs ⟶ S.slot y qs} (hg : S.Tints i g M)
    (m : S.Moored ps i) (h : S.Restr ps qs) :
    S.res x h ≫ g = f ≫ S.res y h := by
  exact Impl.tint_res hf hg m h

lemma Tints.unique (hf : S.Tints i f M)
    {g : S.slot x ps ⟶ S.slot y ps} (hg : S.Tints i g M)
    (m : S.Moored ps i) : f = g := by
  have t := hf.res hg m (S.restr_self ps)
  rw [res_self, res_self, Category.id_comp, Category.comp_id] at t
  exact t.symm

end

lemma tints_grow (e : I ↪ J) (h : S.B.Sub e B)
    {x y : Wrd I}
    {ps : List (Cut (STw p I))} {qs : List (Cut (STw p J))}
    (rx : QSlot.Regular (S.X x) ps)
    (dx : (S.grow e h x).Descends ps qs)
    (dy : (S.grow e h y).Descends ps qs)
    (rx' : QSlot.Regular ((S.withB B).X (x.reaxis e)) qs)
    (ry : QSlot.Regular (S.X y) ps)
    (ry' : QSlot.Regular ((S.withB B).X (y.reaxis e)) qs)
    {i : I} (m : S.Moored ps i) (m' : (S.withB B).Moored qs (e i))
    {M} {f : S.slot x ps ⟶ S.slot y ps}
    {g : (S.withB B).slot (x.reaxis e) qs ⟶
      (S.withB B).slot (y.reaxis e) qs}
    (hf : S.Tints i f M)
    (hg : (S.withB B).Tints (e i) g M) :
    ((S.grow e h x).qslot dx).NatRel
      ((S.grow e h y).qslot dy) f g := by
  exact Impl.tints_grow S e h rx dx dy rx' ry ry' m m' hf hg

lemma tints_red {n} (h : n ≤ S.n)
    {x y : Wrd I}
    {ps : List (Cut (STw p I))} {qs : List (Cut (STw p I))}
    (rx : QSlot.Regular (S.X x) ps)
    (dx : (S.red h x).Descends ps qs)
    (dy : (S.red h y).Descends ps qs)
    (rx' : QSlot.Regular ((S.withN n).X x) qs)
    (ry : QSlot.Regular (S.X y) ps)
    (ry' : QSlot.Regular ((S.withN n).X y) qs)
    {i : I} (m : S.Moored ps i) (m' : (S.withN n).Moored qs i)
    {M} {f : S.slot x ps ⟶ S.slot y ps}
    {g : (S.withN n).slot x qs ⟶
      (S.withN n).slot y qs}
    (hf : S.Tints i f M)
    (hg : (S.withN n).Tints i g M) :
    ((S.red h x).qslot dx).NatRel
      ((S.red h y).qslot dy) f g := by
  exact Impl.tints_red S h rx dx dy rx' ry ry' m m' hf hg

lemma tints_stack_left (e : I ↪ K) (l : J ↪ K) (h : S.B.Sub e C) (k : B.Sub l C)
    (hd : Disjoint S.B.s B.s)
    {x y : Wrd I} {z : Wrd J} {ms : List (Cut (STw p J))}
    {ps : List (Cut (STw p I))} {qs : List (Cut (STw p K))}
    (rx : QSlot.Regular (S.X x) ps) (rz : QSlot.Regular ((S.withB B).X z) ms)
    (dx : (S.stack e l h k hd x z).Descends ps ms qs)
    (dy : (S.stack e l h k hd y z).Descends ps ms qs)
    (rx' : QSlot.Regular ((S.withB C).X (x.reaxis e * z.reaxis l)) qs)
    (ry : QSlot.Regular (S.X y) ps)
    (ry' : QSlot.Regular ((S.withB C).X (y.reaxis e * z.reaxis l)) qs)
    {i : I} (m : S.Moored ps i) (m' : (S.withB C).Moored qs (e i))
    {M} {f : S.slot x ps ⟶ S.slot y ps}
    {g : (S.withB C).slot (x.reaxis e * z.reaxis l) qs ⟶
      (S.withB C).slot (y.reaxis e * z.reaxis l) qs}
    (hf : S.Tints i f M)
    (hg : (S.withB C).Tints (e i) g (M ⊗ₖ 1)) :
    ((S.stack e l h k hd x z).qslot dx).NatRel
      ((S.stack e l h k hd y z).qslot dy) f (𝟙 _) g := by
  exact Impl.tints_stack_left S e l h k hd rx rz dx dy rx' ry ry' m m' hf hg

lemma tints_stack_right (e : I ↪ K) (l : J ↪ K) (h : S.B.Sub e C) (k : B.Sub l C)
    (hd : Disjoint S.B.s B.s)
    {x y : Wrd J} {z : Wrd I} {ms : List (Cut (STw p I))}
    {ps : List (Cut (STw p J))} {qs : List (Cut (STw p K))}
    (rx : QSlot.Regular ((S.withB B).X x) ps) (rz : QSlot.Regular (S.X z) ms)
    (dx : (S.stack e l h k hd z x).Descends ms ps qs)
    (dy : (S.stack e l h k hd z y).Descends ms ps qs)
    (rx' : QSlot.Regular ((S.withB C).X (z.reaxis e * x.reaxis l)) qs)
    (ry : QSlot.Regular ((S.withB B).X y) ps)
    (ry' : QSlot.Regular ((S.withB C).X (z.reaxis e * y.reaxis l)) qs)
    {i : J} (m : (S.withB B).Moored ps i) (m' : (S.withB C).Moored qs (l i))
    {M} {f : (S.withB B).slot x ps ⟶ (S.withB B).slot y ps}
    {g : (S.withB C).slot (z.reaxis e * x.reaxis l) qs ⟶
      (S.withB C).slot (z.reaxis e * y.reaxis l) qs}
    (hf : (S.withB B).Tints i f M)
    (hg : (S.withB C).Tints (l i) g (1 ⊗ₖ M)) :
    ((S.stack e l h k hd z x).qslot dx).NatRel
      ((S.stack e l h k hd z y).qslot dy) (𝟙 _) f g := by
  exact Impl.tints_stack_right S e l h k hd rx rz dx dy rx' ry ry' m m' hf hg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
