module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.GarbMesh
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.BoltLayout

/-!
# Loom: washed bolt
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory Conservatory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable {D : Type}
variable {c : Conservatory B} {p : Nat.Primes} {L : LabelCat B.R.Bs (Shelf D)} [L.Law]
variable {A A' : Row L.cat}
variable {K J : Type}
variable {x : Bolt c p L A K} {y : Bolt c p L A' J}
variable {a : c.Cloud p L A} {b : c.Cloud p L A'}

namespace Bolt
structure Clothes (x : Bolt c p L A K) (a : c.Cloud p L A) : Prop where
  used : x.Used a
  mesh (s) : (x s).Mesh

lemma clothes_origin : (origin c p L A).Clothes (Cloud.zero ..) :=
  ⟨used_origin,fun _ => ⟨Fabric.wash_plain,Fabric.wash_plain⟩⟩

namespace Clothes
lemma act (h : x.Clothes a) (g : A.Iso A') : (x.act g).Clothes (a.act g) :=
  ⟨h.used.act g,h.mesh⟩

lemma shift (h : x.Clothes a) (t : ℝ) : (x.shift t).Clothes (a.shift t) :=
  ⟨h.used.shift t,h.mesh⟩

lemma sum (h : x.Clothes a) (l : y.Clothes b) (e : A.Same A') :
    (x.sum y e).Clothes (a.sum e b) :=
  ⟨h.used.sum l.used e,fun s =>
    ⟨(h.mesh s).1.add (l.mesh s).1 _,(h.mesh s).2.add (l.mesh s).2 _⟩⟩

lemma mul (h : x.Clothes a) (l : y.Clothes b) :
    (x.mul y).Clothes (a.mul b) :=
  ⟨h.used.mul l.used,fun s =>
    ⟨((h.mesh s).1.pull _).pair ((l.mesh s).1.pull _),
      ((h.mesh s).2.pull _).pair ((l.mesh s).2.pull _)⟩⟩


theorem visible [Finite K] [Finite J] (h : x.Clothes a) (l : y.Clothes b)
    (m n : Platform) (f : Mor A.obj A'.obj) (t : ℝ) (s) :
    Measurable (price (x.sew m) f (y.sew n) t s) := by
  unfold price normalized
  exact (measurable_const.mul ((h.mesh s).lsc (l.mesh s) _ _ _ _).measurable).add measurable_const

end Clothes
end Bolt

def Tailored (a : c.Cloud p L A) : Prop := ∃ (K : Type) (_ : Finite K) (x : Bolt c p L A K), x.Clothes a

lemma Bolt.Clothes.tailored [Finite K] (h : x.Clothes a) : Tailored a := ⟨_,inferInstance,x,h⟩

lemma Tailored.zero : Tailored (Cloud.zero c p L A) := Bolt.clothes_origin.tailored

lemma Tailored.shift (h : Tailored a) (t) : Tailored (a.shift t) := by
  obtain ⟨_,_,_,h⟩ := h
  exact (h.shift _).tailored

lemma Tailored.act (h : Tailored a) (g : A.Iso A') : Tailored (a.act g) := by
  obtain ⟨_,_,_,h⟩ := h
  exact (h.act _).tailored

lemma Tailored.sum (h : Tailored a) (l : Tailored b) (e : A.Same A') :
    Tailored (a.sum e b) := by
  obtain ⟨_,_,_,h⟩ := h
  obtain ⟨_,_,_,l⟩ := l
  exact (h.sum l _).tailored

lemma Tailored.mul (h : Tailored a) (l : Tailored b) : Tailored (a.mul b) := by
  obtain ⟨_,_,_,h⟩ := h
  obtain ⟨_,_,_,l⟩ := l
  exact (h.mul l).tailored

end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
