module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Bolt

/-!
# Loom: peeling a branch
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
variable (x y)

def stampMap (f : Mor A.obj A'.obj) (s) : Mat (x s).L (y s).R :=
  (x s).f ≫ₛ (screen p L s).map A A' f ≫ₛ (y s).g

variable {I : Type} {D' : Row L.cat} (z : Bolt c p L D' I)

lemma row (h : A.Same D') (f : Mor h.sum.obj A'.obj) :
    ∀ᶠ s in haze.f,
    (x.sum z h).stampMap y f s =
      Mat.fst ≫ₛ x.stampMap y (bip.inl ≫ₐ f) s +
      Mat.snd ≫ₛ z.stampMap y (bip.inr ≫ₐ f) s := by
  filter_upwards [Projection.map_seq A h.sum A' bip.inl f, Projection.map_seq D' h.sum A' bip.inr f]
    with s hl hr
  simp only [sum,Garb.sum,stampMap,Mat.add_seq,hl,hr,Mat.seq_assoc]

lemma col (h : A'.Same D') (f : Mor A.obj h.sum.obj) :
    ∀ᶠ s in haze.f,
    x.stampMap (y.sum z h) f s =
      x.stampMap y (f ≫ₐ bip.fst) s ≫ₛ Mat.inl +
      x.stampMap z (f ≫ₐ bip.snd) s ≫ₛ Mat.inr := by
  filter_upwards [Projection.map_seq A h.sum A' f bip.fst, Projection.map_seq A h.sum D' f bip.snd]
    with s hl hr
  simp only [sum,Garb.sum,stampMap,Mat.seq_add,hl,hr,Mat.seq_assoc]


lemma left (g : A.Iso D') (f : Mor D'.obj A'.obj) :
    ∀ᶠ s in haze.f,
    (x.act g).stampMap y f s = x.stampMap y (g.hom ≫ₐ f) s := by
  filter_upwards [Projection.map_seq A D' A' g.hom f] with s h
  simp only [act,Garb.act,stampMap,h,Mat.seq_assoc]

lemma right (g : A'.Iso D') (f : Mor A.obj D'.obj) :
    ∀ᶠ s in haze.f,
    x.stampMap (y.act g) f s = x.stampMap y (f ≫ₐ g.inv) s := by
  filter_upwards [Projection.map_seq A D' A' f g.inv] with s h
  simp only [act,Garb.act,stampMap,h,Mat.seq_assoc]

end Bolt
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
