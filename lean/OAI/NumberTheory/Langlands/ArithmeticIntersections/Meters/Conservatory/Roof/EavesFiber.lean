module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.Eaves
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Bounds

/-!
# Old evaluated LMS, embedded in the raw site
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable {D : Type}

namespace Conservatory

variable {c : Conservatory B} {p : Nat.Primes} {L : LabelCat B.R.Bs (Shelf D)} [L.Law]
variable {A : Row B.R.Bs} [HaveSys]
open Harp

namespace Roof
variable [Finite D] (r : c.Roof p L)
variable (i : c.Sky p)

open Node

def echo : (fiber (c.harp i).pitch).Rel ((r.site i).pull L.inclR) where
  has {X} a b := ∃ x : GroundOld p B X, IsScalarBound 0 x ∧
    (hall B p).rep x (c.harp i).pitch = a ∧ r.stage i x = b
  zero _ := ⟨0,.refl _,(hall B p).rep_zero_exact ..,(r.voice i).zero _⟩
  act := by
    rintro _ _ _ _ ⟨x,hx,rfl,rfl⟩ g
    exact ⟨_,bound_act hx g,(hall_all hx).rep_act ..,(r.voice i).act g _ hx⟩
  shift := by
    rintro _ _ _ ⟨x,hx,rfl,rfl⟩ t
    exact ⟨_,hx.shift t,(hall_all hx).rep_shift ..,(r.voice i).shift _ hx t⟩
  sum := by
    rintro _ _ _ _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,rfl,rfl⟩ g
    exact ⟨_,bound_sum hx hy g,(hall_all hx).rep_sum (hall_all hy) g _,
      (r.voice i).sum g _ _ hx hy⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,rfl,rfl⟩
    exact ⟨_,bound_mul hx hy,(hall_all hx).rep_mul (hall_all hy) _,
      (r.voice i).mul _ _ hx hy⟩


theorem echo_isometric : (r.echo i).Isometric := by
  rintro _ _ _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,rfl,rfl⟩
  exact (r.stage_dist hx hy i).symm

theorem echo_in [LMS.RelTheory.{0}] :
    ∃ g : (fiber (c.harp i).pitch).Embedding ((r.site i).pull L.inclR),
      ∀ {X} (x : (B.prime p).Lat (X : Row B.R.Bs).asB.bdl),
        g (A := X) ((c.harp i).pitch.pt x) = r.stage i x.pt := by
  obtain ⟨g,hg,-⟩ := LMS.RelTheory.embedding (r.echo i) (r.echo_isometric i)
    (fillFiber _ _ fun x hx => ⟨_,x,hx,rfl,rfl⟩)
  exact ⟨g,fun x => hg ⟨_,x.isScalarBound_pt,x.rep_pt _,rfl⟩⟩

end Roof
end Conservatory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
