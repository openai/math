module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.Roof.CloudRoof
public import OAI.NumberTheory.Langlands.LMS.PullSect
public import OAI.NumberTheory.Langlands.LMS.DeterminationAPI

/-!
# The pitched fibers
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

abbrev fiber (e : (B.prime p).Eval) := e.system.pull B.R.bs.inclR
section
omit [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable (B p) in
abbrev hall : (GroundOld p B).Sections (B.prime p).law fiber :=
  (B.prime p).sections.restrictRows B.R.bs.inclR

theorem hall_all : (hall B p).AllBounded :=
  (B.prime p).allBounded.restrictRows B.R.bs.inclR

theorem seats {x : GroundOld p B A} (hx : IsScalarBound 0 x) :
    ∃ y : (B.prime p).Lat A.asB.bdl, y.pt = x :=
  (Place.exists_pt_iff _).mpr hx

theorem fillFiber (e : (B.prime p).Eval) {Z : LMS B.R.Bs} (f : (fiber e).Rel Z)
    (hf : ∀ {a} (x : GroundOld p B a), IsScalarBound 0 x → ∃ y, f.has ((hall B p).rep x e) y) :
    (fiber e).Generates (fun x => ∃ y, f.has x y) := by
  intro F h a x
  refine (e.denseRange_pt a.asB).induction_on x (F.closed a) ?_
  intro z
  rw [← z.rep_pt]
  exact h (hf z.pt z.isScalarBound_pt)

end
namespace Roof
variable [Finite D] (r : c.Roof p L)

def stage (i : c.Sky p) (x : GroundOld p B A) : (r.site i).pull L.inclR A :=
  (c.harp i).spread L (r.k i) x

theorem stage_dist {x y : GroundOld p B A} (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y)
    (i : c.Sky p) : dist (r.stage i x) (r.stage i y) =
      dist ((hall B p).rep x (c.harp i).pitch) ((hall B p).rep y (c.harp i).pitch) := by
  obtain ⟨x,rfl⟩ := seats hx
  obtain ⟨y,rfl⟩ := seats hy
  have h := (r.voice i).sample_dist x y
  rw [← x.rep_pt, ← y.rep_pt] at h
  exact h

end Roof
end Conservatory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
