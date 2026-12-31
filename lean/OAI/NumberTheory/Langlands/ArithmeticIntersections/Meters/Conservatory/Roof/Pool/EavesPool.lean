module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.EavesSound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Bounds

/-!
# The old embedding in any raw aggregate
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
variable [Finite D] {r : c.Roof p L}

namespace Pool
open Node
variable (w : r.Pool)

abbrev band := w.join.restrictRows L.inclR

def arch : (GroundOld p B).Rel (w.T.pull L.inclR) where
  has x y := IsScalarBound 0 x ∧ w.band.Rel y (fun i => r.stage i x)
  zero _ := ⟨.refl _, (w.band.rel_zero _).congr (.of_forall fun i => ((r.voice i).zero _).symm)⟩
  act := by
    rintro _ _ _ _ ⟨hx,h⟩ g
    exact ⟨bound_act hx g, (h.act g).congr (.of_forall fun i => ((r.voice i).act g _ hx).symm)⟩
  shift := by
    rintro _ _ _ ⟨hx,h⟩ t
    exact ⟨hx.shift t, (h.shift t).congr (.of_forall fun i => ((r.voice i).shift _ hx t).symm)⟩
  sum := by
    rintro _ _ _ _ _ _ ⟨hx,h⟩ ⟨hy,k⟩ g
    exact ⟨bound_sum hx hy g,
      (h.sum k g).congr (.of_forall fun i => ((r.voice i).sum g _ _ hx hy).symm)⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨hx,h⟩ ⟨hy,k⟩
    exact ⟨bound_mul hx hy,
      (h.mul k).congr (.of_forall fun i => ((r.voice i).mul _ _ hx hy).symm)⟩


theorem isometric : w.arch.Isometric := by
  rintro _ x y _ _ ⟨hx,h⟩ ⟨hy,k⟩
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [← h.integral_dist_sq k, ← (hall B p).integral_dist_sq x y]
  simp_rw [r.stage_dist hx hy]
  exact (c.integral_pitch p (((hall B p).continuous_dist (hall_all hx) (hall_all hy)).pow 2)).symm

theorem slot (x : (B.prime p).Lat A.asB.bdl) : ∃ y, w.arch.has (A := A) x.pt y := by
  obtain ⟨y,h⟩ := w.plays (r.old x)
  exact ⟨y,x.isScalarBound_pt,h.congr (.of_forall fun i => (r.sounds x i).symm)⟩

theorem span : (GroundOld p B).Generates (fun x => ∃ y, w.arch.has x y) := by
  intro f h a x
  exact ((B.prime p).denseRange_pt a.asB).induction_on x (f.closed a)
    (fun z => h (w.slot z))

theorem embeds [LMS.RelTheory.{0}] :
    ∃ g : (GroundOld p B).Embedding (w.T.pull L.inclR),
      ∀ {X : Row B.R.Bs} (x : (B.prime p).Lat X.asB.bdl),
        w.join.Rel (g (A := X) x.pt) (fun i => r.stage i x.pt) := by
  obtain ⟨g,hg,-⟩ := LMS.RelTheory.embedding w.arch w.isometric w.span
  refine ⟨g,fun x => ?_⟩
  obtain ⟨y,h⟩ := w.slot x
  rw [hg h]
  exact h.2

end Pool
end Roof
end Conservatory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
