module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CordBQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.ClassOps

/-!
# Extension rules required of the M model

Edges are extension classes for ghosts of pure bidegree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside

open Cord

/--
An arbitrary additive extension of the edge operation,
constrained on pure ghosts.
-/
structure EdgeLaws (m : Core) where
  equivariant {X Y d} {f : m.hom X Y} :
    (m.hom ..).Pure d f → Y.cordQ.HomQ (X.cordQ.twist d.2) (m.pull f)
  read {X Y} (b : ℤ) : m.hom X Y →+ Y.cordQ.Ext (X.cordQ.twist b)
  detect {X Y d} {f : m.hom X Y} :
    (m.hom ..).Pure d f → m.pull f = 0 → read d.2 f = 0 → f = 0
  part {X Y d} {f : m.hom X Y} :
    (m.hom ..).Pure d f → m.pull f = 0 → ∀ i,
    ((X.partQ (i + d.1 - 1)).twist d.2).push (read d.2 f) = (Y.partQ i).pull (read d.2 f)
  left {X Y Z d e} {f : m.hom X Y} {g : m.hom Y Z} :
    (m.hom ..).Pure d f → (hg : (m.hom ..).Pure e g) → m.pull f = 0 →
    read (d.2+e.2) (m.comp f g) =
      (equivariant hg).pull (Ext.slide e.2 _ rfl (read d.2 f))
  right {X Y Z d e} {f : m.hom X Y} {g : m.hom Y Z} :
    (hf : (m.hom ..).Pure d f) → (m.hom ..).Pure e g → m.pull g = 0 →
    read (d.2+e.2) (m.comp f g) =
      tw d.1 (((equivariant hf).raise e.2 _ rfl).push (read e.2 g))
  cone {X Y : Obj} (u : X ⟶ᵈ Y) (h : u.BQ = 0) :
    (over_twist_zero _).push (read 0 (m.lift u)) = (u.coneSeq h).cls

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside
