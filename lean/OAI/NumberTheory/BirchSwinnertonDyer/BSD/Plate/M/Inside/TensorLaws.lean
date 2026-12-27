module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Assoc

/-!
# Tensor laws required of the M model
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside

/-- Left whiskering; laws. Right whiskering data already in Core. -/
structure TensorLaws (m : Core) where
  left {X Y} (Z : Obj) : m.hom X Y →+ m.hom (Z.tensor X) (Z.tensor Y)
  pure_r {X Y d} {f : m.hom X Y} (Z : Obj) :
    (m.hom ..).Pure d f → (m.hom ..).Pure d (m.right Z f)
  pure_l {X Y d} {f : m.hom X Y} (Z : Obj) :
    (m.hom ..).Pure d f → (m.hom ..).Pure d (left Z f)
  comp_r {X Y Z} (f : m.hom X Y) (g : m.hom Y Z) (U : Obj) :
    m.right U (m.comp f g) = m.comp (m.right U f) (m.right U g)
  comp_l {X Y Z} (f : m.hom X Y) (g : m.hom Y Z) (U : Obj) :
    left U (m.comp f g) = m.comp (left U f) (left U g)
  lift_r {X Y : Obj} {i} (u : X.Hom Y i) (Z : Obj) :
    m.lift (u.tensorRight Z) = m.right Z (m.lift u)
  lift_l {X Y : Obj} {i} (u : X.Hom Y i) (Z : Obj) :
    m.lift (u.tensorLeft Z) = left Z (m.lift u)
  exchange {X Y U V d e} {f : m.hom X Y} {g : m.hom U V} :
    (m.hom ..).Pure d f → (m.hom ..).Pure e g →
    m.comp (left X g) (m.right V f) =
      Dia.sg (e.1*d.1) • m.comp (m.right U f) (left Y g)
  braid {X Y} (f : m.hom X Y) (Z : Obj) :
    m.comp (m.right Z f) (m.lift (Dia.braiding Y Z).hom) =
      m.comp (m.lift (Dia.braiding X Z).hom) (left Z f)
  assoc {X Y} (f : m.hom X Y) (Z U : Obj) :
    m.comp (m.right U (m.right Z f)) (m.lift (Dia.associator Y Z U).hom) =
      m.comp (m.lift (Dia.associator X Z U).hom) (m.right (Z.tensor U) f)
  pr {X Y} (f : m.hom X Y) (S : QP ℚ) :
    m.comp (m.right (Dia.of S) f) (m.lift (Dia.pr₁ Y S)) =
      m.comp (m.lift (Dia.pr₁ X S)) f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside
