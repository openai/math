module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Picard scheme identity component: specification

For a separated finite-type `k`-scheme `X`, consider families of line bundles
on `X` that are algebraically trivial on every geometric fibre.

For pointed geometrically integral projective `X`, the identity component
of its Picard scheme has a universal such family. This characterizes the
component as a `k`-group scheme.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

variable {k : Type} [Field k]
variable (X : SchFT k)

abbrev star (k : Type) [Field k] := SFT.base (Sp k)
abbrev over (X : SchFT k) : Over (Sp k) := Over.mk X.π

abbrev toOver {X Y : SchFT k} (f : X ⟶ Y) : over X ⟶ over Y :=
  Over.homMk f.hom f.over

/-- Product slice at a point. -/
def slice {T : SchFT k} (t : star k ⟶ T) : X ⟶ X.prod T :=
  SFT.pair (𝟙 _) (X.toBase ≫ t)

/-- Link to the trivial line bundle by a connected family. -/
def AlgTrivial (L : X.X.Pic) : Prop :=
  ∃ (T : SchFT k) (_ : ConnectedSpace T.X) (F : (X.prod T).X.Pic)
    (s t : star k ⟶ T),
    (slice X s).hom.picMap F = L ∧
    (slice X t).hom.picMap F = 0

abbrev Lines (T : Over (Sp k)) := (pullback X.π T.hom).Pic

variable {T U : Over (Sp k)}

def changeParam (f : T ⟶ U) : pullback X.π T.hom ⟶ pullback X.π U.hom :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ f.left)
    (by rw [Category.assoc, Over.w]; exact pullback.condition)

def specializeLine (f : T ⟶ U) : Lines X U →+ Lines X T :=
  (changeParam X f).picMap

/-- Algebraically trivial at every geometric fibre. -/
def Neutral (L : Lines X T) : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] (i : Sp K ⟶ Sp k)
    (t : Over.mk i ⟶ T), AlgTrivial (X.baseChange i) (specializeLine X t L)

def sliceLeft (x : star k ⟶ X) (T : Over (Sp k)) : T.left ⟶ pullback X.π T.hom :=
  pullback.lift (T.hom ≫ x.hom) (𝟙 _)
    (by rw [Category.assoc,x.over,Category.id_comp]; exact Category.comp_id _)

/-- Trivial on the left slice. -/
def Based (x : star k ⟶ X) (L : Lines X T) : Prop :=
  (sliceLeft X x T).picMap L = 0

/-- Represents the families of algebraically trivial lines on X.

Used when X has a rational point. In particular for the dual of
an abelian variety and for pointed curves. `T` ranges over all
k-schemes, not just varieties. -/
structure RepresentsZero (x : star k ⟶ X) (D : AGp (Sp k)) (P : Lines X (over D.alg)) : Prop where
  neutral : Neutral X P
  based : Based X x P
  universal {T : Over (Sp k)} (L : Lines X T) :
    Neutral X L → Based X x L → ∃! f : T ⟶ over D.alg, specializeLine X f P = L
  add : specializeLine X (toOver D.addHom) P =
    (specializeLine X (toOver (SFT.fst D.alg D.alg)) P +
      specializeLine X (toOver (SFT.snd D.alg D.alg)) P)

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
