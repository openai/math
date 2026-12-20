module
public import OAI.NumberTheory.BSD.AG.Rel.Product
public import OAI.NumberTheory.BSD.AG.Rel.Chart
public import OAI.NumberTheory.BSD.C06.XP.Geometry

/-!
# Geometry for external products on auxiliary shapes

Use `XPGeom.ok` with `isPi_pow`, `isPi_rows`, `isPi_cols`, general
coordinate block partition `isPi_select`, or any relative product
of good shapes. Use `XPGeom.ok₂` with the analogous binary
`isProd X Y`, `isProd_surf`, `isProd_sum`, `isProd_select`, etc.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}


class XPGeom : Prop where
  ok {ι : Type} [Finite ι] {P : Space} [Over k P] {Z : ι → Shape} [∀ i, Good (Z i)]
    {p : ∀ i, Hom P (Z i).sp} (e : IsPi k p) : LexMod.ProductOK k p

private theorem aux [XPGeom] {P : Space} [Over k P]
    {Z : Bool → Shape} [∀ i, Good (Z i)] (p : ∀ i, Hom P (Z i).sp)
    (e : IsProd k (p false) (p true)) : LexMod.ProductOK₂ k (p false) (p true) := by
  have hp : IsPi k p := by rw [isPi_bool_iff]; exact e
  have h := XPGeom.ok hp
  exact (LexMod.productOK_bool k p).mp h

theorem XPGeom.ok₂ [XPGeom] [Good X] [Good Y] {P : Space} [Over k P]
    {f : Hom P X.sp} {g : Hom P Y.sp} (e : IsProd k f g) :
    LexMod.ProductOK₂ k f g := by
  let Z : Bool → Shape := Bool.rec X Y
  have hz : ∀ i, Good (Z i) := Bool.rec (inferInstanceAs (Good X)) (inferInstanceAs (Good Y))
  let p : ∀ i, Hom P (Z i).sp := Bool.rec f g
  exact @aux _ _ _ Z hz p e

end OAI.NumberTheory.BSD.C11.AuxGeom
