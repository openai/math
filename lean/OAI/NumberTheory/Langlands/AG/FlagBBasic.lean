module

public import OAI.NumberTheory.Langlands.FlagPoint.AlgebraBasic
public import OAI.NumberTheory.Langlands.AG.QC.Basic
public import OAI.NumberTheory.Langlands.AG.DSpace

/-!
# Flag bundles

Descending flags of shape w.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory

variable {k : Type} [CommRing k] {X : Space k} (M : QC X) {m : ℕ} (w : Fin m → ℕ)

/-- Flags as a dependent space. -/
def flagD : DSpace X where
  obj {A} x := FlagPoint A (M.obj x) w
  map φ h := .map (M.isBC φ h)
  map_id {A} x f := by
    have e : (M.mapL (𝟙 A) (X.map_id x) : M.obj x →ₗ[A] M.obj x) = LinearMap.id :=
      LinearMap.ext (M.map_id _)
    exact FlagPoint.ext <| funext fun i => (congrArg (spanMap · (f.F i)) e).trans spanMap_id
  map_map {A B C x y z} φ ψ h h' f := by
    let : RingHomCompTriple (φ.hom : A →+* B) (ψ.hom : B →+* C) ((φ ≫ ψ).hom : A →+* C) :=
      ⟨rfl⟩
    have e : (M.mapL ψ h').comp (M.mapL φ h) =
        M.mapL (φ ≫ ψ) (by rw [X.map_comp, h, h']) :=
      LinearMap.ext (M.map_map φ ψ h h')
    exact FlagPoint.ext <| funext fun i =>
      (spanMap_comp ..).symm.trans (congrArg (spanMap · (f.F i)) e)

/-- Flag bundle. -/
def FlagB : Space k := (flagD M w).space

def FlagB.π : FlagB M w ⟶ X := (flagD M w).π

end OAI.NumberTheory.Langlands.AG
