module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Droplet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Edges
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Wipe

/-!
# Bundled comparison: marked local lifts and global choices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4.Basin

open SharedCat P3.Stars Shore Rect

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C]
variable (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)

variable (m : Marking Y) (e : p.Admits m.E) (u : p.Admits Primary.unit)

/-- The horizontal local lifts giving a class in the extension. -/
def leaf : (B.bundle J e).Leaf (Pro.const.obj (B.wickLamp J)) where
  lB := B.surf (B.foamB J e) (fun n => (B.color J m e).go (B.cape n))
  γ := B.surf (B.foamN J e) (fun n => (B.smear J m e).go (B.cape n))
  dl := B.surf_cycle (B.foamB J e) (B.color J m e)
  dγ := B.surf_cycle (B.foamN J e) (B.smear J m e)

lemma leaf_lB :
    (B.leaf J m e).lB =
      B.surf (B.foamB J e) (fun n => (B.color J m e).go (B.cape n)) := rfl

lemma leaf_γ :
    (B.leaf J m e).γ =
      B.surf (B.foamN J e) (fun n => (B.smear J m e).go (B.cape n)) := rfl

/-- The horizontal unit section at singleton degree. -/
def stem : Pro.const.obj (B.wickLamp J) ⟶ (B.bundle J u).X.X 1 :=
  B.surf (B.foamX J u) (fun n => B.dew J u (B.cape n))

attribute [local instance_reducible] Trine.post

lemma leaf_above :
    (B.leaf J m e).Above (B.bundleMap J e u m.π) (B.stem J u) where
  dw := B.surf_cycle (B.foamX J u) (B.vapor J u)
  i := by
    rw [leaf_lB, stem, surf_B, surf_i]
    exact congrArg _ (funext fun n => B.color_unit J m e u (B.cape n))
  j := by
    rw [leaf_γ, stem, surf_N, surf_j]
    exact congrArg _ (funext fun n => B.smear_unit J m e u (B.cape n))
  k := by
    unfold stem
    exact B.surf_k_zero _ _ _ (fun n I h => by rw [dew_eq, assoc, wipe _ _ _ _ _ h, comp_zero])

variable {m} (t : B.Trace m (B.cape 0))

def stains : ∀ n, B.Trace m (B.cape n)
  | 0 => t
  | n+1 => (B.trace_exists m (B.cape (n+1))).some

lemma stains_zero : B.stains t 0 = t := rfl

/-- Singleton section lift chosen to have specified compact contact at zero. -/
def bud : Pro.const.obj (B.wickLamp J) ⟶ (B.bundle J e).X.X 1 :=
  B.surf (B.foamX J e) (fun n => B.drib J e (B.stains t n))

lemma bud_unit :
    B.bud J e t ≫ (B.bundleMap J e u m.π).X.f 1 = B.stem J u := by
  rw [bud, surf_X, stem]
  exact congrArg _ (funext fun n => B.drib_unit J e u (B.stains t n))

lemma bud_k :
    B.bud J e t ≫ (B.bundle J e).k.f 1 = 0 := by
  unfold bud
  exact B.surf_k_zero _ _ _ (fun n I h => by rw [drib_eq, assoc, wipe _ _ _ _ _ h, comp_zero])

lemma bud_contact :
    (B.bud J e t ≫ (B.bundle J e).i.f 1 - (B.leaf J m e).lB) ≫ B.lip (B.foamB J e) 0 =
      Pro.const.map ((B.haze J).map
        (t.b ≫ (fog B.R).map ((B.crag_valid _).coeff m.ι).carry.betti)) := by
  rw [leaf_lB, bud, surf_i, Preadditive.sub_comp, surf_lip, surf_lip,
    stains_zero, ← Pro.const.map_sub, drib_sub]

lemma bud_head (v : p.S) (l) (h : t.Matches v l) :
    (B.bud J e t ≫ (B.bundle J e).j.f 1 - (B.leaf J m e).γ) ≫
      B.lip (B.foamN J e) 0 ≫ Pro.const.map
        (B.rimπ J e _ v ≫ (B.rimReel J m.E _ v).headπ l) = 0 := by
  rw [leaf_γ, bud, surf_j, Preadditive.sub_comp, surf_lip_assoc, surf_lip_assoc, stains_zero,
    sub_eq_zero, ← Functor.map_comp, ← Functor.map_comp, assoc, drib_head _ _ _ _ _ _ h]

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
