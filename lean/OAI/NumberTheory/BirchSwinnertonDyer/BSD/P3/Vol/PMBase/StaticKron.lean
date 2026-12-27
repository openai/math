module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Functors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Relabel

/-! Comparing static matrices before/after external products. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase
open Log CategoryTheory

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C]
    [CostCat C] [CostLinear ℝ C] {W : C}
    {I : Type*} {M N L : PMBase W I}
    (t : Kronecker M.ctrl N.ctrl L.ctrl)
    (s : Kronecker M.arch.ctrl N.arch.ctrl L.arch.ctrl)

def staticKron (X : M.arch.Cat) (Y : N.arch.Cat) :
    Log.Proj.Relabel (L.static.functor.obj (s.obj X Y))
      (t.obj (M.static.functor.obj X) (N.static.functor.obj Y)) where
  e _ := Equiv.refl _
  natural i x y :=
    (map_mul (Formal.constRingHom W) (X.e i x.1 y.1) (Y.e i x.2 y.2)).symm

variable {X X' : M.arch.Cat} {Y Y' : N.arch.Cat}

@[reassoc]
theorem staticKron_naturality (a : X ⟶ X') (b : Y ⟶ Y') :
    L.static.functor.map (s.map a b) ≫ (staticKron t s X' Y').hom =
      (staticKron t s X Y).hom ≫ t.map (M.static.functor.map a) (N.static.functor.map b) := by
  induction a using Log.Proj.Hom.induction
  induction b using Log.Proj.Hom.induction
  rename_i a b
  simp only [Kronecker.map_arrow, Transform.map_arrow]
  apply Log.Proj.Relabel.square
  exact fun i x y => (map_mul (Formal.constRingHom W)
    (a.mat i x.1 y.1) (b.mat i x.2 y.2)).symm

/-- Relabeling static endpoints. -/
def staticRelabel (M : PMBase W I) {X X' : M.arch.Cat} (r : Log.Proj.Relabel X X') :
    Log.Proj.Relabel (M.static.functor.obj X) (M.static.functor.obj X') where
  e i := r.e i
  natural i x y := congrArg (Formal.constRingHom W) (r.natural i x y)

theorem staticRelabel_hom (r : Log.Proj.Relabel X X') :
    M.static.functor.map r.hom = (M.staticRelabel r).hom :=
  M.static.map_arrow r.rep

/-- Tensor arrows with static endpoints. -/
def staticMap
    (a : M.static.functor.obj X ⟶ M.static.functor.obj X')
    (b : N.static.functor.obj Y ⟶ N.static.functor.obj Y') :
    L.static.functor.obj (s.obj X Y) ⟶ L.static.functor.obj (s.obj X' Y') :=
  (staticKron t s X Y).hom ≫ t.map a b ≫ (staticKron t s X' Y').iso.inv

theorem staticMap_static (a : X ⟶ X') (b : Y ⟶ Y') :
    staticMap t s (M.static.functor.map a) (N.static.functor.map b) =
      L.static.functor.map (s.map a b) := by
  rw [staticMap, ← Category.assoc, ← staticKron_naturality]
  erw [Category.assoc, (staticKron t s X' Y').iso.hom_inv_id, Category.comp_id]

open Log.Proj

/-- Raw tensor of representatives gives `staticMap`. -/
def staticMapRep
    (a : Rep (M.static.functor.obj X) (M.static.functor.obj X'))
    (b : Rep (N.static.functor.obj Y) (N.static.functor.obj Y')) :
    Rep (L.static.functor.obj (s.obj X Y)) (L.static.functor.obj (s.obj X' Y')) where
  mat := a.mat.kron b.mat
  good := t.good a.good b.good
  left := by
    have he : (L.static.functor.obj (s.obj X' Y')).e =
        (t.obj (M.static.functor.obj X') (N.static.functor.obj Y')).e := staticMF_kron ..
    rw [he]
    exact (t.mapRep a b).left
  right := by
    have he : (L.static.functor.obj (s.obj X Y)).e =
        (t.obj (M.static.functor.obj X) (N.static.functor.obj Y)).e := staticMF_kron ..
    rw [he]
    exact (t.mapRep a b).right

theorem staticMap_arrow
    (a : Rep (M.static.functor.obj X) (M.static.functor.obj X'))
    (b : Rep (N.static.functor.obj Y) (N.static.functor.obj Y')) :
    staticMap t s a.arrow b.arrow = (staticMapRep t s a b).arrow := by
  have h := Relabel.square (staticKron t s X Y) (staticKron t s X' Y')
    (staticMapRep t s a b) (t.mapRep a b) (fun _ _ _ => rfl)
  rw [staticMap, t.map_arrow, ← Category.assoc, ← h]
  erw [Category.assoc, (staticKron t s X' Y').iso.hom_inv_id, Category.comp_id]

theorem staticMap_id (X : M.arch.Cat) (Y : N.arch.Cat) :
    staticMap t s (𝟙 (M.static.functor.obj X)) (𝟙 (N.static.functor.obj Y)) = 𝟙 _ := by
  simpa only [Kronecker.map_id, CategoryTheory.Functor.map_id]
    using staticMap_static t s (𝟙 X) (𝟙 Y)

theorem staticMap_comp {X'' : M.arch.Cat} {Y'' : N.arch.Cat}
    (a : M.static.functor.obj X ⟶ M.static.functor.obj X')
    (a' : M.static.functor.obj X' ⟶ M.static.functor.obj X'')
    (b : N.static.functor.obj Y ⟶ N.static.functor.obj Y')
    (b' : N.static.functor.obj Y' ⟶ N.static.functor.obj Y'') :
    staticMap t s (a ≫ a') (b ≫ b') = staticMap t s a b ≫ staticMap t s a' b' := by
  simp only [staticMap, Kronecker.map_comp, Category.assoc]
  erw [(staticKron t s X' Y').iso.inv_hom_id_assoc]

theorem staticMap_relabel (r : Relabel X X') (q : Relabel Y Y') :
    staticMap t s (M.staticRelabel r).hom (N.staticRelabel q).hom =
      (L.staticRelabel (r.kron s q)).hom := by
  rw [← staticRelabel_hom, ← staticRelabel_hom, staticMap_static, Relabel.kron_hom,
    staticRelabel_hom]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase
