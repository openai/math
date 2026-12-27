module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Inflate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CtrlTwist

/-!
# Twist maps of controlled families

Evaluation, constant families, change of index. We bundle these as
`TMap`s for use in transactions, and verify preservation of rays.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open SharedCat

namespace SharedCat.TMap

open P2

section
variable {I J T U : Type*} {W W' : Type}
variable [AddCommGroup T] [Preorder T] [AddCommGroup U] [Preorder U]
variable [AddCommGroup W] [PartialOrder W] [AddCommGroup W'] [PartialOrder W']
variable [IsOrderedAddMonoid T] [IsOrderedAddMonoid U]

theorem rays_axes {f : TMap T U} {r : RayData I W T} {s : RayData J W' U}
    (e : I → J) (g : W →+o W')
    (h : ∀ i b x, f.lin (r.ray i b x) = s.ray (e i) b (g x)) :
    f.Rays r s :=
  fun i x y => ⟨e i, ⟨g x, map_nonneg _ x.property⟩, ⟨g y, map_nonneg _ y.property⟩,
    Subtype.ext (h i false x), Subtype.ext (h i true y)⟩

end

end SharedCat.TMap


namespace P2.Twist

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {I J K P S : Type*}
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Controls P] [Controls S] [ControlsFlip S]
variable {ι κ : Type} {u : ι → ℝ} {v : κ → ℝ}

/-- Evaluation at an index. -/
@[instance_reducible]
def evalMap (u : ι → ℝ) (a : ι) :
    TMap (Twist I (Ctrl u P) (Ctrl u S)) (Twist I P S) :=
  TMap.ofHom (evalHom u a)

@[simp] theorem evalMap_apply (u : ι → ℝ) (a : ι) (D : Twist I (Ctrl u P) (Ctrl u S)) :
    evalMap u a D = D.eval a := rfl

@[simp] theorem evalMap_lin (u : ι → ℝ) (a : ι) :
    (evalMap (I := I) (P := P) (S := S) u a).lin = evalHom u a := rfl

/-- Constant family. -/
@[instance_reducible]
def constMap (u : ι → ℝ) :
    TMap (Twist I P S) (Twist I (Ctrl u P) (Ctrl u S)) :=
  TMap.ofHom (constHom u)

@[simp] theorem constMap_apply (u : ι → ℝ) (D : Twist I P S) :
    constMap u D = D.const u := rfl

@[simp] theorem constMap_lin (u : ι → ℝ) :
    (constMap (I := I) (P := P) (S := S) u).lin = constHom u := rfl

/-- Change of family index. -/
@[instance_reducible]
def reindexMap (r : κ → ι) (h : Lin v (u ∘ r)) :
    TMap (Twist I (Ctrl u P) (Ctrl u S)) (Twist I (Ctrl v P) (Ctrl v S)) :=
  TMap.ofHom (reindexHom r h)

@[simp] theorem reindexMap_apply (r : κ → ι) (h : Lin v (u ∘ r)) (D : Twist I (Ctrl u P) (Ctrl u S)) :
    reindexMap r h D = D.reindex r h := rfl

@[simp] theorem reindexMap_lin (r : κ → ι) (h : Lin v (u ∘ r)) :
    (reindexMap (I := I) (P := P) (S := S) r h).lin = reindexHom r h := rfl

variable [Apart P] [Mass P ℝ] [ControlsMass P]
variable [AtlasOf P] [ControlsAtlas P]
variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

theorem evalMap_rays (u : ι → ℝ) (a : ι) :
    (evalMap u a).Rays ((atlas (Ctrl u P)).rays I (Ctrl u S)) ((atlas P).rays I S) :=
  TMap.rays_axes id (Ctrl.evalOrderHom u a) (fun i b x =>
    eval_unary a i ((atlas (Ctrl u P)).ray b x))

theorem constMap_rays (u : ι → ℝ) :
    (constMap u).Rays ((atlas P).rays I S) ((atlas (Ctrl u P)).rays I (Ctrl u S)) :=
  TMap.rays_axes id (Ctrl.constOrderHom u) (fun i b x =>
    const_unary u i ((atlas P).ray b x))

theorem reindexMap_rays (r : κ → ι) (h : Lin v (u ∘ r)) :
    (reindexMap r h).Rays ((atlas (Ctrl u P)).rays I (Ctrl u S)) ((atlas (Ctrl v P)).rays I (Ctrl v S)) :=
  TMap.rays_axes id (Ctrl.reindexOrderHom r h) (fun i b x =>
    reindex_unary r h i ((atlas (Ctrl u P)).ray b x))

end P2.Twist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
