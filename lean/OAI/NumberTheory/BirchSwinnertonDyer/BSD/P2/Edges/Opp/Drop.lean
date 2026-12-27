module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.CutGradeTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral

/-!
# Clear projections and tensor operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp

open H hiding Cut
open SharedCat

variable {A : Arith} {U V W U' V' : Glass A}

/-- An ambient projection, given by a mono in primal orientation. -/
@[ext]
structure Drop (U V : Glass A) where
  emb : V.obj ⟶ U.obj
  [mono : Mono emb]

attribute [instance] Drop.mono

export Drop (emb)

/-- Preimage of cut. -/
def pre (f : Drop U V) (x : Cut V) : Cut U := du _ (pushCut f.emb (pr x))

def reflDrop (U : Glass A) : Drop U U := ⟨𝟙 _⟩

def chain (f : Drop U V) (g : Drop V W) : Drop U W := ⟨g.emb ≫ f.emb⟩

scoped infixr:60 " ≫ₑ " => chain

def pair (U V : Glass A) : Glass A := ⟨U.obj ⊗ V.obj⟩

scoped infixr:70 " ⧓ " => pair

def plus (x : Cut U) (y : Cut V) : Cut (U ⧓ V) := du _ (pr x ⊗ₖ pr y)

scoped infixr:70 " ⊞ₑ " => plus

def pairDrop (f : Drop U U') (g : Drop V V') : Drop (U ⧓ V) (U' ⧓ V') :=
  let h : Mono (f.emb ⊗ₘ g.emb) := inferInstance
  @Drop.mk _ _ _ _ h

scoped infixr:70 " ⧓ₑ " => pairDrop

def swapDrop (U V : Glass A) : Drop (V ⧓ U) (U ⧓ V) := ⟨(β_ U.obj V.obj).hom⟩

def assDrop (U V W : Glass A) : Drop ((U ⧓ V) ⧓ W) (U ⧓ V ⧓ W) :=
  ⟨(α_ U.obj V.obj W.obj).inv⟩

def unassDrop (U V W : Glass A) : Drop (U ⧓ V ⧓ W) ((U ⧓ V) ⧓ W) :=
  ⟨(α_ U.obj V.obj W.obj).hom⟩

/-- Left (first-axis) cylinder. -/
def lc (x : Cut U) (V : Glass A) : Cut (U ⧓ V) := x ⊞ₑ ⊥

/-- Right (second-axis) cylinder. -/
def rc (U : Glass A) (y : Cut V) : Cut (U ⧓ V) := ⊥ ⊞ₑ y

/-- Rectangle. -/
def rect (x : Cut U) (y : Cut V) : Cut (U ⧓ V) := lc x V ⊓ rc U y

scoped infixr:70 " ⊠ " => rect

def swap (x : Cut (U ⧓ V)) : Cut (V ⧓ U) := pre (swapDrop U V) x

/-- Reassociate, bringing a pair together on the left. -/
def rass (x : Cut (U ⧓ V ⧓ W)) : Cut ((U ⧓ V) ⧓ W) :=
  pre (assDrop U V W) x

def unrass (x : Cut ((U ⧓ V) ⧓ W)) : Cut (U ⧓ V ⧓ W) :=
  pre (unassDrop U V W) x

lemma pre_top (f : Drop U V) : pre f ⊤ = ⊤ :=
  Subobject.push_bot (A.η.map (emb f))

lemma pre_sup (f : Drop U V) (x y) : pre f (x ⊔ y) = pre f x ⊔ pre f y :=
  Subobject.push_inf (A.η.map (emb f)) (pr x) (pr y)

lemma pre_inf (f : Drop U V) (x y) : pre f (x ⊓ y) = pre f x ⊓ pre f y :=
  Subobject.push_sup (A.η.map (emb f)) (pr x) (pr y)

lemma cod_pre (f : Drop U V) (x) : cod (pre f x) = cod x := by
  rw [cod_pr, cod_pr]
  exact size_pushCut_mono (emb f) (pr x)

lemma rat_pre (f : Drop U V) (x) : Ratl (pre f x) ↔ Ratl x :=
  rational_push_iff (U := pr x) (emb f)

lemma cost_pre (f : Drop U V) {x} (h : Ratl x) : cost (pre f x) = cost x :=
  congrArg Neg.neg (h.primal.cutDeg_push_of_mono (emb f))

lemma pre_full (f : Drop U V) {x} (hx : pre f ⊥ ≤ x) : ∃ y, x = pre f y := by
  use du _ (pullCut (emb f) (pr x))
  change pr x = Subobject.push (A.η.map (emb f)) (Subobject.pull _ _)
  rw [Subobject.push_pull, ← Subobject.push_top]
  symm
  exact inf_of_le_right hx

lemma dim_pair (U V : Glass A) : dim (U ⧓ V) = dim U * dim V := by
  simp only [dim_mass]
  exact mass_tensor U.obj V.obj

lemma cod_plus (x : Cut U) (y : Cut V) :
    cod (x ⊞ₑ y) = cod x * cod y := by simp only [cod_pr]; exact size_tensorCut (pr x) (pr y)

lemma plus_sup (x z : Cut U) (y w : Cut V) :
    (x ⊔ z) ⊞ₑ (y ⊔ w) = x ⊞ₑ y ⊔ z ⊞ₑ w :=
  tensorCut_inf_inf (pr x) (pr z) (pr y) (pr w)

lemma rat_plus {x : Cut U} {y : Cut V} :
    Ratl x → Ratl y → Ratl (x ⊞ₑ y) :=
  fun hx hy => hx.primal.tensor hy

lemma cost_plus {x : Cut U} {y : Cut V} (hx : Ratl x) (hy : Ratl y) :
    cost (x ⊞ₑ y) = cost x * cod y + cod x * cost y := by
  simp only [cost, cod_pr]
  change -cutDeg (pr x ⊗ₖ pr y) = _
  rw [hx.primal.cutDeg_tensor hy.primal]
  ring

lemma refl_chain (f : Drop U V) : reflDrop U ≫ₑ f = f :=
  Drop.ext (Category.comp_id (emb f))

lemma chain_refl (f : Drop U V) : f ≫ₑ reflDrop V = f :=
  Drop.ext (Category.id_comp (emb f))

lemma chain_assoc {U V W X : Glass A} (f : Drop U V) (g : Drop V W) (h : Drop W X) :
    (f ≫ₑ g) ≫ₑ h = f ≫ₑ g ≫ₑ h :=
  Drop.ext (Category.assoc (emb h) (emb g) (emb f)).symm

lemma pre_refl (x : Cut U) : pre (reflDrop U) x = x :=
  pushCut_id (pr x)

lemma pre_chain (f : Drop U V) (g : Drop V W) (x : Cut W) :
    pre (f ≫ₑ g) x = pre f (pre g x) :=
  pushCut_comp (emb g) (emb f) (pr x)

lemma pair_refl (U V : Glass A) : reflDrop U ⧓ₑ reflDrop V = reflDrop (U ⧓ V) :=
  Drop.ext (id_tensorHom_id U.obj V.obj)

lemma chain_pair {U'' V'' : Glass A} (f : Drop U U') (g : Drop V V')
    (f' : Drop U' U'') (g' : Drop V' V'') :
    f ⧓ₑ g ≫ₑ f' ⧓ₑ g' = (f ≫ₑ f') ⧓ₑ (g ≫ₑ g') :=
  Drop.ext
    (tensorHom_comp_tensorHom (emb f') (emb g') (emb f) (emb g))

lemma pre_pair_plus (f : Drop U U') (g : Drop V V') (x y) :
    pre (f ⧓ₑ g) (x ⊞ₑ y) = pre f x ⊞ₑ pre g y :=
  pushCut_tensor (emb f) (emb g) (pr x) (pr y)

lemma chain_swap_swap (U V : Glass A) : swapDrop V U ≫ₑ swapDrop U V = reflDrop _ :=
  Drop.ext (SymmetricCategory.symmetry U.obj V.obj)

lemma chain_ass_unass (U V W : Glass A) : assDrop U V W ≫ₑ unassDrop U V W = reflDrop _ :=
  Drop.ext (α_ U.obj V.obj W.obj).hom_inv_id

lemma chain_unass_ass (U V W : Glass A) : unassDrop U V W ≫ₑ assDrop U V W = reflDrop _ :=
  Drop.ext (α_ U.obj V.obj W.obj).inv_hom_id

lemma swap_nat (f : Drop U U') (g : Drop V V') :
    swapDrop U V ≫ₑ f ⧓ₑ g = g ⧓ₑ f ≫ₑ swapDrop U' V' :=
  Drop.ext (BraidedCategory.braiding_naturality (emb f) (emb g))

lemma ass_nat {U V W U' V' W' : Glass A} (f : Drop U U') (g : Drop V V') (h : Drop W W') :
    assDrop U V W ≫ₑ f ⧓ₑ g ⧓ₑ h = (f ⧓ₑ g) ⧓ₑ h ≫ₑ assDrop U' V' W' :=
  Drop.ext (associator_inv_naturality (emb f) (emb g) (emb h))

lemma swap_plus (x : Cut U) (y : Cut V) :
    swap (x ⊞ₑ y) = y ⊞ₑ x :=
  pushCut_braiding (pr x) (pr y)

lemma rass_plus (x : Cut U) (y : Cut V) (z : Cut W) :
    rass (x ⊞ₑ y ⊞ₑ z) = (x ⊞ₑ y) ⊞ₑ z :=
  pushCut_associator_inv (pr x) (pr y) (pr z)

attribute [simp] pre_top cod_pre dim_pair cod_plus
attribute [simp] refl_chain chain_refl pre_refl pair_refl
attribute [simp] chain_swap_swap chain_ass_unass chain_unass_ass

variable (f : Drop U V) {x y : Cut V}

@[simp] theorem dirDist_pre (x y : Cut V) : dirDist (pre f x) (pre f y) = dirDist x y := by
  rw [dirDist_cod, ← pre_sup, cod_pre, cod_pre, ← dirDist_cod]

@[simp] theorem dist_pre (x y : Cut V) : dist (pre f x) (pre f y) = dist x y := by
  simp only [dist_eq_dirDist_add,dirDist_pre]

@[simp] theorem pre_le_pre : pre f x ≤ pre f y ↔ x ≤ y := by
  rw [← dirDist_eq_zero, dirDist_pre, dirDist_eq_zero]

@[simp] theorem pre_eq_pre : pre f x = pre f y ↔ x = y := by
  rw [← dist_eq_zero, dist_pre, dist_eq_zero]

theorem pre_mono (h : x ≤ y) : pre f x ≤ pre f y := (pre_le_pre f).mpr h

theorem Ratl.pre (hx : Ratl x) : Ratl (pre f x) := (rat_pre ..).mpr hx

theorem Free.pre (hx : Free x) : Free (pre f x) :=
  ⟨hx.rat.pre f, (cost_pre f hx.rat).trans hx.cost_zero⟩

@[simp] theorem dirDist_pre_bot (x : Cut V) : dirDist (pre f x) (pre f ⊥) = size x := by simp

@[simp] theorem size_pre_bot : size (pre f ⊥) = dim U - dim V := by
  rw [eq_sub_iff_add_eq]
  simpa using size_add_cod (pre f ⊥)

theorem size_pre (x : Cut V) : size (pre f x) = (dim U - dim V) + size x := by
  rw [← size_pre_bot f, ← dirDist_pre_bot f,
    dirDist_of_ge (pre_mono f bot_le), add_sub_cancel]

theorem dim_le_of_drop (f : Drop U V) : dim V ≤ dim U :=
  sub_nonneg.mp ((size_pre_bot f) ▸ size_nonneg (pre f ⊥))

theorem size_pre_of_dim (h : dim U = dim V) (x : Cut V) : size (pre f x) = size x := by
  rw [size_pre, h, sub_self, zero_add]

theorem pre_bot_of_dim (h : dim U = dim V) : pre f ⊥ = ⊥ := by
  rw [← size_eq_zero, size_pre_of_dim f h, size_bot]

open Limits

@[simp] lemma chain_cancel (g h : Drop V W) :
    f ≫ₑ g = f ≫ₑ h ↔ g = h :=
  ⟨fun e => Drop.ext ((cancel_mono f.emb).mp (congrArg Drop.emb e)), congrArg _⟩

theorem Drop.factor (g : Drop U W) (h : pre f ⊥ ≤ pre g ⊥) :
    ∃ k, f ≫ₑ k = g := by
  have h : Subobject.mk g.emb ≤ Subobject.mk f.emb := by
    rw [← imageSubobject_mono, ← imageSubobject_mono, (saturated_image _).le_iff,
      liftCut_image,liftCut_image,← Subobject.push_top, ← Subobject.push_top]
    exact h
  exact ⟨⟨Subobject.ofMkLEMk _ _ h⟩, Drop.ext (Subobject.ofMkLEMk_comp h)⟩

lemma Drop.isIso (h : pre f ⊥ = ⊥) : IsIso f.emb := by
  obtain ⟨g,e⟩ := f.factor (reflDrop _) (h.trans_le bot_le)
  have v : g ≫ₑ f = reflDrop _ := by
    rw [← chain_cancel f, ← chain_assoc,e,refl_chain,chain_refl]
  exact ⟨g.emb, congrArg Drop.emb v, congrArg Drop.emb e⟩

lemma Drop.equate (g : Drop U W) (h : pre f ⊥ = pre g ⊥) :
    ∃ k, f ≫ₑ k = g ∧ pre k ⊥ = ⊥ ∧ IsIso k.emb := by
  obtain ⟨k,rfl⟩ := f.factor g h.le
  rw [pre_chain,pre_eq_pre] at h
  exact ⟨k,rfl,h.symm,k.isIso h.symm⟩

end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer
