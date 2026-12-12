import OAI.Geometry.Skein.SignedDisk.WebSector.Boundary

/-!
Composition, tensor products and closed isomorphisms in bigraded differential categories satisfy the
graded interchange and Leibniz laws.
-/

/-! Notation and calculus for strict chain maps. -/

namespace OAI

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.Geometry.Skein.SignedDisk OAI.CategoryTheory.DGCat
open scoped Morita
namespace CategoryTheory.TwistedComplex

variable {S T U : Morita.BundledCategory} {x y z w : S}

def mul : S.homComplex y z →ₗ[ℂ] S.homComplex x y →ₗ[ℂ] S.homComplex x z :=
  (S.underlying.compPair x y z).e

scoped infixr:70 " ⊚₀ " => mul

lemma assoc (f : S.homComplex z w) (g : S.homComplex y z) (h : S.homComplex x y) :
    (f ⊚₀ g) ⊚₀ h = f ⊚₀ g ⊚₀ h := (S.underlying.assoc _ _ _).symm

def unit (S : Morita.BundledCategory) (x : S) : S.homComplex x x := S.underlying.id x

lemma left (f : S.homComplex x y) : unit S y ⊚₀ f = f := S.underlying.id_comp ..

lemma right (f : S.homComplex x y) : f ⊚₀ unit S x = f := S.underlying.comp_id ..

def map (F : S ⥤₀ T) : S.homComplex x y →ₗ[ℂ] T.homComplex (F.obj x) (F.obj y) :=
  (F.map x y).map

lemma map_mul (F : S ⥤₀ T) (f : S.homComplex y z) (g : S.homComplex x y) :
    map F (f ⊚₀ g) = map F f ⊚₀ map F g := F.map_comp ..

lemma map_unit (F : S ⥤₀ T) (x : S) : map F (unit S x) = unit T (F.obj x) := F.map_unit x

abbrev Homogeneous {X : Cochain} (d : Degree) (f : X) := f ∈ X.G d

lemma homogeneous_unit (S : Morita.BundledCategory) (x : S) : Homogeneous 0 (unit S x) :=
  S.underlying.id_degree x

lemma homogeneous_mul {d d'} {f : S.homComplex y z} {g : S.homComplex x y} (hf : Homogeneous d f)
    (hg : Homogeneous d' g) :
    Homogeneous (d+d') (f ⊚₀ g) := (S.underlying.compPair ..).deg hf hg

lemma homogeneous_map (F : S ⥤₀ T) {d} {f : S.homComplex x y} (hf : Homogeneous d f) :
    Homogeneous d (map F f) :=
  (F.map ..).preservesDegree hf

def diff {X : Cochain} : X →ₗ[ℂ] X := X.d
scoped notation "∂₀" => diff

lemma d_unit (S : Morita.BundledCategory) (x : S) : ∂₀ (unit S x) = 0 := S.underlying.id_closed x

lemma d_map (F : S ⥤₀ T) (f : S.homComplex x y) : ∂₀ (map F f) = map F (∂₀ f) :=
  ((F.map ..).comm f).symm

lemma d_mul {d} {f : S.homComplex y z} (hf : Homogeneous d f) (g : S.homComplex x y) :
    ∂₀ (f ⊚₀ g) = ∂₀ f ⊚₀ g + sign ℂ d • (f ⊚₀ ∂₀ g) :=
  (S.underlying.compPair ..).diff hf _

variable {u v r : T}

def tensor :
    S.homComplex x y →ₗ[ℂ] T.homComplex u v →ₗ[ℂ] (S.tensorProduct T).homComplex (x, u) (y, v) :=
  (product ..).e

scoped infixr:75 " ⊗₀ " => TwistedComplex.tensor

lemma homogeneous_tensor {d d'} {f : S.homComplex x y} {g : T.homComplex u v}
    (hf : Homogeneous d f) (hg : Homogeneous d' g) : Homogeneous (d+d') (f ⊗₀ g) :=
  (product ..).deg hf hg

lemma d_tensor {d} {f : S.homComplex x y} (hf : Homogeneous d f) (g : T.homComplex u v) :
    ∂₀ (f ⊗₀ g) = ∂₀ f ⊗₀ g + sign ℂ d • (f ⊗₀ ∂₀ g) :=
  (product ..).diff hf g

lemma mul_tensor {d d'} {g : T.homComplex v r} {h : S.homComplex x y}
    (hg : Homogeneous d g) (hh : Homogeneous d' h) (f : S.homComplex y z) (k : T.homComplex u v) :
    (f ⊗₀ g) ⊚₀ (h ⊗₀ k) = koszulSign d d' • ((f ⊚₀ h) ⊗₀ (g ⊚₀ k)) :=
  Tensor.pair_eq _ _ hg hh _ _

lemma tensor_unit : unit S x ⊗₀ unit T u = unit _ _ := rfl

def tensorFunctor {V : Morita.BundledCategory} (F : S ⥤₀ U) (G : T ⥤₀ V) :
    S.tensorProduct T ⥤₀ U.tensorProduct V :=
  DGFunctor.tensor F G

lemma map_tensorFunctor {V : Morita.BundledCategory} (F : S ⥤₀ U) (G : T ⥤₀ V)
    (f : S.homComplex x y) (g : T.homComplex u v) :
    map (tensorFunctor F G) (f ⊗₀ g) = map F f ⊗₀ map G g :=
  Tensor.map_prod _ _ _ _

end CategoryTheory.TwistedComplex

open OAI.CategoryTheory.TwistedComplex

namespace Geometry.Skein.SignedDisk.ChainIso
variable {S T U : Morita.BundledCategory} {x y z : S}

lemma val_inv (p : ChainIso S x y) : p.val ⊚₀ p.inv = unit S y := p.cancel

lemma inv_val (p : ChainIso S x y) : p.inv ⊚₀ p.val = unit S x := p.cancelInv

lemma d_val (p : ChainIso S x y) : ∂₀ p.val = 0 := p.closed

lemma d_inv (p : ChainIso S x y) : ∂₀ p.inv = 0 := p.closedInv

lemma val_inv_assoc (p : ChainIso S x y) (f : S.homComplex z y) :
    p.val ⊚₀ p.inv ⊚₀ f = f := by rw [← assoc, val_inv, left]

lemma inv_val_assoc (p : ChainIso S x y) (f : S.homComplex z x) :
    p.inv ⊚₀ p.val ⊚₀ f = f := by rw [← assoc, inv_val, left]

lemma ext {p q : ChainIso S x y} (h : p.val = q.val) : p = q := by
  have : p.inv = q.inv := by
    rw [← q.inv_val_assoc p.inv, ← h, val_inv, right]
  cases p; cases q; congr

def make (f : S.homComplex x y) (g : S.homComplex y x)
    (gf : Homogeneous 0 f) (gg : Homogeneous 0 g) (df : ∂₀ f = 0) (dg : ∂₀ g = 0)
    (fg : f ⊚₀ g = unit S y) (gf' : g ⊚₀ f = unit S x) : ChainIso S x y :=
  ⟨f, g, gf, gg, df, dg, fg, gf'⟩

def refl (S : Morita.BundledCategory) (x : S) : ChainIso S x x :=
  make (unit S x) (unit S x) (homogeneous_unit ..) (homogeneous_unit ..) (d_unit ..) (d_unit ..)
    (left _) (left _)

def symm (p : ChainIso S x y) : ChainIso S y x :=
  make p.inv p.val p.grInv p.gr p.d_inv p.d_val p.inv_val p.val_inv

def trans (p : ChainIso S x y) (q : ChainIso S y z) : ChainIso S x z :=
  make (q.val ⊚₀ p.val) (p.inv ⊚₀ q.inv)
    (zero_add (0 : Degree) ▸ homogeneous_mul q.gr p.gr)
    (zero_add (0 : Degree) ▸ homogeneous_mul p.grInv q.grInv)
    (by rw [d_mul q.gr, d_val, d_val]; simp)
    (by rw [d_mul p.grInv, d_inv, d_inv]; simp)
    (by rw [assoc, val_inv_assoc, val_inv])
    (by rw [assoc, inv_val_assoc, inv_val])

def map (F : S ⥤₀ T) (p : ChainIso S x y) : ChainIso T (F.obj x) (F.obj y) :=
  make (CategoryTheory.TwistedComplex.map F p.val) (CategoryTheory.TwistedComplex.map F p.inv)
    (homogeneous_map F p.gr) (homogeneous_map F p.grInv)
    (by rw [d_map, d_val, map_zero]) (by rw [d_map, d_inv, map_zero])
    (by rw [← map_mul, val_inv, map_unit])
    (by rw [← map_mul, inv_val, map_unit])

def outer {u v : T} (p : ChainIso S x y) (q : ChainIso T u v) :
    ChainIso (S.tensorProduct T) (x, u) (y, v) :=
  make (p.val ⊗₀ q.val) (p.inv ⊗₀ q.inv)
    (zero_add (0 : Degree) ▸ homogeneous_tensor p.gr q.gr)
    (zero_add (0 : Degree) ▸ homogeneous_tensor p.grInv q.grInv)
    (by rw [d_tensor p.gr, d_val, d_val]; simp)
    (by rw [d_tensor p.grInv, d_inv, d_inv]; simp)
    (by rw [mul_tensor q.gr p.grInv, zero_koszulSign, one_smul, val_inv, val_inv, tensor_unit])
    (by rw [mul_tensor q.grInv p.gr, zero_koszulSign, one_smul, inv_val, inv_val, tensor_unit])

def iso (p : ChainIso S x y) : S.Iso x y where
  val := (S.homComplex ..).cl p.val p.closed
  inv := (S.homComplex ..).cl p.inv p.closedInv
  degree := (S.homComplex ..).cl_G _ p.gr
  inv_degree := (S.homComplex ..).cl_G _ p.grInv
  inverse_laws := by
    constructor
    · rw [Morita.IndexedCategory.mul, Pairing.H_cl]
      exact Cochain.cl_congr _ p.cancel
    · rw [Morita.IndexedCategory.mul, Pairing.H_cl]
      exact Cochain.cl_congr _ p.cancelInv

end Geometry.Skein.SignedDisk.ChainIso

end

end OAI
