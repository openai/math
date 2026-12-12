import OAI.CategoryTheory.DGCat.TriangularTwist

/-!
Matrices on countable families of objects give an ambient category with countable direct sums.
-/

namespace OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

open OAI.Algebra.BigradedComplex BigradedDG
noncomputable section
open scoped Classical BigOperators

variable {A : DGCategory}

namespace Pairing

variable {I : Type} {C D F : Cochain} {L : I→ Cochain}

def coprodLeft (p : ∀ i, BigradedDG.Pairing (L i) C F) : BigradedDG.Pairing (coprod L) C F where
 e := Coprod.casesL fun i => (p i).e
 deg i j x y hx hy := Coprod.on_degree (d := i)
   (fun x => Coprod.casesL (fun i => (p i).e) x y ∈ F.G (i+j)) (by simp)
   (fun k _ ha => by rw [Coprod.casesL_put]; exact (p k).deg ha hy)
   (fun _ _ a b => by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ a b) hx
 diff i x hx y := Coprod.on_degree (d := i)
   (fun x => F.d (Coprod.casesL (fun i => (p i).e) x y) = Coprod.casesL (fun i => (p i).e) ((coprod L).d x) y + sign ℂ i • Coprod.casesL (fun i => (p i).e) x (C.d y))
   (by simp)
   (fun k _ ha => by rw [Coprod.d_put, Coprod.casesL_put, Coprod.casesL_put]; exact (p k).diff ha y)
   (fun _ _ a b => by simp only [map_add, LinearMap.add_apply, smul_add, a, b]; abel) hx

@[simp] lemma coprodLeft_inclusion (p : ∀ i, BigradedDG.Pairing (L i) C F) (i x y) :
 (coprodLeft p).e (Coprod.put L i x) y = (p i).e x y := by change Coprod.casesL (fun i => (p i).e) (Coprod.put L i x) y= _; rw [Coprod.casesL_put]

open BigradedDG.Cochain.GradedProduct

private def piPair (p : ∀ i, BigradedDG.Pairing D C (L i)) : D →ₗ[ℂ] C→ₗ[ℂ] ((i : I) → (L i).V) :=
 LinearMap.mk₂ ℂ (fun d c i => (p i).e d c)
   (fun d e c => funext fun i => by rw [map_add]; rfl)
   (fun a d c => funext fun i => by rw [map_smul]; rfl)
   (fun d a b => funext fun i => by rw [map_add]; rfl)
   (fun a d c => funext fun i => by rw [map_smul]; rfl)

private lemma piPair_mem (p : ∀ i, BigradedDG.Pairing D C (L i)) (d c) :
    piPair p d c ∈ gradedSpan L := by
 induction d using D.cx.toGrading.induction with
 | A d e hd he => rw [map_add,LinearMap.add_apply]; exact Submodule.add_mem _ hd he
 | H j d hj =>
   induction c using C.cx.toGrading.induction with
   | A c b hc hb=> rw [map_add]; exact Submodule.add_mem _ hc hb
   | H k c hk=> exact mem_span L _ (j+k) (fun i => (p i).deg hj hk)

private def productLinear (p : ∀ i, BigradedDG.Pairing D C (L i)) :
    D →ₗ[ℂ] C →ₗ[ℂ] Cochain.GradedProduct.product L := {
 toFun d := (piPair p d).codRestrict (gradedSpan L) (fun c => piPair_mem p d c)
 map_add' a b := LinearMap.ext fun x => Subtype.ext <| DFunLike.congr_fun (map_add (piPair p) a b) x
 map_smul' k a := LinearMap.ext fun x => Subtype.ext <| DFunLike.congr_fun (map_smul (piPair p) k a) x
}
def product (p : ∀ i, BigradedDG.Pairing D C (L i)) :
    BigradedDG.Pairing D C (Cochain.GradedProduct.product L) where
  e := productLinear p
  deg _ _ _ _ h g := (mem_deg L).mpr (fun i => (p i).deg h g)
  diff _i _c h d := ext L fun i => (p i).diff h d

end Pairing

variable (A)

structure CountableFamily where
 indices : Set ℕ
 obj : indices→ A.Obj

namespace CountableFamily
variable (x y z w : CountableFamily A)

abbrev homFamily (a : A.Obj) (j : y.indices) := A.homComplex a (y.obj j)

abbrev column (a : A.Obj) : Cochain := coprod (homFamily A y a)

abbrev homMatrix : Cochain :=
  Cochain.GradedProduct.product (fun i : x.indices => column A y (x.obj i))

variable {A x y z w}

def precomposeColumn (z : CountableFamily A) (a b : A.Obj) :
    BigradedDG.Pairing (column A z b) (A.homComplex a b) (column A z a) :=
 Pairing.coprodLeft fun i => (A.comp a b (z.obj i)).post (Coprod.put (homFamily A z a) i)

@[simp] lemma precomposeColumn_inclusion (a b : A.Obj) (z : CountableFamily A) (i x y) :
    (precomposeColumn (A := A) z a b).e (Coprod.put _ i x) y = Coprod.put _ i
      ((A.comp ..).e x y) := by
 rw [precomposeColumn, Pairing.coprodLeft_inclusion];rfl

def applyColumn (a : A.Obj) : BigradedDG.Pairing (homMatrix A y z) (column A y a) (column A z a) :=
 Coprod.right fun i => (precomposeColumn z a (y.obj i)).arg₁ (Cochain.GradedProduct.coord _ i)

@[simp] lemma applyColumn_inclusion (a) (z' : homMatrix A y z) (i x) :
    (applyColumn a).e z' (Coprod.put (homFamily A y a) i x) = (precomposeColumn z a _).e
      (Cochain.GradedProduct.ev _ z' i) x := by
  rw [applyColumn, Coprod.right_put, Pairing.e_arg₁]; rfl

def comp (A) (x y z : CountableFamily A) :
    BigradedDG.Pairing (homMatrix A y z) (homMatrix A x y) (homMatrix A x z) :=
 Pairing.product fun i => (applyColumn (A := A) (x.obj i)).arg₂ (Cochain.GradedProduct.coord _ i)

@[simp] lemma eval_comp (g : homMatrix A y z) (f : homMatrix A x y) (i) :
    Cochain.GradedProduct.ev _ ((comp A x y z).e g f) i = (applyColumn (x.obj i)).e g
      (Cochain.GradedProduct.ev _ f i) := rfl

section
open BigradedDG.Cochain.GradedProduct

private lemma precomposeColumn_assoc (t : CountableFamily A) (a b c) (u : column A t c)
   (v : A.homComplex b c) (s : A.homComplex a b) :
   (precomposeColumn t a b).e ((precomposeColumn t b c).e u v) s = (precomposeColumn t a c).e u
     ((A.comp a b c).e v s) := by
 induction u using Coprod.induction with
 | _zero => simp
 | _add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
 | _put i x => simp only [precomposeColumn_inclusion]; rw [A.assoc']

lemma applyColumn_precompose (k : homMatrix A z w) (a b) (q : column A z b) (n : A.homComplex a b) :
 (applyColumn a).e k ((precomposeColumn z a b).e q n) = (precomposeColumn w a b).e
   ((applyColumn b).e k q) n := by
 induction q using Coprod.induction with
 | _zero => simp
 | _add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
 | _put i x => rw [precomposeColumn_inclusion,applyColumn_inclusion,applyColumn_inclusion,precomposeColumn_assoc]

lemma assoc (h : homMatrix A z w) (g : homMatrix A y z) (f : homMatrix A x y) :
    (comp A x z w).e h ((comp A x y z).e g f) =
    (comp A x y w).e ((comp A y z w).e h g) f := by
  apply Cochain.GradedProduct.ext; intro i
  rw [eval_comp, eval_comp, eval_comp]
  let f' := Cochain.GradedProduct.ev _ f i
  generalize t : ev _ f i = e
  clear t
  induction e using Coprod.induction with
  | _zero => simp
  | _add e₁ e₂ h₁ h₂=> simp [h₁,h₂]
  | _put j v=> rw [applyColumn_inclusion,applyColumn_inclusion,eval_comp,applyColumn_precompose]

end
open BigradedDG.Cochain

/-- Identity matrix on a countable sum. -/
def unit (A) (x : CountableFamily A) : homMatrix A x x := GradedProduct.tuple _ 0
   (fun i => Coprod.put (homFamily A x (x.obj i)) i (A.unit (x.obj i)))
   (fun i => (Coprod.put (homFamily A x (x.obj i)) i).preservesDegree (A.unit_deg))

variable (A x) in
@[simp] lemma eval_unit (i) :
    GradedProduct.ev _ (unit A x) i = Coprod.put (homFamily A x _) i (A.unit (x.obj i)) := rfl

private lemma unit_left (f : homMatrix A x y) : (comp A x y y).e (unit A y) f = f := by
 apply GradedProduct.ext; intro i
 rw [eval_comp]; generalize e : GradedProduct.ev _ f i = F
 clear e
 induction F using Coprod.induction with
 | _zero => simp | _add x y hx hy => simp [hx,hy]
 | _put j u => rw [applyColumn_inclusion, eval_unit, precomposeColumn_inclusion, A.comp_id]

lemma precomposeColumn_unit (a : A.Obj) (z : CountableFamily A) (u : column A z a) :
    (precomposeColumn z a a).e u (A.unit a) = u := by
 induction u using Coprod.induction with
 | _zero => simp | _add x y hx hy => simp [hx,hy]
 | _put => rw [precomposeColumn_inclusion,A.id_comp]

private lemma unit_right (f : homMatrix A x y) : (comp A x x y).e f (unit A x) = f := by
 apply GradedProduct.ext; intro i
 rw [eval_comp, eval_unit, applyColumn_inclusion]; exact precomposeColumn_unit ..

lemma unit_degree (x : CountableFamily A) : unit A x ∈ (homMatrix A x x).G 0 :=
  GradedProduct.tuple_in ..

private lemma d_unit (x : CountableFamily A) : (homMatrix A x x).d (unit A x) = 0 := by
 apply GradedProduct.ext; intro i
 rw [GradedProduct.ev_d, eval_unit, Coprod.d_put, A.unit_closed]
 exact (Coprod.put _ i).map_zero

end CountableFamily

def sumClosure (A : DGCategory) : DGCategory where
  Obj := CountableFamily A
  homComplex := CountableFamily.homMatrix A
  comp := CountableFamily.comp A
  assoc' := CountableFamily.assoc
  units := {
    u := CountableFamily.unit A
    deg := CountableFamily.unit_degree
    d := CountableFamily.d_unit
    before _i _j := CountableFamily.unit_right
    after _i _j := CountableFamily.unit_left }

end

end OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

/-! ## Inclusions and projections -/

namespace OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

open OAI.Algebra.BigradedComplex BigradedDG
open scoped Classical BigOperators
open Function
noncomputable section

variable {A : DGCategory}
namespace CountableFamily
variable (x : CountableFamily A) (u : Set ℕ)

def singleton (A) (a : A.Obj) : CountableFamily A where
 indices := {0}
 obj _ := a

variable (y : CountableFamily A)

structure Embedding where
  map : x.indices ↪ y.indices
  obj_eq : ∀ i, x.obj i = y.obj (map i)

namespace Embedding
variable {x y}
open BigradedDG.Cochain
variable (u : Embedding x y)

def inclusion : (sumClosure A).homComplex x y := GradedProduct.tuple
    _ 0 (fun i => Coprod.put (homFamily A y (x.obj i)) (u.map i) (A.eqToHom (u.obj_eq i)))
      (fun i => (Coprod.put (homFamily A y (x.obj i)) (u.map i)).preservesDegree
          (A.eqToHom_degree ..))

@[simp] lemma eval_inclusion (i) :
    GradedProduct.ev (fun i => column A y (x.obj i)) u.inclusion i = Coprod.put _ (u.map i)
      (A.eqToHom (u.obj_eq i)) := rfl

@[simp] lemma d_inclusion : ((sumClosure A).homComplex x y).d u.inclusion = 0 := by
 apply GradedProduct.ext; intro i
 rw (transparency := .default) [GradedProduct.ev_d, eval_inclusion, Coprod.d_put, A.eqToHom_closed]
 exact (Coprod.put (homFamily A y (x.obj i)) (u.map i)).map_zero

lemma inclusion_degree : inclusion u ∈ ((sumClosure A).homComplex x y).G 0 :=
  GradedProduct.tuple_in ..

/-- Precomposition with a summand inclusion extracts a column. -/
lemma eval_comp_inclusion {z} (f : (sumClosure A).homComplex y z) (i : x.indices) :
 GradedProduct.ev (fun i => column A z (x.obj i)) (((sumClosure A).comp x y z).e f u.inclusion) i =
      (precomposeColumn z (x.obj i) (y.obj (u.map i))).e (GradedProduct.ev _ f (u.map i))
        (A.eqToHom (u.obj_eq i)) := by
  change GradedProduct.ev _ ((comp A x y z).e f u.inclusion) i = _
  erw [eval_comp, eval_inclusion, applyColumn_inclusion]

end Embedding

/-- A family of disjoint embeddings covering the column indices. -/
structure Partition {I : Type} (R : I→CountableFamily A) (Y : CountableFamily A) where
 embedding (i) : (R i).Embedding Y
 exhaustive (j : Y.indices) : ∃ i a, (embedding i).map a = j
 separate {i k} (u : i ≠ k) : ∀ a b, (embedding i).map a ≠ (embedding k).map b

namespace Partition
variable {I : Type} {T : I→CountableFamily A} {Y : CountableFamily A} (R : Partition T Y)
variable {X : CountableFamily A}

private lemma precompose_cast_cancel (a b : A.Obj) (X : CountableFamily A) (e : a = b)
    (q : column A X b) :
    ((precomposeColumn X b a).e
    ((precomposeColumn X a b).e q (A.eqToHom e)) (A.eqToHom e.symm)) = q := by
 subst b;
 simp only [DGCategory.eqToHom_refl]
 rw [CountableFamily.precomposeColumn_unit, CountableFamily.precomposeColumn_unit]

private lemma precompose_cast_degree {a b : A.Obj} (X : CountableFamily A) {e : a = b} (χ)
    (f : column A X b) (p : f ∈ (column A X b).G χ) :
  ((precomposeColumn X a b).e f (A.eqToHom e)) ∈ (column A X a).G χ := by
  simpa using (precomposeColumn X a b).deg p (A.eqToHom_degree ..)

open BigradedDG.Cochain

private def familyColumn {X : CountableFamily A} (v : ∀ i, (sumClosure A).homComplex (T i) X)
    (i : I) (j) :
    column A X ((T i).obj j) :=
  GradedProduct.ev _ (v i) j

private def block (j : Y.indices) := (R.exhaustive j).choose

private def index (j : Y.indices) := (R.exhaustive j).choose_spec.choose

private lemma embedding_index (j : Y.indices) : (R.embedding (R.block j)).map (R.index j) = j :=
  (R.exhaustive j).choose_spec.choose_spec

private def assembledColumn (v : ∀ i, (sumClosure A).homComplex (T i) X) (j : Y.indices) :
    column A X (Y.obj j) :=
 (precomposeColumn X (Y.obj j) ((T (R.block j)).obj (R.index j))).e (familyColumn v _ _)
   (A.eqToHom (show Y.obj j = _ from (congrArg Y.obj (R.embedding_index j).symm).trans
       ((R.embedding _).obj_eq (R.index j)).symm))

private lemma sigma_ext {i k : I} (a : (T i).indices) (b : (T k).indices)
    (e : (R.embedding i).map a = (R.embedding k).map b) : (⟨i, a⟩ : Σ j, (T j).indices) =
      ⟨k, b⟩ := by
  by_cases u : i = k
  · subst k; rw [(R.embedding i).map.injective e]
  exact False.elim (R.separate u a b e)

private lemma assembledColumn_apply (v : ∀ i, (sumClosure A).homComplex (T i) X) (i a) (j)
    (e : j = (R.embedding i).map a) :
 R.assembledColumn v j = (precomposeColumn X (Y.obj j) ((T i).obj a)).e
     (familyColumn v i a) (A.eqToHom (b := (T i).obj a) ((congrArg Y.obj e).trans
           ((R.embedding i).obj_eq a).symm)) := by
  let V :
      ∀ (k : Σ i : I, (T i).indices), (w : j = (R.embedding k.1).map k.2) → column A X (Y.obj j) :=
        fun k w =>
       (precomposeColumn X (Y.obj j) ((T k.1).obj k.2)).e (familyColumn v k.1 k.2) (A.eqToHom ((congrArg Y.obj w).trans ((R.embedding k.1).obj_eq k.2).symm))
  change V ⟨R.block j, R.index j⟩ (R.embedding_index j).symm = V ⟨i, a⟩ e
  have tv (k l : Σ i:I,(T i).indices) (w s') (x : k=l) : V k w = V l s' := by subst l; rfl
  exact tv ⟨R.block j, R.index j⟩ ⟨i, a⟩ (R.embedding_index j).symm e
    (R.sigma_ext _ _ ((R.embedding_index j).trans e))

lemma assembledColumn_degree {v : ∀ i, (sumClosure A).homComplex (T i) X} {χ}
    (h : ∀ i, v i ∈ ((sumClosure A).homComplex (T i) X).G χ) (j : Y.indices) :
 R.assembledColumn v j ∈ (column A X (Y.obj j)).G χ := by
 unfold assembledColumn
 apply precompose_cast_degree; exact (GradedProduct.mem_deg _).mp (h _) _

def desc {v : ∀ i, (sumClosure A).homComplex (T i) X} {χ}
    (h : ∀ i, v i ∈ ((sumClosure A).homComplex (T i) X).G χ) :
    (sumClosure A).homComplex Y X :=
 GradedProduct.tuple _ χ (R.assembledColumn v) (R.assembledColumn_degree h)

lemma desc_degree {v : ∀ i, (sumClosure A).homComplex (T i) X} {χ}
    (h : ∀ i, v i ∈ ((sumClosure A).homComplex (T i) X).G χ) :
 R.desc h ∈ ((sumClosure A).homComplex Y X).G χ := GradedProduct.tuple_in ..

lemma inclusion_desc {v : ∀ i, (sumClosure A).homComplex (T i) X} {χ}
    (h : ∀ i, v i ∈ ((sumClosure A).homComplex (T i) X).G χ) (i : I) :
  ((sumClosure A).comp (T i) Y X).e (R.desc h) (R.embedding i).inclusion = v i := by
 apply GradedProduct.ext; intro a
 erw [(R.embedding i).eval_comp_inclusion]
 rw [desc, GradedProduct.tuple_ev, assembledColumn_apply R v i a _ rfl]
 exact precompose_cast_cancel ..

include R
lemma hom_ext {v w : (sumClosure A).homComplex Y X}
    (h : ∀ i, ((sumClosure A).comp ..).e v (R.embedding i).inclusion = ((sumClosure A).comp ..).e w
        (R.embedding i).inclusion) : v = w := by
 apply GradedProduct.ext; intro a
 obtain ⟨i, j, rfl⟩ := R.exhaustive a
 have t :=
   congrArg (fun p : (sumClosure A).homComplex (T i) X => GradedProduct.ev
       (fun k => column A X ((T i).obj k)) p j) (h i)
 erw [Embedding.eval_comp_inclusion, Embedding.eval_comp_inclusion] at t
 have e :=
   congrArg (fun v' => (precomposeColumn X _ _).e v' (A.eqToHom (((R.embedding i).obj_eq j).symm)))
     t
 rwa [precompose_cast_cancel .., precompose_cast_cancel ..] at e

end Partition
end CountableFamily

end

end OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

namespace OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

open OAI.Algebra.BigradedComplex BigradedDG Set Function
open scoped BigOperators Classical
noncomputable section

variable {A : DGCategory} {I : Type}
namespace CountableFamily
variable (f : I→CountableFamily A) (U : I ↪ ℕ)

private def indexEmbedding : (Σ i : I, (f i).indices) ↪ ℕ where
 toFun i := Nat.pair (U i.1) i.2.val
 inj' := by
   rintro ⟨i, a⟩ ⟨j, b⟩ e
   obtain ⟨rfl, l⟩ := Nat.pair_eq_pair.mp e |>.imp_left (U.injective ·)
   rw [show a = b from Subtype.ext l]

private def indexEquiv : (Σ i : I, (f i).indices) ≃ Set.range (indexEmbedding f U) :=
 Equiv.ofBijective _ (show Function.Bijective (fun i:Σ i : I,
       (f i).indices => (⟨ indexEmbedding f U i, i, rfl⟩ : Set.range ⇑(indexEmbedding f U))) from
   ⟨fun _i _j h => (indexEmbedding f U).injective (congrArg Subtype.val h), fun ⟨_, ⟨j, h⟩⟩ => ⟨j, Subtype.ext h⟩⟩)

def flatten : CountableFamily A where
 indices := Set.range (indexEmbedding f U)
 obj i := ((fun j : Σ i : I, (f i).indices => (f j.1).obj j.2) ((indexEquiv f U).symm i))

def blockEmbedding (i : I) : (f i).Embedding (flatten f U) where
 map := { toFun := fun x => (indexEquiv f U) ⟨i, x⟩, inj' := fun _ _ h => eq_of_heq (Sigma.ext_iff.mp ((indexEquiv f U).injective h)).2 }
 obj_eq j := by
   change (f i).obj j = (fun k : Σ i : I, (f i).indices => (f k.1).obj k.2)
     ((indexEquiv f U).symm ((indexEquiv f U) ⟨i, j⟩))
   rw [Equiv.symm_apply_apply]

def flattenPartition : Partition f (flatten f U) where
 embedding := blockEmbedding f U
 exhaustive i := by
   obtain ⟨⟨j, a⟩, rfl⟩ := (indexEquiv f U).surjective i; exact ⟨_, _, rfl⟩
 separate {i j} e x y h := e (Sigma.mk.inj ((indexEquiv f U).injective h)).1

end CountableFamily

variable (A)

structure CoproductData (f : I→A.Obj) (x : A.Obj) where
 inc : ∀ i, A.homComplex (f i) x
 inc_degree i : inc i ∈ (A.homComplex (f i) x).G 0
 inc_closed i : (A.homComplex (f i) x).d (inc i) = 0
 desc : ∀ ⦃y d⦄ {u : ∀ i, A.homComplex (f i) y}, (∀ i, u i ∈ (A.homComplex (f i) y).G d)→ A.homComplex x y
 desc_degree : ∀ ⦃y d⦄ {u : ∀ i, A.homComplex (f i) y} (w), desc (d := d) (u := u) w ∈ (A.homComplex x y).G d
 inc_desc : ∀ ⦃y d i⦄ {u : ∀ i, A.homComplex (f i) y} (w), (A.comp _ _ y).e (desc (d := d) (u := u) w) (inc i) = u i
 hom_ext : ∀ ⦃v⦄ {p q : A.homComplex x v}, (∀ i, (A.comp _ _ _).e p (inc i) = (A.comp _ _ _).e q (inc i)) → p = q

namespace CountableFamily.Partition
variable {A}

def coproductData {T : I→CountableFamily A} {Y : CountableFamily A} (e : Partition T Y) :
    CoproductData (sumClosure A) T Y where
 inc i := (e.embedding i).inclusion
 inc_degree _i := Embedding.inclusion_degree _
 inc_closed _i := Embedding.d_inclusion _
 desc _ _ _u w := e.desc w
 desc_degree _ _ _ _ := e.desc_degree _
 inc_desc _ _ i _ w := e.inclusion_desc w i
 hom_ext _ _ _ := e.hom_ext

end CountableFamily.Partition

end

end OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

namespace OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

open OAI.Algebra.BigradedComplex BigradedDG Function
noncomputable section

variable {A : DGCategory} {I : Type} {g : I→A.Obj} {Y : A.Obj}
namespace CoproductData
variable {B : I → Twist A} (C : CoproductData A (fun i => (B i).obj) Y)

def sumTwist : A.homComplex Y Y :=
 C.desc (u := fun i => (A.comp (B i).obj (B i).obj Y).e (C.inc i) (B i).twist)
   (d := step) fun i => by
       have ip := (A.comp (B i).obj (B i).obj Y).deg (C.inc_degree i) (B i).degree
       simpa using ip

lemma sumTwist_inclusion (i) :
    (A.comp (B i).obj Y Y).e (C.sumTwist) (C.inc i) = (A.comp ..).e (C.inc i) (B i).twist :=
      C.inc_desc _

lemma sumTwist_degree : C.sumTwist ∈ (A.homComplex Y Y).G step := by
  unfold sumTwist; apply C.desc_degree

lemma sumTwist_maurer_cartan :
    (A.homComplex Y Y).d C.sumTwist + (A.comp Y Y Y).e C.sumTwist C.sumTwist = 0 := by
 apply C.hom_ext
 intro i
 rw [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply]
 have h := (A.comp (B i).obj Y Y).diff C.sumTwist_degree (C.inc i)
 rw [sumTwist_inclusion, (A.comp ..).diff (C.inc_degree i), C.inc_closed, map_zero, map_zero,
     LinearMap.zero_apply, sign_zero, one_smul, smul_zero, add_zero, zero_add] at h
 rw [← h, ← A.assoc', sumTwist_inclusion, A.assoc', sumTwist_inclusion, ← A.assoc', ← map_add,
     (B i).maurer_cartan, map_zero]

def twistedSum : Twist A := ⟨Y, C.sumTwist, C.sumTwist_degree, C.sumTwist_maurer_cartan⟩

def twistedCoproduct : CoproductData (twistCategory A) B C.twistedSum where
 inc i := C.inc i
 inc_degree i := C.inc_degree i
 inc_closed i := by
   change Twist.differential A (B i) C.twistedSum (C.inc i) = 0
   erw [Twist.differential_homogeneous' A _ _ (C.inc_degree i)]
   change (A.homComplex (B i).obj Y).d (C.inc i) + (A.comp (B i).obj Y Y).e C.sumTwist (C.inc i) -
     sign ℂ 0 • (A.comp ..).e (C.inc i) (B i).twist = _
   rw [C.inc_closed, sumTwist_inclusion, sign_zero, one_smul, zero_add, sub_self]; rfl
 desc P d u h := C.desc (u := fun i => (u i : A.homComplex _ _)) (fun i => h i)
 desc_degree _ _ u h := C.desc_degree (y := _) (u := fun i => (u i : A.homComplex _ _)) h
 inc_desc P χ i u d := C.inc_desc (i := i) (u := fun i => (u i : A.homComplex _ _)) (d := χ) d
 hom_ext _ p q h := C.hom_ext (v := _) (p := p) (q := q) h

end CoproductData
variable (A)

private abbrev twistedSums := twistCategory (sumClosure A)

def coproductObj {T : I→ (twistedSums A).Obj} (u : I↪ℕ) : (twistedSums A).Obj :=
  (CountableFamily.Partition.coproductData (A := A) (CountableFamily.flattenPartition
        (fun i => (T i).obj) u)).twistedSum

def coproductData (T : I→ (twistedSums A).Obj) (u : I↪ℕ) :
    CoproductData (twistedSums A) T (coproductObj A (T := T) u) :=
  CoproductData.twistedCoproduct (CountableFamily.Partition.coproductData (A := A)
      (CountableFamily.flattenPartition (fun i => (T i).obj) u))

end

end OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

/-! ## Binary sums -/

namespace OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

open OAI.Algebra.BigradedComplex BigradedDG
open scoped BigOperators Classical
noncomputable section

variable {A : DGCategory}
namespace CoproductData
variable {x y z : A.Obj}

abbrev either (x y : A.Obj) : Bool→A.Obj | true=>x | false=>y

variable (p : CoproductData A (either x y) z)

private def fstComponent : ∀ b, A.homComplex (either (A := A) x y b) x
 | true => A.unit x
 | false => 0

private def sndComponent : ∀ b, A.homComplex (either (A := A) x y b) y
 | true => 0
 | false => A.unit y

private lemma fstComponent_degree (i : Bool) :
    fstComponent (x := x) (y := y) i ∈ (A.homComplex _ _).G 0 := by
  cases i; exact Submodule.zero_mem _; exact A.unit_deg

private lemma sndComponent_degree (i : Bool) :
    sndComponent (x := x) (y := y) i ∈ (A.homComplex _ _).G 0 := by
  cases i; exact A.unit_deg; exact Submodule.zero_mem _

def fst := p.desc (fstComponent_degree (x := x) (y := y))

def snd := p.desc (sndComponent_degree (x := x) (y := y))
attribute [local simp] fst snd
theorem inl_fst : (A.comp x z x).e p.fst (p.inc true) = A.unit x :=
  p.inc_desc (i := true) fstComponent_degree

theorem inr_fst : (A.comp y z x).e p.fst (p.inc false) = 0 :=
  p.inc_desc (i := false) fstComponent_degree

theorem inl_snd : (A.comp x z y).e p.snd (p.inc true) = 0 :=
  p.inc_desc (i := true) sndComponent_degree

theorem inr_snd : (A.comp y z y).e p.snd (p.inc false) = A.unit y :=
  p.inc_desc (i := false) sndComponent_degree

private lemma closed_binaryDesc {v} (t : ∀ i, A.homComplex (either x y i) v)
    (h : ∀ i, t i ∈ (A.homComplex ..).G 0)
    (w : ∀ i, (A.homComplex ..).d (t i) = 0) :
      (A.homComplex z v).d (p.desc h) = 0 := by
 apply p.hom_ext; intro i
 have l := (A.comp ..).diff (p.desc_degree h) (p.inc i)
 rw [p.inc_desc, w, p.inc_closed, map_zero, smul_zero, add_zero] at l
 exact (l.symm.trans (by rw [map_zero, LinearMap.zero_apply]))

def biproductData : BiproductData A x y z := {
 inl := p.inc true
 inr := p.inc false
 fst := p.fst, snd := p.snd
 inl_degree := p.inc_degree true, inr_degree := p.inc_degree false
 fst_degree := p.desc_degree fstComponent_degree, snd_degree := p.desc_degree sndComponent_degree
 inl_closed := p.inc_closed true, inr_closed := p.inc_closed false
 fst_closed := p.closed_binaryDesc fstComponent fstComponent_degree (by rintro (_|_); exact map_zero _; exact A.unit_closed _)
 snd_closed := p.closed_binaryDesc sndComponent sndComponent_degree (by rintro (_|_); exact A.unit_closed _; exact map_zero _)
 inl_fst := p.inl_fst, inr_snd := p.inr_snd, inl_snd := p.inl_snd, inr_fst := p.inr_fst
 total := by
   apply p.hom_ext; rintro (_|_)
   · change ((A.comp y z z).e _) _ = ((A.comp y z z).e _ ) _
     rw [map_add, LinearMap.add_apply, ← A.assoc', ← A.assoc', p.inr_fst, p.inr_snd, A.comp_id,
         map_zero, zero_add, A.id_comp]
   change ((A.comp x z z).e _) _ = ((A.comp x z z).e _) _
   rw [map_add, LinearMap.add_apply, ← A.assoc', ← A.assoc', p.inl_fst, p.inl_snd, A.id_comp, map_zero, add_zero, A.comp_id] }

end CoproductData

end

end OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

namespace OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

open OAI.Algebra.BigradedComplex BigradedDG
open scoped BigOperators Classical
noncomputable section

variable {A : DGCategory}
namespace CountableFamily

variable (x : CountableFamily A) {y z : CountableFamily A}

def replaceObjects (v : x.indices → A.Obj) : CountableFamily A where
 indices := x.indices
 obj := v

namespace Componentwise
open BigradedDG.Cochain
variable {s : Degree} {x} (z' : x.indices→ A.Obj) (J : ∀ i : x.indices,
    ShiftIso A (x.obj i) (z' i) s)

def shiftIso : ShiftIso (sumClosure A) x (x.replaceObjects z') s where
 hom := GradedProduct.tuple _ s (fun i => Coprod.put (homFamily A (x.replaceObjects z') (x.obj i)) i ((J i).hom))
    (fun i => (Coprod.put (homFamily A (x.replaceObjects z') (x.obj i)) i).preservesDegree (J i).hom_degree)
 inv := GradedProduct.tuple _ (-s) (fun i => Coprod.put (homFamily A x ((x.replaceObjects z').obj i)) i ((J i).inv))
    (fun i => (Coprod.put (homFamily A x ((x.replaceObjects z').obj i)) i).preservesDegree (J i).inv_degree)
 hom_degree := GradedProduct.tuple_in ..; inv_degree := GradedProduct.tuple_in ..
 hom_closed := by
   apply GradedProduct.ext; intro i
   erw [GradedProduct.ev_d, GradedProduct.tuple_ev, Coprod.d_put, (J i).hom_closed]; exact (Coprod.put _ i).map_zero
 inv_closed := by
   apply GradedProduct.ext; intro i
   erw [GradedProduct.ev_d, GradedProduct.tuple_ev, Coprod.d_put, (J i).inv_closed]; exact (Coprod.put _ i).map_zero
 hom_inv := by
   apply GradedProduct.ext; intro i
   erw [eval_comp, GradedProduct.tuple_ev, applyColumn_inclusion, GradedProduct.tuple_ev, precomposeColumn_inclusion, (J i).hom_inv]; rfl
 inv_hom := by
   apply GradedProduct.ext; intro i
   erw [eval_comp, GradedProduct.tuple_ev, applyColumn_inclusion, GradedProduct.tuple_ev, precomposeColumn_inclusion, (J i).inv_hom]; rfl

end Componentwise

def shift (x : CountableFamily (shiftClosure A)) (s : Degree) : CountableFamily (shiftClosure A) :=
  replaceObjects _ fun i => (x.obj i).shift A s

def shiftIso (x : CountableFamily (shiftClosure A)) (s : Degree) :
    ShiftIso (sumClosure (shiftClosure A)) x (shift x s) s :=
 Componentwise.shiftIso _ fun i => ShiftedObj.shiftIso A (x.obj i) s

def empty (A : DGCategory) : CountableFamily A := { indices:=∅, obj := fun j => j.2.elim }

lemma unit_empty : (sumClosure A).unit (empty A) = 0 := by
 apply Cochain.GradedProduct.ext; exact fun i => False.elim i.property

end CountableFamily

def twistedShifts (A : DGCategory) := twistCategory (sumClosure (shiftClosure A))

namespace twistedShifts

private abbrev shiftedSums (A : DGCategory) := sumClosure (shiftClosure A)

private def boolEmbedding : Bool ↪ ℕ where
 toFun b := if b then 0 else 1
 inj' a b h := by cases a <;>cases b<;>simp_all

private abbrev pairFamily (x y : (shiftedSums A).Obj) : Bool→(shiftedSums A).Obj :=
  CoproductData.either (A := shiftedSums A) x y

private def underlyingSum (x y : (shiftedSums A).Obj) : (shiftedSums A).Obj :=
  CountableFamily.flatten (pairFamily x y) boolEmbedding

private def underlyingBiproduct (x y : (shiftedSums A).Obj) :
    BiproductData (shiftedSums A) x y (underlyingSum x y) :=
 (CountableFamily.flattenPartition (A := shiftClosure A) (pairFamily x y)
     boolEmbedding).coproductData.biproductData

variable {X Y : (twistedShifts A).Obj} {f : (twistedShifts A).homComplex X Y}

def extension (p : f ∈ ((twistedShifts A).homComplex X Y).G step)
    (h : ((twistedShifts A).homComplex X Y).d f = 0) :
    (twistedShifts A).Obj :=
 BiproductData.extension (shiftedSums A) (x := (X : Twist (shiftedSums A)))
   (y := (Y : Twist (shiftedSums A))) (underlyingBiproduct X.obj Y.obj) (p) (h)

def extensionData (p : f ∈ ((twistedShifts A).homComplex X Y).G step)
    (h : ((twistedShifts A).homComplex X Y).d f = 0) :
 ExtensionData (twistedShifts A) X Y (extension p h) f :=
 (underlyingBiproduct X.obj Y.obj).extensionData (shiftedSums A) p h

def shift (X : (twistedShifts A).Obj) (s : Degree) : (twistedShifts A).Obj :=
 ShiftIso.transportTwist (shiftedSums A) (x := (X : Twist (shiftedSums A)))
   (CountableFamily.shiftIso X.obj s)

def shiftIso (X : (twistedShifts A).Obj) (s : Degree) :
    ShiftIso (twistedShifts A) X (shift X s) s :=
 ShiftIso.liftTwist (shiftedSums A) (x := (X : Twist (shiftedSums A)))
   (CountableFamily.shiftIso X.obj s)

def biproduct (X Y : (twistedShifts A).Obj) : (twistedShifts A).Obj :=
 extension (X := X) (Y := Y) (Submodule.zero_mem _) (map_zero _)

def biproductData (X Y : (twistedShifts A).Obj) : BiproductData (twistedShifts A) X Y (biproduct X Y) := ExtensionData.biproductOfZero <|
 extensionData (X := X) (Y := Y) (f := 0) (Submodule.zero_mem _) (map_zero _)

def zeroObj (A : DGCategory) : (twistedShifts A).Obj :=
 Twist.mk (CountableFamily.empty (shiftClosure A)) (0 : (shiftedSums A).homComplex _ _)
   (Submodule.zero_mem _) (by simp)

lemma unit_zeroObj (A : DGCategory) : (twistedShifts A).unit (zeroObj A) = 0 :=
 CountableFamily.unit_empty (A := shiftClosure A)

end twistedShifts

end

end OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull
