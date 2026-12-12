import OAI.CategoryTheory.DGCat.PerfectHull
import OAI.CategoryTheory.TensorCoherence

/-!
Fully faithful inclusions and closure under twists extend tensor functors to pretriangulated hulls.
-/

namespace OAI.CategoryTheory.DGCat.HullFunctor

open OAI.Algebra.BigradedComplex
open Function Bigraded BigradedDG
open scoped BigOperators
noncomputable section

variable (A : DGCategory)
open GradedTriangles TwistedComplex

structure ConeClosed where
  pretriangulated : GradedTriangles.HasTriangles A
  has_shift (x : A.Obj) : ∃ y, Nonempty (ShiftIso A x y step)
  has_extension {x y} {f : A.homComplex x y} (h : f ∈ (A.homComplex x y).G step) (k : (A.homComplex x y).d f = 0) :
    ∃ z, Nonempty (ExtensionData A x y z f)

namespace ConeClosed
variable {A}
variable (P : ConeClosed A)

theorem hull (A : DGCategory) : ConeClosed (TwistedComplex.hull A) where
  pretriangulated := hull.pretriangulated A
  has_shift x := ⟨_, ⟨TwistedComplex.hull.shiftIso x step⟩⟩
  has_extension h k := ⟨_, ⟨TwistedComplex.hull.extensionData h k⟩⟩

end ConeClosed

end

end OAI.CategoryTheory.DGCat.HullFunctor

namespace OAI.CategoryTheory.DGCat.HullFunctor

open OAI.Algebra.BigradedComplex
open Function Bigraded BigradedDG
open scoped BigOperators
noncomputable section

open GradedTriangles TwistedComplex

namespace Composition
variable {A : DGCategory} {p q s t : A.Obj}

lemma add_comp (x y : A.homComplex q s) (z : A.homComplex p q) :
    chainComp (x+y) z = chainComp x z + chainComp y z :=
  map_add ((A.comp p q s).e.flip z) x y

lemma comp_add (z : A.homComplex q s) (x y : A.homComplex p q) :
    chainComp z (x+y) = chainComp z x + chainComp z y :=
  map_add ((A.comp p q s).e z) x y

lemma comp_neg (x : A.homComplex q s) (z : A.homComplex p q) : chainComp x (-z) = - chainComp x z :=
  map_neg ((A.comp p q s).e x) z

@[simp] lemma zero_comp (z : A.homComplex p q) : chainComp (0 : A.homComplex q s) z = 0 :=
  map_zero ((A.comp p q s).e.flip z)

@[simp] lemma comp_zero (x : A.homComplex q s) :
    chainComp x (0 : A.homComplex p q) = 0 := map_zero _

@[simp] lemma unit_comp (x : A.homComplex q s) : chainComp (A.unit s) x = x := A.comp_id _

@[simp] lemma comp_unit (x : A.homComplex q s) : chainComp x (A.unit q) = x := A.id_comp _

end Composition

end

end OAI.CategoryTheory.DGCat.HullFunctor

namespace OAI.CategoryTheory.DGCat.HullFunctor

open OAI.Algebra.BigradedComplex
open Function Bigraded BigradedDG
open scoped BigOperators
noncomputable section

open GradedTriangles TwistedComplex Bigraded.TriangleCategory Bigraded.TriangleCategory.RightModule
  Composition
variable {A : DGCategory} {p q s t : A.Obj}
namespace Composition

lemma d_comp_zero (x : A.homComplex q s) (y : A.homComplex p q) (h : x ∈ (A.homComplex q s).G 0) :
 (A.homComplex p s).d (chainComp x y) = chainComp ((A.homComplex q s).d x) y +
   chainComp x ((A.homComplex p q).d y) := by
      unfold chainComp; rw [(A.comp ..).diff h, sign_zero, one_smul]

end Composition

end

end OAI.CategoryTheory.DGCat.HullFunctor

namespace OAI.CategoryTheory.DGCat.HullFunctor

open OAI.Algebra.BigradedComplex
open Function Bigraded BigradedDG
open scoped BigOperators
noncomputable section

open GradedTriangles TwistedComplex Bigraded.TriangleCategory Bigraded.TriangleCategory.RightModule
open Composition
variable {A : DGCategory}

structure PointedClosure (A : DGCategory) extends ConeClosed A where
  zeroObj : A.Obj
  unit_eq_zero : A.unit zeroObj = 0

namespace PointedClosure

noncomputable def hull (A : DGCategory) : PointedClosure (TwistedComplex.hull A) where
  toConeClosed := ConeClosed.hull A
  zeroObj := TwistedComplex.hull.Cone.zeroObj A
  unit_eq_zero := by apply funext; rintro ⟨i,j⟩; exact Fin.elim0 i

end PointedClosure

end

end OAI.CategoryTheory.DGCat.HullFunctor

namespace OAI.CategoryTheory.DGCat.HullFunctor

open OAI.Algebra.BigradedComplex Function Bigraded BigradedDG
open scoped BigOperators
noncomputable section

open GradedTriangles TwistedComplex Bigraded.TriangleCategory Composition
set_option backward.isDefEq.respectTransparency false
variable {A B : DGCategory}
variable {x y z X Y Z t : A.Obj} {s d j : Degree}
namespace EssentialImage

abbrev Closed {x y : A.Obj} (f : A.homComplex x y) := (A.homComplex _ _).d f = 0

lemma comp_degree {f : A.homComplex y z} {g : A.homComplex x y} (h : f ∈ (A.homComplex _ _).G d)
    (e : g ∈ (A.homComplex _ _).G s) :
    chainComp f g ∈ (A.homComplex x z).G (d+s) :=
  (A.comp x y z).deg h e

lemma comp_degree_of_zero_left {f : A.homComplex y z} {g : A.homComplex x y}
    (h : f ∈ (A.homComplex _ _).G 0) (e : g ∈ (A.homComplex _ _).G s) :
    chainComp f g ∈ (A.homComplex x z).G s := by
  simpa only [zero_add] using comp_degree h e

lemma comp_degree_of_zero_right {f : A.homComplex y z} {g : A.homComplex x y}
    (h : f ∈ (A.homComplex _ _).G d) (e : g ∈ (A.homComplex _ _).G 0) :
    chainComp f g ∈ (A.homComplex x z).G d := by
  simpa only [add_zero] using comp_degree h e

lemma closed_comp {f : A.homComplex y z} {g : A.homComplex x y} (h : f ∈ (A.homComplex _ _).G d)
    (l : Closed f) (m : Closed g) :
    Closed (chainComp f g) := by
 unfold Closed chainComp
 rw [(A.comp ..).diff h, l, m, map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

abbrev ClosedIso (x y : A.Obj) := ShiftIso A x y 0

namespace Transport

def refl (x : A.Obj) : ClosedIso x x where
 hom := A.unit x
 inv := A.unit x
 hom_degree := A.unit_deg
 inv_degree := by rw [neg_zero]; exact A.unit_deg
 hom_closed := A.unit_closed _
 inv_closed := A.unit_closed _
 hom_inv := Composition.unit_comp _
 inv_hom := Composition.unit_comp _

def trans (p : ShiftIso A x y s) (q : ShiftIso A y z d) : ShiftIso A x z (d+s) where
 hom := chainComp q.hom p.hom
 inv := chainComp p.inv q.inv
 hom_degree := comp_degree q.hom_degree p.hom_degree
 inv_degree := by rw [show -(d+s) = -s + -d by abel]; exact comp_degree p.inv_degree q.inv_degree
 hom_closed := closed_comp q.hom_degree q.hom_closed p.hom_closed
 inv_closed := closed_comp p.inv_degree p.inv_closed q.inv_closed
 hom_inv := by change chainComp (chainComp _ _) (chainComp _ _) = _; rw [chainComp_assoc,← chainComp_assoc q.inv,show chainComp _ _ = _ from q.hom_inv]; simp [show chainComp p.inv p.hom= _ from p.hom_inv]
 inv_hom := by change chainComp (chainComp _ _) (chainComp _ _) = _; rw [chainComp_assoc,← chainComp_assoc p.hom,show chainComp _ _ = _ from p.inv_hom]; simp [show chainComp q.hom q.inv= _ from q.inv_hom]

lemma degree_neg_zero {f : A.homComplex x y} (h : f ∈ (A.homComplex _ _).G (-0)) :
    f ∈ (A.homComplex _ _).G 0 := by
  simpa using h

def symm (p : ShiftIso A x y s) : ShiftIso A y x (-s) where
 hom := p.inv
 inv := p.hom
 hom_degree:=p.inv_degree; inv_degree:=by rw [neg_neg]; exact p.hom_degree
 hom_closed := p.inv_closed; inv_closed := p.hom_closed; hom_inv := p.inv_hom; inv_hom := p.hom_inv

def mapShiftIso (F : DGFunctor A B) (p : ShiftIso A x y s) : ShiftIso B (F.obj x) (F.obj y) s := {
 hom := F.map x y p.hom
 inv := F.map _ _ p.inv
 hom_degree := (F.map ..).preservesDegree p.hom_degree
 inv_degree := (F.map ..).preservesDegree p.inv_degree
 hom_closed := map_closed _ p.hom_closed
 inv_closed := map_closed _ p.inv_closed
 hom_inv := (F.map_comp p.inv p.hom).symm.trans (by rw [p.hom_inv, F.map_unit])
 inv_hom := (F.map_comp p.hom p.inv).symm.trans (by rw [p.inv_hom,F.map_unit]) }

variable {f : A.homComplex x y} (p : ExtensionData A x y z f)

protected def mapExtension (F : DGFunctor A B) :
    ExtensionData B (F.obj x) (F.obj y) (F.obj z) (F.map .. |>.map f) where
 degree := (F.map ..).preservesDegree p.degree
 cocycle := map_closed _ p.cocycle
 inl := F.map _ _ p.inl
 inr := F.map _ _ p.inr
 fst := F.map _ _ p.fst
 snd := F.map _ _ p.snd
 inl_degree := (F.map ..).preservesDegree p.inl_degree
 inr_degree := (F.map ..).preservesDegree p.inr_degree
 fst_degree := (F.map ..).preservesDegree p.fst_degree
 snd_degree := (F.map ..).preservesDegree p.snd_degree
 d_inl := by rw [← CochainMap.commute_d,p.d_inl,F.map_comp]; rfl
 d_inr := map_closed _ p.d_inr
 d_fst := map_closed _ p.d_fst
 d_snd := by rw [← CochainMap.commute_d,p.d_snd]; exact (CochainMap.map_neg (F.map ..) _).trans (congrArg Neg.neg (F.map_comp _ _))
 inl_fst := by rw [← F.map_comp,p.inl_fst,F.map_unit]
 inr_snd := by rw [← F.map_comp,p.inr_snd,F.map_unit]
 inr_fst := by rw [← F.map_comp,p.inr_fst]; exact CochainMap.map_zero _
 inl_snd := by rw [← F.map_comp,p.inl_snd]; exact CochainMap.map_zero _
 total := by rw [← F.map_comp,← F.map_comp,← CochainMap.map_add,p.total,F.map_unit]

variable {g : A.homComplex X Y} (q : ExtensionData A X Y Z g)

def blockMap (c : A.homComplex x X) (d : A.homComplex y Y) :=
  chainComp q.inl (chainComp c p.fst) + chainComp q.inr (chainComp d p.snd)

theorem blockMap_degree (c d) (C : c ∈ (A.homComplex x X).G 0) (D : d ∈ (A.homComplex y Y).G 0) :
    blockMap p q c d ∈ (A.homComplex z Z).G 0 :=
 ((A.homComplex _ _).G 0).add_mem (comp_degree_of_zero_left q.inl_degree
     (comp_degree_of_zero_left C p.fst_degree)) (comp_degree_of_zero_left q.inr_degree
     (comp_degree_of_zero_left D p.snd_degree))

theorem closed_blockMap (c d) (C : c ∈ (A.homComplex x X).G 0) (D : d ∈ (A.homComplex y Y).G 0)
    (w : Closed c) (k : Closed d)
    (l : chainComp g c = chainComp d f) : Closed (blockMap p q c d) := by
 unfold Closed blockMap
 change (A.homComplex x X).d _ = _ at w
 change (A.homComplex y Y).d _ = _ at k
 rw [map_add, d_comp_zero _ _ q.inl_degree, d_comp_zero _ _ q.inr_degree, d_comp_zero _ _ C,
     d_comp_zero _ _ D, w, k]
 erw [q.d_inl, q.d_inr, p.d_fst, p.d_snd]
 change chainComp (chainComp q.inr g) _ + _ + (chainComp 0 _ + chainComp q.inr (chainComp 0 p.snd +
       chainComp d (-chainComp f p.fst))) = 0
 simp only [Composition.zero_comp, Composition.comp_zero, zero_add, add_zero, chainComp_assoc,
     comp_neg]
 rw [← chainComp_assoc g c, l]
 rw [chainComp_assoc d]
 abel

theorem blockMap_inl (c : A.homComplex x X) d :
    chainComp (blockMap p q c d) p.inl = chainComp q.inl c := by
 unfold blockMap
 simp only [add_comp, chainComp_assoc, show chainComp _ _ = _ from p.inl_fst, show chainComp _ _ = _ from p.inl_snd]; simp

theorem blockMap_inr (c : A.homComplex x X) d :
    chainComp (blockMap p q c d) p.inr = chainComp q.inr d := by
 unfold blockMap
 simp only [add_comp, chainComp_assoc, show chainComp _ _ = _ from p.inr_snd, show chainComp _ _ = _ from p.inr_fst]; simp

private theorem hom_ext (u v : A.homComplex z t) (h : chainComp u p.inl = chainComp v p.inl) (k : chainComp u p.inr = chainComp v p.inr) : u=v := calc
 _ = chainComp u (chainComp p.inl p.fst + chainComp p.inr p.snd) := by rw [show chainComp _ _ + chainComp _ _ = _ from p.total]; exact (Composition.comp_unit ..).symm
 _ = chainComp v (chainComp p.inl p.fst + chainComp p.inr p.snd) := by simp only [Composition.comp_add,← chainComp_assoc,h,k]
 _ = _ := by rw [show chainComp _ _ + chainComp _ _ = _ from p.total,Composition.comp_unit]

private lemma blockMap_inv (a : A.homComplex x X) (b : A.homComplex y Y) (u : A.homComplex X x)
    (v : A.homComplex Y y)
   (h : chainComp u a = A.unit x)(j : chainComp v b = A.unit y) : chainComp (blockMap q p u v)
     (blockMap p q a b) = A.unit z := by
 apply hom_ext p
 · rw [chainComp_assoc, blockMap_inl, ← chainComp_assoc, blockMap_inl, chainComp_assoc, h,
       Composition.unit_comp, Composition.comp_unit]
 rw [chainComp_assoc, blockMap_inr, ← chainComp_assoc, blockMap_inr, chainComp_assoc, j,
     Composition.unit_comp, Composition.comp_unit]

def extensionIso (a : ClosedIso x X) (b : ClosedIso y Y) (h : chainComp g a.hom =
      chainComp b.hom f) :
    ClosedIso z Z where
 hom := blockMap p q a.hom b.hom
 inv := blockMap q p a.inv b.inv
 hom_degree := blockMap_degree _ _ _ _ a.hom_degree b.hom_degree
 inv_degree := by rw [neg_zero]; exact blockMap_degree _ _ _ _ (degree_neg_zero a.inv_degree) (degree_neg_zero b.inv_degree)
 hom_closed := closed_blockMap _ _ _ _ a.hom_degree b.hom_degree a.hom_closed b.hom_closed h
 inv_closed := closed_blockMap _ _ _ _ (degree_neg_zero a.inv_degree) (degree_neg_zero b.inv_degree) a.inv_closed b.inv_closed (by
    rw [show f = chainComp b.inv (chainComp g a.hom) by rw [h, ← chainComp_assoc, show chainComp b.inv b.hom=_ from b.hom_inv,Composition.unit_comp],chainComp_assoc,chainComp_assoc,show chainComp a.hom a.inv = _ from a.inv_hom,Composition.comp_unit])
 hom_inv := blockMap_inv p q _ _ _ _ a.hom_inv b.hom_inv
 inv_hom := blockMap_inv q p _ _ _ _ a.inv_hom b.inv_hom

end Transport
open Transport

variable {F : DGFunctor A B}
variable {X Y Z : B.Obj}

protected lemma map_degree_iff (φ : FullyFaithful F) {f : A.homComplex x y} {i} :
    F.map _ _ f ∈ (B.homComplex _ _).G i ↔ f ∈ (A.homComplex _ _).G i := by
 constructor
 · intro h; exact ((A.homComplex x y).cx.mem_component).mpr ((φ x y).1 ((hom_proj (F.map ..) i f).trans ((B.homComplex _ _).cx.mem_component.mp h)))
 exact fun h => (F.map ..).preservesDegree h

structure Preimage (F : DGFunctor A B) (X : B.Obj) where
 obj : A.Obj
 iso : ClosedIso (F.obj obj) X

namespace Preimage
variable (a : Preimage F X) (b : Preimage F Y)

variable (P : PointedClosure A)

include a b P in
lemma nonempty_of_extension {f : B.homComplex X Y} (p : ExtensionData B X Y Z f)
    (φ : FullyFaithful F) :
    Nonempty (Preimage F Z) := by
 let α := a.iso
 let β := b.iso
 let u := chainComp β.inv (chainComp f α.hom)
 obtain ⟨g, e⟩ := (φ a.obj b.obj).2 u
 have h₁ : g ∈ (A.homComplex _ _).G step := (EssentialImage.map_degree_iff φ).1 (by rw [e]; exact comp_degree_of_zero_left (degree_neg_zero β.inv_degree) (comp_degree_of_zero_right p.degree α.hom_degree))
 have h₂ : (A.homComplex _ _).d g = 0 := (φ a.obj b.obj).1 (by rw [CochainMap.commute_d, CochainMap.map_zero, e]; exact closed_comp β.inv_degree β.inv_closed (closed_comp p.degree p.cocycle α.hom_closed))
 obtain ⟨z, ⟨w⟩⟩ := P.has_extension h₁ h₂
 refine ⟨⟨z, extensionIso (Transport.mapExtension w F) p α β ?_⟩⟩
 change chainComp f α.hom = chainComp β.hom (F.map _ _ g)
 rw [e]; unfold u; rw [← chainComp_assoc, show chainComp β.hom β.inv = _ from β.inv_hom, Composition.unit_comp]

include a in
lemma nonempty_of_shift {i : Degree} (p : ShiftIso B X Y i) (q : ∀ (x : A.Obj), ∃ y : A.Obj,
      Nonempty (ShiftIso A x y i)) :
    Nonempty (Preimage F Y) := by
 obtain ⟨x, ⟨v⟩⟩ := q a.obj
 refine ⟨⟨x, ?_⟩⟩
 let e := trans (trans (symm (mapShiftIso F v)) a.iso) p
 rwa [zero_add, add_neg_cancel] at e

include P in

lemma nonempty_of_hull (f : hull A|>.Obj) (q : ∀ (x : A.Obj) i, ∃ y : A.Obj,
      Nonempty (ShiftIso A x y i)) :
    Nonempty (Preimage (hull.ι A) f) := by
 apply hull.Generation.induction _ _ _ _ _ f
 · intro x; exact ⟨⟨x, refl _⟩⟩
 · intro x h
   refine ⟨⟨P.zeroObj, { hom := 0, inv := 0, hom_degree := Submodule.zero_mem _, inv_degree := Submodule.zero_mem _, hom_closed := map_zero _, inv_closed := map_zero _, hom_inv := ?_, inv_hom := ?_ }⟩⟩
   · change chainComp (0 : _) (0 : _) = (hull A).unit _
     rw [← (hull.ι A).map_unit P.zeroObj, P.unit_eq_zero, CochainMap.map_zero,
         Composition.zero_comp]
   · change chainComp (0 : _) _ = (hull A).unit _
     rw [h, Composition.zero_comp]
 · intro x y z f w a b; rcases a with ⟨a⟩; rcases b with ⟨b⟩; exact nonempty_of_extension a b P w fullyFaithful_inclusion
 · intro x y d p h; obtain ⟨a⟩ := h; exact nonempty_of_shift a p (fun x => q x _)

end Preimage
end EssentialImage

end

end OAI.CategoryTheory.DGCat.HullFunctor

namespace OAI.CategoryTheory.DGCat.HullFunctor

open OAI.Algebra.BigradedComplex Function Bigraded BigradedDG
open scoped BigOperators
noncomputable section

open GradedTriangles TwistedComplex Bigraded.TriangleCategory Composition
namespace EssentialImage.Preimage

variable {A B : DGCategory} {F : DGFunctor A B} {x y z : A.Obj}
open Transport

def mapEquiv (h : FullyFaithful F) (x y : A.Obj) :=
  LinearEquiv.ofBijective (F.map x y).map (show _ from h x y)

private lemma map_symm_apply (h : FullyFaithful F) (f : B.homComplex (F.obj x) (F.obj y)) :
    F.map x y ((Preimage.mapEquiv h x y).symm f) = f := by
 exact (Preimage.mapEquiv h x y).apply_symm_apply _

def inverseMap (h : FullyFaithful F) :
    Hom (B.homComplex (F.obj x) (F.obj y)) (A.homComplex x y) where
 map := (Preimage.mapEquiv h x y).symm
 preservesDegree i f p := (EssentialImage.map_degree_iff h).1 (by erw [show F.map x y _ = f from map_symm_apply h f]; exact p)
 comm f := (h x y).1 (by rw [CochainMap.commute_d]; erw [map_symm_apply, map_symm_apply])

lemma map_inverseMap (h : FullyFaithful F) (f : B.homComplex (F.obj x) (F.obj y)) :
    F.map x y (inverseMap (x := x) (y := y) h f) = f :=
  map_symm_apply h f

variable (L : ∀ X : B.Obj, Preimage F X)

set_option quotPrecheck false
local notation "μ" x => ((L x).iso.hom)
local notation "ν" x => ((L x).iso.inv)
abbrev conjugate (x y : B.Obj) (f : B.homComplex x y) := chainComp (ν y) (chainComp f (μ x))

def conjugation (x y : B.Obj) :
    Hom (B.homComplex x y) (B.homComplex (F.obj (L x).obj) (F.obj (L y).obj)) where
 map := ((B.comp ..).e (ν y)) ∘ₗ ((B.comp ..).e.flip (μ x))
 preservesDegree i f h := comp_degree_of_zero_left (Transport.degree_neg_zero (L y).iso.inv_degree) (comp_degree_of_zero_right h (L x).iso.hom_degree)
 comm f := by
    change conjugate L x y ((B.homComplex x y).d f) = (B.homComplex _ _).d (conjugate L x y f)
    unfold conjugate
    rw [d_comp_zero _ _ (Transport.degree_neg_zero (L y).iso.inv_degree), (L y).iso.inv_closed]

    simp only [Composition.zero_comp, zero_add]
    apply congrArg (chainComp (ν y))
    induction f using (B.homComplex x y).cx.toGrading.induction with
    | H i f h =>
      unfold chainComp; rw [(B.comp ..).diff h, (L x).iso.hom_closed, map_zero, smul_zero, add_zero]
    | A f g p q => rw [map_add,add_comp,add_comp,map_add,p,q]

variable (h : FullyFaithful F)

def quasiInverse : DGFunctor B A where
 obj X := (L X).obj
 map x y := CochainMap.comp (inverseMap h) (conjugation L x y)
 map_unit x := (h _ _).1 (by
   change F.map (L x).obj _ (inverseMap h (conjugation L x x (B.unit x))) = _
   erw [map_inverseMap, F.map_unit]
   change chainComp (ν x) (chainComp (B.unit x) (μ x)) = _
   rw [Composition.unit_comp]; exact (L x).iso.hom_inv)
 map_comp {x y z} a b := (h _ _).1 (by
   change F.map (L x).obj (L z).obj _ = F.map _ _ (chainComp (inverseMap h (conjugation L y z a))
       (inverseMap h (conjugation L x y b)))
   have eq :
       ∀ (x y : B.Obj) f, F.map (L x).obj (L y).obj ((CochainMap.comp (inverseMap h)
             (conjugation L x y)) f) = conjugate L x y f :=
     fun x y f => map_inverseMap h _
   erw [eq, F.map_comp, map_inverseMap, map_inverseMap]; change _ = chainComp (conjugate L y z a) (conjugate L x y b); unfold conjugate
   change chainComp (ν z) (chainComp (chainComp a b) (μ x)) = _
   simp only [chainComp_assoc]; rw [← chainComp_assoc (μ y), show chainComp (μ y) (ν y) = _ from (L y).iso.inv_hom]; simp)

lemma map_quasiInverse {X Y : B.Obj} (f : B.homComplex X Y) :
    F.map (L X).obj (L Y).obj ((quasiInverse L h).map X Y f) = conjugate L X Y f :=
  map_inverseMap h _

def liftIso {A B} {F : DGFunctor A B} (q : FullyFaithful F) (x y : A.Obj)
    (v : ClosedIso (F.obj x) (F.obj y)) :
    ClosedIso x y where
 hom := inverseMap q v.hom
 inv := inverseMap q v.inv
 hom_degree := (inverseMap q).preservesDegree v.hom_degree
 inv_degree := (inverseMap q).preservesDegree v.inv_degree
 inv_closed := map_closed _ v.inv_closed
 hom_closed := map_closed _ v.hom_closed
 hom_inv := (q x x).1 (by erw [F.map_comp, F.map_unit, map_inverseMap, map_inverseMap]; exact v.hom_inv)
 inv_hom := (q y y).1 (by erw [F.map_comp, F.map_unit, map_inverseMap, map_inverseMap]; exact v.inv_hom )

def unitIso (x : A.Obj) : ClosedIso x ((L (F.obj x)).obj) :=
  liftIso h x _ (show ClosedIso _ _ from {
 hom := ν (F.obj x)
 inv := μ (F.obj x)
 hom_degree := Transport.degree_neg_zero (L (F.obj x)).iso.inv_degree
 inv_degree := by rw [neg_zero]; exact (L _).iso.hom_degree
 hom_closed := (L _).iso.inv_closed
 inv_closed := (L _).iso.hom_closed
 hom_inv := (L _).iso.inv_hom
 inv_hom := (L _).iso.hom_inv })

lemma unitIso_natural (f : A.homComplex x y) :
   chainComp ((quasiInverse L h).map .. |>.map (F.map x y f)) (unitIso L h x).hom =
       chainComp (unitIso L h y).hom f := by
 apply (h ..).1
 have w x : F.map _ _ (unitIso L h x).hom = ν (F.obj x) := map_inverseMap h _
 unfold chainComp; erw [F.map_comp, F.map_comp, w x, w y, map_quasiInverse L h (F.map x y f)]
 change chainComp (chainComp (ν (F.obj y)) (chainComp (F.map x y f) (μ (F.obj x)))) (ν (F.obj x)) =
   _
 rw [chainComp_assoc, chainComp_assoc, show chainComp (μ (F.obj x)) (ν (F.obj x)) = _ from (L (F.obj x)).iso.inv_hom]; simp; rfl

end EssentialImage.Preimage

end

end OAI.CategoryTheory.DGCat.HullFunctor

namespace OAI.CategoryTheory.DGCat.HullFunctor

open OAI.Algebra.BigradedComplex
open Function Bigraded BigradedDG
open scoped BigOperators
noncomputable section

open GradedTriangles TwistedComplex Bigraded.TriangleCategory Bigraded.TriangleCategory.RightModule
  Composition
variable {A B : DGCategory}
namespace HullInclusion.Naturality

variable (F : DGFunctor A B) (x : A.Obj)

private lemma cell_ext {A} (x y : TriangularTwist A) (e : x.obj = y.obj) (k : HEq x.twist y.twist) :
    x = y := by
 cases x with
 | mk x hx => cases y with
   | mk y hy => cases x; cases y; congr!

lemma obj_eq : (hullMap F).obj ((hull.ι A).obj x) = (hull.ι B).obj (F.obj x) := by
  apply cell_ext
  · rfl
  apply heq_of_eq

  change (additiveMap (shiftMap F)).map _ _ 0 = _; exact CochainMap.map_zero _

private theorem map_heq_of_apply {z z' t t' : (hull B).Obj} {y : A.Obj}
    (f : Hom (A.homComplex x y) ((hull B).homComplex z z'))
    (g : Hom (A.homComplex x y) ((hull B).homComplex t t'))
 (e : z = t) (i : z' = t') (h : ∀ a, HEq (f a) (g a)) : HEq f g := by
 subst e i; exact heq_of_eq (CochainMap.eq_of_apply_eq (fun a => eq_of_heq (h a)))

lemma map_heq (y : A.Obj) (f : A.homComplex x y) :
    HEq ((hullMap F).map _ _ ((hull.ι A).map x y f)) ((hull.ι B).map _ _ (F.map _ _ f)) := by

 rfl

lemma naturality : DGFunctor.comp (hullMap F) (hull.ι A) = DGFunctor.comp (hull.ι B) F := by
 apply DGFunctor.ext_cast
 · exact obj_eq F
 intro x y
 exact map_heq_of_apply x _ _ (obj_eq F x) (obj_eq F y) (map_heq F x y)

end HullInclusion.Naturality

end

end OAI.CategoryTheory.DGCat.HullFunctor

namespace OAI.CategoryTheory.DGCat.HullFunctor

open OAI.Algebra.BigradedComplex
open Function Bigraded BigradedDG
open scoped BigOperators
noncomputable section

open GradedTriangles TwistedComplex Bigraded.TriangleCategory Bigraded.TriangleCategory.RightModule
  Composition
variable {A B : DGCategory}
namespace TensorInclusion.FixedFactor

variable (Q : B.Obj) (z : A.Obj)
open DGFunctor TensorUnit

protected def fixLeft (A : DGCategory) (Q : B.Obj) : DGFunctor A (B.tensor A) :=
  DGFunctor.comp ((point B Q).tensor (DGFunctor.id A)) (DGFunctor.leftUnitorInv A)

protected def fixRight (B : DGCategory) (z : A.Obj) : DGFunctor B (B.tensor A) :=
  DGFunctor.comp ((DGFunctor.id B).tensor (point A z)) (DGFunctor.rightUnitorInv B)
set_option backward.isDefEq.respectTransparency false
lemma fixLeft_map {a b : A.Obj} (f : A.homComplex a b) :
    (FixedFactor.fixLeft A Q).map _ _ f = (product _ _).e (B.unit Q) f := by
 change Tensor.map _ _ ((leftUnitorIso _).inv f) = _
 erw [TensorUnit.leftUnitor_inv, Tensor.map_prod]
 apply congrArg (fun y => (product _ _).e y f)
 exact one_smul ℂ _

lemma fixRight_map {a b : B.Obj} (f : B.homComplex a b) :
    (FixedFactor.fixRight B z).map _ _ f = (product _ _).e f (A.unit z) := by
 change Tensor.map _ _ ((DGFunctor.rightUnitorInv B).map _ _ f) = _
 erw [DGFunctor.rightUnitorInv_map, TensorUnit.rightUnitor_inv, Tensor.map_prod]
 apply congrArg ((product _ _).e f)
 exact one_smul ℂ _

end TensorInclusion.FixedFactor

end

end OAI.CategoryTheory.DGCat.HullFunctor

namespace OAI.CategoryTheory.DGCat.HullFunctor

open OAI.Algebra.BigradedComplex Function Bigraded BigradedDG
open scoped BigOperators
noncomputable section

open GradedTriangles TwistedComplex Bigraded.TriangleCategory Composition EssentialImage
variable {A B C D : DGCategory}
open EssentialImage.Transport TensorInclusion TensorInclusion.FixedFactor
namespace TensorExtension
variable {F : DGFunctor A B} (φ : FullyFaithful F)
include φ
lemma fullyFaithful_shift : FullyFaithful (shiftMap F) := fun a b => φ a.obj b.obj

lemma fullyFaithful_additiveHull : FullyFaithful (additiveMap F) := by
 rintro (a : FiniteFamily A) (b : FiniteFamily A)
 let M : b.Index A × a.Index A → Type := fun ij => (A.homComplex (a.obj ij.2) (b.obj ij.1)).V
 let N : b.Index A × a.Index A → Type :=
   fun ij => (B.homComplex (F.obj (a.obj ij.2)) (F.obj (b.obj ij.1))).V
 let e : ∀ p, M p → N p := fun p => F.map (a.obj p.2) (b.obj p.1)
 have g (p) : Function.Bijective (e p) := φ ..
 refine ⟨fun (x y : ∀ p, M p) i => ?_, ?_⟩
 · apply funext; rintro ⟨p, q⟩; exact (g _).1 (congrFun (show (fun p => e p (x p)) = (fun p => e p (y p)) from i) (p, q))
 rintro (y : ∀ p, N p)
 choose k h using (fun p : b.Index A×a.Index A => (g p).2 (y p))
 exact ⟨k, funext h⟩

lemma fullyFaithful_hull : FullyFaithful (hullMap F) := by
 intro a b
 change Bijective (((additiveMap (shiftMap F)).map
       ((show TriangularTwist (shiftClosure A) from a).obj)
       ((show TriangularTwist (shiftClosure A) from b).obj)))
 apply fullyFaithful_additiveHull (fullyFaithful_shift φ)

private lemma inverseMap_map (u v : A.Obj) (x : A.homComplex u v) :
    Preimage.inverseMap φ (F.map u v x) = x :=
  (φ ..).1 (Preimage.map_inverseMap φ _)

lemma fullyFaithful_tensor {G : DGFunctor C D} (k : FullyFaithful G) :
    FullyFaithful (F.tensor G) := by
 intro a b
 let M :=
   Tensor.map (Preimage.inverseMap (x := a.1) (y := b.1) φ) (Preimage.inverseMap (x := a.2)
       (y := b.2) k)
 refine Function.bijective_iff_has_inverse.mpr ⟨fun x => M x, ?_, ?_⟩
 · change ∀ x : tensor (A.homComplex a.1 b.1) (C.homComplex a.2 b.2), M ((F.tensor G).map a b x) = x
   intro x
   induction x using Tensor.induction with
   | _zero => erw [CochainMap.map_zero]
   | _add x z hx hz => erw [CochainMap.map_add,CochainMap.map_add,hx,hz]
   | _prod x z => rw [DGFunctor.tensor_apply]; change Tensor.map _ _ _ = _; erw [Tensor.map_prod]; rw [inverseMap_map, inverseMap_map]
 change ∀ x : tensor (B.homComplex _ _) (D.homComplex _ _), (F.tensor G).map a b (M x) = x
 intro x
 induction x using Tensor.induction with
 | _zero => erw [CochainMap.map_zero]; rfl
 | _add x z hx hz => erw [CochainMap.map_add,CochainMap.map_add,hx,hz]; rfl
 | _prod x z => erw [show M ((product _ _).e x z)=_ from Tensor.map_prod _ _ x z,DGFunctor.tensor_apply, Preimage.map_inverseMap,Preimage.map_inverseMap]
omit φ

set_option backward.isDefEq.respectTransparency false
lemma fullyFaithful_hullTensor (A B : DGCategory) :
    FullyFaithful (hullMap ((hull.ι A).tensor (hull.ι B))) :=
  fullyFaithful_hull (fullyFaithful_tensor fullyFaithful_inclusion fullyFaithful_inclusion)

private lemma preimage_shift {s} (F : DGFunctor A B) {X Y} (p : Nonempty (Preimage F X))
    (J : ShiftIso B X Y s)
 (q : ∀ x : A.Obj, ∃ y : A.Obj, Nonempty (ShiftIso A x y s)) : Nonempty (Preimage F Y) :=
   p.elim fun a => Preimage.nonempty_of_shift a J q

private lemma preimage_zero (F : DGFunctor A B) (X : B.Obj) (h : B.unit X = 0)
    (S : PointedClosure A) :
    Nonempty (Preimage F X) := by
 refine ⟨⟨S.zeroObj, { hom := 0, inv := 0, hom_degree := Submodule.zero_mem _, inv_degree := Submodule.zero_mem _, hom_closed := map_zero _, inv_closed := map_zero _, hom_inv := ?_, inv_hom := ?_ }⟩⟩
 · change chainComp 0 (0 : B.homComplex (F.obj S.zeroObj) X) = _
   erw [← F.map_unit, S.unit_eq_zero, CochainMap.map_zero]; simp
 change chainComp (0 : B.homComplex (F.obj S.zeroObj) X) 0 = _
 rw [h]; simp

theorem preimage_of_generators {A B : DGCategory} {F : DGFunctor A B} (S : PointedClosure A)
    (n : ∀ x : A.Obj, ∀ s : Degree, ∃ y : A.Obj, Nonempty (ShiftIso A x y s))
    (D : DGCategory) (R : DGFunctor (hull D) B) (φ : FullyFaithful F)
    (h : ∀ a : D.Obj, Nonempty (Preimage F ((DGFunctor.comp R (hull.ι D)).obj a)))
    (x : (hull D).Obj) : Nonempty (Preimage F (R.obj x)) := by
 apply hull.Generation.induction (fun x => Nonempty (Preimage F (R.obj x))) h
 · intro x hx
   apply preimage_zero _ _ _ S
   rw [← R.map_unit, hx]; exact CochainMap.map_zero _
 · intro _ _ z f w u v
   obtain ⟨u⟩ := u; obtain ⟨v⟩ := v
   exact Preimage.nonempty_of_extension u v S (Transport.mapExtension w R) φ
 · intro x y s j p
   exact preimage_shift _ p (Transport.mapShiftIso R j) (fun x => n x s)

private abbrev tensorClosure : PointedClosure (hull (A.tensor B)) := PointedClosure.hull _

private lemma tensor_has_shifts :
    ∀ x : (hull (A.tensor B)).Obj, ∀ s : Degree, ∃ y : (hull (A.tensor B)).Obj,
      Nonempty (ShiftIso (hull (A.tensor B)) x y s) :=
  fun x s => ⟨_, ⟨hull.shiftIso x s⟩⟩

private lemma preimage_pair (x : A.Obj) (y : B.Obj) :
    let X : (hull ((hull A).tensor (hull B))).Obj :=
      ((hull.ι ((hull A).tensor (hull B))).obj (((hull.ι A).obj x), (hull.ι B).obj y))
    Nonempty (Preimage (hullMap ((hull.ι A).tensor (hull.ι B))) X) := by
  dsimp only
  let v : (A.tensor B).Obj := (x, y)
  change Nonempty (Preimage (hullMap ((hull.ι A).tensor (hull.ι B)))
      ((DGFunctor.comp (hull.ι ((hull A).tensor (hull B))) ((hull.ι A).tensor (hull.ι B))).obj v))
  rw [← HullInclusion.Naturality.naturality ((hull.ι A).tensor (hull.ι B))]; exact ⟨⟨_, refl _⟩⟩

protected theorem preimage_hullTensor (A B : DGCategory) :
    ∀ X : (hull ((hull A).tensor (hull B))).Obj, Nonempty
      (Preimage (hullMap ((hull.ι A).tensor (hull.ι B))) X) := by

 have g (X : (hull A).Obj) :
     ∀ Y : (hull B).Obj, Nonempty (Preimage (hullMap ((hull.ι A).tensor (hull.ι B)))
         ((hull.ι ((hull A).tensor (hull B))).obj (X, Y))) := by
   intro Y; apply (preimage_of_generators (tensorClosure (A := A) (B := B)) tensor_has_shifts B (DGFunctor.comp (hull.ι _) (FixedFactor.fixLeft (hull B) X)) (fullyFaithful_hullTensor A B) ?_ Y)
   intro y
   exact preimage_of_generators tensorClosure tensor_has_shifts A (DGFunctor.comp (hull.ι _)
       (FixedFactor.fixRight _ ((hull.ι B).obj y))) (fullyFaithful_hullTensor A B)
     (fun x => preimage_pair x y) X
 exact preimage_of_generators tensorClosure tensor_has_shifts ((hull A).tensor (hull B))
   (DGFunctor.id (hull ((hull A).tensor (hull B)))) (fullyFaithful_hullTensor A B)
   (fun a => g a.1 a.2)

end TensorExtension

end

end OAI.CategoryTheory.DGCat.HullFunctor

namespace OAI.CategoryTheory.DGCat.HullFunctor

open OAI.Algebra.BigradedComplex Function Bigraded BigradedDG
open scoped BigOperators
noncomputable section

open GradedTriangles TwistedComplex Bigraded.TriangleCategory Composition EssentialImage
variable {A B C D : DGCategory}
open EssentialImage.Transport TensorInclusion TensorInclusion.FixedFactor
namespace TensorExtension

lemma map_comp (F : DGFunctor A B) {x y z : A.Obj} (f : A.homComplex y z) (g : A.homComplex x y) :
    F.map _ _ (chainComp f g) = chainComp (F.map .. |>.map f) (F.map .. |>.map g) :=
  F.map_comp ..

/-- Degree-zero natural isomorphisms. -/
structure NaturalIso (F G : DGFunctor A B) where
 app x : ClosedIso (F.obj x) (G.obj x)
 naturality {x y : A.Obj} (f : A.homComplex x y) : chainComp (app y).hom (F.map _ _ f) = chainComp (G.map _ _ f) (app x).hom

namespace NaturalIso
variable {F G H : DGFunctor A B} (P : NaturalIso F G)

lemma inv_naturality {x y : A.Obj} (f : A.homComplex x y) : chainComp (F.map _ _ f) (P.app x).inv = chainComp (P.app y).inv (G.map _ _ f) := calc
  _ = chainComp (chainComp (P.app y).inv (chainComp (P.app y).hom (F.map _ _ f))) (P.app x).inv := by rw [← chainComp_assoc (P.app y).inv,show chainComp _ _ = _ from (P.app y).hom_inv, Composition.unit_comp]
  _ = _ := by erw [P.naturality,chainComp_assoc,chainComp_assoc,show chainComp _ _ = _ from (P.app x).inv_hom]; simp

def inverse : NaturalIso G F where
 app x := { hom := (P.app x).inv, inv := (P.app x).hom, hom_degree := Transport.degree_neg_zero (P.app x).inv_degree, inv_degree := by rw [neg_zero]; exact (P.app x).hom_degree, hom_closed := (P.app x).inv_closed, inv_closed := (P.app x).hom_closed, hom_inv := (P.app x).inv_hom, inv_hom := (P.app x).hom_inv }
 naturality _ := (P.inv_naturality _).symm

def trans (Q : NaturalIso G H) : NaturalIso F H where
 app x := {
   hom := chainComp (Q.app x).hom (P.app x).hom
   inv := chainComp (P.app x).inv (Q.app x).inv
   hom_degree := comp_degree_of_zero_left (Q.app x).hom_degree (P.app x).hom_degree
   inv_degree := comp_degree_of_zero_right (P.app x).inv_degree (Transport.degree_neg_zero (Q.app x).inv_degree)
   hom_closed := EssentialImage.closed_comp (Q.app x).hom_degree (Q.app x).hom_closed (P.app x).hom_closed
   inv_closed := EssentialImage.closed_comp (P.app x).inv_degree (P.app x).inv_closed (Q.app x).inv_closed
   hom_inv := (Transport.trans (P.app x) (Q.app x)).hom_inv
   inv_hom := (Transport.trans (P.app x) (Q.app x)).inv_hom }
 naturality {x y} f := by change chainComp (chainComp _ _) _=chainComp _ (chainComp _ _); erw [chainComp_assoc,P.naturality,← chainComp_assoc (Q.app y).hom,Q.naturality,chainComp_assoc]

def whiskerLeft (R : DGFunctor C A) : NaturalIso (F.comp R) (G.comp R) where
 app _x := P.app _
 naturality f := P.naturality (R.map _ _ f)

def whiskerRight (R : DGFunctor B C) : NaturalIso (R.comp F) (R.comp G) where
 app x := mapShiftIso R (P.app x)
 naturality {x y} f := by
    change chainComp (R.map _ _ _) (R.map _ _ (F.map _ _ _)) = chainComp (R.map _ _ (G.map _ _ _))
      (R.map _ _ _)
    erw [← map_comp, ← map_comp, P.naturality]

end NaturalIso

end TensorExtension

end

end OAI.CategoryTheory.DGCat.HullFunctor

namespace OAI.CategoryTheory.DGCat.HullFunctor

open OAI.Algebra.BigradedComplex Function Bigraded BigradedDG
open scoped BigOperators
noncomputable section

open GradedTriangles TwistedComplex Bigraded.TriangleCategory Composition EssentialImage
variable {A B C D : DGCategory}
open EssentialImage.Transport TensorInclusion TensorInclusion.FixedFactor HullInclusion
namespace TensorExtension
open EssentialImage.Preimage DGFunctor
local infixr:90 " ⋄ " => DGFunctor.comp
private def unitIso {F : DGFunctor A B} (L : ∀ X : B.Obj, Preimage F X) (h : FullyFaithful F) :
    NaturalIso (DGFunctor.id A) (quasiInverse L h ⋄ F) where
 app x := Preimage.unitIso L h x
 naturality := by intro x y v; exact (Preimage.unitIso_natural L h v).symm

namespace Extension

abbrev tensorInclusion (B A : DGCategory) := (hull.ι B).tensor (hull.ι A)

abbrev hullTensorInclusion (B A : DGCategory) := hullMap (tensorInclusion B A)

def tensorPreimage (B A : DGCategory) (x) : Preimage (hullTensorInclusion B A) x :=
  Classical.choice (TensorExtension.preimage_hullTensor B A x)

def hullPreimage (S : PointedClosure A) (q : ∀ x : A.Obj, ∀ i : Degree, ∃ y,
      Nonempty (ShiftIso A x y i))
            (x : (hull A).Obj) := Classical.choice (Preimage.nonempty_of_hull S x q)

private def iteratedPreimage (A : DGCategory) :=
  hullPreimage (PointedClosure.hull A) (fun x i => ⟨_, ⟨hull.shiftIso x i⟩⟩)

abbrev flattenHull (A : DGCategory) :=
  quasiInverse (iteratedPreimage A) TwistedComplex.fullyFaithful_inclusion

abbrev tensorInverse (B A : DGCategory) :=
  quasiInverse (tensorPreimage B A) (fullyFaithful_hullTensor B A)

variable (U : DGFunctor (B.tensor A) (hull C))
set_option quotPrecheck false

local notation "ι" => strict.ι

def extend : DGFunctor ((hull B).tensor (hull A)) (hull C) :=
 (flattenHull C ⋄ (hullMap U)) ⋄ (tensorInverse B A ⋄ (hull.ι ((hull B).tensor (hull A))))

def restrictionIso : NaturalIso U ((extend U) ⋄ tensorInclusion B A) := by
 unfold extend
 rw [DGFunctor.comp_assoc, DGFunctor.comp_assoc (hull.ι _) (tensorInverse B A),
     ← Naturality.naturality (tensorInclusion B A)]
 let L := tensorInverse B A; let T := flattenHull C ⋄ hullMap U

 let e := TensorExtension.unitIso (tensorPreimage B A) (fullyFaithful_hullTensor B A)
 let f := TensorExtension.unitIso (iteratedPreimage C) TwistedComplex.fullyFaithful_inclusion
 let Y := (hull.ι (B.tensor A))
 have e₁ : NaturalIso Y (L ⋄ hullMap (tensorInclusion B A) ⋄ Y) := by
     let ℒ := (e.whiskerLeft Y)
     have UML : NaturalIso (DGFunctor.id _ ⋄ Y) ((L ⋄ hullMap (tensorInclusion B A)) ⋄ Y) := ℒ
     rwa [DGFunctor.id_comp, DGFunctor.comp_assoc] at UML
 refine NaturalIso.trans ?_ (e₁.whiskerRight T)

 change NaturalIso U ((flattenHull C ⋄ hullMap U) ⋄ hull.ι (B.tensor A))
 rw [DGFunctor.comp_assoc, Naturality.naturality U, ← DGFunctor.comp_assoc]
 let ℒ := f.whiskerLeft U
 have UML : NaturalIso (DGFunctor.id _ ⋄ U) ((flattenHull C ⋄ hull.ι (hull C)) ⋄ U) := ℒ
 rwa [DGFunctor.id_comp] at UML

end Extension
end TensorExtension

end

end OAI.CategoryTheory.DGCat.HullFunctor
