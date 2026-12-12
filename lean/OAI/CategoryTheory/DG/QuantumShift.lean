import OAI.CategoryTheory.DG.CartesianModules
import OAI.CategoryTheory.DG.MonoidalProduct

/-!
Integer shifts of the quantum grading act on DG modules and add under external tensor product.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open OAI.Algebra.BigradedComplex BigradedDG MonoidalCategory

local notation "ten" => BigradedDG.tensor
namespace QDegree
variable {X Y Z : Cochain} {s t u : ℤ}

def shiftQMap (e : s = t) (f : Hom X Y) :
    Hom (Morita.quantumShift s X) (Morita.quantumShift t Y) where
  map := f.map
  comm := f.comm
  preservesDegree := by
    subst e
    intro _ _ hx
    exact f.preservesDegree hx

lemma shiftQ_grade (t : ℤ) {x : X} {i : Degree} (hx : x ∈ X.G i) :
    x ∈ (Morita.quantumShift t X).G (i + (0, t)) := by
  change x ∈ X.G _
  rw [add_sub_cancel_right]; exact hx

def shiftQZero (X : Cochain) : X ≅ Morita.quantumShift 0 X where
  hom := ⟨LinearMap.id, by intro i x h; change x ∈ X.G (i-0); simpa, fun _ => rfl⟩
  inv := ⟨LinearMap.id, by intro i x h; change x ∈ X.G (i-0) at h; rw [sub_zero] at h; exact h, fun _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

def shiftQAdd (h : s+t = u) (X : Cochain) :
    Morita.quantumShift s (Morita.quantumShift t X) ≅ Morita.quantumShift u X where
  hom := ⟨LinearMap.id, by
    intro i x hx
    change x ∈ X.G (i - (0, s) - (0, t)) at hx
    change x ∈ X.G (i - (0, u))
    rw [sub_sub, Prod.mk_add_mk, zero_add, h] at hx
    exact hx, fun _ => rfl⟩
  inv := ⟨LinearMap.id, by
    intro i x hx
    change x ∈ X.G (i - (0, s) - (0, t))
    rw [sub_sub, Prod.mk_add_mk, zero_add, h]
    exact hx, fun _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

def shiftElement (t : ℤ) {X : Cochain} : X →ₗ[ℂ] Morita.quantumShift t X := LinearMap.id

lemma shiftElement_deg (t : ℤ) {x : X} {i : Degree} (hx : x ∈ X.G i) :
    shiftElement t x ∈ (Morita.quantumShift t X).G (i + (0, t)) :=
  shiftQ_grade t hx

lemma shiftElement_surj (x : Morita.quantumShift t X) : ∃ y, shiftElement t y = x := ⟨x, rfl⟩

lemma quasi_shiftQMap (e : s = t) (f : Hom X Y) :
    (shiftQMap e f).QuasiIso ↔ f.QuasiIso := by
  rw [quasi_iff_total, quasi_iff_total]
  rfl

lemma shiftElement_map (e : s = t) (f : Hom X Y) (x : X) :
    shiftQMap e f (shiftElement s x) = shiftElement t (f x) := rfl

def shiftQPair (h : s+t = u) (p : Pairing X Y Z) :
    Pairing (Morita.quantumShift s X) (Morita.quantumShift t Y) (Morita.quantumShift u Z) where
  e := p.e
  deg i j x y hx hy := by
    change p.e x y ∈ Z.G (i + j - (0, u))
    have e : ((0,u):Degree) = (0,s)+(0,t) := by ext <;> simp [h]
    rw [e, add_sub_add_comm]
    exact p.deg hx hy
  diff i x hx y := by
    rw [show sign ℂ i = sign ℂ (i-(0, s)) by simp [sign]]
    exact p.diff hx y

def shiftQTensorMap (h : s+t = u) (X Y : Cochain) :
    Hom (ten (Morita.quantumShift s X) (Morita.quantumShift t Y)) (Morita.quantumShift u
        (ten X Y)) :=
  Tensor.lift (shiftQPair h (product _ _))

def unshiftQPair (h : s+t = u) (p : Pairing (Morita.quantumShift s X) (Morita.quantumShift t Y) Z) :
    Pairing X Y (Morita.quantumShift (-u) Z) where
  e := p.e
  deg i j x y hx hy := by
    change p.e x y ∈ Z.G (i + j - (0, -u))
    have e : ((0,-u):Degree) = -((0,s)+(0,t)) := by ext <;> simp [h]
    rw [e, sub_neg_eq_add, add_add_add_comm]
    exact p.deg (shiftElement_deg s hx) (shiftElement_deg t hy)
  diff i x hx y := by
    rw [show sign ℂ i = sign ℂ (i+(0, s)) by simp [sign]]
    exact p.diff (shiftElement_deg s hx) y

def unshiftQMap (f : Hom X (Morita.quantumShift (-u) Y)) :
    Hom (Morita.quantumShift u X) Y where
  map := f.map
  comm := f.comm
  preservesDegree := by
    intro i x hx
    have l : f.map x ∈ Y.G (i-(0, u)-(0, -u)) := f.preservesDegree hx
    rw [sub_sub, Prod.mk_add_mk, zero_add, add_neg_cancel] at l
    exact (sub_zero i) ▸ l

def shiftQTensorInv (h : s+t = u) (X Y : Cochain) :
    Hom (Morita.quantumShift u (ten X Y)) (ten (Morita.quantumShift s X)
        (Morita.quantumShift t Y)) :=
  unshiftQMap (Tensor.lift (unshiftQPair h (product _ _)))

lemma shiftQTensor_prod (h : s+t = u) (x : X) (y : Y) :
    shiftQTensorMap h X Y ((product _ _).e (shiftElement s x) (shiftElement t y)) =
      shiftElement u ((product X Y).e x y) := rfl

lemma shiftQTensor_inv_prod (h : s+t = u) (x : X) (y : Y) :
    shiftQTensorInv h X Y (shiftElement u ((product X Y).e x y)) =
      (product _ _).e (shiftElement s x) (shiftElement t y) := rfl

lemma shiftQTensor_hom_inv (h : s+t = u) (X Y : Cochain) (m) :
    shiftQTensorInv h X Y (shiftQTensorMap h X Y m) = m := by
  induction m using Tensor.ind with
  | ha => simp [*]
  | hp x y _ _ _ _ =>
    obtain ⟨x, rfl⟩ := shiftElement_surj x
    obtain ⟨y, rfl⟩ := shiftElement_surj y
    rw [shiftQTensor_prod, shiftQTensor_inv_prod]

lemma shiftQTensor_inv_hom (h : s+t = u) (X Y : Cochain) (m) :
    shiftQTensorMap h X Y (shiftQTensorInv h X Y m) = m := by
  obtain ⟨m, rfl⟩ := shiftElement_surj m
  induction m using Tensor.ind with
  | ha => simp [*]
  | hp => rw [shiftQTensor_inv_prod,shiftQTensor_prod]

def shiftQTensor (h : s+t = u) (X Y : Cochain) :
    ten (Morita.quantumShift s X) (Morita.quantumShift t Y) ≅ Morita.quantumShift u (ten X Y) where
  hom := shiftQTensorMap h X Y
  inv := shiftQTensorInv h X Y
  hom_inv_id := CochainMap.eq_of_apply_eq (shiftQTensor_hom_inv h X Y)
  inv_hom_id := CochainMap.eq_of_apply_eq (shiftQTensor_inv_hom h X Y)

lemma ind₂ (m : ten (Morita.quantumShift s X) (Morita.quantumShift t Y))
    {p : ten (Morita.quantumShift s X) (Morita.quantumShift t Y) → Prop}
    (hp : ∀ x y i j, x ∈ X.G i → y ∈ Y.G j → p ((product _ _).e (shiftElement s x)
          (shiftElement t y)))
    (ha : ∀ x y, p x → p y → p (x+y)) : p m := by
  induction m using Tensor.ind with
  | ha => apply ha <;> assumption
  | hp _ _ i j hx hy => exact hp _ _ _ _ hx hy

lemma shiftQTensor_shiftElement (s : ℤ) (p : Pairing X Y Z) (x y) :
    (Morita.shiftPairRight s p).e x (shiftElement s y) = shiftElement s (p.e x y) := rfl

lemma shiftQTensor_action {X' Y' U V : Cochain} (h : s+t = u)
    (p : Pairing U X X') (q : Pairing V Y Y') (a m) :
    shiftQTensorMap h X' Y' ((Tensor.pair (Morita.shiftPairRight s p) (Morita.shiftPairRight t q)).e
        a m) =
      (Morita.shiftPairRight u (Tensor.pair p q)).e a (shiftQTensorMap h X Y m) := by
  induction a using Tensor.ind with
  | ha => simp [*]
  | hp a b i j ha hb =>
    induction m using ind₂ with
    | ha => simp [*]
    | hp x y k l hx hy =>
      rw [Tensor.pair_eq _ _ hb (shiftElement_deg s hx), shiftQTensor_shiftElement,
          shiftQTensor_shiftElement, CochainMap.map_smul,
        shiftQTensor_prod, shiftQTensor_prod, shiftQTensor_shiftElement, Tensor.pair_eq _ _ hb hx, _root_.map_smul]
      simp [koszulSign]

lemma shiftQTensor_inv_action {X' Y' U V : Cochain} (h : s+t = u)
    (p : Pairing U X X') (q : Pairing V Y Y') (a m) :
    shiftQTensorInv h X' Y' ((Morita.shiftPairRight u (Tensor.pair p q)).e a m) =
      (Tensor.pair (Morita.shiftPairRight s p) (Morita.shiftPairRight t q)).e a
        (shiftQTensorInv h X Y m) := by
  rw [← shiftQTensor_hom_inv h _ _ ((Tensor.pair ..).e a _)]
  rw [shiftQTensor_action, shiftQTensor_inv_hom]

lemma shiftQTensor_nat {X' Y' : Cochain} {s' t' u' : ℤ}
    (h : s+t = u) (h' : s'+t' = u') (hs : s = s') (ht : t = t') (hu : u = u')
    (f : Hom X X') (g : Hom Y Y') (m) :
    shiftQTensorMap h' X' Y' (Tensor.map (shiftQMap hs f) (shiftQMap ht g) m) =
      shiftQMap hu (Tensor.map f g) (shiftQTensorMap h X Y m) := by
  induction m using ind₂ with
  | ha => simp [*]
  | hp => rw [Tensor.map_prod,shiftElement_map,shiftElement_map,shiftQTensor_prod,shiftQTensor_prod,shiftElement_map,
      Tensor.map_prod]

end QDegree

namespace DGModule
variable {A B : DG.DGCat} {M N : DGModule A} {s t u : ℤ}

def shiftQ (t : ℤ) (M : DGModule A) : DGModule A where
  C a := Morita.quantumShift t (M.C a)
  act a b := Morita.shiftPairRight t (M.act a b)
  assoc' x y z := M.assoc' x y z
  unit := M.unit

def shiftQMap (e : s = t) (f : M ⟶ N) : shiftQ s M ⟶ shiftQ t N where
  app a := QDegree.shiftQMap e (f.app a)
  linear x y := f.linear x y

def shiftQZero (M : DGModule A) : M ≅ shiftQ 0 M where
  hom := ⟨fun _ => (QDegree.shiftQZero _).hom, by intros; rfl⟩
  inv := ⟨fun _ => (QDegree.shiftQZero _).inv, by intros; rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

def shiftQAdd (h : s+t = u) (M : DGModule A) : shiftQ s (shiftQ t M) ≅ shiftQ u M where
  hom := ⟨fun _ => (QDegree.shiftQAdd h _).hom, by intros; rfl⟩
  inv := ⟨fun _ => (QDegree.shiftQAdd h _).inv, by intros; rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

def shiftQExternalTensor (h : s+t = u) (M : DGModule A) (N : DGModule B) :
    externalTensor (shiftQ s M) (shiftQ t N) ≅ shiftQ u (externalTensor M N) where
  hom := {
    app a := QDegree.shiftQTensorMap h (M.C a.1) (N.C a.2)
    linear x m := QDegree.shiftQTensor_action h (M.act _ _) (N.act _ _) x m
  }
  inv := {
    app a := QDegree.shiftQTensorInv h (M.C a.1) (N.C a.2)
    linear x m := QDegree.shiftQTensor_inv_action h (M.act _ _) (N.act _ _) x m
  }
  hom_inv_id := hom_ext fun a => QDegree.shiftQTensor_hom_inv h (M.C a.1) (N.C a.2)
  inv_hom_id := hom_ext fun a => QDegree.shiftQTensor_inv_hom h (M.C a.1) (N.C a.2)

def shiftQFunctor (A : DG.DGCat) (t : ℤ) : DGModule A ⥤ DGModule A where
  obj := shiftQ t
  map := shiftQMap rfl
  map_id _ := rfl
  map_comp _ _ := rfl

def shiftQNegAdd (t : ℤ) (M : DGModule A) : shiftQ (-t) (shiftQ t M) ≅ M :=
  shiftQAdd (neg_add_cancel t) M ≪≫ (shiftQZero M).symm

def shiftQAddNeg (t : ℤ) (M : DGModule A) : shiftQ t (shiftQ (-t) M) ≅ M :=
  shiftQAdd (add_neg_cancel t) M ≪≫ (shiftQZero M).symm

def shiftQEquivalence (A : DG.DGCat) (t : ℤ) : DGModule A ≌ DGModule A where
  functor := shiftQFunctor A t
  inverse := shiftQFunctor A (-t)
  unitIso := NatIso.ofComponents (fun M => (shiftQNegAdd t M).symm) (by intros; rfl)
  counitIso := NatIso.ofComponents (shiftQAddNeg t) (by intros; rfl)
  functor_unitIso_comp _ := rfl

instance (A : DG.DGCat) (t : ℤ) : (shiftQFunctor A t).IsEquivalence :=
  (shiftQEquivalence A t).isEquivalence_functor

lemma weakEq_shiftQMap_iff (e : s = t) (f : M ⟶ N) :
    WeakEq (shiftQMap e f) ↔ WeakEq f := by
  rw [weakEq_iff, weakEq_iff]
  exact forall_congr' fun a => QDegree.quasi_shiftQMap e (f.app a)

lemma homotopical_shiftQ (A : DG.DGCat) (t : ℤ) : Homotopical (shiftQFunctor A t) :=
  fun _ _ _ => (weakEq_shiftQMap_iff rfl _).mpr

end DGModule

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category

open OAI.Algebra.BigradedComplex BigradedDG MonoidalCategory

abbrev QDegree := Discrete (Multiplicative ℤ)

scoped instance : SymmetricCategory QDegree where
  symmetry _ _ := Subsingleton.elim _ _

namespace QDegree

abbrev ofInt (t : ℤ) : QDegree := .mk (.ofAdd t)

abbrev asInt (x : QDegree) : ℤ := x.as.toAdd

abbrev hom {s t : ℤ} (h : s = t) : ofInt s ⟶ ofInt t :=
  Discrete.eqToHom h

lemma integer_eq {x y : QDegree} (f : x ⟶ y) : x.asInt = y.asInt :=
  Discrete.eq_of_hom f

local notation "ten" => BigradedDG.tensor

lemma shiftQ_braid (s t : ℤ) (X Y : Cochain) (m) :
    shiftQMap (add_comm s t) (Tensor.symmH X Y)
      (shiftQTensorMap rfl X Y m) =
    shiftQTensorMap (show t+s = t+s from rfl) Y X (Tensor.symmH _ _ m) := by
  induction m using ind₂ with
  | ha => simp [*]
  | hp x y i j hx hy =>
    rw [shiftQTensor_prod, shiftElement_map, Tensor.symmH_eq _ _ hx hy, map_smul,
      Tensor.symmH_eq _ _ (shiftElement_deg s hx) (shiftElement_deg t hy), CochainMap.map_smul, shiftQTensor_prod]
    simp [koszulSign]

lemma shiftQ_assoc (s t u : ℤ) (X Y Z : Cochain)
    (m : ten (ten (Morita.quantumShift s X) (Morita.quantumShift t Y)) (Morita.quantumShift u Z)) :
    shiftQMap (add_assoc s t u) (Tensor.assocIso X Y Z).hom
      (shiftQTensorMap rfl (ten X Y) Z
        (Tensor.map (shiftQTensorMap rfl X Y) (Morita.quantumShift u Z).id m)) =
    shiftQTensorMap (show s+(t+u) = _ from rfl) X (ten Y Z)
      (Tensor.map (Morita.quantumShift s X).id (shiftQTensorMap rfl Y Z)
        ((Tensor.assocIso _ _ _).hom m)) := by
  induction m using Tensor.induction with
  | _zero => simp
  | _add => simp [*]
  | _prod xy z =>
    obtain ⟨z, rfl⟩ := shiftElement_surj z
    induction xy using ind₂ with
    | ha => simp only [map_add,LinearMap.add_apply,CochainMap.map_add, *]
    | hp x y _ _ _ _ =>
      rw [Tensor.map_prod, shiftQTensor_prod, Tensor.assocIso_prod, Tensor.map_prod,
        shiftQTensor_prod]
      change shiftQMap _ _ (shiftQTensorMap _ _ _ ((product _ _).e _ (shiftElement u z))) =
        shiftQTensorMap _ _ _ ((product _ _).e (shiftElement s x) _)
      rw [shiftQTensor_prod, shiftQTensor_prod, shiftElement_map, Tensor.assocIso_prod]

open DGCat.TensorUnit

abbrev shiftQUnit : Hom scalarComplex (Morita.quantumShift 0 scalarComplex) :=
  (shiftQZero _).hom

lemma shiftElement_ε (x : scalarComplex) : shiftQUnit x = shiftElement 0 x := rfl

lemma shiftQ_left (s : ℤ) (X : Cochain) (m) :
    (leftUnitorIso (Morita.quantumShift s X)).hom m =
    shiftQMap (zero_add s) (leftUnitorIso X).hom
      (shiftQTensorMap rfl scalarComplex X (Tensor.map shiftQUnit (Morita.quantumShift s X).id
            m)) := by
  induction m using Tensor.ind with
  | ha => simp [*]
  | hp a x _ _ _ _ =>
    obtain ⟨x, rfl⟩ := shiftElement_surj x
    rw [leftUnitor_hom, Tensor.map_prod, shiftElement_ε]
    change _ = shiftQMap _ _ (shiftQTensorMap _ _ _ ((product _ _).e _ (shiftElement s x)))
    rw [shiftQTensor_prod, shiftElement_map, leftUnitor_hom, map_smul]

abbrev right (X : Cochain) : Hom (ten X scalarComplex) X :=
  (leftUnitorIso X).hom.comp (Tensor.symmH _ _)

lemma right_prod {X : Cochain} {x : X} {i} (hx : x ∈ X.G i) (a : scalarComplex) :
    right X ((product _ _).e x a) = (a : ℂ) • x := by
  rw [right, CochainMap.comp_apply, Tensor.symmH_eq _ _ hx (mem_degree_zero a), koszulSign_zero,
      one_smul, leftUnitor_hom]

lemma shiftQ_right (s : ℤ) (X : Cochain) (m) :
    right (Morita.quantumShift s X) m =
    shiftQMap (add_zero s) (right X)
      (shiftQTensorMap rfl X scalarComplex (Tensor.map (Morita.quantumShift s X).id shiftQUnit
            m)) := by
  induction m using Tensor.ind with
  | ha => simp [*]
  | hp x a i _ hx _ =>
    obtain ⟨x, rfl⟩ := shiftElement_surj x
    rw [right_prod hx, Tensor.map_prod, shiftElement_ε]
    change _ = shiftQMap _ _ (shiftQTensorMap _ _ _ ((product _ _).e (shiftElement s x) _))
    rw [shiftQTensor_prod, shiftElement_map, right_prod (show x ∈ X.G (i - (0, s)) from hx),
        map_smul]

abbrev zero (X : Cochain) : Hom X (Morita.quantumShift 0 X) := (shiftQZero X).hom

lemma shiftQ_zero (X Y : Cochain) (m) :
    shiftQTensorMap (add_zero 0) X Y (Tensor.map (zero X) (zero Y) m) =
      zero (ten X Y) m := by
  induction m using Tensor.ind with
  | ha => simp [*]
  | hp x y _ _ _ _ => exact shiftQTensor_prod (add_zero 0) x y

abbrev add {s t u : ℤ} (h : s+t = u) (X : Cochain) :
    Hom (Morita.quantumShift s (Morita.quantumShift t X)) (Morita.quantumShift u X) :=
      (shiftQAdd h X).hom

lemma shiftQ_add {s t u s' t' u' s'' t'' u'' : ℤ}
    (h : s+t = u) (h' : s'+t' = u') (h'' : s''+t'' = u'')
    (hs : s+s' = s'') (ht : t+t' = t'') (hu : u+u' = u'')
    (X Y : Cochain) (m) :
    shiftQTensorMap hu X Y (Tensor.map (add h X) (add h' Y) m) =
      add h'' (ten X Y) (shiftQMap rfl (shiftQTensorMap ht X Y)
        (shiftQTensorMap hs (Morita.quantumShift t X) (Morita.quantumShift t' Y) m)) := by
  induction m using ind₂ with
  | ha => simp [*]
  | hp x y _ _ _ _ =>
    obtain ⟨x, rfl⟩ := shiftElement_surj x
    obtain ⟨y, rfl⟩ := shiftElement_surj y
    rw [Tensor.map_prod, shiftQTensor_prod, shiftElement_map, shiftQTensor_prod]
    exact shiftQTensor_prod hu x y

end QDegree

namespace TotalRep

variable {s t u : ℤ} {X Y : TotalRep}

def shiftQ (t : ℤ) (X : TotalRep) : TotalRep where
  base := X.base
  rep := X.rep.shiftQ t

def shiftQMap (e : s = t) (f : X ⟶ Y) : shiftQ s X ⟶ shiftQ t Y :=
  ⟨f.base, DGModule.shiftQMap e f.hom⟩

def shiftQFun : QDegree × TotalRep ⥤ TotalRep where
  obj X := shiftQ X.1.asInt X.2
  map f := shiftQMap (QDegree.integer_eq f.1) f.2
  map_id _ := rfl
  map_comp _ _ := rfl

def shiftQZero (X : TotalRep) : X ≅ shiftQ 0 X :=
  (fiber _).mapIso (DGModule.shiftQZero _)

def shiftQAdd (h : s+t = u) (X : TotalRep) :
    shiftQ s (shiftQ t X) ≅ shiftQ u X :=
  (fiber _).mapIso (DGModule.shiftQAdd h _)

def shiftQTensor (h : s+t = u) (X Y : TotalRep) :
    shiftQ s X ⊗ shiftQ t Y ≅ shiftQ u (X ⊗ Y) :=
  (fiber _).mapIso (DGModule.shiftQExternalTensor h X.rep Y.rep)

lemma shiftQTensor_nat {s' t' u' : ℤ} (h : s+t = u) (h' : s'+t' = u')
    (hs : s = s') (ht : t = t') (hu : u = u') {X' Y' : TotalRep} (f : X ⟶ X') (g : Y ⟶ Y') :
    (shiftQMap hs f ⊗ₘ shiftQMap ht g) ≫ (shiftQTensor h' X' Y').hom =
      (shiftQTensor h X Y).hom ≫ shiftQMap hu (f ⊗ₘ g) := by
  refine TotalRepOver.fac_ext rfl ?_
  intro a m
  exact heq_of_eq (QDegree.shiftQTensor_nat h h' hs ht hu (f.app a.1) (g.app a.2) m)

lemma shiftQ_assoc (s t u : ℤ) (X Y Z : TotalRep) :
    whiskerRight (shiftQTensor (show s+t = s+t from rfl) X Y).hom (shiftQ u Z) ≫
      (shiftQTensor rfl (X ⊗ Y) Z).hom ≫
      shiftQMap (add_assoc s t u) (α_ X Y Z).hom =
    (α_ (shiftQ s X) (shiftQ t Y) (shiftQ u Z)).hom ≫
      whiskerLeft (shiftQ s X) (shiftQTensor rfl Y Z).hom ≫ (shiftQTensor rfl X (Y ⊗ Z)).hom := by
  refine TotalRepOver.fac_ext ?_ ?_
  · change whiskerRight (𝟙 (X.base ⊗ Y.base)) Z.base ≫ 𝟙 _ ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ whiskerLeft X.base (𝟙 _) ≫ 𝟙 _
    rw [id_whiskerRight, whiskerLeft_id, id_comp, id_comp, id_comp, comp_id]
  · intro a m
    exact heq_of_eq (QDegree.shiftQ_assoc s t u (X.rep.C a.1.1) (Y.rep.C a.1.2)
      (Z.rep.C a.2) m)

def shiftQCore : shiftQFun.CoreMonoidal where
  εIso := shiftQZero _
  μIso X Y := shiftQTensor rfl X.2 Y.2
  μIso_hom_natural_left {X Y} f Z :=
    shiftQTensor_nat rfl rfl (QDegree.integer_eq f.1) (rfl (a := Z.1.asInt))
      (congrArg (· + Z.1.asInt) (QDegree.integer_eq f.1)) f.2 (𝟙 Z.2)
  μIso_hom_natural_right {X Y} Z f :=
    shiftQTensor_nat rfl rfl (rfl (a := Z.1.asInt)) (QDegree.integer_eq f.1)
      (congrArg (Z.1.asInt + ·) (QDegree.integer_eq f.1)) (𝟙 Z.2) f.2
  associativity X Y Z := shiftQ_assoc X.1.asInt Y.1.asInt Z.1.asInt X.2 Y.2 Z.2
  left_unitality X := by
    refine TotalRepOver.fac_ext ?_ ?_
    · change (λ_ X.2.base).hom = whiskerRight (𝟙 _) X.2.base ≫ 𝟙 _ ≫ (λ_ _).hom
      rw [id_whiskerRight, id_comp, id_comp]
    · intro a m
      exact heq_of_eq (QDegree.shiftQ_left X.1.asInt (X.2.rep.C a.2) m)
  right_unitality X := by
    refine TotalRepOver.fac_ext ?_ ?_
    · change (ρ_ X.2.base).hom = whiskerLeft X.2.base (𝟙 _) ≫ 𝟙 _ ≫ (ρ_ _).hom
      rw [whiskerLeft_id, id_comp, id_comp]
    · intro a m
      exact heq_of_eq (QDegree.shiftQ_right X.1.asInt (X.2.rep.C a.1) m)

instance : shiftQFun.Monoidal := shiftQCore.toMonoidal

instance : shiftQFun.Braided where
  braided X Y := by
    refine TotalRepOver.fac_ext rfl ?_
    intro a m
    exact heq_of_eq (QDegree.shiftQ_braid X.1.asInt Y.1.asInt
      (X.2.rep.C a.1) (Y.2.rep.C a.2) m)

lemma shiftQTensor_zero (X Y : TotalRep) :
    ((shiftQZero X).hom ⊗ₘ (shiftQZero Y).hom) ≫ (shiftQTensor (add_zero 0) X Y).hom =
      (shiftQZero (X ⊗ Y)).hom := by
  refine TotalRepOver.fac_ext ?_ ?_
  · change (𝟙 X.base ⊗ₘ 𝟙 Y.base) ≫ 𝟙 _ = 𝟙 _
    rw [comp_id, id_tensorHom_id]
  · intro a m
    exact heq_of_eq (QDegree.shiftQ_zero (X.rep.C a.1) (Y.rep.C a.2) m)

lemma shiftQTensor_add {s' t' u' s'' t'' u'' : ℤ}
    (h : s+t = u) (h' : s'+t' = u') (h'' : s''+t'' = u'')
    (hs : s+s' = s'') (ht : t+t' = t'') (hu : u+u' = u'') (X Y : TotalRep) :
    ((shiftQAdd h X).hom ⊗ₘ (shiftQAdd h' Y).hom) ≫ (shiftQTensor hu X Y).hom =
      (shiftQTensor hs (shiftQ t X) (shiftQ t' Y)).hom ≫
        shiftQMap rfl (shiftQTensor ht X Y).hom ≫ (shiftQAdd h'' (X ⊗ Y)).hom := by
  refine TotalRepOver.fac_ext ?_ ?_
  · change (𝟙 X.base ⊗ₘ 𝟙 Y.base) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    rw [id_tensorHom_id, id_comp, id_comp]
  · intro a m
    exact heq_of_eq (QDegree.shiftQ_add h h' h'' hs ht hu (X.rep.C a.1) (Y.rep.C a.2) m)

open TotalRepOver RepLift

lemma fiberQuasi_shiftQMap (e : s = t) (f : X ⟶ Y) :
    FiberQuasi (shiftQMap e f) ↔ FiberQuasi f :=
  DGModule.weakEq_shiftQMap_iff e f.hom

end TotalRep

end

end OAI.CategoryTheory.DG
