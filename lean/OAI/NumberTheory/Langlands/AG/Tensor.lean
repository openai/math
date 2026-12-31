module

public import OAI.NumberTheory.Langlands.AG.Zero
public import OAI.NumberTheory.Langlands.AG.BComplex.TensorCoherence
import OAI.NumberTheory.Langlands.AG.BComplex.TensorTriangle

/-!
# Tensor and WK products
-/

@[expose] public section
open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.BComplex

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {σ : R →+* S} {τ : S →+* T}
variable {P P' : BComplex R} {Q Q' : BComplex S} {Z Z' : BComplex T}

lemma Rel.paste {A : BComplex R} {B : BComplex S}
    {i : Map σ P Q} {j : Map σ P' Q'} {l : Map σ A B}
    {f : Hom P P'} {f' : Hom P' A} {g : Hom Q Q'} {g' : Hom Q' B}
    (e : j.comp f ≈ₕ g.comp i) (e' : l.comp f' ≈ₕ g'.comp j) :
    l.comp (f'.comp f) ≈ₕ (g'.comp g).comp i :=
  (e'.pre f).trans (e.post g')

lemma Rel.tensor_sq {A A' : BComplex R} {B B' : BComplex S}
    {i : Map σ P Q} {i' : Map σ P' Q'} {j : Map σ A B} {j' : Map σ A' B'}
    {f : Hom P A} {f' : Hom P' A'} {g : Hom Q B} {g' : Hom Q' B'}
    (e : j.comp f ≈ₕ g.comp i) (e' : j'.comp f' ≈ₕ g'.comp i') :
    (j.tensor j').comp (f.tensor f') ≈ₕ (g.tensor g').comp (i.tensor i') :=
  (tensor_comp_rel ..).trans ((e.tensor e').trans (tensor_comp_rel ..).symm)

/-- Unit map -/
def unitLM (σ : R →+* S) : R →ₛₗ[σ] S where
  toFun := σ
  map_add' := σ.map_add
  map_smul' := σ.map_mul

def unitMap (σ : R →+* S) : Map σ (unit R) (unit S) :=
  singleMap (M := ModuleCat.of R R) (N := ModuleCat.of S S) (unitLM σ) 0

lemma unit_bc (σ : R →+* S) : IsBC (unitLM σ) := by
  intro M _ _ g
  refine ⟨LinearMap.toSpanSingleton S M (g 1), fun x => ?_, fun f h => ?_⟩
  · simpa [unitLM] using (g.map_smulₛₗ x 1).symm
  · ext
    simpa [unitLM] using h 1

end OAI.NumberTheory.Langlands.AG.BComplex

namespace OAI.NumberTheory.Langlands.AG
open BComplex

variable {k : Type} [CommRing k]
variable {X Y : Space k} {F : Arrows X} {G : Arrows Y}
variable {P Q : WPerf X F} {s t u : Set X.Pt}

namespace WPerf

/-- Unit -/
def unit (X : Space k) (F : Arrows X := Arrows.plain X) : WPerf X F where
  obj _ := BComplex.unit _
  perf {A} _ := by
    change FiniteProjective A A
    constructor <;> infer_instance
  map _ := unitMap _
  cart {A B φ _ _} _ := isCart_of_isBC (unit_bc φ.hom.toRingHom)
  comp _ _ := Rel.refl _

/-- Tensor -/
def tensor (P Q : WPerf X F) : WPerf X F where
  obj x := (P.obj x).tensor (Q.obj x)
  perf x := (P.perf x).tensor (Q.perf x)
  map a := (P.map a).tensor (Q.map a)
  cart a := (P.cart a).tensor (Q.cart a)
  comp a b := (Rel.of (tensor_comp ..)).trans ((P.comp a b).tensor (Q.comp a b))

lemma Supp.tensor (hp : P.Supp s) (hq : Q.Supp t) (h : s ∩ t ⊆ u) :
    (P.tensor Q).Supp u := by
  intro A ha x p hx
  apply IsZero.tensor
  by_cases e : Space.point x p ∈ s
  · exact .inr (hq ha x p (fun d => hx (h ⟨e,d⟩)))
  · exact .inl (hp ha x p e)

variable {R T : WPerf X F}

/-- Tensor maps -/
def Hom.tensor (f : Hom P Q) (g : Hom R T) : Hom (P.tensor R) (Q.tensor T) where
  app x := (f.app x).tensor (g.app x)
  nat a := (f.nat a).tensor_sq (g.nat a)

/-- Identity -/
def id (P : WPerf X F) : Hom P P := ⟨fun _ => BComplex.id _, fun _ => Rel.refl _⟩

lemma Triangle.tensor (h : Triangle P Q R) (T : WPerf X F) :
    Triangle (P.tensor T) (Q.tensor T) (R.tensor T) := by
  obtain ⟨f,g,j,n,t⟩ := h
  refine ⟨f.tensor (id T),g.tensor (id T),
    fun x => (sh _ _).comp ((j x).tensor (T.obj x).id),
    ?_, fun x => (t x).tensor _⟩
  intro A B φ x y a
  exact ((n a).tensor_sq ((id T).nat a)).paste (sh_nat (P.map a) (T.map a))

lemma iso_comm : (P.tensor Q).Iso (Q.tensor P) :=
  ⟨⟨fun _ => comm _ _, fun a => (comm_nat (P.map a) (Q.map a)).symm⟩,
    fun _ => isEqv_comm ..⟩

lemma iso_assoc : ((P.tensor Q).tensor R).Iso (P.tensor (Q.tensor R)) :=
  ⟨⟨fun _ => assoc _ _ _, fun a => (assoc_nat (P.map a) (Q.map a) (R.map a)).symm⟩,
    fun _ => isEqv_assoc ..⟩

lemma iso_lun : P.Iso ((unit X F).tensor P) :=
  ⟨⟨fun x => lun (P.obj x), fun {_ _ φ _ _} a =>
    lun_nat (unitMap _) (map_one φ.hom.toRingHom) (P.map a)⟩,
    fun _ => isEqv_lun⟩

end WPerf

namespace WK

/-- Tensor on right by a complex -/
def tensor (h : s ∩ t ⊆ u) (Q : WPerf X F) (hq : Q.Supp t) : WK s F →ₗ[ℚ] WK u F :=
  lift (fun P hp => of (P.tensor Q) (hp.tensor hq h)) (fun _ _ _ _ _ _ tr =>
    of_triangle _ _ _ (tr.tensor Q))

@[simp] lemma tensor_of (h : s ∩ t ⊆ u) (hq : Q.Supp t) (hp : P.Supp s) :
    tensor h Q hq (of P hp) = of (P.tensor Q) (hp.tensor hq h) := lift_of ..

lemma tensor_symm (h : s ∩ t ⊆ u) (h' : t ∩ s ⊆ u) (hp : P.Supp s) (hq : Q.Supp t) :
    tensor h Q hq (of P hp) = tensor h' P hp (of Q hq) := by
  rw [tensor_of,tensor_of]
  exact of_iso WPerf.iso_comm _ _

/-- Product -/
def mul (h : s ∩ t ⊆ u) : WK s F →ₗ[ℚ] WK t F →ₗ[ℚ] WK u F :=
  let h' : t ∩ s ⊆ u := Set.inter_comm s t ▸ h
  lift (tensor h') (by
    intro a b c ha hb hc tr
    refine ext fun Q hq => ?_
    rw [LinearMap.add_apply,tensor_symm h' h,tensor_symm h' h,tensor_symm h' h,
      of_triangle ha hb hc tr,map_add])

@[simp] lemma mul_of (h : s ∩ t ⊆ u) (hp : P.Supp s) (hq : Q.Supp t) :
    mul h (of P hp) (of Q hq) = of (P.tensor Q) (hp.tensor hq h) := by
  unfold mul
  rw [lift_of,tensor_symm _ h,tensor_of]

lemma mul_comm (h : s ∩ t ⊆ u) (h' : t ∩ s ⊆ u) (x : WK s F) (y : WK t F) :
    mul h x y = mul h' y x := by
  induction x using WK.inductionOn with
  | of =>
    induction y using WK.inductionOn with
    | of => rw [mul_of,mul_of]; exact of_iso WPerf.iso_comm _ _
    | _ => simp [*]
  | _ => simp [*]

lemma mul_assoc {v r r' : Set X.Pt} (a : s ∩ t ⊆ r) (b : r ∩ u ⊆ v)
    (c : t ∩ u ⊆ r') (d : s ∩ r' ⊆ v) (x : WK s F) (y : WK t F) (z : WK u F) :
    mul b (mul a x y) z = mul d x (mul c y z) := by
  induction x using WK.inductionOn with
  | of =>
    induction y using WK.inductionOn with
    | of =>
      induction z using WK.inductionOn with
      | of => rw [mul_of,mul_of,mul_of,mul_of]; exact of_iso WPerf.iso_assoc _ _
      | _ => simp [-mul_of, *]
    | _ => simp [*]
  | _ => simp [*]

instance : One (WK (Set.univ : Set X.Pt) F) := ⟨of (WPerf.unit X F) (WPerf.supp_univ _)⟩

lemma one_eq : 1 = of (WPerf.unit X F) (WPerf.supp_univ _) := rfl

lemma one_mul (x : WK s F) : mul (s := Set.univ) Set.inter_subset_right 1 x = x := by
  induction x using WK.inductionOn with
  | of => rw [one_eq,mul_of]; exact (of_iso WPerf.iso_lun _ _).symm
  | _ => simp [*]

lemma mul_one (x : WK s F) : mul (t := Set.univ) Set.inter_subset_left x 1 = x :=
  (mul_comm _ _ _ _).trans (one_mul x)

lemma pullF_mul {s' t' u' : Set Y.Pt} {f : X ⟶ Y} (g : Arrows.Map f F G)
    (hs : Space.ptMap f ⁻¹' s' ⊆ s) (ht : Space.ptMap f ⁻¹' t' ⊆ t)
    (hu : Space.ptMap f ⁻¹' u' ⊆ u) (h : s ∩ t ⊆ u) (h' : s' ∩ t' ⊆ u')
    (x : WK s' G) (y : WK t' G) :
    pullF g hu (mul h' x y) = mul h (pullF g hs x) (pullF g ht y) := by
  induction x using WK.inductionOn with
  | of =>
    induction y using WK.inductionOn with
    | of => rw [mul_of,pullF_of,pullF_of,pullF_of,mul_of]; rfl
    | _ => simp [-pullF_of, *]
  | _ => simp [*]

lemma pullF_one {f : X ⟶ Y} (g : Arrows.Map f F G) :
    pullF (t := Set.univ) g (Set.Subset.refl Set.univ) 1 = 1 := by
  erw [one_eq,pullF_of]
  rfl

lemma pull_mul {s' t' u' : Set Y.Pt} (f : X ⟶ Y)
    (hs : Space.ptMap f ⁻¹' s' ⊆ s) (ht : Space.ptMap f ⁻¹' t' ⊆ t)
    (hu : Space.ptMap f ⁻¹' u' ⊆ u) (h : s ∩ t ⊆ u) (h' : s' ∩ t' ⊆ u')
    (x : WK s') (y : WK t') :
    pull f hu (mul h' x y) = mul h (pull f hs x) (pull f ht y) := pullF_mul ..

lemma pull_one (f : X ⟶ Y) :
    pull (t := Set.univ) f (Set.Subset.refl Set.univ) 1 = 1 := pullF_one _

end WK
end OAI.NumberTheory.Langlands.AG
