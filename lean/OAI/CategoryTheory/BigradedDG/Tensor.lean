import OAI.CategoryTheory.BigradedDG.Modules
import OAI.CategoryTheory.BigradedDG.Totalization

/-!
The tensor differential and symmetry use Koszul signs from the homological degree. Tensor products
over ℂ preserve quasi-isomorphisms.
-/

/-! ## Tensor product of bigraded complexes -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

open scoped TensorProduct
open TensorProduct (tmul_zero zero_tmul)

variable (X Y Z W : Cochain)

namespace Tensor

abbrev space := X ⊗[ℂ] Y

def design : Grading.Generators ℂ (space X Y) where
  proj i := TensorProduct.lift <| X.cx.sumBilinearMaps Y.cx.toGrading
    (fun r s => if i = r+s then TensorProduct.mk ℂ X Y else 0)
  IsGenerator i t := ∃ r s, i = r+s ∧ ∃ x ∈ X.G r, ∃ y ∈ Y.G s, t = x ⊗ₜ[ℂ] y
  spans p z a h t := by
    induction t using TensorProduct.inductionOn with
    | add _ _ hp hq => exact a _ _ hp hq
    | tmul x y =>
      induction x using X.cx.toGrading.induction with
      | A x t hx ht => rw [TensorProduct.add_tmul]; exact a _ _ hx ht
      | H i x hx =>
        induction y using Y.cx.toGrading.induction with
        | A y t hy ht => rw [TensorProduct.tmul_add]; exact a _ _ hy ht
        | H j y hy => exact h _ _ ⟨i,j,rfl,x,hx,y,hy,rfl⟩
  proj_eq_self := by
    rintro i t ⟨r, s, rfl, x, hx, y, hy, rfl⟩
    rw [TensorProduct.lift.tmul, X.cx.sumBilinearMaps_apply _ hx hy]; simp
  proj_eq_zero := by
    rintro i j t ⟨r, s, rfl, x, hx, y, hy, rfl⟩ w
    rw [TensorProduct.lift.tmul, X.cx.sumBilinearMaps_apply _ hx hy]; simp [w]

lemma tmul_mem {x : X} {y : Y} {i j} (hx : x ∈ X.G i) (hy : y ∈ Y.G j) :
    x ⊗ₜ[ℂ] y ∈ (design X Y).grading.component (i+j) :=
  (design X Y).mem_component ⟨i, j, rfl, x, hx, y, hy, rfl⟩

def d : space X Y →ₗ[ℂ] space X Y :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun x y => X.d x ⊗ₜ[ℂ] y + X.parity x ⊗ₜ[ℂ] Y.d y)
    (by intros; simp [TensorProduct.add_tmul]; abel)
    (by intros; simp [smul_add, TensorProduct.smul_tmul'])
    (by intros; simp [TensorProduct.tmul_add]; abel)
    (by intros; simp [smul_add, TensorProduct.tmul_smul])

lemma d_tmul (x : X) (y : Y) :
    d X Y (x ⊗ₜ[ℂ] y) = X.d x ⊗ₜ[ℂ] y + X.parity x ⊗ₜ[ℂ] Y.d y := rfl

def cx : Complex ℂ (space X Y) where
  toGrading := (design X Y).grading
  d := d X Y
  d_sq t := by
    induction t using TensorProduct.inductionOn with
    | add => simp [*]
    | tmul x y =>
      simp [d_tmul, X.parity_d, TensorProduct.neg_tmul]
  d_mem := by
    intro i t ht
    let R := (design X Y).grading.component (i + step)
    refine (design X Y).induction_component (fun w => d X Y w ∈ R) ?_ ?_ ?_ ht
    · simp
    · rintro u ⟨r, s, rfl, x, hx, y, hy, rfl⟩
      rw [d_tmul, X.parity_G hx, ←TensorProduct.smul_tmul']
      refine R.add_mem ?_ (R.smul_mem _ ?_)
      · have h := tmul_mem _ _ (X.cx.d_mem hx) hy
        rw [add_right_comm] at h; exact h
      · have h := tmul_mem _ _ hx (Y.cx.d_mem hy)
        rw [← add_assoc] at h; exact h
    · intros; rw [map_add]; apply R.add_mem <;> assumption

end Tensor

def tensor : Cochain := Cochain.bundle <| Tensor.cx X Y

def product : Pairing X Y (tensor X Y) where
  e := TensorProduct.mk ℂ X Y
  deg _ _ _ _ := Tensor.tmul_mem X Y
  diff i x hx y := by
    change Tensor.d X Y (x ⊗ₜ y) = X.d x ⊗ₜ[ℂ] y + sign ℂ i • x ⊗ₜ[ℂ] Y.d y
    rw [Tensor.d_tmul, X.parity_G hx, TensorProduct.smul_tmul']

namespace Tensor
/-- Induction with degree prescribed. -/
lemma on_degree {i} (p : tensor X Y → Prop) (z : p 0)
    (m : ∀ r s, i = r+s → ∀ x ∈ X.G r, ∀ y ∈ Y.G s, p ((product X Y).e x y))
    (a : ∀ x y, p x → p y → p (x+y)) {t} (h : t ∈ (tensor X Y).G i) : p t :=
  (design X Y).induction_component p z (by rintro _ ⟨r, s, e, _, hx, _, hy, rfl⟩; exact m _ _ e _ hx _ hy) a h

lemma induction (p : tensor X Y → Prop)
    (_zero : p 0) (_prod : ∀ x y, p ((product X Y).e x y))
    (_add : ∀ x y, p x → p y → p (x+y)) (t) : p t :=
  TensorProduct.inductionOn t _prod _add

variable {X Y Z} (r : Pairing X Y Z)

variable {R : Type} [AddCommGroup R] [Module ℂ R]

def linear (f : X →ₗ[ℂ] Y →ₗ[ℂ] R) : tensor X Y →ₗ[ℂ] R := TensorProduct.lift f

@[simp] lemma linear_prod (f : X →ₗ[ℂ] Y →ₗ[ℂ] R) (x y) :
    linear f ((product X Y).e x y) = f x y := rfl

def lift : Hom (tensor X Y) Z where
  map := linear r.e
  preservesDegree i t h := on_degree _ _ (i := i) (fun t => linear r.e t ∈ Z.G i)
    (by simp)
    (fun _ _ e _ hx _ hy => e.symm ▸ r.deg hx hy)
    (fun _ _ a b => by rw [map_add]; exact (Z.G _).add_mem a b) h
  comm t := by
    induction t using induction with
    | _zero => simp
    | _add => simp [*]
    | _prod x y =>
      change linear r.e ((tensor X Y).d _) = Z.d _
      rw [(product X Y).deriv, map_add, linear_prod, linear_prod, linear_prod, r.deriv]

@[simp] lemma lift_prod (x y) : lift r ((product X Y).e x y) = r.e x y := rfl

end Tensor

namespace Pairing
variable {X Y Z W A : Cochain} (r : Pairing X Y W) (s : Pairing W Z A)

private def assoc₀ (x : X) : tensor Y Z →ₗ[ℂ] A :=
  Tensor.linear (s.e.comp (r.e x))

private def assoc : X →ₗ[ℂ] tensor Y Z →ₗ[ℂ] A where
  toFun := assoc₀ r s
  map_add' x x' := by
    apply LinearMap.ext; intro t
    induction t using Tensor.induction with
    | _zero => simp
    | _add => rw [map_add,map_add]; congr 1
    | _prod => simp [assoc₀]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    apply LinearMap.ext; intro t
    induction t using Tensor.induction with
    | _zero => simp
    | _add => rw [map_add,map_add]; congr 1
    | _prod => simp [assoc₀]

private lemma assoc_prod (x y z) : assoc r s x ((product Y Z).e y z) = s.e (r.e x y) z := rfl

/-- The pairing (x,(y,z)) ↦ ((x,y),z), pairing x with y via r, pairing with z via s.
Equivalently the inverse associator followed by the two chain maps on tensors. -/
def compose : Pairing X (tensor Y Z) A where
  e := r.assoc s
  deg := by
    intro i j x t hx h
    refine Tensor.on_degree _ _ (fun t => r.assoc s x t ∈ A.G (i+j))
      (by simp) ?_ (fun _ _ a b => by rw [map_add]; exact (A.G _).add_mem a b) h
    intro u v e _ hy _ hz; rw [e, ←add_assoc, r.assoc_prod]; exact s.deg (r.deg hx hy) hz
  diff i x hx t := by
    induction t using Tensor.induction with
    | _zero => simp
    | _add => simp only [map_add,smul_add, *]; abel
    | _prod y z =>
      rw [r.assoc_prod, s.deriv, r.deriv, r.parity_e, (product Y Z).deriv, X.parity_G hx]
      simp only [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, r.assoc_prod,
          smul_add]
      abel

@[simp] lemma compose_prod (x y z) :
    (r.compose s).e x ((product Y Z).e y z) = s.e (r.e x y) z := rfl

end Pairing

end

end OAI.CategoryTheory.BigradedDG

/-! ## Tensor products over ℂ preserve quasi-isomorphisms -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

variable {X Y Z W T R : Cochain}

namespace Tensor

def map (f : Hom X Y) (g : Hom Z W) : Hom (tensor X Z) (tensor Y W) :=
  lift (((product Y W).arg₁ f).arg₂ g)

variable (f f' : Hom X Y) (g g' : Hom Z W)

@[simp] lemma map_prod (x z) : map f g ((product X Z).e x z) =
    (product Y W).e (f x) (g z) := rfl

lemma comp (r : Hom Y T) (s : Hom W R) :
    (map r s).comp (map f g) = map (r.comp f) (s.comp g) := by
  apply CochainMap.eq_of_apply_eq; intro x
  induction x using Tensor.induction with
  | _zero => simp
  | _add => rw [CochainMap.map_add,(map _ _).map_add]; congr 1
  | _prod => rfl

@[simp] lemma id : map X.id Z.id = (tensor X Z).id := by
  apply CochainMap.eq_of_apply_eq; intro x
  induction x using Tensor.induction with
  | _zero => simp
  | _add => simp [*]
  | _prod => rfl

def liftS (S : X →ₗ[ℂ] Y) (P : Z →ₗ[ℂ] W) : tensor X Z →ₗ[ℂ] tensor Y W :=
  linear (((product Y W).e.comp S).flip.comp P).flip

lemma liftS_prod (S : X →ₗ[ℂ] Y) (P : Z →ₗ[ℂ] W) (x z) :
    liftS S P ((product X Z).e x z) = (product Y W).e (S x) (P z) := rfl

lemma left (h : Homotopy f f') : Homotopy (map f g) (map f' g) := by
  obtain ⟨S, d, k⟩ := h
  refine ⟨liftS S g.map, ?_, fun x => ?_⟩
  · intro i x hx
    let G := (tensor Y W).G (i-step)
    refine Tensor.on_degree X Z (fun a => liftS S g.map a ∈ G) (by simp)
      ?_ (fun _ _ a b => by rw [map_add]; exact G.add_mem a b) hx
    intro j u e y hy z hz
    have hh := (product Y W).deg (d hy) (g.preservesDegree hz)
    rw [show j-step+u = i-step by rw [e]; abel] at hh
    exact hh
  induction x using Tensor.induction with
  | _zero => simp
  | _add x y a b => simp only [map_add,CochainMap.map_add]; rw [add_add_add_comm,a,b]; abel
  | _prod x z =>
    rw [liftS_prod, (product _ _).deriv, (product _ _).deriv, map_add, liftS_prod, liftS_prod,
      map_prod, map_prod, add_add_add_comm]
    have v := Homotopy.parity S d x
    simp only [CochainMap.map_coe, g.commute_d]
    have hh : ∀ a b c, (product Y W).e a c + (product Y W).e b c = (product Y W).e (a+b) c :=
      fun a b c => by rw [map_add]; rfl
    rw [hh, hh, v, k, map_zero, map_sub]
    simp

lemma right (h : Homotopy g g') : Homotopy (map f g) (map f g') := by
  obtain ⟨S, d, k⟩ := h
  refine ⟨liftS (f.map.comp X.parity) S, ?_, fun x => ?_⟩
  · intro i x hx
    let G := (tensor Y W).G (i-step)
    refine Tensor.on_degree X Z (fun a => liftS (f.map.comp X.parity) S a ∈ G) (by simp)
      ?_ (fun _ _ a b => by rw [map_add]; exact G.add_mem a b) hx
    intro j u e y hy z hz
    have p : X.parity y ∈ X.G j := by rw [X.parity_G hy]; exact (X.G _).smul_mem _ hy
    have hh := (product Y W).deg (f.preservesDegree p) (d hz)
    rw [show j+(u-step) = i-step by rw [e]; abel] at hh
    exact hh
  induction x using Tensor.induction with
  | _zero => simp
  | _add x y a b => simp only [map_add,CochainMap.map_add]; rw [add_add_add_comm,a,b]; abel
  | _prod x z =>
    rw [liftS_prod, (product _ _).deriv, (product _ _).deriv, map_add, liftS_prod, liftS_prod,
      map_prod, map_prod, add_add_add_comm]
    simp only [LinearMap.comp_apply, CochainMap.map_coe]
    rw [X.parity_d, f.map_neg, ← X.hom_parity f, f.commute_d, X.parity_twice, ← map_add, k, map_sub,
        map_neg,
      LinearMap.neg_apply, add_neg_cancel, zero_add]

lemma both (h : Homotopy f f') (k : Homotopy g g') : Homotopy (map f g) (map f' g') := by
  obtain ⟨S, d, j⟩ := left _ _ g h
  obtain ⟨P, e, v⟩ := right f' _ _ k
  refine ⟨S+P, fun i x hx => Submodule.add_mem _ (d hx) (e hx), fun x => ?_⟩
  rw [LinearMap.add_apply, map_add, LinearMap.add_apply, add_add_add_comm, j, v]; abel

lemma quasi (p : f.QuasiIso) (q : g.QuasiIso) : (map f g).QuasiIso := by
  obtain ⟨u, a, b⟩ := exists_homotopy_inverse f p
  obtain ⟨v, c, d⟩ := exists_homotopy_inverse g q
  apply quasi_of_homotopy_inverse _ (map u v)
  · rw [comp, ← Tensor.id]; exact both _ _ _ _ a c
  · rw [comp, ← Tensor.id]; exact both _ _ _ _ b d

end Tensor

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
open LinearMap
open scoped TensorProduct

noncomputable section
section

@[simp] lemma koszulSign_zero (i) : koszulSign i 0 = 1 := by simp [koszulSign]

@[simp] lemma zero_koszulSign (i) : koszulSign 0 i = 1 := by simp [koszulSign]

variable {X Y Z W P Q R : Cochain}
/-- Induction all tensors by simple tensors, homogeneous separately. -/
theorem Tensor.ind (x : tensor X Y) {p : tensor X Y → Prop}
    (hp : ∀ x y i j, x ∈ X.G i → y ∈ Y.G j → p ((product X Y).e x y))
    (ha : ∀ x y, p x → p y → p (x+y)) : p x := by
  induction x using Tensor.induction with
  | _zero => simpa using hp 0 0 0 0 (zero_mem _) (zero_mem _)
  | _add => apply ha <;> assumption
  | _prod x y =>
    induction x using X.cx.toGrading.induction with
    | H i x h =>
      induction y using Y.cx.toGrading.induction with
      | H => exact hp x _ i _ h ‹_›
      | A => rw [map_add]; apply ha <;> assumption
    | A => rw [map_add]; apply ha <;> assumption

variable (X Y)
namespace Tensor
/-- Full complex associator. -/
def assoc0 (Z) : tensor (tensor X Y) Z ≃ₗ[ℂ] tensor X (tensor Y Z) := TensorProduct.assoc ℂ X Y Z

lemma assoc0A (x y z) : assoc0 X Y Z ((product (tensor X Y) Z).e ((product X Y).e x y) z) =
  (product X (tensor Y Z)).e x ((product Y Z).e y z) := rfl

def assocH (Z : Cochain) : Hom (tensor (tensor X Y) Z) (tensor X (tensor Y Z)) where
  map := assoc0 X Y Z
  preservesDegree := by
    intro i x hx
    let J := (tensor X (tensor Y Z)).G i
    refine on_degree _ _ (fun x => assoc0 X Y Z x ∈ J) (by simp) ?_ (fun x y hx hy => by rw [map_add]; exact J.add_mem hx hy) hx
    intro r s e a h b k
    refine on_degree _ _ (fun c => assoc0 X Y Z ((product (tensor X Y) Z).e c b) ∈ J) (by simp) ?_
      (fun x y hx hy => by rw [map_add, add_apply, map_add]; exact J.add_mem hx hy) h
    intro u v j z l w m
    rw [assoc0A]
    have e' : i = u + (v+s) := by rw [e,j,add_assoc]
    dsimp only [J]
    exact e'.symm ▸ (product X _).deg l ((product Y Z).deg m k)
  comm := by
    intro x
    change assoc0 X Y Z ((tensor (tensor X Y) Z).d x) = (tensor X (tensor Y Z)).d (assoc0 X Y Z x)
    induction x using Tensor.induction with
    | _zero => simp
    | _add => simp [*]
    | _prod x z =>
      induction x using Tensor.induction with
      | _zero => simp
      | _add => simp [*]
      | _prod x y =>
        rw [(product _ _).deriv, (product X Y).deriv, (product X Y).parity_e, assoc0A]
        simp only [map_add, add_apply, assoc0A, (product _ _).deriv, add_assoc]

def assocIso (Z : Cochain) : Iso (tensor (tensor X Y) Z).cx (tensor X (tensor Y Z)).cx where
  hom := assocH X Y Z
  inv := Tensor.lift ((product X Y).compose (product (tensor X Y) Z))
  inv_hom_apply x := by
    induction x using Tensor.induction with
    | _zero => simp
    | _add => simp [*]
    | _prod x z =>
      induction x using Tensor.induction with
      | _zero => simp
      | _add => simp [*]
      | _prod x y => rfl
  hom_inv_apply x := by
    induction x using Tensor.induction with
    | _zero => simp
    | _add => simp [*]
    | _prod x y =>
      induction y using Tensor.induction with
      | _zero => simp
      | _add => simp only [map_add,CochainMap.map_add, *]
      | _prod x y => rfl

@[simp] lemma assocIso_prod (x y z) : (assocIso X Y Z).hom
    ((product (tensor X Y) Z).e ((product X Y).e x y) z)
    = (product X (tensor Y Z)).e x ((product Y Z).e y z) := rfl

@[simp] lemma assocIso_symm_prod (x y z) : (assocIso X Y Z).inv
    ((product X (tensor Y Z)).e x ((product Y Z).e y z))
    = (product (tensor X Y) Z).e ((product X Y).e x y) z := rfl

def symmH : Hom (tensor X Y) (tensor Y X) := Tensor.lift (product Y X).braided

lemma symmH_eq {x y i j} (hx : x ∈ X.G i) (hy : y ∈ Y.G j) :
    symmH X Y ((product X Y).e x y) = koszulSign i j • (product Y X).e y x := by
  rw [symmH, lift_prod, (product Y X).braided_apply hy hx, koszulSign_comm]

@[simp] lemma symmH_cancel (x) : symmH Y X (symmH X Y x) = x := by
  induction x using Tensor.ind with
  | ha => simp [*]
  | hp x y i j h k =>
    rw [symmH_eq X Y h k, CochainMap.map_smul, symmH_eq Y X k h, smul_smul, koszulSign_comm j,
        koszulSign_sq, one_smul]

def symmIso : Iso (tensor X Y).cx (tensor Y X).cx where
  hom := Tensor.symmH X Y
  inv := Tensor.symmH Y X
  inv_hom_apply x := by simp
  hom_inv_apply x := by simp

variable {X Y}

def middle (X Y W Z) : Hom (tensor (tensor X Y) (tensor W Z))
     (tensor (tensor X W) (tensor Y Z)) :=

  (assocIso X W (tensor Y Z)).inv.comp <|
    (Tensor.map X.id <| (assocIso W Y Z).hom.comp <|
      (Tensor.map (symmH Y W) Z.id).comp
        (assocIso Y W Z).inv).comp
    (assocIso X Y _).hom

lemma middle_eq {y w i j} (hy : y ∈ Y.G i) (hw : w ∈ W.G j) (x z) :
    middle X Y W Z ((product _ _).e ((product X Y).e x y) ((product W Z).e w z)) =
     koszulSign i j • (product _ _).e ((product X W).e x w) ((product Y Z).e y z) := by
  rw [middle, CochainMap.comp_apply, CochainMap.comp_apply, assocIso_prod, map_prod,
      CochainMap.comp_apply, CochainMap.comp_apply, assocIso_symm_prod, map_prod,
      symmH_eq Y W hy hw]
  simp

/-- Enriched pairing external tensor product. -/
def pair (p : Pairing X W P) (q : Pairing Y Z Q) : Pairing (tensor X Y) (tensor W Z) (tensor P Q) :=
  ((product _ _).post (middle X Y W Z)).post (Tensor.map (Tensor.lift p) (Tensor.lift q))

lemma pair_eq (p : Pairing X W P) (q : Pairing Y Z Q) {y w i j}
    (hy : y ∈ Y.G i) (hw : w ∈ W.G j) (x z) :
    (pair p q).e ((product X Y).e x y) ((product W Z).e w z) =
     koszulSign i j • (product P Q).e (p.e x w) (q.e y z) := by simp [pair,middle_eq hy hw]

end Tensor
end

lemma Tensor.pair_square {X Y U V P Q R D T J E F : Cochain}
    {α : Pairing X P U} {β : Pairing P T E} {γ : Pairing X E J} {ζ : Pairing U T J}
    {δ : Pairing Y Q V} {ε : Pairing Q R D} {η : Pairing Y D F} {μ : Pairing V R F}
    (p : ∀ (x : X) (y : P) (z : T), ζ.e (α.e x y) z = γ.e x (β.e y z))
    (q : ∀ (x : Y) (y : Q) (z : R), μ.e (δ.e x y) z = η.e x (ε.e y z))
    (x y z) : (Tensor.pair ζ μ).e ((Tensor.pair α δ).e x y) z = (Tensor.pair γ η).e x
      ((Tensor.pair β ε).e y z) := by
  induction x using Tensor.ind with
  | ha => simp [*]
  | hp x x' i i' hx hx' =>
    induction y using Tensor.ind with
    | ha => simp [*]
    | hp y y' j j' hy hy'=>
      induction z using Tensor.ind with
      | ha => simp [*]
      | hp z z' k k' hz hz' =>
        rw [Tensor.pair_eq _ _ hx' hy, Tensor.pair_eq _ _ hy' hz, map_smul, LinearMap.smul_apply,
          map_smul, Tensor.pair_eq _ _ (δ.deg hx' hy') hz, Tensor.pair_eq _ _ hx' (β.deg hy hz), p, q, smul_smul, smul_smul, add_koszulSign, koszulSign_add]
        congr 1
        rw [mul_comm (koszulSign j' k), mul_assoc]

end

end OAI.CategoryTheory.BigradedDG

/-! ## Coproduct of tensors -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

variable {ι : Type} (A B : ι → Cochain) {W X : Cochain}

abbrev tensorSum : Cochain := coprod fun i => tensor (A i) (B i)

namespace TensorSum

/-- Generating tensor as a chain pairing. -/
def wrap (i : ι) : Pairing (A i) (B i) (tensorSum A B) :=
  (product _ _).post (Coprod.put (fun i => tensor (A i) (B i)) i)

variable {A B}

def cases (f : ∀ i, Pairing (A i) (B i) W) : Hom (tensorSum A B) W :=
  Coprod.cases (fun i => Tensor.lift (f i))

@[simp] lemma cases_wrap (f : ∀ i, Pairing (A i) (B i) W) (i x y) :
    cases f ((wrap A B i).e x y) = (f i).e x y := by
  unfold wrap cases; simp

def bind {Y : ι → Cochain} (f : ∀ i, Pairing X (A i) (Y i)) (g : ∀ i, Pairing (Y i) (B i) W) :
    Pairing X (tensorSum A B) W :=
  Coprod.right (fun i => (f i).compose (g i))

@[simp] lemma bind_wrap {Y : ι → Cochain} (f : ∀ i, Pairing X (A i) (Y i))
    (g : ∀ i, Pairing (Y i) (B i) W) (x i a b) :
    (bind f g).e x ((wrap A B i).e a b) = (g i).e ((f i).e x a) b := by
  unfold wrap bind; simp

lemma induction (p : tensorSum A B → Prop) (t) (zero : p 0)
    (step : ∀ i x y, p ((wrap A B i).e x y))
    (add : ∀ x y, p x → p y → p (x+y)) : p t := by
  let q := fun i => Coprod.put (fun i => tensor (A i) (B i)) i
  refine Coprod.induction p zero (fun i z =>
    Tensor.induction (A i) (B i) (fun w => p (q i w)) ?_ (step i) ?_ z) add t
  · rw [CochainMap.map_zero]; exact zero
  · intro x y; rw [(q i).map_add]; exact add _ _

end TensorSum

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG

noncomputable section
open OAI.Algebra.BigradedComplex

lemma Pairing.diff_grade_of_deriv {X Y Z : Cochain} (f : X →ₗ[ℂ] Y →ₗ[ℂ] Z)
    (deriv : ∀ x y, Z.d (f x y) = f (X.d x) y + f (X.parity x) (Y.d y))
    {i : Degree} (x : X) (hx : x ∈ X.G i) (y : Y) :
    Z.d (f x y) = f (X.d x) y + sign ℂ i • f x (Y.d y) := by
  rw [deriv, X.parity_G hx, map_smul f]; rfl

namespace TensorSum
variable {ι : Type} {A B : ι → Cochain} {E F G : Cochain} {Y : ι → Cochain}
  {X : Type} [AddCommGroup X] [Module ℂ X]

def extendL (f : ∀ i, A i →ₗ[ℂ] B i →ₗ[ℂ] X) : tensorSum A B →ₗ[ℂ] X :=
  Coprod.casesL (fun i => Tensor.linear (f i))

@[simp] lemma extendL_apply (f : ∀ i, A i →ₗ[ℂ] B i →ₗ[ℂ] X) (i x y) :
    extendL f ((wrap A B i).e x y) = f i x y := by
  unfold extendL wrap
  rw [Pairing.e_post, Coprod.casesL_put, Tensor.linear_prod]

/-- Homogeneous atom recursion. -/
theorem part {d} (p : tensorSum A B → Prop) (_zero : p 0)
    (_wrap : ∀ i r s, d = r+s →
       ∀ x ∈ (A i).G r, ∀ y ∈ (B i).G s, p ((wrap A B i).e x y))
    (_add : ∀ x y, p x → p y → p (x+y)) {x}
    (h : x ∈ (tensorSum A B).G d) : p x := by
  refine Coprod.on_degree (A := fun i => tensor (A i) (B i)) p _zero (fun i w hw => ?_) _add h
  refine Tensor.on_degree (A i) (B i)
    (fun t => p (Coprod.put (fun i => tensor (A i) (B i)) i t)) ?_ (_wrap i) ?_ hw
  · simpa using _zero
  intro _ _ hp hq
  rw [CochainMap.map_add]; exact _add _ _ hp hq

variable (p : ∀ i, Pairing (B i) E (Y i)) (g : ∀ i, Pairing (A i) (Y i) F)

def bindLastL : tensorSum A B →ₗ[ℂ] E →ₗ[ℂ] F :=
  extendL (fun i => (((LinearMap.llcomp ℂ E (Y i) F).comp (g i).e).flip.comp (p i).e).flip)

lemma bindLastL_wrap (i x y z) : bindLastL p g ((wrap A B i).e x y) z =
    (g i).e x ((p i).e y z) := by rw [bindLastL,extendL_apply]; rfl

lemma bindLastL_deriv (x y) :
    F.d (bindLastL p g x y) = bindLastL p g ((tensorSum A B).d x) y +
      bindLastL p g ((tensorSum A B).parity x) (E.d y) := by
  induction x using induction with
  | zero => simp
  | add _ _ hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]; abel
  | step =>
    rw [bindLastL_wrap, Pairing.deriv, Pairing.deriv, Pairing.parity_e, Pairing.deriv,
        map_add (bindLastL p g),
      LinearMap.add_apply, bindLastL_wrap, bindLastL_wrap, bindLastL_wrap, map_add, add_assoc]

def bindLast : Pairing (tensorSum A B) E F where
  e := bindLastL p g
  deg u v t z ht hz := part (fun t => bindLastL p g t z ∈ F.G (u+v)) (by simp)
    (fun i r s e x hx y hy => by rw [bindLastL_wrap, e, add_assoc]; exact (g _).deg hx ((p _).deg hy hz))
    (fun _ _ hx hy => by rw [map_add, LinearMap.add_apply]; exact (F.G _).add_mem hx hy) ht
  diff _ x hx y := Pairing.diff_grade_of_deriv _ (bindLastL_deriv p g) x hx y

@[simp] lemma bindLast_wrap (i x y z) :
    (bindLast p g).e ((wrap A B i).e x y) z = (g i).e x ((p i).e y z) :=
  bindLastL_wrap p g i x y z

end TensorSum

namespace DoubleComplex

structure EndAct (D E : DoubleComplex) (X : Cochain) where
  layer : ∀ n, Pairing (D.lv n) X (E.lv n)
  horiz : ∀ n x y, (layer n).e (D.bd n x) y = E.bd n ((layer (n+1)).e x y)

lemma sign_degreeShift (n : ℕ) : sign ℂ (degreeShift n) = (-1 : ℂ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [degreeShift_succ,sign_sub,ih,sign_step,pow_succ]

lemma parity_inc (D : DoubleComplex) (n x) : D.tot.parity (D.inc n x) =
    (-1 : ℂ)^n • D.inc n ((D.lv n).parity x) := by
  induction x using (D.lv n).cx.toGrading.induction with
  | H i x hx =>
    rw [(D.lv _).parity_G hx, map_smul, D.tot.parity_G (D.inc_G hx), sign_add, sign_degreeShift,
      smul_smul, mul_comm]
  | A => simp [*,smul_add]

namespace EndAct
variable {D E : DoubleComplex} {X : Cochain} (p : EndAct D E X)

def onTotL : D.tot →ₗ[ℂ] X →ₗ[ℂ] E.tot :=
  D.caseL fun n => (p.layer n).e.compr₂ (E.inc n)

lemma onTotL_inc (n x y) : p.onTotL (D.inc n x) y = E.inc n ((p.layer n).e x y) := by
  rw [onTotL, D.caseL_inc]; rfl

lemma onTotL_deriv (x y) : E.tot.d (p.onTotL x y) = p.onTotL (D.tot.d x) y +
    p.onTotL (D.tot.parity x) (X.d y) := by
  induction x using D.induction with
  | _zero => simp
  | _add _ _ hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]; abel
  | _inc n x =>
    cases n with
    | zero =>
      rw [onTotL_inc, E.d_base, D.d_base, D.parity_inc, onTotL_inc, Pairing.deriv, map_add,
        pow_zero, one_smul, onTotL_inc]
    | succ n =>
      rw [onTotL_inc, E.d_succ, D.d_succ, D.parity_inc, Pairing.deriv]
      simp only [map_add, map_smul, smul_add, LinearMap.add_apply, LinearMap.smul_apply,
        onTotL_inc, p.horiz, add_assoc]

def onTot : Pairing D.tot X E.tot where
  e := p.onTotL
  deg i j _ y hx hy := D.part (fun v => p.onTotL v y ∈ E.tot.G (i+j)) (by simp)
    (fun n x h => by
      rw [onTotL_inc]; have w := E.inc_G ((p.layer _).deg h hy)
      rw [add_right_comm, sub_add_cancel] at w; exact w)
    (fun _ _ ha hb => by rw [map_add, LinearMap.add_apply]; exact (E.tot.G _).add_mem ha hb) hx
  diff _ x hx y := Pairing.diff_grade_of_deriv _ p.onTotL_deriv x hx y

@[simp] lemma onTot_inc (n x y) : p.onTot.e (D.inc n x) y = E.inc n ((p.layer n).e x y) :=
  p.onTotL_inc ..

end EndAct
end DoubleComplex

end

end OAI.CategoryTheory.BigradedDG

namespace OAI.CategoryTheory.BigradedDG.Tensor

open OAI.Algebra.BigradedComplex
noncomputable section

lemma triple_comp {X Y Z U V W P Q R : Cochain} (p : Pairing X U P) (q : Pairing Y V Q)
    (r : Pairing Z W R) (x y) :
    (assocIso P Q R).hom ((Tensor.pair (Tensor.pair p q) r).e x y) =
      (Tensor.pair p (Tensor.pair q r)).e ((assocIso X Y Z).hom x) ((assocIso U V W).hom y) := by
  -- Induction separates six simple factors.
  induction x using Tensor.induction with
  | _zero => simp
  | _add => simp [*]
  | _prod x z =>
    induction y using Tensor.induction with
    | _zero => simp
    | _add => simp [*]
    | _prod y w =>
      induction x using Tensor.ind with
      | ha => simp [*]
      | hp a b i j h k =>
        induction y using Tensor.ind with
        | ha => simp [*]
        | hp c d m n hc hd =>
          induction z using Z.cx.toGrading.induction with
          | A => simp [*]
          | H e z hz =>

            rw [pair_eq _ _ hz ((product _ _).deg hc hd), assocIso_prod, assocIso_prod,
              pair_eq _ _ ((product _ _).deg k hz) hc, pair_eq _ _ k hc,
              pair_eq _ _ hz hd]
            simp only [map_smul, LinearMap.smul_apply, CochainMap.map_smul, assocIso_prod,
                smul_smul]
            rw [koszulSign_add, add_koszulSign]
            congr 1; ac_rfl

end

end OAI.CategoryTheory.BigradedDG.Tensor
