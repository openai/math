module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Maps
public import Mathlib.RingTheory.IsTensorProduct
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Operator
import Mathlib.Tactic.Abel

/-! # Forms on products: injectivity

The tensor product of the two complexes has action from coefficients
in the coproduct ring. Commutator with d extends this to an action of
the algebra of forms. Apply to `1 ⊗ 1` to get left inverse of the external
product map.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms

variable {R S K A B Z : Type} [CommRing R] [CommRing S] [CommRing K]
  [CommRing A] [CommRing B] [CommRing Z]

section
variable (f : R →+* A)

/-- Sign involution. -/
def twist : Forms f →+ Forms f :=
  lift f (fun a l => ((-1:ℤ)^l.length) • sym f a l) (by
    constructor
    · intros; rw [(good f).add,smul_add]
    · intros; simp only [(good f).sum,List.length_append,List.length_cons,smul_add]
    · intros; simp only [(good f).prod,List.length_append,List.length_cons,smul_add]
    · intros; rw [(good f).const,smul_zero]
    · intros; rw [(good f).alt,smul_zero])

lemma twist_one : twist f 1 = 1 := by rw [← sym_one_nil,twist,lift_sym]; simp

lemma twist_smul (a : A) (x) : twist f (a • x) = a • twist f x := by
  induction x using induction with
  | add _ _ h k => rw [smul_add,map_add,map_add,h,k,smul_add]
  | sym => rw [smul_sym,twist,lift_sym,lift_sym,smul_comm a,smul_sym]

lemma twist_d (x) : twist f (d f x) = -(d f (twist f x)) := by
  induction x using induction with
  | add _ _ h k => simp [h,k,add_comm]
  | sym => rw [d_sym,twist,lift_sym,lift_sym,map_zsmul,d_sym]; simp [pow_succ]

variable [Algebra K A] [Algebra K (Forms f)] [IsScalarTower K A (Forms f)]

def twistL : Forms f →ₗ[K] Forms f :=
  { twist f with
    map_smul' := fun r x => by
      change twist f (r • x) = r • twist f x
      simp only [← algebraMap_smul A r,twist_smul] }

def diffL (h : ∀ r, D f (algebraMap K A r) = 0) : Forms f →ₗ[K] Forms f :=
  { d f with
    map_smul' := fun r x => by
      change d f (r • x) = r • d f x
      rw [← algebraMap_smul A r,d_smul,h,zero_mul,zero_add,algebraMap_smul] }

end

open scoped TensorProduct

variable [Algebra K A] [Algebra K B]

public lemma coproduct_ind (i : A →+* Z) (j : B →+* Z)
    (e : A ⊗[K] B ≃+* Z) (he : ∀ a b, e (a ⊗ₜ b) = i a * j b)
    (P : Z → Prop) (gen : ∀ x, x ∈ Set.range i ∪ Set.range j → P x)
    (add : ∀ x y, P x → P y → P (x+y))
    (mul : ∀ x y, P x → P y → P (x*y)) (x) : P x := by
  obtain ⟨x,rfl⟩ := e.surjective x
  induction x with
  | tmul a b => rw [he]; exact mul _ _ (gen _ (.inl ⟨a,rfl⟩)) (gen _ (.inr ⟨b,rfl⟩))
  | add _ _ h k => rw [map_add]; exact add _ _ h k

variable {f : R →+* A} {g : S →+* B}
  [Algebra K (Forms f)] [Algebra K (Forms g)]
  [IsScalarTower K A (Forms f)] [IsScalarTower K B (Forms g)]

local notation "T" => Forms f ⊗[K] Forms g
local notation "E" => Module.End K (Forms f ⊗[K] Forms g)

omit [Algebra K A] [Algebra K B] [IsScalarTower K A (Forms f)] [IsScalarTower K B (Forms g)] in
lemma E_ext {x y : E} (h : ∀ a b, x (a ⊗ₜ b) = y (a ⊗ₜ b)) : x = y := by
  apply LinearMap.ext; intro z; induction z <;> simp [*]

lemma differential
    (hf : ∀ r, D f (algebraMap K A r) = 0)
    (hg : ∀ r, D g (algebraMap K B r) = 0) :
    ∃ t : E, t*t=0 ∧ ∀ x y, t (x ⊗ₜ y) = d f x ⊗ₜ y + twist f x ⊗ₜ d g y := by
  let t : E := TensorProduct.map (diffL f hf) .id + TensorProduct.map (twistL f) (diffL g hg)
  have h (x y) : t (x ⊗ₜ y) = d f x ⊗ₜ y + twist f x ⊗ₜ d g y := by
    unfold t; rw [LinearMap.add_apply,TensorProduct.map_tmul,TensorProduct.map_tmul]
    rfl
  refine ⟨t,E_ext (fun x y => ?_),h⟩
  simp [Module.End.mul_apply,h,d_d,twist_d,TensorProduct.neg_tmul]

lemma coeff_action (i : A →+* Z) (j : B →+* Z)
    (e : A ⊗[K] B ≃+* Z) (he : ∀ a b, e (a ⊗ₜ b) = i a * j b) :
    ∃ F : Z →+* E, (∀ a x y, F (i a) (x ⊗ₜ y) = (a • x) ⊗ₜ y) ∧
      ∀ b x y, F (j b) (x ⊗ₜ y) = x ⊗ₜ (b • y) := by
  let m := Algebra.TensorProduct.map (IsScalarTower.toAlgHom K A (Forms f))
    (IsScalarTower.toAlgHom K B (Forms g))
  let F := ((Algebra.lmul K (T)).comp m).toRingHom.comp e.symm.toRingHom
  have act (a b x y) : F (i a * j b) (x ⊗ₜ y) = (a • x) ⊗ₜ (b • y) := by
    rw [← he]; change m (e.symm _) * _ = _
    rw [e.symm_apply_apply]
    unfold m; rw [Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.tmul_mul_tmul]; rfl
  exact ⟨F, fun a x y => by simpa using act a 1 x y, fun b x y => by simpa using act 1 b x y⟩

lemma operators
    (hf : ∀ r, D f (algebraMap K A r) = 0)
    (hg : ∀ r, D g (algebraMap K B r) = 0)
    (i : A →+* Z) (j : B →+* Z)
    (e : A ⊗[K] B ≃+* Z) (he : ∀ a b, e (a ⊗ₜ b) = i a * j b) :
    ∃ (F : Z →+* E) (t : E), t*t=0 ∧
      (∀ a x y, F (i a) (x ⊗ₜ y) = (a • x) ⊗ₜ y) ∧
      (∀ b x y, F (j b) (x ⊗ₜ y) = x ⊗ₜ (b • y)) ∧
      (∀ a x y, delta F t (i a) (x ⊗ₜ y) = (D f a * x) ⊗ₜ y) ∧
      (∀ b x y, delta F t (j b) (x ⊗ₜ y) = twist f x ⊗ₜ (D g b * y)) := by
  obtain ⟨t,sq,ht⟩ := differential hf hg
  obtain ⟨F,fi,fj⟩ := coeff_action (f:=f) (g:=g) i j e he
  refine ⟨F,t,sq,fi,fj,?_,?_⟩
  · intro a x y
    change t (F (i a) _) - F (i a) (t _) = _
    rw [fi,ht,ht,d_smul,twist_smul,TensorProduct.add_tmul,map_add,fi,fi]
    abel
  · intro b x y
    change t (F (j b) _) - F (j b) (t _) = _
    rw [fj,ht,ht,d_smul,TensorProduct.tmul_add,map_add,fj,fj]
    abel

public lemma decode
    (hf : ∀ r, D f (algebraMap K A r) = 0)
    (hg : ∀ r, D g (algebraMap K B r) = 0)
    (i : A →+* Z) (j : B →+* Z) (h : S →+* Z)
    (e : A ⊗[K] B ≃+* Z) (he : ∀ a b, e (a ⊗ₜ b) = i a * j b)
    (sq : ∀ s, h s = j (g s))
    (hi : Allows f h i) (hj : Allows g h j) :
    ∃ L : Forms h →+ (Forms f ⊗[K] Forms g),
      ∀ x y, L (map i hi x * map j hj y) = x ⊗ₜ y := by
  obtain ⟨F,t,sq0,fi,fj,di,dj⟩ := operators hf hg i j e he
  have co (s) : delta F t (h s) = 0 := by
    apply E_ext; intros; rw [sq,dj,D_const,zero_mul,TensorProduct.tmul_zero]; rfl
  let gen (z) := z ∈ Set.range i ∪ Set.range j
  have comm : ∀ z, gen z → ∀ w, gen w → Commute (delta F t z) (F w) := by
    rintro _ (⟨a,rfl⟩|⟨a,rfl⟩) _ (⟨b,rfl⟩|⟨b,rfl⟩) <;>
      apply E_ext <;> intros <;> simp [di,dj,fi,fj,twist_smul]
  have alt : ∀ z, gen z → delta F t z * delta F t z = 0 := by
    rintro _ (⟨a,rfl⟩|⟨a,rfl⟩) <;> apply E_ext <;> intros <;>
      simp [di,dj,← mul_assoc,D_sq]
  obtain ⟨G,c,cm,d⟩ := lift_operator F t h gen (coproduct_ind i j e he) sq0 co comm alt
  let v : T := 1 ⊗ₜ 1
  have right (y) : G (map j hj y) v = 1 ⊗ₜ y := by
    induction y using induction with
    | add _ _ h k => rw [map_add,map_add,LinearMap.add_apply,h,k,TensorProduct.tmul_add]
    | sym b l =>
      induction l with
      | nil => unfold v; rw [sym_nil,map_C,c,fj,← C_mul,mul_one]
      | cons _ _ ih =>
        rw [← D_sym,map_mul,map_D,d,Module.End.mul_apply,ih,dj,twist_one]
  refine ⟨.mk' (fun z => G z v) (by intros; rw [map_add,LinearMap.add_apply]), fun x y => ?_⟩
  change G _ v = _
  induction x using induction with
  | add _ _ h k => rw [map_add,add_mul,map_add,LinearMap.add_apply,h,k,TensorProduct.add_tmul]
  | sym a l =>
    induction l with
    | nil => rw [sym_nil,map_C,cm,Module.End.mul_apply,right,fi,← C_mul,mul_one]
    | cons _ _ ih =>
      rw [← D_sym,map_mul (map i hi),map_D,mul_assoc,d,Module.End.mul_apply,ih,di]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms
