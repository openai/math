module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.Integrality
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Crossed cocycles with rectangular matrix values
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CocycleAction

open OAI.NumberTheory.Transcendence Set Filter _root_.Topology
open PeriodBounds MarkedSystems Matrix

variable {G H : Type*} [Group G] [Group H] (p : G →* H)

def twist (g : G) : p.ker →* p.ker :=
  MonoidHom.mk' (fun k => ⟨g⁻¹ * k.val * g, by
    change p _ = 1
    rw [map_mul,map_mul,map_inv,show p k.val = 1 from k.property,mul_one,inv_mul_cancel]⟩)
    (fun k l => Subtype.ext (by simp [mul_assoc]))

lemma twist_twice (g h : G) (k) :
    twist p h (twist p g k) = twist p (g*h) k :=
  Subtype.ext (show _ * (_* _*_) * _ = _ * _ * _ from by simp [mul_assoc])

lemma self_twist (k l : p.ker) :
    k * l = l * twist p l k :=
  Subtype.ext (show _ * _ = _ * (_ * _ * _) from by simp [mul_assoc])

lemma continuous_twist [TopologicalSpace G] [IsTopologicalGroup G] :
    Continuous (fun u : G × p.ker => twist p u.1 u.2) :=
  continuous_induced_rng.mpr ((continuous_fst.inv.mul
    (continuous_subtype_val.comp continuous_snd)).mul continuous_fst)

def gen {A : Type} (e : G ≃* FreeGroup A) (a : A) : G :=
  e.symm (.of a)
lemma gen_ind {A : Type} (e : G ≃* FreeGroup A) {P : G → Prop} (g : G)
    (one : P 1) (base : ∀ a, P (gen e a)) (inv : ∀ g, P g → P g⁻¹)
    (mul : ∀ g h, P g → P h → P (g*h)) : P g := by
  obtain ⟨w,rfl⟩ := e.symm.surjective g
  induction w using FreeGroup.induction_on with
  | one => rwa [map_one]
  | of a => exact base a
  | inv_of a h => rw [map_inv]; exact inv _ h
  | mul _ _ h i => rw [map_mul]; exact mul _ _ h i

variable {n R : Type} [DecidableEq n] [Fintype n] [Ring R]
  (ρ : G →* Matrix n n R)

lemma rho_twist (g : G) (k : p.ker) :
    ρ g * ρ (twist p g k) = ρ k * ρ g := by
  rw [← map_mul,← map_mul]
  exact congrArg ρ (show _ * (_ * _ * _) = _ from by simp [mul_assoc])

structure CrossedCocycle (m : Type) where
  z : p.ker → Matrix n m R
  rule (k l) : z (k*l) = z k + ρ k * z l

namespace CrossedCocycle

def delta : CrossedCocycle p ρ n where
  z k := ρ k - 1
  rule k l := by rw [Subgroup.coe_mul,map_mul,mul_sub,mul_one]; abel

variable {m : Type}

private def affine (k : p.ker) (U : Matrix n m R) : Equiv.Perm (Matrix n m R) where
  toFun X := U + ρ k * X
  invFun X := ρ (k.val⁻¹) * (X - U)
  left_inv X := by
    dsimp only
    rw [add_sub_cancel_left, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel,map_one, Matrix.one_mul]
  right_inv X := by
    dsimp only
    rw [← Matrix.mul_assoc, ← map_mul, mul_inv_cancel,map_one, Matrix.one_mul, add_sub_cancel]

lemma free {A : Type} (e : p.ker ≃* FreeGroup A) (U : A → Matrix n m R) :
    ∃ Z : CrossedCocycle p ρ m, ∀ a, Z.z (gen e a) = U a := by
  let φ := (FreeGroup.lift (fun a => affine p ρ (gen e a) (U a))).comp e.toMonoidHom
  have init (a) (X) : φ (gen e a) X = U a + ρ (gen e a).val * X := by
    simp [φ,gen,affine]
  have diff (k : p.ker) (X Y) : φ k X - φ k Y = ρ k * (X - Y) := by
    induction k using gen_ind e generalizing X Y with
    | one => simp
    | base a => rw [init,init, Matrix.mul_sub,add_sub_add_left_eq_sub]
    | mul k l hk hl =>
      rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk, hl,
        Subgroup.coe_mul, map_mul, Matrix.mul_assoc]
    | inv k hk =>
      rw [map_inv, Subgroup.coe_inv]
      have aux (X) : φ k ((φ k)⁻¹ X) = X := by simp
      conv => rhs; arg 2; rw [← aux X, ← aux Y]
      rw [hk,← Matrix.mul_assoc, ← map_mul, inv_mul_cancel,map_one, Matrix.one_mul]
  refine ⟨⟨fun k => φ k 0, fun k l => ?_⟩, fun a => ?_⟩
  · rw [map_mul, Equiv.Perm.mul_apply, add_comm, ← sub_eq_iff_eq_add,diff,sub_zero]
  · simpa using init a 0

variable {p ρ} (Z : CrossedCocycle p ρ m)

lemma one : Z.z 1 = 0 := by simpa using Z.rule 1 1

lemma inv (k) : Z.z k⁻¹ = -(ρ (k.val⁻¹) * Z.z k) := by
  have h := Z.rule k⁻¹ k
  rw [inv_mul_cancel,Z.one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

def post {l} [Fintype m] (M : Matrix m l R) : CrossedCocycle p ρ l where
  z k := Z.z k * M
  rule k l := by rw [Z.rule, Matrix.add_mul, Matrix.mul_assoc]

def pre (g : G) : CrossedCocycle p ρ m where
  z k := ρ g * Z.z (twist p g k)
  rule k l := by
    rw [map_mul,Z.rule, Matrix.mul_add, ← Matrix.mul_assoc,rho_twist, Matrix.mul_assoc]

lemma eq_words (Y : CrossedCocycle p ρ m) {B : Type*} [Group B] {A : Type} (e : B ≃* FreeGroup A)
    (i : B →* p.ker) (h : ∀ a, Z.z (i (gen e a)) = Y.z (i (gen e a))) (b) :
    Z.z (i b) = Y.z (i b) := by
  induction b using gen_ind e with
  | one => rw [map_one,Z.one,Y.one]
  | base a => exact h a
  | inv k hk => rw [map_inv,Z.inv,Y.inv,hk]
  | mul k l hk hl => rw [map_mul,Z.rule,Y.rule,hk,hl]

lemma whole {S : Type} [CommRing S] [Algebra S R]
    (hρ : ∀ g, IntegralMatrix S (ρ g)) {A : Type} (e : p.ker ≃* FreeGroup A)
    (h : ∀ a, IntegralMatrix S (Z.z (gen e a))) (k) : IntegralMatrix S (Z.z k) := by
  induction k using gen_ind e with
  | one => rw [Z.one]; exact IntegralMatrix.zero
  | base a => exact h a
  | inv _ hk => rw [Z.inv]; exact ((hρ _).mul hk).neg
  | mul _ _ hk hl => rw [Z.rule]; exact hk.add ((hρ _).mul hl)
