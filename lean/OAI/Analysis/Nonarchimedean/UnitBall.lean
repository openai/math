module

public import OAI.Analysis.Nonarchimedean.IsometricRingEquiv
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# The closed unit ball as a normed subring

For an ultrametric seminormed commutative ring `A` with `‖1‖ ≤ 1`,
`UnitBall A` consists of the elements of norm at most one.
Contractive homomorphisms preserve the unit ball. Over a normed field,
its units are precisely the elements of norm one.
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis.Nonarchimedean

variable (A : Type*) [SeminormedCommRing A] [IsUltrametricDist A] [NormOneLeOne A]

/-- Closed unit ball. -/
structure UnitBall (A : Type*) [SeminormedCommRing A] [IsUltrametricDist A] [NormOneLeOne A] where
  /-- Underlying element. -/
  val : A
  norm_le : ‖val‖ ≤ 1

variable {A}
variable {B C : Type*}
  [SeminormedCommRing B] [IsUltrametricDist B] [NormOneLeOne B]
  [SeminormedCommRing C] [IsUltrametricDist C] [NormOneLeOne C]
variable {S : Type*} [Semiring S]

namespace UnitBall

open IsUltrametricDist

attribute [coe] val

instance : CoeOut (UnitBall A) A := ⟨val⟩

@[ext] theorem ext {x y : UnitBall A} (h : (x : A) = (y : A)) : x = y := by
  cases x
  cases y
  cases h
  rfl

theorem coe_injective : Function.Injective ((↑) : UnitBall A → A) := fun _ _ => ext

@[simp, norm_cast] theorem coe_inj {x y : UnitBall A} : (x : A) = (y : A) ↔ x = y :=
  coe_injective.eq_iff

@[simp] theorem coe_mk (x : A) (h) : (UnitBall.mk x h : A) = x := rfl

@[simp] theorem mk_coe (x : UnitBall A) : UnitBall.mk (x : A) x.norm_le = x := rfl

instance : CanLift A (UnitBall A) (↑) (‖·‖ ≤ 1) where
  prf x h := ⟨⟨x, h⟩, rfl⟩

variable (A)

/-- Closed unit ball as a subring. -/
def subring : Subring A where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by change ‖(0 : A)‖ ≤ 1; simp
  one_mem' := norm_one_le
  add_mem' hx hy := (norm_add_le_max _ _).trans <| max_le hx hy
  neg_mem' {x} hx := (norm_neg x).le.trans hx
  mul_mem' hx hy := (norm_mul_le _ _).trans <| (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy

variable {A}

theorem mem_subring {x : A} : x ∈ subring A ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem mem (x : UnitBall A) : (x : A) ∈ subring A := x.norm_le

instance : CommRing (UnitBall A) := fast_instance% by
  letI : Zero (UnitBall A) := ⟨⟨_, mem_subring.mp ((subring A).zero_mem)⟩⟩
  letI : One (UnitBall A) := ⟨⟨_, mem_subring.mp ((subring A).one_mem)⟩⟩
  letI : Neg (UnitBall A) := ⟨fun x => ⟨_, mem_subring.mp ((subring A).neg_mem x.mem)⟩⟩
  letI : Add (UnitBall A) := ⟨fun x y => ⟨_, mem_subring.mp ((subring A).add_mem x.mem y.mem)⟩⟩
  letI : Sub (UnitBall A) := ⟨fun x y => ⟨_, mem_subring.mp ((subring A).sub_mem x.mem y.mem)⟩⟩
  letI : Mul (UnitBall A) := ⟨fun x y => ⟨_, mem_subring.mp ((subring A).mul_mem x.mem y.mem)⟩⟩
  letI : Pow (UnitBall A) ℕ := ⟨fun x n => ⟨_, mem_subring.mp ((subring A).pow_mem x.mem n)⟩⟩
  letI : SMul ℕ (UnitBall A) := ⟨fun n x => ⟨_, mem_subring.mp (nsmul_mem x.mem n)⟩⟩
  letI : SMul ℤ (UnitBall A) := ⟨fun n x => ⟨_, mem_subring.mp (zsmul_mem x.mem n)⟩⟩
  letI : NatCast (UnitBall A) := ⟨fun n => ⟨_, mem_subring.mp (natCast_mem (subring A) n)⟩⟩
  letI : IntCast (UnitBall A) := ⟨fun n => ⟨_, mem_subring.mp (intCast_mem (subring A) n)⟩⟩
  apply coe_injective.commRing val <;> intros <;> rfl

/-- Inclusion of the ball. -/
def coe : UnitBall A →+* A where
  toFun := val
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem coe_apply (x : UnitBall A) : coe x = (x : A) := rfl

@[simp, norm_cast] theorem coe_zero :
    ((0 : UnitBall A) : A) = 0 := rfl

@[simp, norm_cast] theorem coe_one :
    ((1 : UnitBall A) : A) = 1 := rfl

@[simp, norm_cast] theorem coe_natCast (n : ℕ) :
    ((n : UnitBall A) : A) = n := rfl

@[simp, norm_cast] theorem coe_intCast (n : ℤ) :
    ((n : UnitBall A) : A) = n := rfl

@[simp, norm_cast] theorem coe_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n) : UnitBall A) : A) = ofNat(n) := rfl

@[simp, norm_cast] theorem coe_neg (x : UnitBall A) :
    ↑(-x) = -(x : A) := rfl

@[simp, norm_cast] theorem coe_add (x y : UnitBall A) :
    ↑(x + y) = (x : A) + (y : A) := rfl

@[simp, norm_cast] theorem coe_sub (x y : UnitBall A) :
    ↑(x - y) = (x : A) - (y : A) := rfl

@[simp, norm_cast] theorem coe_mul (x y : UnitBall A) :
    ↑(x * y) = (x : A) * (y : A) := rfl

@[simp, norm_cast] theorem coe_pow (x : UnitBall A) (n : ℕ) :
    ↑(x ^ n) = (x : A) ^ n := rfl

@[simp, norm_cast] theorem coe_nsmul (n : ℕ) (x : UnitBall A) :
    ↑(n • x) = n • (x : A) := rfl

@[simp, norm_cast] theorem coe_zsmul (n : ℤ) (x : UnitBall A) :
    ↑(n • x) = n • (x : A) := rfl

@[simp, norm_cast] theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → UnitBall A) :
    ((∑ i ∈ s, f i) : UnitBall A).val = ∑ i ∈ s, (f i : A) := map_sum coe _ _

@[simp, norm_cast] theorem coe_prod {ι : Type*} (s : Finset ι) (f : ι → UnitBall A) :
    ((∏ i ∈ s, f i) : UnitBall A).val = ∏ i ∈ s, (f i : A) := map_prod coe _ _

/-- Lift through the inclusion. -/
def lift (f : S →+* A) (h : ∀ x, ‖f x‖ ≤ 1) : S →+* UnitBall A where
  toFun x := ⟨f x, h x⟩
  map_one' := ext (map_one f)
  map_zero' := ext (map_zero f)
  map_mul' x y := ext (map_mul f x y)
  map_add' x y := ext (map_add f x y)

@[simp] theorem coe_lift (f : S →+* A) (h) (x) : (lift f h x : A) = f x := rfl

@[simp] theorem coe_comp_lift (f : S →+* A) (h) : coe.comp (lift f h) = f := rfl

theorem hom_ext {f g : S →+* UnitBall A} (h : coe.comp f = coe.comp g) : f = g :=
  RingHom.ext fun x => ext (DFunLike.congr_fun h x)

/-- Functoriality of closed balls. -/
def map (f : A →+*₁ B) : UnitBall A →+* UnitBall B :=
  lift (f.toRingHom.comp coe) fun x => (f.norm_le _).trans x.norm_le

@[simp] theorem coe_map (f : A →+*₁ B) (x : UnitBall A) :
    (map f x : B) = f x := rfl

theorem map_mk (f : A →+*₁ B) (x : A) (hx) :
    map f ⟨x, hx⟩ = ⟨f x, (f.norm_le _).trans hx⟩ := rfl

theorem coe_comp_map (f : A →+*₁ B) :
    coe.comp (map f) = f.toRingHom.comp coe := rfl

@[simp] theorem map_id :
    map (ContractiveHom.id A) = RingHom.id _ := rfl

theorem map_comp (f : B →+*₁ C) (g : A →+*₁ B) :
    map (f.comp g) = (map f).comp (map g) := rfl

theorem map_injective {f : A →+*₁ B} (hf : Function.Injective f) :
    Function.Injective (map f) := fun _ _ h => ext <| hf <| congrArg val h

/-- Functoriality of closed balls for equivalences. -/
def mapEquiv (e : A ≃+*₁ B) : UnitBall A ≃+* UnitBall B where
  __ := map e.hom
  invFun := map e.symm.hom
  left_inv x := ext (e.symm_apply_apply x)
  right_inv x := ext (e.apply_symm_apply x)

@[simp] theorem mapEquiv_apply (e : A ≃+*₁ B) (x : UnitBall A) :
    mapEquiv e x = map e.hom x := rfl

@[simp] theorem mapEquiv_symm (e : A ≃+*₁ B) :
    (mapEquiv e).symm = mapEquiv e.symm := rfl

theorem range_coe : Set.range ((↑) : UnitBall A → A) = {x | ‖x‖ ≤ 1} :=
  Set.ext fun x => ⟨by rintro ⟨x, rfl⟩; exact x.norm_le, fun h => ⟨⟨x, h⟩, rfl⟩⟩

instance : SeminormedCommRing (UnitBall A) :=
  SeminormedCommRing.induced (UnitBall A) A coe

instance {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R] :
    NormedCommRing (UnitBall R) :=
  NormedCommRing.induced (UnitBall R) R coe coe_injective

@[simp] theorem norm_eq (x : UnitBall A) : ‖x‖ = ‖(x : A)‖ := rfl

theorem norm_le_one (x : UnitBall A) : ‖x‖ ≤ 1 := x.norm_le

theorem isometry_coe : Isometry ((↑) : UnitBall A → A) := fun _ _ => rfl

theorem dist_eq (x y : UnitBall A) : dist x y = dist (x : A) (y : A) := rfl

@[fun_prop] theorem continuous_coe : Continuous ((↑) : UnitBall A → A) :=
  isometry_coe.continuous

theorem norm_map_le (f : A →+*₁ B) (x : UnitBall A) : ‖map f x‖ ≤ ‖x‖ :=
  f.norm_le x

instance : NormOneLeOne (UnitBall A) := ⟨norm_le_one _⟩

instance [NormOneClass A] : NormOneClass (UnitBall A) := ⟨norm_one (α := A)⟩

instance [Nontrivial A] : Nontrivial (UnitBall A) :=
  ⟨0, 1, fun h => zero_ne_one' A (congrArg val h)⟩

instance : IsUltrametricDist (UnitBall A) where
  dist_triangle_max x y z := IsUltrametricDist.dist_triangle_max (x : A) y z

instance [CompleteSpace A] : CompleteSpace (UnitBall A) :=
  isometry_coe.isUniformInducing.completeSpace <| by
    rw [range_coe]
    exact (isClosed_le continuous_norm continuous_const).isComplete

end UnitBall

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem UnitBall.isUnit_iff {x : UnitBall K} : IsUnit x ↔ ‖x‖ = 1 := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y, h⟩
    apply x.norm_le_one.antisymm
    calc
      1 = ‖x * y‖ := by rw [h, norm_one]
      _ ≤ ‖x‖ * ‖y‖ := norm_mul_le x y
      _ ≤ ‖x‖ := mul_le_of_le_one_right (norm_nonneg _) y.norm_le_one
  · intro h
    have hx : ‖(x : K)‖ = 1 := h
    exact ⟨⟨(x : K)⁻¹, by simp [hx]⟩,
      UnitBall.ext (mul_inv_cancel₀ (norm_ne_zero_iff.mp (hx ▸ one_ne_zero)))⟩

variable {R : Type*} [SeminormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  {p : ℕ} [CharP R p]

scoped instance (priority := 500) unitBallCharP : CharP (UnitBall R) p :=
  UnitBall.coe.charP UnitBall.coe_injective p

end OAI.Analysis.Nonarchimedean
