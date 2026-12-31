module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.LiftBasic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Changing scalars

Compatibility of the elementary algebra with scalar extensions, and the conditions
we impose for use with complex arguments.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

variable {d : ℕ} {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable (φ : R →+* S)

namespace Pairs

/-- Change scalars pointwise. -/
def castVec (z : Pairs d R) : Pairs d S := φ ∘ z

@[simp] theorem castVec_apply (z : Pairs d R) (a : Axis d) : castVec φ z a = φ (z a) := rfl

theorem castVec_injective (h : Function.Injective φ) : Function.Injective (castVec (d := d) φ) :=
  fun _ _ e => funext fun _ => h (congrFun e _)

@[simp] theorem castVec_zero : castVec φ (0 : Pairs d R) = 0 :=
  funext fun _ => map_zero φ

@[simp] theorem castVec_add (z w : Pairs d R) :
    castVec φ (z + w) = castVec φ z + castVec φ w := funext fun _ => map_add ..

theorem castVec_smul (t : R) (z : Pairs d R) :
    castVec φ (t • z) = φ t • castVec φ z := funext fun a => map_mul φ t (z a)

@[simp] theorem castVec_vec (a : Axis d) : castVec φ a.vec = a.vec := by
  funext b
  rw [castVec_apply, Axis.vec_apply, Axis.vec_apply]
  split
  · cases a <;> simp [Axis.sign]
  · exact map_zero _

@[simp] theorem pq_castVec (z w : Pairs d R) :
    pq (castVec φ z) (castVec φ w) = φ (pq z w) := by
  rw [pq_apply, pq_apply, map_sum]
  simp only [castVec_apply, map_mul]

@[simp] theorem bracket_castVec (z w : Pairs d R) :
    bracket (castVec φ z) (castVec φ w) = φ (bracket z w) := by
  rw [bracket_apply, bracket_apply, pq_castVec, pq_castVec, map_sub]

theorem castVec_ext {M : Type*} [AddCommMonoid M] [Module S M]
    (f g : Pairs d S →ₗ[S] M) (h : ∀ z, f (castVec φ z) = g (castVec φ z)) : f = g := by
  refine LinearMap.pi_ext fun a s => ?_
  have e : Pi.single a s = s • castVec φ (Pi.single a 1) := by
    funext b
    rw [Pi.single_apply, Pi.smul_apply, castVec_apply, Pi.single_apply]
    split <;> simp
  rw [e, map_smul, map_smul, h]

end Pairs

open Pairs

namespace Shape

variable (s : Shape d) (t : R) (z : Pairs d R)

@[simp] theorem X_castVec : s.X (castVec φ z) = castVec φ (s.X z) := by
  cases s with
  | mix a b =>
    rw [X, X]
    split <;> simp only [castVec_zero, castVec_add, castVec_smul, castVec_vec, castVec_apply]
  | _ => simp [X, castVec_smul]

@[simp] theorem step_castVec : s.step (φ t) (castVec φ z) = castVec φ (s.step t z) := by
  rw [step, step, X_castVec, castVec_add, castVec_smul]

variable [Algebra ℚ R] [Algebra ℚ S]

@[simp] theorem H_castVec : s.H (castVec φ z) = φ (s.H z) := by
  cases s with
  | mix =>
    rw [H, H]
    split <;> simp
  | _ => simp [H, map_rat_smul]

@[simp] theorem contact_castVec : s.contact (castVec φ z) = φ (s.contact z) := by
  cases s <;> simp [contact, map_rat_smul]

end Shape

namespace Sp

/- Scalar extension of A. For its a-th output coordinate, take the symplectic pairing
with the (cast) A⁻¹-image of a.vec. -/
def mapLin (A : Sp d R) : Pairs d S →ₗ[S] Pairs d S :=
  LinearMap.pi fun a => bracket (castVec φ (A⁻¹ a.vec))

theorem mapLin_castVec (A : Sp d R) (z : Pairs d R) :
    mapLin φ A (castVec φ z) = castVec φ (A z) := by
  funext a
  change bracket (castVec φ (A⁻¹ a.vec)) (castVec φ z) = φ (A z a)
  rw [bracket_castVec, ← A.bracket_apply, A.apply_inv_apply, bracket_vec_left]

theorem mapLin_cancel (A B : Sp d R) (h : A * B = 1) :
    (mapLin φ A).comp (mapLin φ B) = LinearMap.id := by
  refine castVec_ext φ _ _ fun z => ?_
  rw [LinearMap.comp_apply, mapLin_castVec, mapLin_castVec, ← mul_apply, h]
  rfl

theorem bracket_mapLin (A : Sp d R) (z w : Pairs d S) :
    bracket (mapLin φ A z) (mapLin φ A w) = bracket z w := by
  have h : bracket.compl₁₂ (mapLin φ A) (mapLin φ A) = bracket := by
    refine castVec_ext φ _ _ fun x => castVec_ext φ _ _ fun y => ?_
    rw [LinearMap.compl₁₂_apply, mapLin_castVec, mapLin_castVec, bracket_castVec, bracket_castVec,
      bracket_apply]
  exact LinearMap.congr_fun (LinearMap.congr_fun h z) w

theorem ext_castVec {A B : Sp d S} (h : ∀ z, A (castVec φ z) = B (castVec φ z)) : A = B :=
  ext (LinearMap.congr_fun (castVec_ext φ A.linear.toLinearMap B.linear.toLinearMap h))

/-- Scalar extension. -/
def map : Sp d R →* Sp d S where
  toFun A :=
    { linear := LinearEquiv.ofLinearMap (mapLin φ A) (mapLin φ A⁻¹)
        (mapLin_cancel φ _ _ (mul_inv_cancel A)) (mapLin_cancel φ _ _ (inv_mul_cancel A))
      bracket_linear := bracket_mapLin φ A }
  map_one' := ext_castVec φ fun z => mapLin_castVec φ 1 z
  map_mul' A B := ext_castVec φ fun z => by
    change mapLin φ (A * B) (castVec φ z) = mapLin φ A (mapLin φ B (castVec φ z))
    rw [mapLin_castVec, mapLin_castVec, mapLin_castVec]
    rfl

@[simp] theorem map_castVec (A : Sp d R) (z : Pairs d R) :
    map φ A (castVec φ z) = castVec φ (A z) := mapLin_castVec ..

theorem map_injective (h : Function.Injective φ) :
    Function.Injective (map (d := d) φ) := by
  intro A B e
  refine ext fun z => castVec_injective φ h ?_
  rw [← map_castVec, ← map_castVec, e]

theorem map_comp (ψ : S →+* T) (A : Sp d R) : map (ψ.comp φ) A = map ψ (map φ A) := by
  refine ext_castVec (ψ.comp φ) fun z => ?_
  rw [map_castVec]
  change _ = map ψ (map φ A) (castVec ψ (castVec φ z))
  rw [map_castVec, map_castVec]
  rfl

@[simp] theorem map_sp (r : Root d) (t : R) :
    map φ (r.sp t) = r.sp (φ t) :=
  ext_castVec φ fun z => (map_castVec ..).trans (Shape.step_castVec φ r.shape t z).symm

@[simp] theorem map_scale (r : Fin d → Rˣ) :
    map φ (scale r) = scale (fun i => Units.map φ.toMonoidHom (r i)) := by
  refine ext_castVec φ fun z => ?_
  rw [map_castVec]
  funext a
  rw [castVec_apply, scale_apply, map_mul, scale_apply, castVec_apply]
  cases a <;> rw [Axis.factor, Axis.factor]
  · rfl
  · rw [← map_inv]
    rfl

@[simp] theorem map_turn (i : Fin d) : map φ (turn i) = turn i := by
  simp only [turn, rotate, inv_one, Units.val_one, map_mul, map_sp, map_one]

@[simp] theorem map_squeeze (i : Fin d) (u : Rˣ) :
    map φ (squeeze i u) = squeeze i (Units.map φ.toMonoidHom u) := by
  rw [squeeze, squeeze, map_scale]
  refine congrArg scale (funext fun _ => ?_)
  split
  · rfl
  · exact map_one _

end Sp

namespace Lift

/-- Compatibility with scalar extension on inputs in the smaller ring. -/
structure Rel (A : Lift d R) (B : Lift d S) : Prop where
  f (z) : B.f (castVec φ z) = castVec φ (A.f z)
  k (z) : B.k (castVec φ z) = φ (A.k z)

namespace Rel

theorem one : Rel φ (1 : Lift d R) 1 :=
  ⟨fun _ => rfl, fun _ => (map_zero φ).symm⟩

variable {φ}
variable {A A' : Lift d R} {B B' : Lift d S}

theorem unique (h : Rel φ A B) (h' : Rel φ A' B) (i : Function.Injective φ) : A = A' := by
  refine Lift.ext (fun z => castVec_injective φ i ?_) (fun z => i ?_)
  · rw [← h.f, h'.f]
  · rw [← h.k, h'.k]

theorem mul (h : Rel φ A B) (h' : Rel φ A' B') : Rel φ (A * A') (B * B') where
  f z := by rw [f_mul, f_mul, Equiv.Perm.mul_apply, h'.f, h.f]; rfl
  k z := by rw [k_mul, k_mul, map_add, h'.f, h'.k, h.k]

theorem inv (h : Rel φ A B) : Rel φ A⁻¹ B⁻¹ := by
  have e (z) : B.f⁻¹ (castVec φ z) = castVec φ (A.f⁻¹ z) := by
    apply B.f.injective
    rw [h.f]
    simp
  exact ⟨e, fun z => by rw [k_inv, k_inv, e, h.k, map_neg]⟩

theorem rescale (h : Rel φ A B) (u : Rˣ) :
    Rel φ (rescale u A) (rescale (Units.map φ.toMonoidHom u) B) := by
  have e (v : Rˣ) (z : Pairs d R) :
      castVec φ (v • z) = Units.map φ.toMonoidHom v • castVec φ z :=
    funext fun a => map_mul φ (v : R) _
  constructor
  · intro z
    rw [f_rescale, f_rescale, e, ← h.f, e, map_inv]
  · intro z
    rw [k_rescale, k_rescale, map_mul, map_pow, ← h.k, e, map_inv]
    rfl

theorem central (φ : R →+* S) (c : R) : Rel (d := d) φ (central c) (central (φ c)) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem linear (φ : R →+* S) (A : Sp d R) :
    Rel φ (Lift.linear A) (Lift.linear (Sp.map φ A)) :=
  ⟨Sp.map_castVec φ A, fun _ => (map_zero φ).symm⟩

end Rel

variable [Algebra ℚ R] [Algebra ℚ S]

theorem Rel.translate (v : Pairs d R) :
    Rel φ (translate v) (translate (castVec φ v)) :=
  ⟨fun _ => (castVec_add ..).symm, fun z => by
    rw [k_translate, k_translate, map_rat_smul, bracket_castVec]⟩

theorem Rel.center (v : Pairs d R) :
    Rel φ (center v) (center (castVec φ v)) := by
  rw [Lift.center, Lift.center, pq_castVec, ← map_rat_smul φ]
  exact (Rel.central φ _).mul (Rel.translate φ _)

theorem Rel.shape (s : Shape d) (t : R) : Rel φ (s.lift t) (s.lift (φ t)) :=
  ⟨Shape.step_castVec φ s t, fun z => by
    rw [Shape.k_lift, Shape.k_lift, Shape.contact_castVec, map_mul]⟩

theorem Rel.cot {φ : R →+* S} {A : Lift d R} {B : Lift d S}
    (h : Rel φ A B) (z : Pairs d R) :
    B.cot (castVec φ z) = φ (A.cot z) := by
  rw [Lift.cot, Lift.cot, h.k, h.f, pq_castVec, pq_castVec, map_add, map_rat_smul, map_sub]

end Lift

namespace Lift

/-- The lifted map and inverse are real on real inputs. -/
def Real (A : Lift d ℂ) : Prop := ∃ B : Lift d ℝ, Rel Complex.ofRealHom B A

open Classical in
/-- Restriction to the reals. -/
def realPart (A : Lift d ℂ) : Lift d ℝ := if h : A.Real then h.choose else 1

variable {A B : Lift d ℂ}

theorem Real.rel (h : A.Real) : Rel Complex.ofRealHom A.realPart A := by
  rw [realPart, dite_eq_left h]
  exact h.choose_spec

theorem realPart_eq {B : Lift d ℝ} (h : Rel Complex.ofRealHom B A) : A.realPart = B :=
  (Real.rel ⟨_, h⟩).unique h Complex.ofReal_injective

theorem Real.one : Real (1 : Lift d ℂ) := ⟨_, Rel.one _⟩

@[simp] theorem realPart_one : realPart (1 : Lift d ℂ) = 1 := realPart_eq (Rel.one _)

theorem Real.mul (ha : A.Real) (hb : B.Real) : (A * B).Real :=
  ⟨_, ha.rel.mul hb.rel⟩

theorem realPart_mul (ha : A.Real) (hb : B.Real) :
    (A * B).realPart = A.realPart * B.realPart := realPart_eq (ha.rel.mul hb.rel)

theorem Real.inv (ha : A.Real) : (A⁻¹).Real :=
  ⟨_, ha.rel.inv⟩

theorem realPart_inv (ha : A.Real) : (A⁻¹).realPart = A.realPart⁻¹ :=
  realPart_eq ha.rel.inv

/-- Differentiable exact lift, in the symmetric primitive
β z v = bracket v z / 2. -/
structure Exact {𝕜 : Type*} [NontriviallyNormedField 𝕜] (A : Lift d 𝕜) : Prop where
  f : Differentiable 𝕜 A.f
  k : Differentiable 𝕜 A.k
  dk : ∀ z v, fderiv 𝕜 A.k z v =
    bracket v z / 2 - bracket (fderiv 𝕜 A.f z v) (A.f z) / 2

/-- A real, biholomorphic exact lift. -/
structure Good (A : Lift d ℂ) : Prop extends A.Exact where
  real : A.Real
  invExact : (A⁻¹).Exact

theorem Good.inv (h : A.Good) : (A⁻¹).Good :=
  ⟨h.invExact, h.real.inv, by rw [inv_inv]; exact h.toExact⟩

end Lift
end OAI.MathematicalPhysics.NewtonianGravity.Three
