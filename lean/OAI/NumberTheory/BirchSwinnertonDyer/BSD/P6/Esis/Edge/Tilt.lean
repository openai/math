module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Signed

/-!
# Signed averaging
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

variable {G : Type*} [Group G] [Fintype G]

/-- Sign divided by group order. -/
def tiltCoeff (χ : G →* ℤˣ) (g : G) : ℚ :=
  ((χ g : ℤ) : ℚ) / (Fintype.card G : ℚ)

/-- Signed average over a finite group. -/
def tilt (χ : G →* ℤˣ) {A : Type*} [AddCommGroup A] [Module ℚ A] (x : G → A) : A :=
  ∑ g, tiltCoeff χ g • x g

variable (χ : G →* ℤˣ)

lemma tiltCoeff_inv (g : G) : tiltCoeff χ g⁻¹ = tiltCoeff χ g := by
  simp [tiltCoeff]

lemma tiltCoeff_mul (g h : G) :
    tiltCoeff χ (g*h) = ((χ g : ℤ) : ℚ) * tiltCoeff χ h := by
  simp [tiltCoeff, mul_div_assoc]

lemma tiltCoeff_mul' (g h : G) :
    tiltCoeff χ (g*h) = ((χ h : ℤ) : ℚ) * tiltCoeff χ g := by
  simp [tiltCoeff]; ring

lemma tiltCoeff_cancel (g : G) :
    tiltCoeff χ g * ((χ g : ℤ) : ℚ) = (Fintype.card G : ℚ)⁻¹ := by
  rw [tiltCoeff, div_mul_eq_mul_div, ←Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_div]

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℚ A] [Module ℚ B]

lemma tilt_congr {x y : G → A} (h : ∀ g, x g = y g) : tilt χ x = tilt χ y :=
  congrArg _ (funext h)

lemma tilt_zero : tilt χ (fun _ => (0 : A)) = 0 := by simp [tilt]

lemma tilt_add (x y : G → A) : tilt χ (fun g => x g + y g) = tilt χ x + tilt χ y := by
  simp [tilt, Finset.sum_add_distrib]

lemma tilt_sub (x y : G → A) : tilt χ (fun g => x g - y g) = tilt χ x - tilt χ y := by
  simp [tilt, smul_sub, Finset.sum_sub_distrib]

lemma map_tilt {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] (f : F) (x : G → A) :
    f (tilt χ x) = tilt χ (fun g => f (x g)) := by
  simp [tilt, map_rat_smul]

lemma map_tilt' (f : A → B) (hf : ∀ x y, f (x+y) = f x + f y) (x : G → A) :
    f (tilt χ x) = tilt χ (fun g => f (x g)) :=
  map_tilt χ (AddMonoidHom.mk' f hf) x

lemma tilt_smul {R : Type*} [Monoid R] [DistribMulAction R A] (r : R) (x : G → A) :
    tilt χ (fun g => r • x g) = r • tilt χ x :=
  (map_tilt' χ _ (smul_add r) _).symm

lemma tilt_inv (x : G → A) : tilt χ (fun g => x g⁻¹) = tilt χ x :=
  Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by simp [tiltCoeff_inv]

lemma tilt_signed (x : A) : tilt χ (fun g => χ g • x) = x := by
  have h (g : G) : tiltCoeff χ g • (χ g • x) = (Fintype.card G : ℚ)⁻¹ • x := by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, tiltCoeff_cancel]
  simp_rw [tilt, h]
  rw [Finset.sum_const, Finset.card_univ, ←Nat.cast_smul_eq_nsmul ℚ,
    smul_inv_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]

lemma tilt_mul (h : G) (x : G → A) :
    tilt χ (fun g => x (h*g)) = χ h • tilt χ x := by
  rw [tilt, tilt, Units.smul_def, ←Int.cast_smul_eq_zsmul ℚ, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  rw [Equiv.coe_mulLeft, tiltCoeff_mul, smul_smul, ←mul_assoc, ←Int.cast_mul,
    Int.units_coe_mul_self, Int.cast_one, one_mul]

lemma tilt_mul' (h : G) (x : G → A) :
    tilt χ (fun g => x (g*h)) = χ h • tilt χ x := by
  rw [tilt, tilt, Units.smul_def, ←Int.cast_smul_eq_zsmul ℚ, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  rw [Equiv.coe_mulRight, tiltCoeff_mul', smul_smul, ←mul_assoc, ←Int.cast_mul,
    Int.units_coe_mul_self, Int.cast_one, one_mul]

/-- Signed average of elements in a rational subspace. -/
lemma tilt_mem (S : Submodule ℚ A) {x : G → A} (hx : ∀ g, x g ∈ S) : tilt χ x ∈ S :=
  S.sum_mem fun g _ => S.smul_mem _ (hx g)

lemma tilt_induction (P : A → Prop)
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (c : ℚ) x, P x → P (c • x))
    {x : G → A} (hx : ∀ g, P (x g)) :
    P (tilt χ x) :=
  Finset.sum_induction _ _ add (by simpa using smul 0 _ (hx 1)) (fun g _ => smul _ _ (hx g))

/-- Duality trick: moving the projector through a pairing. -/
lemma tilt_pair {C : Type*} [AddCommGroup C] [Module ℚ C] (p : A → B → C)
    (ha : ∀ x x' y, p (x+x') y = p x y + p x' y)
    (hb : ∀ x y y', p x (y+y') = p x y + p x y')
    (x : A) (y : B) (u : G → A) (v : G → B)
    (dual : ∀ g, p (u g) y = p x (v g⁻¹)) :
    p (tilt χ u) y = p x (tilt χ v) := by
  rw [map_tilt' χ (fun z => p z y) (fun a b => ha a b y),
    map_tilt' χ (p x) (hb x)]
  exact (tilt_congr χ dual).trans (tilt_inv χ (fun g => p x (v g)))

section Action
variable (ρ : G → A → A)
variable (add : ∀ g x y, ρ g (x+y) = ρ g x + ρ g y)
variable (mul : ∀ g h x, ρ g (ρ h x) = ρ (h*g) x)
include add mul

/-- Tilt projects for right actions (e.g. pullbacks). -/
lemma acts_tilt (h : G) (x : A) :
    ρ h (tilt χ (fun g => ρ g x)) = χ h • tilt χ (fun g => ρ g x) := by
  rw [map_tilt' χ _ (add h)]
  exact (tilt_congr χ (fun g => mul h g x)).trans (tilt_mul' χ h (fun g => ρ g x))

lemma tilt_fixed_iff (x : A) :
    tilt χ (fun g => ρ g x) = x ↔ ∀ g, ρ g x = χ g • x := by
  constructor
  · intro e h
    rw [←e]
    exact acts_tilt χ ρ add mul h x
  · intro h
    exact (tilt_congr χ h).trans (tilt_signed χ x)

lemma tilt_idem (x : A) :
    tilt χ (fun h => ρ h (tilt χ (fun g => ρ g x))) = tilt χ (fun g => ρ g x) :=
  (tilt_fixed_iff χ ρ add mul _).mpr (fun h => acts_tilt χ ρ add mul h x)

end Action


/-! ### Passing mirror isomorphisms through Poincaré duality -/

/-- The graph of a map gives unique lifts on chosen subspaces (for linear
maps the kernel condition gives uniqueness). -/
structure Hinge (f : A → B) (P : A → A) (Q : B → B) : Prop where
  detect : ∀ x, P x = x → f x = 0 → x = 0
  lift : ∀ y, ∃ x, P x = x ∧ f x = Q y

open Function

variable {C D : Type*} [AddCommGroup C] [AddCommGroup D] [Module ℚ C] [Module ℚ D]

/-- Use on ordinary cohomology (A,B), with dual pairings against compact
cohomology (C,D). It suffices that kernel and cokernel of the dual map (i)
be killed by the corresponding projectors. -/
theorem hinge_dual (a : C →ₗ[ℚ] A →ₗ[ℚ] ℚ) (b : D →ₗ[ℚ] B →ₗ[ℚ] ℚ)
    (ha : Bijective a.flip) (hb : Bijective b.flip)
    (i : D → C) (hi : ∀ y y', i (y+y') = i y + i y')
    {f : A → B} (dual : ∀ y x, a (i y) x = b y (f x))
    (P : A → A) (Q : B → B) (U : C → C) (V : D → D)
    (ua : ∀ z x, a (U z) x = a z (P x))
    (vb : ∀ z x, b (V z) x = b z (Q x))
    (pp : ∀ x, P (P x) = P x) (qq : ∀ y, Q (Q y) = Q y)
    (compat : ∀ x, f (P x) = Q (f x))
    (ker : ∀ z, i z = 0 → V z = 0) (cok : ∀ z, ∃ y, i y = U z) :
    Hinge f P Q where
  detect x px fx := ha.injective (by
    ext z
    obtain ⟨y,hy⟩ := cok z
    rw [map_zero, LinearMap.zero_apply, LinearMap.flip_apply,
      ←px, ←ua, ←hy, dual, fx, map_zero])
  lift y := by
    let j : D →ₗ[ℚ] C := ⟨⟨i, hi⟩, fun c x => map_rat_smul (AddMonoidHom.mk' i hi) c x⟩
    have hker : LinearMap.ker j ≤ LinearMap.ker (b.flip (Q y)) := by
      intro z hz
      change b z (Q y) = 0
      rw [←vb, ker z hz, map_zero, LinearMap.zero_apply]
    have h : b.flip (Q y) ∈ LinearMap.range j.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
      rw [Submodule.mem_dualAnnihilator]
      exact fun _ hz => hker hz
    obtain ⟨z,hz⟩ := h
    obtain ⟨x,rfl⟩ := ha.surjective z
    have hx : f x = Q y := by
      apply hb.injective
      ext d
      rw [←hz, LinearMap.flip_apply, ←dual]
      rfl
    exact ⟨P x, pp x, by rw [compat, hx, qq]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
