module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalPoints
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois

/-!
# Tate modules of Weil restrictions

Compatibility with morphisms and Galois labels. No smoothness or
invertibility-of-prime hypothesis needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function
open scoped TensorProduct RepNotation

namespace BSD.Common

section BaseChange

variable {R : Type} [CommRing R] (S : Type) [CommRing S] [Algebra R S]
variable {X X' Y Y' : Type} [AddCommGroup X] [AddCommGroup X']
  [AddCommGroup Y] [AddCommGroup Y']
  [Module R X] [Module R X'] [Module R Y] [Module R Y']

lemma bijective_pi_baseChange {ι : Type} [Finite ι] (p : ι → X →ₗ[R] Y)
    (h : Bijective fun x i => p i x) :
    Bijective fun x i => (p i).baseChange S x := by
  classical
  let := Fintype.ofFinite ι
  let e := ((LinearEquiv.ofBijective (LinearMap.pi p) h).baseChange R S _ _).trans
    (TensorProduct.piRight R S S (fun _ : ι => Y))
  refine (congrArg Bijective ?_).mpr e.bijective
  funext x i
  induction x with
  | tmul => rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

lemma square_baseChange {f : X →ₗ[R] X'} {p : X →ₗ[R] Y} {p' : X' →ₗ[R] Y'}
    {g : Y →ₗ[R] Y'} (h : ∀ x, p' (f x) = g (p x)) (x) :
    p'.baseChange S (f.baseChange S x) = g.baseChange S (p.baseChange S x) := by
  have he : p'.comp f = g.comp p := LinearMap.ext h
  simpa only [LinearMap.baseChange_comp, LinearMap.comp_apply]
    using LinearMap.congr_fun (congrArg (LinearMap.baseChange S) he) x

lemma triangle_baseChange {f : X →ₗ[R] X'} {p : X →ₗ[R] Y} {p' : X' →ₗ[R] Y}
    (h : ∀ x, p' (f x) = p x) (x) :
    p'.baseChange S (f.baseChange S x) = p.baseChange S x := by
  rw [show p = p'.comp f from (LinearMap.ext h).symm, LinearMap.baseChange_comp]
  rfl

variable {G H : Type} [Group G] [Group H]

lemma IsCoindFamily.baseChange {φ : H →* G} [Finite (G ⧸ φ.range)]
    {ρ : Representation R G X} {σ : Representation R H Y}
    {p : G → X →ₗ[R] Y} (h : IsCoindFamily φ ρ σ p) :
    IsCoindFamily φ (ρ.baseChange S) (σ.baseChange S)
      (fun g => (p g).baseChange S) where
  left t g x := (triangle_baseChange S (fun x => (h.left t g x).symm) x).symm
  right g g' x := (triangle_baseChange S (fun x => (h.right g g' x).symm) x).symm
  bijective := bijective_pi_baseChange S _ h.bijective

end BaseChange

section Tate

variable (ℓ : Nat.Primes) {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

lemma Tate.bijective_pi_map {ι : Type} (p : ι → X →+ Y)
    (h : Bijective fun x i => p i x) :
    Bijective fun x i => Tate.map (p := ℓ) (p i) x := by
  constructor
  · intro x y e
    ext n
    exact h.1 (funext fun i => DFunLike.congr_fun (congrFun e i) n)
  · intro y
    choose x hx using fun n : ℕ => h.2 (fun i => y i n)
    have e (i n) : p i (x n) = y i n := congrFun (hx n) i
    refine ⟨⟨x, h.1 ?_, fun n => h.1 ?_⟩, ?_⟩
    · funext i
      simp [e]
    · funext i
      simp [e]
    · funext i
      exact Tate.ext fun n => e i n

lemma IsCoindFamily.tate {G H : Type} [Group G] [Group H] {φ : H →* G}
    {ρ : Representation ℤ G X} {σ : Representation ℤ H Y}
    {p : G → X →ₗ[ℤ] Y} (h : IsCoindFamily φ ρ σ p) :
    IsCoindFamily φ (Tate.rep ρ) (Tate.rep σ)
      (fun g => Tate.map (p := ℓ) (p g).toAddMonoidHom) where
  left t g x := Tate.ext fun n => h.left t g (x n)
  right g g' x := Tate.ext fun n => h.right g g' (x n)
  bijective := Tate.bijective_pi_map _ _ h.bijective

end Tate

namespace GS

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

section Coind

variable [Algebra.IsSeparable K L]
variable (X : GS L) [HasRes K X] (ℓ : Nat.Primes)
  (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

local notation "φ" => ContinuousMonoidHom.toMonoidHom (GalAbs.restrict i)

local instance : Finite (GalAbs K ⧸ (φ).range) :=
  Finite.of_equiv _ (GalAbs.cosetEquiv i).symm

def resCoindTp :
    (X.res K).ρT ℓ ≃ᵣ (X.ρT ℓ).coind φ :=
  ((X.coindCoord_family i).tate ℓ).equiv

def resCoindVp :
    (X.res K).ρV ℓ ≃ᵣ (X.ρV ℓ).coind φ :=
  (((X.coindCoord_family i).tate ℓ).baseChange ℚ_[ℓ]).equiv

def resCoindVpC [Algebra ℚ_[ℓ] ℂ] :
    (X.res K).ρVC ℓ ≃ᵣ (X.ρVC ℓ).coind φ :=
  ((((X.coindCoord_family i).tate ℓ).baseChange ℚ_[ℓ]).baseChange ℂ).equiv

lemma resCoindTp_apply (x : (X.res K).Tp ℓ) (g : GalAbs K) (n : ℕ) :
    (X.resCoindTp ℓ i x).val g n = X.coindCoord i g (x n) := rfl

lemma resCoindVp_tmul (c : ℚ_[ℓ]) (x : (X.res K).Tp ℓ) (g : GalAbs K) :
    (X.resCoindVp ℓ i (c ⊗ₜ x)).val g =
      c ⊗ₜ (X.resCoindTp ℓ i x).val g := rfl

lemma resCoindVpC_tmul [Algebra ℚ_[ℓ] ℂ]
    (c : ℂ) (x : (X.res K).Vp ℓ) (g : GalAbs K) :
    (X.resCoindVpC ℓ i (c ⊗ₜ x)).val g =
      c ⊗ₜ (X.resCoindVp ℓ i x).val g := rfl

variable {X} {Y : GS L} [HasRes K Y]

lemma resCoindTp_resMap (u : X ⟶ Y) (g : GalAbs K) (x : (X.res K).Tp ℓ) :
    (Y.resCoindTp ℓ i ((resMap K u).onTp ℓ x)).val g =
      u.onTp ℓ ((X.resCoindTp ℓ i x).val g) :=
  Tate.ext fun n => coindCoord_resMap i u g (x n)

lemma resCoindVp_resMap (u : X ⟶ Y) (g : GalAbs K) (x : (X.res K).Vp ℓ) :
    (Y.resCoindVp ℓ i ((resMap K u).onVp ℓ x)).val g =
      u.onVp ℓ ((X.resCoindVp ℓ i x).val g) := by
  refine square_baseChange ℚ_[ℓ]
    (p := Tate.map (X.coindCoord i g).toAddMonoidHom)
    (p' := Tate.map (Y.coindCoord i g).toAddMonoidHom)
    (f := (resMap K u).onTp ℓ) (g := u.onTp ℓ) ?_ x
  exact resCoindTp_resMap ℓ i u g

lemma resCoindVpC_resMap [Algebra ℚ_[ℓ] ℂ]
    (u : X ⟶ Y) (g : GalAbs K) (x : (X.res K).VpC ℓ) :
    (Y.resCoindVpC ℓ i ((resMap K u).onVpC ℓ x)).val g =
      u.onVpC ℓ ((X.resCoindVpC ℓ i x).val g) := by
  refine square_baseChange ℂ
    (p := (Tate.map (X.coindCoord i g).toAddMonoidHom).baseChange ℚ_[ℓ])
    (p' := (Tate.map (Y.coindCoord i g).toAddMonoidHom).baseChange ℚ_[ℓ])
    (f := (resMap K u).onVp ℓ) (g := u.onVp ℓ) ?_ x
  exact resCoindVp_resMap ℓ i u g

end Coind

section Label

variable [IsGalois K L]
variable (Y : GS K) [HasRes K (Y.bc (algebraMap K L))]
  (ℓ : Nat.Primes) (i : L →ₐ[K] AlgebraicClosure K)

local notation "η" => algebraMap K L
local notation "W" => GS.res K (Y.bc η)

abbrev labelCoordTp (g : Gal(L/K)) : (W).Tp ℓ →ₗ[ℤ_[ℓ]] Y.Tp ℓ :=
  Tate.map (Y.labelCoord i g).toAddMonoidHom

lemma labelCoordTp_bijective :
    Bijective fun x g => Y.labelCoordTp ℓ i g x :=
  Tate.bijective_pi_map _ _ (Y.labelCoord_bijective i)

abbrev labelCoordVp (g : Gal(L/K)) : (W).Vp ℓ →ₗ[ℚ_[ℓ]] Y.Vp ℓ :=
  (Y.labelCoordTp ℓ i g).baseChange ℚ_[ℓ]

lemma labelCoordVp_bijective :
    Bijective fun x g => Y.labelCoordVp ℓ i g x :=
  bijective_pi_baseChange _ _ (Y.labelCoordTp_bijective ℓ i)

variable [Algebra ℚ_[ℓ] ℂ]

def labelsVpC : (W).VpC ℓ ≃ₗ[ℂ] (Gal(L/K) → Y.VpC ℓ) :=
  LinearEquiv.ofBijective (LinearMap.pi fun g => (Y.labelCoordVp ℓ i g).baseChange ℂ)
    (bijective_pi_baseChange _ _ (Y.labelCoordVp_bijective ℓ i))

lemma labelsVpC_resLabel (g h : Gal(L/K)) (x : (W).VpC ℓ) :
    Y.labelsVpC ℓ i ((Y.resLabel L h).onVpC ℓ x) g =
      Y.labelsVpC ℓ i x (g * h) := by
  have ht (y) :
      Y.labelCoordTp ℓ i g ((Y.resLabel L h).onTp ℓ y) =
        Y.labelCoordTp ℓ i (g * h) y :=
    Tate.ext fun n => Y.labelCoord_resLabel i g h (y n)
  exact triangle_baseChange ℂ (triangle_baseChange ℚ_[ℓ] ht) x

lemma labelsVpC_action (σ : GalAbs K) (g : Gal(L/K)) (x : (W).VpC ℓ) :
    Y.labelsVpC ℓ i ((W).ρVC ℓ σ x) g =
      Y.ρVC ℓ σ (Y.labelsVpC ℓ i x ((GalAbs.quotient i σ)⁻¹ * g)) := by
  have ht (y) :
      Y.labelCoordTp ℓ i g ((W).ρT ℓ σ y) =
        Y.ρT ℓ σ (Y.labelCoordTp ℓ i ((GalAbs.quotient i σ)⁻¹ * g) y) :=
    Tate.ext fun n => Y.labelCoord_action i σ _ (GalAbs.quotient_apply i σ) g (y n)
  exact square_baseChange ℂ (square_baseChange ℚ_[ℓ] ht) x

lemma labelsVpC_resMap {Y Z : GS K} [HasRes K (Y.bc η)] [HasRes K (Z.bc η)]
    (u : Y ⟶ Z) (g : Gal(L/K)) (x : ((Y.bc η).res K).VpC ℓ) :
    Z.labelsVpC ℓ i ((resMap K (u.bc η)).onVpC ℓ x) g =
      u.onVpC ℓ (Y.labelsVpC ℓ i x g) := by
  have ht (y) :
      Z.labelCoordTp ℓ i g ((resMap K (u.bc η)).onTp ℓ y) =
        u.onTp ℓ (Y.labelCoordTp ℓ i g y) :=
    Tate.ext fun n => labelCoord_resMap i u g (y n)
  exact square_baseChange ℂ (square_baseChange ℚ_[ℓ] ht) x

end Label

end GS
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
