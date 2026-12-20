module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD

/-!
# Characters and dual algebra

The elementary finite projective bialgebra calculation behind Cartier duality.
-/

@[expose] public noncomputable section

open WithConv
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.AGp.Covector

variable {R A B D : Type} [CommRing R]

abbrev Dual (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] :=
  WithConv (A →ₗ[R] R)

section

variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Contract with a linear form on the first tensor factor. -/
def contract : A ⊗[R] B →ₗ[R] Dual R A →ₗ[R] B :=
  (LinearMap.flip {
    toFun := fun φ => TensorProduct.lift ((LinearMap.lsmul R B).comp φ.ofConv)
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp [mul_smul]
  })

@[simp] lemma contract_tmul (a : A) (b : B) (φ : Dual R A) :
    contract (a ⊗ₜ b) φ = φ a • b :=
  by simp [contract]

lemma contract_bijective [Module.Projective R A] [Module.Finite R A] :
    Function.Bijective (contract (A := A) (B := B) (R := R)) := by
  let e := (TensorProduct.congr (Module.evalEquiv R A) (LinearEquiv.refl R B)).trans <|
    (LinearEquiv.ofBijective _ (Module.bijective_dualTensorHom R (Module.Dual R A) B)).trans <|
    ((WithConv.linearEquiv R _).symm.arrowCongr (LinearEquiv.refl R B))
  have : contract (A := A) (B := B) (R := R) = e.toLinearMap := by
    ext
    simp [e]
  rw [this]
  exact e.bijective
end

variable [CommRing A] [Bialgebra R A] [CommRing B] [Algebra R B]

open Algebra.TensorProduct

abbrev ev {A : Type} [CommRing A] [Algebra R A] [CommRing D] [Algebra R D] (x : A →ₐ[R] D) (z : B →ₐ[R] D) :
    A ⊗[R] B →ₐ[R] D :=
  lift x z fun _ _ => Commute.all ..

/-- Character equations over the parameter ring B. -/
structure GroupLike (t : A ⊗[R] B) : Prop where
  one {D : Type} [CommRing D] [Algebra R D] (z : B →ₐ[R] D) :
    ev ((1 : WithConv (A →ₐ[R] D)).ofConv) z t = 1
  mul {D : Type} [CommRing D] [Algebra R D] (x y : WithConv (A →ₐ[R] D)) (z : B →ₐ[R] D) :
    ev (x * y).ofConv z t = ev x.ofConv z t * ev y.ofConv z t

lemma ev_one [CommRing D] [Algebra R D] (z : B →ₐ[R] D) (t : A ⊗[R] B) :
    ev ((1 : WithConv (A →ₐ[R] D)).ofConv) z t = z (contract t 1) := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp [ht, hu]
  | tmul a b =>
    simp [ev, AlgHom.convOne_apply, LinearMap.convOne_apply, Algebra.smul_def]

private lemma test₃ (s t : (A ⊗[R] A) ⊗[R] B) :
    s = t ↔ ∀ {D : Type} [CommRing D] [Algebra R D] (x y : WithConv (A →ₐ[R] D)) (z : B →ₐ[R] D),
      ev (ev x.ofConv y.ofConv) z s = ev (ev x.ofConv y.ofConv) z t := by
  refine ⟨by rintro rfl; intros; rfl, fun h => ?_⟩
  let x : A →ₐ[R] (A ⊗[R] A) ⊗[R] B := includeLeft.comp includeLeft
  let y : A →ₐ[R] (A ⊗[R] A) ⊗[R] B := includeLeft.comp includeRight
  let z : B →ₐ[R] (A ⊗[R] A) ⊗[R] B := includeRight
  have : ev (ev (toConv x).ofConv (toConv y).ofConv) z = AlgHom.id .. := by
    ext <;> simp [ev, x, y, z]
  simpa only [this, AlgHom.id_apply] using h (toConv x) (toConv y) z

private lemma test_map (t : A ⊗[R] B) [CommRing D] [Algebra R D]
    (x y : WithConv (A →ₐ[R] D)) (z : B →ₐ[R] D)
    (f : A →ₐ[R] A ⊗[R] A) (g : WithConv (A →ₐ[R] D))
    (h : (ev x.ofConv y.ofConv).comp f = g.ofConv) :
    ev (ev x.ofConv y.ofConv) z (map f (AlgHom.id ..) t) = ev g.ofConv z t := by
  rw [← h]
  induction t using TensorProduct.inductionOn with
  | add _ _ a b => simp [a, b]
  | tmul a b => simp [ev]

private lemma mul_eq (t : A ⊗[R] B) :
    (∀ {D : Type} [CommRing D] [Algebra R D] (x y : WithConv (A →ₐ[R] D)) (z : B →ₐ[R] D),
      ev (x * y).ofConv z t = ev x.ofConv z t * ev y.ofConv z t) ↔
    map (Bialgebra.comulAlgHom R A) (AlgHom.id ..) t =
      map (S := R) includeLeft (AlgHom.id ..) t * map (S := R) includeRight (AlgHom.id ..) t := by
  rw [test₃]
  refine forall_congr' fun D => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun x => forall_congr' fun y => forall_congr' fun z => ?_
  rw [map_mul, test_map _ _ _ _ _ (x*y) (by ext; rw [AlgHom.convMul_apply]; rfl), test_map _ _ _ _ _ x (by ext; simp [ev]),
    test_map _ _ _ _ _ y (by ext; simp [ev])]

private def two (f g : Dual R A) : (A ⊗[R] A) ⊗[R] B →ₗ[R] B :=
  contract.flip g ∘ₗ contract.flip f ∘ₗ (TensorProduct.assoc R A A B).toLinearMap

private lemma two_tmul (f g : Dual R A) (a : A ⊗[R] A) (b : B) :
    two f g (a ⊗ₜ b) =
      (LinearMap.mul' R R (TensorProduct.map f.ofConv g.ofConv a)) • b := by
  induction a using TensorProduct.inductionOn with
  | add _ _ h k => simp [TensorProduct.add_tmul, h, k, add_smul]
  | tmul _ _ => simp [two, mul_smul]

private lemma test₂ [Module.Projective R A] [Module.Finite R A]
    (s t : (A ⊗[R] A) ⊗[R] B) :
    s = t ↔ ∀ f g : Dual R A, two f g s = two f g t := by
  refine ⟨by rintro rfl; intros; rfl, fun h => (TensorProduct.assoc ..).injective ?_⟩
  exact contract_bijective.injective (LinearMap.ext fun f =>
    contract_bijective.injective (LinearMap.ext (h f)))

private lemma two_comul (t : A ⊗[R] B) (f g : Dual R A) :
    two f g (map (Bialgebra.comulAlgHom R A) (AlgHom.id ..) t) = contract t (f * g) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ h k => simp [h, k]
  | tmul a b => rw [map_tmul, two_tmul, contract_tmul]; rfl

private lemma two_mul (s t : A ⊗[R] B) (f g : Dual R A) :
    two f g (map (S := R) includeLeft (AlgHom.id ..) s *
      map (S := R) includeRight (AlgHom.id ..) t) = contract s f * contract t g := by
  induction s using TensorProduct.inductionOn with
  | add _ _ h k => simp [add_mul, h, k]
  | tmul a b =>
    induction t using TensorProduct.inductionOn with
    | add _ _ h k => simp only [map_add, LinearMap.add_apply, mul_add, h, k]
    | tmul a' b' => simp [two_tmul, mul_smul]; apply smul_comm

lemma contract_map [CommRing D] [Algebra R D] (u : B →ₐ[R] D)
    (t : A ⊗[R] B) (f : Dual R A) :
    contract (map (AlgHom.id R A) u t) f = u (contract t f) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ h k => simp [h, k]
  | tmul _ _ => simp

variable [Module.Projective R A] [Module.Finite R A]

lemma groupLike_iff (t : A ⊗[R] B) :
    GroupLike t ↔ contract t 1 = 1 ∧ ∀ f g : Dual R A,
      contract t (f * g) = contract t f * contract t g := by
  conv_rhs =>
    arg 2; enter [f,g]
    rw [← two_comul, ← two_mul]
  rw [← test₂, ← mul_eq]
  refine ⟨fun h => ⟨?_, h.mul⟩, fun h => ⟨fun z => ?_, h.2⟩⟩
  · simpa only [ev_one, AlgHom.id_apply] using h.one (AlgHom.id R B)
  · rw [ev_one,h.1,map_one]

def classify (t : A ⊗[R] B) (ht : GroupLike t) : Dual R A →ₐ[R] B :=
  AlgHom.ofLinearMap _ ((groupLike_iff _).mp ht).1 ((groupLike_iff _).mp ht).2

lemma classify_injective {s t : A ⊗[R] B} {hs : GroupLike s} {ht : GroupLike t}
    (h : classify s hs = classify t ht) : s = t :=
  contract_bijective.injective (congrArg AlgHom.toLinearMap h)

lemma classify_surjective (u : Dual R A →ₐ[R] B) :
    ∃ t ht, classify t ht = u := by
  obtain ⟨t, h⟩ := contract_bijective.surjective u.toLinearMap
  have ht : GroupLike t := by
    rw [groupLike_iff, h]
    exact ⟨map_one u, map_mul u⟩
  exact ⟨t,ht, AlgHom.ext fun x => DFunLike.congr_fun h x⟩

end OAI.NumberTheory.Transcendence.AGp.Covector
