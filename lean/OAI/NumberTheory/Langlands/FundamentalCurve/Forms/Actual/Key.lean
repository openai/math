module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Pieces
public import OAI.NumberTheory.Langlands.ED.Mirror

/-!
# Point transport along an elliptic mirror
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open CategoryTheory AG

variable {k l : Type} [Field k] [Field l]

def carry {A B : Type} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    Rational A ≃ₗ[ℚ] Rational B :=
  LinearEquiv.ofBijective (Rational.map e) ⟨
    Rational.map_injective _ e.injective, by
      intro p
      obtain ⟨q, y, rfl⟩ := Rational.frac p
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨q • Rational.of x, by rw [map_smul, Rational.map_of]; rfl⟩⟩

private lemma carry_of {A B : Type} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (x) :
    carry e (Rational.of x) = Rational.of (e x) := by
  unfold carry
  erw [LinearEquiv.ofBijective_apply, Rational.map_of]
  rfl

open ED

variable [Curve] [OriginData] [Algebra K0 k] [Algebra K0 l]

/-- A change of elliptic model, certified by `Mirrors`. -/
structure Key (σ : l ≃+* k) where
  iso : Ek k ≅ (Ek l).baseChange σ.toRingHom
  mirrors : Mirrors (β := σ.toRingHom.comp (algebraMap K0 l)) iso

lemma Key.nonempty [MirrorLaw] (σ : l ≃+* k) : Nonempty (Key σ) :=
  let h := MirrorLaw.mirror (algebraMap K0 k) (σ.toRingHom.comp (algebraMap K0 l))
  ⟨⟨h.choose, h.choose_spec⟩⟩

namespace Key

variable {σ : l ≃+* k} (w : Key σ) {R S : CommAlgCat.{0} k}

local notation "r" => restrictAlg σ.toRingHom

def app (R : CommAlgCat.{0} k) : Ek k R ≃+ Ek l (r R) where
  toFun := w.iso.hom.app
  invFun := w.iso.inv.app
  left_inv := Space.inv_hom_app w.iso
  right_inv := Space.hom_inv_app w.iso
  map_add' := w.mirrors.add

lemma natural (f : R ⟶ S) (x) :
    w.app S ((Ek k).map f x) = (Ek l).map (restrictMap σ.toRingHom f) (w.app R x) :=
  w.iso.hom.naturality f x

def pi (R : CommAlgCat.{0} k) : RPt R ≃ₗ[ℚ] RPt (r R) :=
  carry (w.app R)

lemma pi_of (x) : w.pi R (RPt.of x) = RPt.of (w.app R x) :=
  carry_of (w.app R) x

lemma pi_map (f : R ⟶ S) (p) :
    w.pi S (RPt.map f p) = RPt.map (restrictMap σ.toRingHom f) (w.pi R p) := by
  obtain ⟨q, x, rfl⟩ := RPt.frac p
  rw [map_smul, map_smul, map_smul, map_smul, RPt.map_of, pi_of, pi_of, RPt.map_of, natural]

lemma pi_i (p) (h : algebraMap K0 k K0.I = σ (algebraMap K0 l K0.I)) :
    w.pi R (RPt.i p) = RPt.i (w.pi R p) := by
  obtain ⟨q, x, rfl⟩ := RPt.frac p
  have he : w.app R (rot.app x) = rot.app (w.app R x) := w.mirrors.smul h gi x
  rw [map_smul, map_smul, map_smul, map_smul, RPt.i_of, pi_of, pi_of, RPt.i_of, he]

lemma pi_i_neg (p) (h : algebraMap K0 k K0.I ≠ σ (algebraMap K0 l K0.I)) :
    w.pi R (RPt.i p) = -RPt.i (w.pi R p) := by
  obtain ⟨q, x, rfl⟩ := RPt.frac p
  have he := w.mirrors.conj h gi x
  rw [show star gi = -gi from rfl, neg_smul] at he
  change w.app R (rot.app x) = -rot.app (w.app R x) at he
  rw [map_smul, map_smul, map_smul, map_smul, RPt.i_of, pi_of, pi_of, RPt.i_of, he,
    map_neg, smul_neg]

variable [Good k] [Pieces k] [Good l] [Pieces l]

lemma pi_lcq (z : LCQ R) (p : RPt R) :
    w.pi R (z • p) = (show LCQ (r R) from z) • w.pi R p := by
  obtain ⟨q, hq⟩ := (w.pi R).surjective ((show LCQ (r R) from z) • w.pi R p)
  rw [← hq]
  congr 1
  apply RPt.eq_of_const z
  intro S f c hf
  have hg : Const (show LCQ (r R) from z) (restrictMap σ.toRingHom f) c := hf
  apply (w.pi S).injective
  rw [RPt.const_smul hf, map_smul, pi_map, pi_map, hq, RPt.const_smul hg]

end Key

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
