module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geometry
import Mathlib.RingTheory.LocalProperties.Basic

/-! # Point ideals under Frobenius -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo
open CategoryTheory NumberTheory.Langlands.AG Space QIdeal

variable {K : Type} [Field K]
variable {A : CommAlgCat.{0} ℤ} {U V W : Space ℤ}
variable {X Y : Over (spec K)}
variable {p : ℕ} [Fact p.Prime]

lemma qideal_ext_local {I J : QIdeal U}
    (h : ∀ ⦃A : CommAlgCat.{0} ℤ⦄ [IsLocalRing A] (x : U A), I.val x = J.val x) :
    I = J := by
  refine QIdeal.ext fun {A} x => Ideal.eq_of_localization_maximal fun m hm => ?_
  let B := CommAlgCat.of ℤ (Localization.AtPrime m)
  let f : A ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom ℤ A (Localization.AtPrime m))
  exact (I.naturality f x).symm.trans ((h (U.map f x)).trans (J.naturality f x))

lemma power_stamp (hp : InChar p U) (n : ℕ) (s : Stamp U) :
    s.ideal.pull (hp.power n) = s.ideal ^ (p^n) := by
  apply qideal_ext_local
  intro A _ x
  obtain ⟨b⟩ := QC.Line.Frame.nonempty s.L x
  rw [val_pull, val_pow]
  change s.ideal.val (U.map (InChar.algPow (hp x) n) x) = _
  rw [s.ideal.naturality, s.val_frame b, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_pow]
  rfl

lemma pointPower_pull (hp : InChar p X.left) (n : ℕ) (I : QIdeal X.left) :
    PointPower (p^n) I (I.pull (hp.power n)) where
  good := by rw [good_pull, InChar.ptMap_power]; rfl
  stamp f s hs := by
    rw [← QIdeal.pull_comp, ← (hp.pull f).natural hp f n, QIdeal.pull_comp, ← hs, power_stamp]

lemma preIso (f : U ⟶ V) [IsIso f] (g : V ⟶ W) :
    imIdeal (f ≫ g) = imIdeal g := by
  apply le_antisymm
  · rw [le_imIdeal]
    conv_lhs => rhs; rw [← IsIso.inv_hom_id_assoc f g]
    rw [QIdeal.pull_comp, pull_imIdeal, pull_bot]
  · rw [le_imIdeal, QIdeal.pull_comp, pull_imIdeal, pull_bot]

lemma postIso (f : U ⟶ V) (g : V ⟶ W) [IsIso g] :
    (imIdeal (f ≫ g)).pull g = imIdeal f := by
  apply le_antisymm
  · rw [le_imIdeal, ← QIdeal.pull_comp, pull_imIdeal]
  · have h : (imIdeal f).pull (inv g) ≤ imIdeal (f ≫ g) := by
      rw [le_imIdeal, ← QIdeal.pull_comp]
      simp [pull_imIdeal]
    simpa only [← QIdeal.pull_comp, IsIso.hom_inv_id, QIdeal.pull_id] using pull_mono g h

variable [IsAlgClosed K] [CharP K p]

lemma powerIso (hp : InChar p (spec K)) (n : ℕ) : IsIso (hp.power n) := by
  have one : IsIso (hp.power 1) := by
    let e := frobeniusEquiv K p
    have eq : hp.power 1 = sp e.toRingHom := by
      rw [hp.power_spec]
      unfold sp
      congr 1
      ext x
      change x ^ (p^1) = x^p
      rw [pow_one]
    rw [eq]
    refine ⟨sp e.symm.toRingHom, ?_, ?_⟩ <;>
      rw [← sp_comp, ← sp_id] <;> congr 1 <;> ext <;> simp
  induction n with
  | zero => rw [hp.power_zero]; infer_instance
  | succ n _ => rw [hp.power_add]; infer_instance

lemma power (hp : InChar p X.left) {n : ℕ} (g : X ⟶ Y)
    (h : X.left ⟶ Y.left) [IsIso h] (hg : g.left = hp.power n ≫ h)
    (x : basePt K ⟶ X) :
    PointPower (p^n) (ptIdeal x) ((ptIdeal (x ≫ g)).pull g.left) := by
  have := powerIso (hp.pull (raw x)) n
  unfold ptIdeal
  rw [show raw (x ≫ g) = raw x ≫ g.left from rfl, hg,
    ← Category.assoc, ← (hp.pull (raw x)).natural hp, Category.assoc,
    preIso, QIdeal.pull_comp, postIso]
  exact pointPower_pull hp n _

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo
