module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.GeometricLift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Charge
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Picard-valued quadratic form
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG Space ED

variable [Curve] {k : Type} [Field k] [Algebra K0 k] {R S T : CommAlgCat.{0} k}
  [Theta k] [Valid k] [ProperTest k]

open Trop

lemma charge_parallelogram (q : Ek k R → Classes R)
    (hq : ∀ x, Charge x (L2 k).cls (q x)) (x y) :
    q (x+y) + q (x-y) = q x + q x + q y + q y := by
  let z : (Ek k ×ₛ Ek k) R := (x, y)
  have hp : Proper (toPt (Ek k ×ₛ Ek k)) :=
    (Valid.proper.base (Space.prod.isPullback ..)).comp Valid.proper
  have ha := Charge.pull plus z (hq (x+y))
  have hb := Charge.pull minus z (hq (x-y))
  have hx := Charge.pull Space.prod.fst z (hq x)
  have hy := Charge.pull Space.prod.snd z (hq y)
  exact (ha.add hb).unique hp (((hx.add hx).add hy).add hy) Valid.parallelogram

lemma charge_rotate (x : Ek k R) {D E : Classes R}
    (hr : Charge (rot.app x) (L2 k).cls D) (hx : Charge x (L2 k).cls E) : D = E :=
  (Charge.pull rot x hr).unique Valid.proper hx Valid.rotate

/-- Polarization of the theta charge. The diagonal on integral points
is the full charge; we divide by 2 below. -/
lemma charge_polar (h : IsFlatRing R) :
    ∃ b : RPt R →ₗ[ℚ] RPt R →ₗ[ℚ] Classes R, (∀ p p', b p p' = b p' p) ∧
      ∀ x, Charge x (L2 k).cls (b (RPt.of x) (RPt.of x)) := by
  obtain ⟨s⟩ := (Valid.basis (k := k))
  have hq (x : Ek k R) : ∃ D, Charge x (L2 k).cls D := by
    obtain ⟨e⟩ := nonempty_frame (L := L2 k) (x := x) h
    exact ⟨_, Charge.pay e (generates_basis s Valid.generated)⟩
  choose q hq using hq
  have hs := charge_parallelogram q hq
  have h0 : q 0 = 0 := by
    have ht := hs 0 0
    rw [add_zero, sub_zero] at ht
    linear_combination (norm := module) (-1/2 : ℚ) • ht
  obtain ⟨b, bc, bh⟩ := Rational.polarization q h0 hs
  exact ⟨b, bc, fun x => show Charge _ _ (b _ _) from (bh x).symm ▸ hq x⟩

variable [Good k] [Pieces k]

lemma pic_exists (h : IsFlatRing R) : ∃ b, Phi.PicSpec (R := R) b := by
  obtain ⟨b, bc, bh⟩ := charge_polar h
  refine ⟨(1/2 : ℚ) • b, ?_, ?_, ?_⟩
  · intro p p'
    exact congrArg ((1/2 : ℚ) • ·) (bc p p')
  · intro p D hD
    obtain ⟨s⟩ := (Valid.basis (k := k))
    have hs := generates_basis s Valid.generated
    obtain ⟨d, hd, x, hx, e, he⟩ := (lift_iff hs).mp hD
    have eq := (bh x).unique Valid.proper (Charge.pay e hs) rfl
    rw [hx, he, map_smul cl, ← Nat.cast_smul_eq_nsmul ℚ, map_smul b, LinearMap.smul_apply,
      map_smul] at eq
    change (1/2 : ℚ) • b p p = cl D
    rw [← inv_smul_smul₀ (show 2*(d:ℚ)^2 ≠ 0 by positivity) (cl D), ← eq,
      smul_smul (d:ℚ), smul_smul]
    congr 1
    field_simp
  · intro p
    suffices b (RPt.i p) (RPt.i p) = b p p from congrArg ((1/2 : ℚ) • ·) this
    obtain ⟨r, x, hx⟩ := RPt.frac p
    rw [hx, map_smul, RPt.i_of]
    simp only [map_smul, LinearMap.smul_apply]
    rw [charge_rotate x (bh _) (bh _)]

lemma pic_spec (h : IsFlatRing R) : Phi.PicSpec (Phi.picBil R) := by
  rw [Phi.picBil, dite_eq_left (pic_exists h)]
  exact (pic_exists h).choose_spec

lemma charge_pic (h : IsFlatRing R) (x : Ek k R) :
    Charge x (L2 k).cls ((2 : ℚ) • Phi.picBil R (RPt.of x) (RPt.of x)) := by
  obtain ⟨s⟩ := (Valid.basis (k := k))
  have hs := generates_basis s Valid.generated
  obtain ⟨e⟩ := nonempty_frame (L := L2 k) (x := x) h
  have hl : Phi.Lift (R := R) (RPt.of x) ((2 : ℚ)⁻¹ • cost e hs) := by
    refine (lift_iff hs).mpr ⟨1, by decide, x, (one_smul _ _).symm, e, ?_⟩
    simp
  rw [(pic_spec h).lift hl, map_smul, smul_inv_smul₀ (by norm_num)]
  exact Charge.pay ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
