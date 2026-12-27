module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KFloor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LawPairing

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open scoped commutatorElement

namespace AV

/-- Displacement forms and their transformation laws.

The value of c will come from pairing a Frobenius displacement with a
second lifted element. It carries information when f fixes μₙ and both
arguments have zero Kummer localization for f (are in `relators`);
the construction uses value zero otherwise. -/
structure LiftProfile (A : AV ℚ) (P : Biext A.toGS A.toGS) (n : ℕ) [NeZero n] where
  c : GalAbs ℚ → A.ShortMW n → A.ShortMW n → ZMod n
  locallyConstant : IsLocallyConstant c
  symm (f x y) : c f x y = c f y x
  add_left {f x y z} : x ∈ A.relators n f → y ∈ A.relators n f →
    c f (x+y) z = c f x z + c f y z
  conj (σ f x y) : c (σ*f*σ⁻¹) x y = (cycMod ℚ n σ : ZMod n) * c f x y
  /-- Corners shift by restriction. -/
  slide {f a} (hf : cycMod ℚ n f = 1) (ha : cycMod ℚ n a = 1) (h : A.AgreeParts n a 1)
      {x y} (hx : x ∈ A.relators n f) (hy : y ∈ A.relators n f) :
    c (a*f) x y = c f x y + c a x y ∧ c (f*a) x y = c f x y + c a x y
  comm (a b : (A.ρₙ n).ker) (ha : cycMod ℚ n a.val = 1) (hb : cycMod ℚ n b.val = 1) :
    A.AgreeParts n ⁅a.val,b.val⁆ 1 ∧
    ∀ x y, c ⁅a.val,b.val⁆ x y =
      P.eP n (A.translation n a x) (A.translation n b y) +
      P.eP n (A.translation n a y) (A.translation n b x)

namespace LiftProfile

variable {A : AV ℚ} {P : Biext A.toGS A.toGS} {n : ℕ} [NeZero n]
    (t : A.LiftProfile P n) {f : GalAbs ℚ}

theorem shift (a b : (A.ρₙ n).ker) (hf : cycMod ℚ n f = 1)
    (ha : cycMod ℚ n a.val = 1) (hb : cycMod ℚ n b.val = 1)
    {x y} (hx : x ∈ A.relators n f) (hy : y ∈ A.relators n f) :
    t.c (f * ⁅a.val,b.val⁆) x y = t.c f x y +
      (P.eP n (A.translation n a x) (A.translation n b y) +
      P.eP n (A.translation n a y) (A.translation n b x)) := by
  rw [(t.slide hf (by simp [commutatorElement_def]) (t.comm a b ha hb).1 hx hy).2,
      (t.comm a b ha hb).2]

theorem add_right {x y z} (hx : x ∈ A.relators n f) (hy : y ∈ A.relators n f) :
    t.c f z (x+y) = t.c f z x + t.c f z y := by
  rw [t.symm,t.add_left hx hy,t.symm _ x,t.symm _ y]

def right (f : GalAbs ℚ) (x : A.ShortMW n) : A.relators n f →ₗ[ZMod n] ZMod n :=
  (AddMonoidHom.mk' (fun y : A.relators n f => t.c f x y) (fun y z =>
    t.add_right y.property z.property)).toZModLinearMap n

def form (f : GalAbs ℚ) : A.relators n f →ₗ[ZMod n] A.relators n f →ₗ[ZMod n] ZMod n :=
  (AddMonoidHom.mk' (fun x : A.relators n f => t.right f x) (fun x y =>
    LinearMap.ext fun _ => t.add_left x.property y.property)).toZModLinearMap n

@[simp] theorem right_apply (x y) : t.right f x y = t.c f x y := rfl
@[simp] theorem form_apply (x y) : t.form f x y = t.c f x y := rfl

def Nondegenerate (f : GalAbs ℚ) : Prop :=
  ∀ x ∈ A.relators n f, (∀ y ∈ A.relators n f, t.c f x y = 0) → x = 0

def Wins (f : GalAbs ℚ) : Prop := A.TestOnto n f ∧ t.Nondegenerate f

theorem nondegenerate_iff :
    t.Nondegenerate f ↔ LinearMap.Nondegenerate (t.form f) := by
  constructor
  · intro h
    have hl : (t.form f).SeparatingLeft :=
      fun x e => Subtype.ext (h x x.property fun y hy => e ⟨y,hy⟩)
    exact ⟨hl, fun y e => hl y (fun x => (t.symm f y x).trans (e x))⟩
  · intro h x hx e
    exact congrArg Subtype.val (h.1 ⟨x,hx⟩ (fun y => e y y.property))

theorem nondegenerate_conj (σ f : GalAbs ℚ) :
    t.Nondegenerate (σ*f*σ⁻¹) ↔ t.Nondegenerate f := by
  simp [Nondegenerate,A.relators_conj,t.conj]

theorem wins_conj (σ f : GalAbs ℚ) : t.Wins (σ*f*σ⁻¹) ↔ t.Wins f := by
  rw [Wins,Wins,A.testOnto_conj,t.nondegenerate_conj]

theorem lc_nondegenerate : IsLocallyConstant t.Nondegenerate :=
  ((A.lc_relators n).prodMk t.locallyConstant).comp
    (fun p => ∀ x ∈ p.1, (∀ y ∈ p.1, p.2 x y = 0) → x = 0)

theorem lc_wins : IsLocallyConstant t.Wins :=
  ((A.lc_testOnto n).prodMk t.lc_nondegenerate).comp (fun p => p.1 ∧ p.2)

end LiftProfile
end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
