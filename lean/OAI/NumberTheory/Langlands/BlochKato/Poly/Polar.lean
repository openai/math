module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.View
public import OAI.NumberTheory.Langlands.FRep.FRepOp
import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Forms with a multiplier
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Poly

open Function TensorProduct

variable {k G : Type} [Field k] [Group G]

structure Polar (X : FRep k G) (χ : G →* k) (s : k) where
  b : X →ₗ[k] X →ₗ[k] k
  swap : ∀ x y, b x y = s * b y x
  move : ∀ g x y, b (X.ρ g x) (X.ρ g y) = χ g * b x y

def Polar.ND {X : FRep k G} {χ : G →* k} {s : k} (p : Polar X χ s) : Prop := Injective p.b

def Polarizable (X : FRep k G) (χ : G →* k) (s : k) : Prop :=
  ∃ p : Polar X χ s, p.ND

variable {X Y : FRep k G} {χ ψ : G →* k} {s t : k}

namespace Polar

lemma nd_iff (p : Polar X χ s) :
    p.ND ↔ ∀ x, (∀ y, p.b x y = 0) → x = 0 := by
  simp [ND,injective_iff_map_eq_zero,LinearMap.ext_iff]

lemma ND.surjective {p : Polar X χ s} (h : p.ND) : Surjective p.b :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq ..).symm).mp h

def hom (p : Polar X χ s) : X.Hom (X.dual.twist χ) :=
  FRep.Hom.mk' _ _ p.b (fun g x => LinearMap.ext fun y => by
    change p.b (X.ρ g x) y = χ g * p.b x (X.ρ g⁻¹ y)
    rw [← p.move,← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl)

def pull (p : Polar X χ s) (f : Y.Hom X) : Polar Y χ s where
  b := p.b.compl₁₂ f.toLinearMap f.toLinearMap
  swap x y := p.swap _ _
  move g x y := by
    change p.b (f _) (f _) = _
    rw [f.comm,f.comm]
    exact p.move ..

def restrict {H : Type} [Group H] (p : Polar X χ s) (f : H →* G) :
    Polar (X.comp f) (χ.comp f) s :=
  ⟨p.b,p.swap,fun g => p.move (f g)⟩

end Polar

lemma Polarizable.iso (i : X.Iso Y) (h : Polarizable X χ s) : Polarizable Y χ s := by
  obtain ⟨p,h⟩ := h
  obtain ⟨f⟩ := i.symm
  refine ⟨p.pull f.toIntertwiningMap, (Polar.nd_iff _).mpr fun y k => f.injective ?_⟩
  rw [map_zero]
  refine (p.nd_iff.mp h) _ fun x => ?_
  obtain ⟨y',rfl⟩ := f.surjective x
  exact k y'

lemma Polarizable.dual (h : Polarizable X 1 s) : X.Iso X.dual := by
  obtain ⟨p,h⟩ := h
  rw [← X.dual.twist_one]
  exact ⟨p.hom.ofBijective ⟨h,h.surjective⟩⟩

lemma HasAlt.polar (h : HasAlt X χ) : Polarizable X χ (-1) := by
  obtain ⟨b,alt,nd,move⟩ := h
  have swap (x y) : b x y = -1 * b y x := by
    rw [neg_one_mul,← add_eq_zero_iff_eq_neg]
    simpa [add_comm,alt] using alt (x+y)
  exact ⟨⟨b,swap,move⟩,(Polar.nd_iff _).mpr nd⟩

lemma Polarizable.toAlt [CharZero k] (h : Polarizable X χ (-1)) : HasAlt X χ := by
  obtain ⟨p,h⟩ := h
  refine ⟨p.b,fun x => ?_,p.nd_iff.mp h,p.move⟩
  apply (mul_eq_zero.mp (show 2 * p.b x x = 0 from ?_)).resolve_left two_ne_zero
  rw [two_mul,add_eq_zero_iff_eq_neg]
  simpa using p.swap x x

/-- Check an additive identity on pure tensors in both arguments. -/
private lemma bilinear {V W : Type} [AddCommMonoid V] [AddCommMonoid W]
    [Module k V] [Module k W] {P : V ⊗[k] W → V ⊗[k] W → Prop}
    (zero : ∀ y, P 0 y) (add : ∀ x z y, P x y → P z y → P (x+z) y)
    (zero' : ∀ x, P x 0) (add' : ∀ x y z, P x y → P x z → P x (y+z))
    (tmul : ∀ a b c d, P (a ⊗ₜ b) (c ⊗ₜ d)) (x y) : P x y := by
  rw [← zero_add x]
  apply add 0 x y (zero y)
  induction x with
  | add => exact add _ _ _ ‹_› ‹_›
  | tmul =>
    rw [← zero_add y]
    apply add' _ 0 y (zero' _)
    induction y with
    | add => exact add' _ _ _ ‹_› ‹_›
    | tmul => exact tmul ..

lemma Polarizable.tensor (h : Polarizable X χ s) (j : Polarizable Y ψ t) :
    Polarizable (X.tensor Y) (χ * ψ) (s*t) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,j⟩ := j
  let e : X ⊗[k] Y ≃ₗ[k] (X ⊗[k] Y →ₗ[k] k) :=
    (TensorProduct.congr
      (.ofBijective p.b ⟨h,h.surjective⟩)
      (.ofBijective q.b ⟨j,j.surjective⟩)).trans
      (dualDistribEquiv k X Y)
  have eq (x y u v) : e (x ⊗ₜ y) (u ⊗ₜ v) = p.b x u * q.b y v :=
    mul_comm (q.b y v) (p.b x u)
  have swap : ∀ x y, e x y = (s*t) * e y x := by
    refine bilinear ?_ ?_ ?_ ?_ (fun x y u v => ?_)
    · simp
    · intros; rw [map_add, map_add, mul_add, LinearMap.add_apply]; congr 1
    · simp
    · intros; rw [map_add, map_add, LinearMap.add_apply, mul_add]; congr 1
    · rw [eq,eq,p.swap,q.swap]; ring
  have move : ∀ g x y, e ((X.tensor Y).ρ g x) ((X.tensor Y).ρ g y) = (χ*ψ) g * e x y := by
    intro g
    refine bilinear ?_ ?_ ?_ ?_ (fun x y u v => ?_)
    · simp
    · intros; simp only [map_add, LinearMap.add_apply,mul_add]; congr 1
    · simp
    · intros; simp only [map_add,mul_add]; congr 1
    · change e (_ ⊗ₜ _) (_ ⊗ₜ _) = _
      rw [eq,eq,p.move,q.move]; exact mul_mul_mul_comm ..
  exact ⟨⟨e.toLinearMap,swap,move⟩,e.injective⟩

variable {l : Type} [Field l]

lemma Polarizable.baseChange (h : Polarizable X χ s) [Algebra k l] :
    Polarizable (X.baseChange l) ((algebraMap k l).toMonoidHom.comp χ) (algebraMap k l s) := by
  obtain ⟨p,h⟩ := h
  let e : l ⊗[k] X ≃ₗ[l] (l ⊗[k] X →ₗ[l] l) :=
    ((LinearEquiv.ofBijective p.b ⟨h,h.surjective⟩).baseChange k l _ _).trans
      (isBaseChange ..).toDualBaseChange
  have eq (u x v y) : e (u ⊗ₜ x) (v ⊗ₜ y) = v * (u * algebraMap k l (p.b x y)) := by
    rw [show (v ⊗ₜ[k] y) = v • ((1:l) ⊗ₜ y) by simp [smul_tmul'],map_smul]
    exact congrArg (v * ·) ((isBaseChange ..).toDualBaseChange_tmul u (p.b x) y)
  have swap : ∀ x y, e x y = (algebraMap k l s) * e y x := by
    refine bilinear ?_ ?_ ?_ ?_ (fun u x v y => ?_)
    · simp
    · intros; simp only [map_add, LinearMap.add_apply,mul_add]; congr 1
    · simp
    · intros; simp only [map_add, LinearMap.add_apply,mul_add]; congr 1
    · rw [eq,eq,p.swap,map_mul]; ring
  have move : ∀ g x y, e ((X.baseChange l).ρ g x) ((X.baseChange l).ρ g y) =
      algebraMap k l (χ g) * e x y := by
    intro g
    refine bilinear ?_ ?_ ?_ ?_ (fun u x v y => ?_)
    · simp
    · intros; simp only [map_add, LinearMap.add_apply,mul_add]; congr 1
    · simp
    · intros; simp only [map_add,mul_add]; congr 1
    · change e (u ⊗ₜ _) (v ⊗ₜ _) = _
      rw [eq,eq,p.move,map_mul]; ring
  exact ⟨⟨e.toLinearMap,swap,move⟩,e.injective⟩

lemma Polarizable.map (h : Polarizable X χ s) (f : k →+* l) :
    Polarizable (X.map f) (f.toMonoidHom.comp χ) (f s) :=
  letI := f.toAlgebra
  h.baseChange

lemma Polarizable.map_one (h : Polarizable X 1 s) (f : k →+* l) :
    Polarizable (X.map f) 1 (f s) := by
  simpa using h.map f

end OAI.NumberTheory.Langlands.BlochKato.Poly
