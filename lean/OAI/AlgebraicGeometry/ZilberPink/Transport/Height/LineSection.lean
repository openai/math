module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Height.Restrict
public import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting


@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Port

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped TensorProduct

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
  {p : Port P} {d : ℕ+} {G : Type} [Group G] {F : Torsor P.A G}

open Curves Polynomial

variable {K : Type} [Field K]

lemma change {A J : Type} [CommRing A] [CommRing J] [Algebra A J]
    [Module.Finite A J] [Algebra.Etale A J]
    (L : Line K) (f : A →+* L.R) :
    ∃ (Y : Curves.Cover L) (g : J →+* Y),
      (∀ a, g (algebraMap A J a) = algebraMap _ _ (f a)) ∧
      ∀ y : L.R →+* K, Nat.card (Sol (y.comp f) J) = Nat.card (Sol y Y) := by
  let := f.toAlgebra
  refine ⟨{ carrier := L.R ⊗[A] J }, Algebra.TensorProduct.includeRight.toRingHom,
    ?_,fun y => Nat.card_congr Sol.tensorEquiv.symm⟩
  intro a
  exact (Algebra.TensorProduct.includeRight.commutes a).trans
    (IsScalarTower.algebraMap_apply A L.R _ a)

section
variable (p d) (σ : E →+* K) (h : K)

def cutPoly : K[X] :=
  p.A.value (C.comp σ) (C h * X ^ (d:ℕ)) (p.c + X ^ (d:ℕ))

lemma cutEval (z : K) :
    (p.cutPoly d σ h).eval₂ (.id K) z =
      p.A.value σ (h * z ^ (d:ℕ)) (p.c + z ^ (d:ℕ)) := by
  change eval₂RingHom _ _ (p.A.value ..) = _
  rw [Plane.map_value,map_add,map_mul,map_pow,p.map_c]
  rw [show (eval₂RingHom (RingHom.id K) z).comp (C.comp σ) = σ from RingHom.ext (by simp)]
  simp

lemma cut_zero : (p.cutPoly d σ h).eval₂ (.id K) 0 ≠ 0 := by
  rw [cutEval]
  simpa [d.pos.ne'] using (p.center d σ).ne_zero

def cut : Line K :=
  ⟨p.cutPoly d σ h,fun e => p.cut_zero d σ h (by rw [e]; exact eval₂_zero ..)⟩

lemma cut_unit :
    let L := p.cut d σ h
    IsUnit (p.A.value ((algebraMap K L.R).comp σ)
      (algebraMap K L.R h * L.t ^ (d:ℕ))
      (p.c + L.t ^ (d:ℕ))) := by
  intro L
  have H := L.d_unit
  change IsUnit (algebraMap K[X] L.R (p.A.value ..)) at H
  rw [Plane.map_value,← RingHom.comp_assoc, ← algebraMap_eq, ← IsScalarTower.algebraMap_eq,
    map_mul, ← IsScalarTower.algebraMap_apply,map_pow,map_add,map_pow,p.map_c] at H
  exact H

end

variable [IsAlgClosed K] [FiniteDimensional ℚ E]

lemma Cap.cut (c : p.Cap d F) (σ : E →+* K) (h : K) :
    ∃ (Y : Curves.Cover (p.cut d σ h)) (g : c.J →+* Y),
      Y.deg = Nat.card G ∧
      (∀ x, g (c.a (p.k d x)) = algebraMap K Y (σ x)) ∧
      g (c.a (p.s d)) = algebraMap K Y h * Y.t ^ (d:ℕ) ∧
      g (c.a (p.u d)) = Y.t := by
  let L := p.cut d σ h
  obtain ⟨Y,g,ga,deg⟩ := change (J := c.J) L (p.pt d _ _ _ (p.cut_unit d σ h))
  refine ⟨Y,g,?_,fun x => ?_,?_,?_⟩
  · obtain ⟨z,hz,hne⟩ : ∃ z, L.d.eval₂ (.id K) z ≠ 0 ∧ z ≠ 0 := by
      by_contra! h
      exact (mul_ne_zero L.ne (Polynomial.X_ne_zero (R := K)))
        (Polynomial.funext fun z => by
          rw [eval_mul,eval_X,eval_zero,mul_eq_zero]
          exact or_iff_not_imp_left.mpr (h z))
    rw [← Y.card_fiber hz, ← Nat.card_eq_fintype_card,
      Nat.card_congr (Y.fiberEquiv _ hz.isUnit), ← deg]
    apply c.card
    rw [key]
    split
    · rw [RingHom.comp_apply,pt_u]
      change IsUnit ((L.eval (.id K) z hz.isUnit) L.t)
      rw [show _ = z from L.eval_t ..]
      exact hne.isUnit
    · simp
  · rw [ga,pt_k,RingHom.comp_apply,← IsScalarTower.algebraMap_apply]
  · rw [ga,pt_s,map_mul,map_pow,← IsScalarTower.algebraMap_apply]; rfl
  · rw [ga,pt_u]; rfl

omit [FiniteDimensional ℚ E] in
lemma cut_origin (σ : E →+* K) (h : K)
    (Y : Curves.Cover (p.cut d σ h)) (hy : 0 < Y.deg) :
    Nonempty (Y.Fiber (.id K) 0) :=
  Fintype.card_pos_iff.mp (by rwa [Y.card_fiber (p.cut_zero d σ h)])

lemma Cap.origin (c : p.Cap d F) [Finite G] (σ : E →+* K) :
    Nonempty (Sol (p.pt d σ 0 0 (p.center d σ)) c.J) := by
  obtain ⟨Y,g,deg,k,s,u⟩ := c.cut σ 0
  obtain ⟨⟨y,hy⟩⟩ := cut_origin σ 0 Y (by rw [deg]; exact Nat.card_pos)
  change y.toRingHom Y.t = 0 at hy
  refine ⟨y.toRingHom.comp g, RingHom.congr_fun (show
    (y.toRingHom.comp g).comp c.a = _ from p.ext_B d (fun a => ?_) ?_ ?_)⟩
  · rw [pt_k,RingHom.comp_apply,RingHom.comp_apply,k]
    exact y.commutes _
  · rw [pt_s,RingHom.comp_apply,RingHom.comp_apply,s,map_zero,zero_mul,map_zero]
  · rw [pt_u,RingHom.comp_apply,RingHom.comp_apply,u,hy]

end OAI.AlgebraicGeometry.ZilberPink.Transport.Port
