module

public import OAI.NumberTheory.Langlands.GMMatrix
public import OAI.NumberTheory.Langlands.LAG.CompactAPI
public import Mathlib.LinearAlgebra.Semisimple
import OAI.NumberTheory.Langlands.GM.Class
import OAI.NumberTheory.Langlands.GM.Transport

/-! # Semisimple conjugacy over the coefficient field -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

set_option autoImplicit false

open GM Module LAG

private theorem reflect {G H : Type} [Group G] [Group H] (e : G ≃* H)
    {x y : G} (h : IsConj (e x) (e y)) : IsConj x y := by
  obtain ⟨a,h⟩ := isConj_iff.mp h
  obtain ⟨a,rfl⟩ := e.surjective a
  exact isConj_iff.mpr ⟨a, e.injective (by rwa [map_mul,map_mul,map_inv])⟩

variable {n : Type} [Fintype n] [DecidableEq n] [CompactAPI]

private theorem complex {G : Subgroup (Gl n ℂ)}
    (hc : ZClosed ℂ (G : Set (Gl n ℂ))) (hs : (taut G).Semisimple)
    {x y : G} (hx : End.IsSemisimple ((taut G).ρ x)) (hy : End.IsSemisimple ((taut G).ρ y))
    (h : ∀ X : FRep ℂ G, X.Algebraic → X.char x = X.char y) : IsConj x y := by
  obtain ⟨b,hb⟩ := exists_placed hc hs
  let J := changeGrp G b
  let f : G ≃* J := G.equivMapOfInjective _ (MulAut.conj b).injective
  have rf : Regular ℂ f := regular_subtype_iff.mpr
    (((regular_const (y := b)).mul regular_subtype_val).mul regular_const)
  let j : taut G ≃ₗ[ℂ] taut J :=
    LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (n → ℂ)
      (Matrix.GeneralLinearGroup.toLin b)
  have ss (z : G) : End.IsSemisimple ((taut G).ρ z) ↔ End.IsSemisimple ((taut J).ρ (f z)) := by
    apply j.isSemisimple_iff
    change Matrix.toLin' b.val ∘ₗ Matrix.toLin' z.val.val =
      Matrix.toLin' (f z).val.val ∘ₗ Matrix.toLin' b.val
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
    exact congrArg (fun g : Gl n ℂ => Matrix.toLin' g.val)
      (show b * z.val = b * z.val * b⁻¹ * b by simp)
  exact reflect f (hb.conj ((ss x).mp hx) ((ss y).mp hy)
    (fun X hX => h _ (hX.comp f.toMonoidHom rf)))

theorem separate {k : Type} [Field k] [CharZero k]
    (i : k ≃+* ℂ) {G : Subgroup (Gl n k)}
    (hc : ZClosed k (G : Set (Gl n k))) (hs : (taut G).Semisimple)
    {x y : G} (hx : End.IsSemisimple ((taut G).ρ x)) (hy : End.IsSemisimple ((taut G).ρ y))
    (h : ∀ X : FRep k G, X.Algebraic → X.char x = X.char y) : IsConj x y := by
  have a := Across.image i G
  apply reflect a.equiv
  refine complex (a.closed hc) (a.semisimple hs)
    (semisimple_matrix_map i.toRingHom hx) (semisimple_matrix_map i.toRingHom hy) ?_
  intro X hX
  have e := h _ (a.symm.algebraic hX)
  rw [a.symm.char,a.symm.char] at e
  exact i.symm.injective e

end OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse
