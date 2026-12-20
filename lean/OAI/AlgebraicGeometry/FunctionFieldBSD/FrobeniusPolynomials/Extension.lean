module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.API
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart

import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Frobenius polynomials and base field extensions
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Polynomial

lemma charpoly_map_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {ℓ : ℕ} [Fact ℓ.Prime] [Module.Finite ℚ_[ℓ] (Tate.V A ℓ)]
    [Module.Finite ℚ_[ℓ] (Tate.V B ℓ)]
    (φ : A →+ B) (h : Function.Bijective (Tate.map ℓ φ))
    {f : A →+ A} {g : B →+ B} (e : ∀ x, φ (f x) = g (φ x)) :
    (Tate.map ℓ f).charpoly = (Tate.map ℓ g).charpoly := by
  let c := LinearEquiv.ofBijective _ h
  have hc : c.conj (Tate.map ℓ f) = Tate.map ℓ g := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := c.surjective y
    change c (Tate.map ℓ f (c.symm (c x))) = _
    rw [c.symm_apply_apply]
    exact Tate.map_comm ℓ e x
  rw [← hc, c.charpoly_conj]

lemma geo_pow {Ω : Type} [Field Ω]
    (q : ℕ) (σ : Ω →+* Ω) (hσ : ∀ x, (σ x)^q = x)
    (n : ℕ) (x : Ω) :
    ((σ^n) x)^(q^n) = x := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_one]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', pow_mul]
    exact (congrArg (·^(q^n)) (hσ _)).trans ih

section
variable {S : Scheme.{0}} {R : Type} [CommRing R]

lemma fixes_pow {x : S.pt R} {σ : R →+* R} (h : x.map σ = x) (n : ℕ) :
    x.map (σ^n) = x := by
  induction n with
  | zero => rw [pow_zero]; exact x.map_id
  | succ n ih =>
    rw [pow_succ']
    exact (x.map_map _ _).symm.trans (by rw [ih,h])

lemma pow_tate (G : AGp S) (ℓ : ℕ) [Fact ℓ.Prime]
    {x : S.pt R} (σ : R →+* R) (h : x.map σ = x) (n : ℕ) :
    Tate.map ℓ (G.map σ h) ^ n = Tate.map ℓ (G.map (σ^n) (fixes_pow h n)) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (Tate.map_id ℓ).symm.trans (congrArg (Tate.map ℓ)
      ((AddMonoidHom.ext (AGp.map_id (G := G))).symm.trans (AGp.map_congr (pow_zero σ).symm)))
  | succ n ih =>
    rw [pow_succ', ih, Module.End.mul_eq_comp, ← Tate.map_comp]
    apply congrArg
    apply AddMonoidHom.ext
    intro a
    rw [AddMonoidHom.comp_apply, AGp.map_map]
    exact DFunLike.congr_fun (AGp.map_congr (pow_succ' σ n).symm) a
end

variable {k k' : Type} [Field k] [Field k'] [Finite k] [Finite k']
variable {G : AGp (Sp k)} {G' : AGp (Sp k')}

theorem Result.roots_geo (r : Result G)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (i : k →+* Ω)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (σ : Ω →+* Ω) (hσ : ∀ x, (σ x)^Nat.card k = x)
    (e : ℚ_[ℓ] →+* ℂ) :
    letI := r.finiteV i ℓ hℓ
    (poly G).aroots ℂ =
      ((Tate.map ℓ (G.map σ (fixes_geo i σ hσ))).charpoly.map e).roots := by
  have := r.finiteV i ℓ hℓ
  rw [← r.geo i ℓ hℓ σ hσ, map_map,
      show e.comp (algebraMap ℚ ℚ_[ℓ]) = algebraMap ℚ ℂ from Subsingleton.elim _ _]

/-- Eigenvalues simply get raised to the extension degree. -/
theorem roots_extension [Available] (hg : G.Good) (hg' : G'.Good)
    {i : k →+* k'} (c : AGp.Cart (Sp.map i) G' G)
    (n : ℕ) (hc : Nat.card k' = Nat.card k ^ n) :
    (poly G').aroots ℂ = ((poly G).aroots ℂ).map (· ^ n) := by
  obtain ⟨ℓ, hp, hℓ⟩ := exists_ell k
  have hℓ' : (ℓ : k') ≠ 0 := by
    simpa using i.injective.ne hℓ
  let e := Arith.Local.stdEmb ℓ
  let j' := algebraMap k' (AlgebraicClosure k')
  let j := j'.comp i
  obtain ⟨σ, hσ⟩ := exists_geo j
  have hσ' : ∀ x, ((σ^n) x)^Nat.card k' = x := by rw [hc]; exact geo_pow _ σ hσ n
  have := (result hg).finiteV j ℓ hℓ
  have := (result hg').finiteV j' ℓ hℓ'
  have ej : (Sp.map i).pt (Sp.pt j') = Sp.pt j := by simp [Sp.map_pt, j]
  rw [(result hg').roots_geo j' ℓ hℓ' _ hσ' e, (result hg).roots_geo j ℓ hℓ σ hσ e,
      ← Spectral.roots_map_pow, pow_tate]
  congr 2
  exact charpoly_map_congr (c.pt ej).toAddMonoidHom
    (Tate.map_bijective ℓ (c.pt ej).bijective)
    (c.pt_map ej ej _ _ _)

theorem tr_extension [Available] (hg : G.Good) (hg' : G'.Good)
    {i : k →+* k'} (c : AGp.Cart (Sp.map i) G' G)
    (n : ℕ) (hc : Nat.card k' = Nat.card k ^ n) :
    (tr G' : ℂ) = (((poly G).aroots ℂ).map (· ^ n)).sum := by
  rw [(result hg').tr_eq, roots_extension hg hg' c n hc]

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
