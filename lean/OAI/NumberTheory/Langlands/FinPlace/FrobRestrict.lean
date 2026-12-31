module

public import OAI.NumberTheory.Langlands.PlacesFrobenius

/-!
Restriction of Frobenius through finite extensions.
Only equality of both base residue sizes is needed in the more general lemma.
-/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.FinPlace

variable {F K E L : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Field L] [NumberField L]

lemma isArithFrobAt_iff [Algebra F K] {σ : Gal(K/F)} {u : FinPlace K} {v : FinPlace F}
    (h : u.restrict (algebraMap F K) = v) :
    IsArithFrobAt (𝓞 F) σ u.asIdeal ↔ ∀ x : 𝓞 K, σ • x - x ^ v.q ∈ u.asIdeal := by
  subst v
  rw [q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rfl

lemma isArithFrobAt_restrict_of_q [Algebra F K] [Algebra E L] (f : K →+* L)
    {w : FinPlace L} {u : FinPlace K} (hu : w.restrict f = u)
    (hq : (w.restrict (algebraMap E L)).q = (u.restrict (algebraMap F K)).q)
    {τ : Gal(L/E)} {σ : Gal(K/F)} (he : ∀ x, τ (f x) = f (σ x))
    (hτ : IsArithFrobAt (𝓞 E) τ w.asIdeal) :
    IsArithFrobAt (𝓞 F) σ u.asIdeal := by
  subst u
  rw [isArithFrobAt_iff rfl, ← hq]
  intro x
  let g := RingOfIntegers.mapRingHom f
  have he' : g (σ • x) = τ • g x := Subtype.ext (he x).symm
  rw [mem_restrict, map_sub, map_pow, he']
  exact (isArithFrobAt_iff rfl).mp hτ _

variable [Algebra F K] [Algebra F L]

lemma isArithFrobAt_restrict (f : K →+* L) (hf : f.comp (algebraMap F K) = algebraMap F L)
    {w : FinPlace L} {u : FinPlace K} (hu : w.restrict f = u)
    {τ : Gal(L/F)} {σ : Gal(K/F)} (he : ∀ x, τ (f x) = f (σ x))
    (hτ : IsArithFrobAt (𝓞 F) τ w.asIdeal) :
    IsArithFrobAt (𝓞 F) σ u.asIdeal := by
  refine isArithFrobAt_restrict_of_q f hu ?_ he hτ
  rw [← hf, restrict_comp, hu]

lemma eq_arFrob_restrict [IsGalois F K] [IsGalois F L]
    (f : K →+* L) (hf : f.comp (algebraMap F K) = algebraMap F L)
    {w : FinPlace L} {u : FinPlace K} (hu : w.restrict f = u) (hr : u.ramIdx F = 1)
    {σ : Gal(K/F)} (he : ∀ x, w.arFrob F (f x) = f (σ x)) :
    σ = u.arFrob F :=
  arFrob_unique hr (isArithFrobAt_restrict f hf hu he (w.isArithFrobAt F))

end OAI.NumberTheory.Langlands.FinPlace
