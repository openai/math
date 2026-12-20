module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget
import OAI.NumberTheory.Transcendence.MixedTate.AV.Division
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Tame multiplication over arbitrary base

The étale tangent argument for a field in `OAI.NumberTheory.Transcendence.MixedTate.AV.Division` works
pointwise over arbitrary base.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme} {n : ℕ}

lemma division_etale (A : AGp S) [Smooth A.alg.π] (h : IsUnit (n : Γ(S, ⊤))) :
    Etale (n : A.End).alg.hom := by
  rw [Scheme.Hom.etale_iff_forall_etaleAt]
  intro x
  let s := A.alg.π.pt (A.alg.X.ptOs x)
  let y : A.pt s := A.mkPt _ rfl
  have supp : y.val.support = x := Scheme.pt.support_ptOs _
  rw [← supp, Hom.etaleAt_iff]

  let R := A.alg.X.Os x
  let e : Γ(S, ⊤) →+* R := (s.hom.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom).hom
  have hr : IsUnit (n : R) := by simpa using h.map e
  simpa [Nat.cast_smul_eq_nsmul] using! hr.smul_bijective (β := A.Lie s)

lemma AbVar.division {A : AGp S} (hA : A.AbVar) (h : IsUnit (n : Γ(S, ⊤))) :
    IsFinite (n : A.End).alg.hom ∧ Etale (n : A.End).alg.hom ∧
    Surjective (n : A.End).alg.hom := by
  obtain ⟨⟨_, _⟩, _⟩ := hA
  have he := A.division_etale h
  have := etale_to_locallyQuasiFinite (n : A.End).alg.hom
  have : IsProper ((n : A.End).alg.hom ≫ A.alg.π) := by
    rw [SFT.Hom.over]
    exact IsProjective.isProper _
  have := IsProper.of_comp (n : A.End).alg.hom A.alg.π
  exact ⟨.of_isProper_of_locallyQuasiFinite _, he, Hom.surjective_of_open _⟩

end OAI.NumberTheory.Transcendence.AGp
