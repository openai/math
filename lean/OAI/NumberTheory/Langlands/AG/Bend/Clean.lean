module

public import OAI.NumberTheory.Langlands.AG.EStamp.StampOps
public import OAI.NumberTheory.Langlands.AG.QCFlat
public import OAI.NumberTheory.Langlands.AG.QC.FpqcGlue
public import OAI.NumberTheory.Langlands.AG.CArt.Sharp

/-!
# A criterion for sharpness via factorization
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Bend

open Space

variable {k : Type} [Field k]
variable {X Y : Space k} {A B : CommAlgCat.{0} k}

variable {G : GD X} {H : GD Y} (s : EStamp G)

def Factors (x : X A) := ∃ B, ∃ y : X B, s.SharpAt y ∧ ∃ ψ, X.map ψ y = x

/-- For sharpness it suffices to factor points, fpqc locally, through a
sharp point (which need not be flat). -/
lemma sharp (h : ∀ {A} (x : X A), FLocal A fun φ => Factors s (X.map φ x)) : s.Sharp := by
  intro A x hx m n en
  apply QC.eq_of_fLocal
  refine (h x).bind ?_
  rintro C a ⟨B, y, hy, b, e⟩
  let Z := pb (ofPoint x) (ofPoint y)
  have hf := hx.pb_snd (ofPoint y)
  have : IsScheme Z := hf.representable.scheme
  let z : Z C := ⟨(a,b), e.symm⟩
  refine (zar_factors_chart z).fpqc.mono ?_
  rintro D c ⟨R, r, hr, ψ, ep⟩
  let φ : A ⟶ R := r.val.1
  have ee : φ ≫ ψ = a ≫ c := congrArg (fun t => t.val.1) ep
  have hs : s.SharpAt (X.map φ x) := by
    rw [show X.map φ x = X.map r.val.2 y from r.property]
    exact CArt.sharp_flat hy (hf.onCharts r hr)
  rw [← ee]
  have eψ : X.map ψ (X.map φ x) = X.map (φ ≫ ψ) x := (X.map_comp ..).symm
  rw [← QC.map_map _ φ ψ rfl eψ, ← QC.map_map _ φ ψ rfl eψ]
  congr 1
  apply hs
  rw [QC.Hom.naturality, en, QC.Hom.naturality]

end Bend
end OAI.NumberTheory.Langlands.AG
