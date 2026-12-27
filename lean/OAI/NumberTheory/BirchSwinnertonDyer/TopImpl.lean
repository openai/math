module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.RawPeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.InflateSing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Interval

/-!
# Volume expressions and classes
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.Plate BSD.Plate.Sing
open scoped BSD.Common.Analytic TensorProduct
open AlgebraicGeometry

variable {d : ℕ}
local notation "q" => qbarComplex.toRingHom

namespace BSD.Plate.QP

/-- Top degree classes have representatives which are regular multiples of
a volume form, on an affine. -/
lemma volume_span (X : QP ℂ) [X.space.Aff]
    [SmoothOfRelativeDimension d X.space.scheme.hom]
    (V : (X.scene (.id ℂ)).Form)
    (rep : ∃ v : X.space.DExpr d, V = X.ink (.id ℂ) v)
    (hnz : ∀ y, V y ≠ 0)
    (w : Betti (X.pt (.id ℂ)) ℂ) (hw : (Betti (X.pt (.id ℂ)) ℂ).Deg d w) :
    ∃ f : X.space.Func, (X.scene (.id ℂ)).period (fun y => X.space.eval y f • V y) = w := by
  obtain ⟨e, _, rfl⟩ := exists_period_ink X w hw
  obtain ⟨f, hf⟩ := X.volume_multiple _ V rep hnz e
  exact ⟨f, congrArg _ hf⟩

end BSD.Plate.QP

namespace BSD.P6.PoGeo.U.Impl

variable (g : Poly (Fin d) Qbar)

private lemma exists_mem_D (f : Reg g) :
    ∃ x ∈ ((U g).realizeN (.id Qbar) d).D,
      (Sing.inflateN ((U g).pt q) ℂ d x).val =
        ((U g).scene q).period (form g q f) := by
  refine (QP.period_ink_Qbar (U g) _).mp ⟨(omega g).scale f, ?_, ?_⟩
  · exact Common.Sch.DExpr.closed_top _
  · rw [form_eq]

private def val (f : Reg g) : ℂ ⊗[ℚ] ((Betti ((U g).pt q) ℚ).slice d) :=
  (exists_mem_D g f).choose

private lemma inflate_val (f : Reg g) :
    (Sing.inflateN ((U g).pt q) ℂ d (val g f)).val =
      ((U g).scene q).period (form g q f) :=
  (exists_mem_D g f).choose_spec.2

noncomputable def top :
    Reg g →ₛₗ[q] ℂ ⊗[ℚ] ((Betti ((U g).pt q) ℚ).slice d) where
  toFun := val g
  map_add' f h := by
    apply inflateN_injective ((U g).pt q)
    apply Subtype.ext
    rw [map_add, inflate_val, form_add, map_add, ← inflate_val, ← inflate_val]; rfl
  map_smul' c f := by
    apply inflateN_injective ((U g).pt q)
    apply Subtype.ext
    rw [map_smul, inflate_val, form_smul, map_smul, ← inflate_val]; rfl

lemma inflate_top (f : Reg g) :
    (Sing.inflateN ((U g).pt q) ℂ d (top g f)).val =
      ((U g).scene q).period (form g q f) :=
  inflate_val g f

lemma top_mem (f) : top g f ∈ ((U g).realizeN (.id Qbar) d).D :=
  (exists_mem_D g f).choose_spec.1

lemma top_diff (i f) : top g (diff g i f) = 0 := by
  apply inflateN_injective ((U g).pt q)
  rw [map_zero]
  apply Subtype.ext
  rw [inflate_top]
  cases d with
  | zero => exact i.elim0
  | succ d =>
    obtain ⟨b,hb,h⟩ := form_diff g q i f
    rw [← h, Stage.period_d _ hb]; rfl

lemma top_surj : ∀ x ∈ ((U g).realizeN (.id Qbar) d).D, ∃ f, top g f = x := by
  intro x hx
  obtain ⟨e, _, he⟩ := (QP.period_ink_Qbar (U g) _).mpr ⟨x,hx,rfl⟩
  obtain ⟨f,hf⟩ := (U g).ink_top_span q (omega g) (alt_omega_ne_zero g) e
  use f
  apply inflateN_injective ((U g).pt q)
  apply Subtype.ext
  rw [inflate_top, form_eq, hf]
  exact he

end BSD.P6.PoGeo.U.Impl

end OAI.NumberTheory.BirchSwinnertonDyer
