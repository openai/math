module

public import OAI.NumberTheory.Langlands.Labelled
public import OAI.NumberTheory.Langlands.Numbers
import OAI.NumberTheory.Langlands.CMComparison
import OAI.NumberTheory.Langlands.PComparison
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.FieldTheory.Langlands.Fixed

/-!
# Consequences of recovery

Even a single prime of recovery suffices for descent, comparison and conjugate symmetry
(under the relevant hypotheses there).
-/

public section

namespace OAI.NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]

local notation "k" => QpBar p

lemma FinPlace.exists_comparison (v : FinPlace F) (τ : F →+* k) :
    ∃ P : k →+* QpBar v.p.val, τ ∈ v.labelFiber P := by
  obtain ⟨σ, hσ⟩ := v.labelFiber_nonempty (RingHom.id _) rfl
  have := countable_numberField F
  obtain ⟨i, hi⟩ := exists_padic_comparison τ σ
  exact ⟨i.toRingHom, (v.mem_labelFiber ..).mpr (fun x ↦ by
    change ‖i _‖ = _
    rw [hi]
    exact (v.mem_labelFiber ..).mp hσ x)⟩

variable [PeriodRings]
variable {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar p') (AbsGal F)}
variable {v : FinPlace F}

namespace FRep.LabelledAt

open FieldTheory.Langlands


lemma descent (hx : X.LabelledAt v)
    (hm : ∀ x ∈ X.aFrobRoots v, x ∈ maximalCM k)
    {τ τ' : F →+* k} (h : ∀ x ∈ maximalCM F, τ x = τ' x) :
    X.ht τ = X.ht τ' := by
  obtain ⟨g, hg, he⟩ := exists_fixedCM_padic τ τ' h
  obtain ⟨P, hP⟩ := v.exists_comparison τ'
  let Q := P.comp g.toRingHom
  have hQ : τ ∈ v.labelFiber Q := (v.mem_labelFiber ..).mpr fun x ↦ by
    change ‖P (g _)‖ = _
    rw [he]
    exact (v.mem_labelFiber ..).mp hP x
  apply Multiset.map_injective (Int.cast_injective (α := ℝ))
  rw [← hx.roots rfl _ hQ, ← hx.roots rfl _ hP]
  exact Multiset.map_congr rfl fun x hx ↦ congrArg (padSlope v.q P) (hg x (hm x hx))

lemma compare (hx : X.LabelledAt v) (hy : Y.LabelledAt v)
    {i : AlgClosure ℚ →+* k} {j : AlgClosure ℚ →+* QpBar p'}
    (h : SameRoots i j (X.aFrobRoots v) (Y.aFrobRoots v))
    (τ : F →+* AlgClosure ℚ) :
    X.ht (i.comp τ) = Y.ht (j.comp τ) := by
  obtain ⟨P, hP⟩ := v.exists_comparison (j.comp τ)
  have := countable_of_isAlgebraic ℚ (AlgClosure ℚ)
  obtain ⟨Q, he⟩ := exists_padic_comparison i (P.comp j)
  have hQ : i.comp τ ∈ v.labelFiber Q.toRingHom := (v.mem_labelFiber ..).mpr fun x ↦ by
    change ‖Q (i _)‖ = _
    rw [he]
    exact (v.mem_labelFiber ..).mp hP x
  apply Multiset.map_injective (Int.cast_injective (α := ℝ))
  obtain ⟨s, hs, hs'⟩ := h
  rw [← hx.roots rfl _ hQ, ← hy.roots rfl _ hP, ← hs, ← hs',
    Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ ↦
    congrArg (fun y ↦ -Real.log ‖y‖ / Real.log v.q) (he x)

omit [PeriodRings] in
private lemma comparison_equiv (i : k →+* ℂ) :
    ∃ j : k ≃+* ℂ, ∀ (τ : F →+* k) x, j (τ x) = i (τ x) := by
  let f : AlgClosure ℚ →+* k := (IsAlgClosed.lift (R := ℚ)).toRingHom
  have := countable_of_isAlgebraic ℚ (AlgClosure ℚ)
  obtain ⟨j, hj⟩ := exists_padic_complex_comparison f (i.comp f)
  refine ⟨j, fun τ x ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := (embComp_bijective F f).2 τ
  exact hj _

lemma conjugate (hx : X.LabelledAt v) {w : ℤ}
    (hw : ∀ x ∈ X.aFrobRoots v, HasAllNorm x ((v.q : ℝ) ^ ((w : ℝ) / 2)))
    (i : k →+* ℂ)
    {τ τ' : F →+* k} (h : ∀ x, i (τ' x) = star (i (τ x))) :
    X.ht τ' = (X.ht τ).map (w - ·) := by
  obtain ⟨j, hj⟩ := comparison_equiv (F := F) i
  have he (x) : conjugationOf j (τ x) = τ' x :=
    j.injective (by rw [apply_conjugationOf, hj, hj, h]; rfl)
  obtain ⟨P, hP⟩ := v.exists_comparison τ'
  let Q := P.comp (conjugationOf j).toRingHom
  have hQ : τ ∈ v.labelFiber Q := (v.mem_labelFiber ..).mpr fun x ↦ by
    change ‖P (conjugationOf j _)‖ = _
    rw [he]
    exact (v.mem_labelFiber ..).mp hP x
  apply Multiset.map_injective (Int.cast_injective (α := ℝ))
  rw [Multiset.map_map, show (Int.cast (R := ℝ)) ∘ (w - ·) =
      ((w : ℝ) - ·) ∘ Int.cast from funext fun _ ↦ Int.cast_sub ..,
    ← Multiset.map_map, ← hx.roots rfl _ hP, ← hx.roots rfl _ hQ, Multiset.map_map]
  exact Multiset.map_congr rfl fun x hx ↦ eq_sub_of_add_eq
    ((hw x hx).add_conjugate_slope_weil v.one_lt_q j P (padSlope_q v rfl P) (apply_conjugationOf ..))

end FRep.LabelledAt
end OAI.NumberTheory.Langlands
