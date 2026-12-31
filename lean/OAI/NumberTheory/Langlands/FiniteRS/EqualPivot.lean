module

public import OAI.NumberTheory.Langlands.FiniteRS.Classic

/-! # Pivot at equal rank -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open MeasureTheory.Langlands

open Filter _root_.MeasureTheory Matrix BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m : ℕ} {ψ : AddCharacter K} {π τ : SmRep (MGL m K)}
  {W W' : MGL m K → ℂ} {Φ : (Fin m → K) → ℂ}

lemma Value.reflect {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℂ → X → ℂ} {z : Mer} {s : ℂ} (h : Value μ f z (1-s)) :
    Value μ (fun u => f (1-u)) (Mer.reflect 1 z) s :=
  ⟨h.integrable,(Mer.reflect_mem_Reg ..).mpr h.reg,h.eq⟩

lemma prob_empty {ι κ X : Type} [Fintype ι] [Fintype κ] [IsEmpty (ι × κ)]
    [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    IsProbabilityMeasure (matMeasure ι κ μ) :=
  ⟨(measurePreserving_matUncurry ι κ μ).measure_preimage MeasurableSet.univ.nullMeasurableSet
    |>.trans (Measure.pi_empty_univ ..)⟩

omit [LocalFld K] [IsUltrametricDist K] in
lemma pivot_zero (g : MGL m K) (A : Matrix (Fin m) (Fin 0) K) :
    pivot g A = g := by
  rw [← flip_flip g, pivot_flip, ul, embedUL_refl, Subsingleton.elim (long ..) 1,
    Subsingleton.elim A 0, rad₂_zero, mul_one, show ((1,1) : MGL m K × MGL 0 K) = 1 from rfl,
    map_one, mul_one]

omit [IsUltrametricDist K] in
lemma primal_equal :
    primal (d:=0) W W' Φ = RS.ieqFn W W' Φ := by
  ext s g
  rw [primal, RS.ieqFn, embedUL_refl]
  simp

variable [MeasurableSpace K] [BorelSpace K] {μ : Measure (MGL m K)}


lemma Tests.dual_equal (t : Tests (d:=0) ψ π τ W W' Φ) (hψ : ψ ≠ 1)
    (hμ : IsMeasure μ) {z : Mer} {s : ℂ}
    (h : Value (dualMeasure ψ μ 0) (dual W W' Φ) z (1-s)) :
    Value μ (primal (d:=0) (RS.tilde W) (RS.tilde W') Φ) (Mer.reflect 1 z) s := by
  have := hμ.sigmaFinite
  have : IsProbabilityMeasure (matMeasure (Fin m) (Fin 0) ψ.haar) := prob_empty _
  have v : Value (dualMeasure ψ μ 0) (fun s p => dual W W' Φ (1-s) (flip p.1,p.2))
      (Mer.reflect 1 z) s := h.reflect.equiv (t.dual_equiv hψ hμ (1-s))
  rw [primal_equal]
  apply v.slice
  intro g
  simp [dual, pivot_zero, columnTest_flip, nu_flip, RS.ieqFn, RS.tilde,
    show long _ K * contragredient g = flip g from rfl]

lemma Tests.dual_equalZ (t : Tests (d:=0) ψ π τ W W' Φ) (hψ : ψ ≠ 1)
    (hμ : IsMeasure μ) {z : Mer}
    (h : ∀ᶠ s in leftHalf, Value (dualMeasure ψ μ 0) (dual W W' Φ) z s) :
    primalZ (d:=0) μ (RS.tilde W) (RS.tilde W') Φ = Mer.reflect 1 z :=
  cont_eq right_neBot (((right_reflect 1).eventually h).mono fun _ => t.dual_equal hψ hμ)

section Adjacent

variable {V : MGL (m+1) K → ℂ}

omit [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K] in
lemma front_adj : front V W = RS.iadjFn V W := by
  ext s g
  rw [front, RS.iadjFn, Nat.cast_zero, zero_add (1:ℂ)]

omit [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K] in
private lemma stage_adj (g : MGL m K) (X : Matrix (Fin 0) (Fin m) K) :
    stage g X = ul 1 g := by
  have hz : addRow X 0 = 0 := by
    ext i j
    rw [show i = Fin.last 0 by omega, addRow_last]
    rfl
  rw [stage, hz, transpose_zero, rad₂_zero, MGL.transpose_one, mul_one]

omit [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K] in
lemma long_single : long 1 K = 1 := by
  rw [long, Subsingleton.elim Fin.revPerm 1, map_one]

omit [IsUltrametricDist K] in
lemma back_adj (hμ : IsMeasure μ) {z : Mer} {s : ℂ}
    (h : Value (backMeasure ψ μ 0) (back V W) z (1-s)) :
    Value μ (RS.iadjFn (RS.tilde V) (RS.tilde W)) (Mer.reflect 1 z) s := by
  have := hμ.sigmaFinite
  have : IsProbabilityMeasure (matMeasure (Fin 0) (Fin m) ψ.haar) := prob_empty _
  rw [← front_adj]
  apply h.reflect.slice
  intro g
  have e : block₂ m (0+1) rfl (1,long (0+1) K) = 1 := by
    rw [long_single, Prod.mk_one_one, map_one]
  simp only [back, stage_adj, e, mul_one, sub_sub_cancel, integral_const,
    probReal_univ, one_smul]
  rfl

end Adjacent
end OAI.NumberTheory.Langlands.FiniteRS
