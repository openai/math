module

public import OAI.NumberTheory.Langlands.FiniteRS.Convergence
public import OAI.NumberTheory.Langlands.MGL.Frame
import OAI.NumberTheory.Langlands.MaxK

/-!
# The classical integrals, unequal ranks

See pu:integrals. We use j=0 in the unequal ranks.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS

open MeasureTheory.Langlands

open Filter _root_.MeasureTheory Matrix BZ MGL

variable {K : Type} {m l : ℕ}

section Algebra

variable [CommRing K]

/-- The matrix `[g,0,0; X,1,0; 0,0,1]`. -/
def stage (g : MGL m K) (X : Matrix (Fin l) (Fin m) K) : MGL (m+(l+1)) K :=
  ul (l+1) g * MGL.transpose (rad₂ m _ rfl (addRow X 0)ᵀ)

/-- Change of variables. -/
def sweep (X : Matrix (Fin l) (Fin m) K) (y : Fin m → K) :=
  (- (addRow X y)ᵀ) * (long (l+1) K).val


variable (X : Matrix (Fin l) (Fin m) K) (y : Fin m → K)

/-- Verify block entries. -/
lemma stage_mulVec (g : MGL m K) (v : Fin m → K) (z : Fin (l+1) → K) :
    (stage g X).val *ᵥ cat rfl v z = cat rfl (g.val *ᵥ v) (addRow X 0 *ᵥ v + z) := by
  rw [stage, ul_eq, Units.val_mul, ← mulVec_mulVec, val_transpose, mulVec_transpose,
    cat_vecMul_rad₂, vecMul_transpose, block₂_mulVec_cat, Units.val_one, one_mulVec]

lemma sweep_sep : sweep X y = sweep X 0 + sweep 0 y := by
  have e : addRow X y = addRow X 0 + addRow 0 y := by
    ext i j
    induction i using cat_cases (rfl (a := l+1)) <;> simp [addRow]
  rw [sweep, e, transpose_add, neg_add, Matrix.add_mul]; rfl

lemma sweep_zero : sweep (0 : Matrix (Fin l) (Fin m) K) 0 = 0 :=
  add_left_cancel ((sweep_sep 0 _).symm.trans (add_zero _).symm)

lemma sweep_fst : sweep X y *ᵥ fstVec (l+1) K = -y := by
  rw [sweep, ← mulVec_mulVec, long_fstVec, eLast_succ, neg_mulVec, mulVec_transpose,
    single_one_vecMul]
  rw [Matrix.row, addRow_last]

lemma pivot_sweep (g : MGL m K) :
    pivot (flip g) (sweep X 0) =
      flip (stage g X * block₂ m _ rfl (1,long (l+1) K)) := by
  have ht (a : MGL (m+(l+1)) K) : contragredient (MGL.transpose a) = a⁻¹ := rfl
  rw [pivot_flip, block₂_mul_rad₂, flip, flip, stage, map_mul contragredient (ul _ g * _),
    map_mul, ht, ← rad₂_neg, contragredient_block₂, sweep]
  simp only [mul_assoc, Units.val_one, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv,
    Matrix.mul_one, map_one, contragredient_long]

end Algebra

variable [NontriviallyNormedField K] [LocalFld K]
  (W : MGL (m+(l+1)) K → ℂ) (W' : MGL m K → ℂ)

/-- `I₀(s,W,W')` integrand. -/
def front (s : ℂ) (g : MGL m K) :=
  W (ul (l+1) g) * W' g * nu (s-(l+1)/2) g


/-- `I_l(1-s,R(diag(1,w)) W~,W'~)` integrand. -/
def back (s : ℂ) (p : MGL m K × Matrix (Fin l) (Fin m) K) :=
  RS.tilde W (stage p.1 p.2 * block₂ m _ rfl (1,long (l+1) K)) *
    RS.tilde W' p.1 * nu (1-s-(l+1)/2) p.1

section

variable [MeasurableSpace K] [BorelSpace K] (ψ : AddCharacter K) (μ : Measure (MGL m K))

abbrev backMeasure (l : ℕ) := μ.prod (matMeasure (Fin l) (Fin m) ψ.haar)

variable {W W'}
variable [IsUltrametricDist K]

def frontZ (W : MGL (m+(l+1)) K → ℂ) (W' : MGL m K → ℂ) :=
  cont rightHalf μ (front W W')

/-- Classic j=0 local functional equation. -/
structure ClassicFE (W : MGL (m+(l+1)) K → ℂ) (W' : MGL m K → ℂ) (γ : Mer) : Prop where
  right : ∀ᶠ s in rightHalf, Value μ (front W W') (frontZ μ W W') s
  left : ∀ᶠ s in leftHalf, Value (backMeasure ψ μ l) (back W W') (γ * frontZ μ W W') s
  rat : frontZ μ W W' ∈ rational (resCard K)

end

omit [LocalFld K] in
lemma continuous_sweep (X : Matrix (Fin l) (Fin m) K) : Continuous (sweep X) := by
  have h : Continuous (addRow X) := (vcatHomeo (b:=1) rfl _ K).continuous.comp
    (continuous_const.prodMk (continuous_pi (fun _ => continuous_id)))
  exact h.matrix_transpose.neg.matrix_mul continuous_const

variable [MeasurableSpace K] [BorelSpace K]

lemma preserving_sweep [IsUltrametricDist K] [Jacobian K] (ψ : AddCharacter K) :
    MeasurePreserving (Function.uncurry sweep)
      ((matMeasure (Fin l) (Fin m) ψ.haar).prod (Measure.pi fun _ => ψ.haar))
      (matMeasure _ _ ψ.haar) := by
  have h := Jacobian.right (long (l+1) K) (matMeasure (Fin m) _ ψ.haar)
  simp [leftFactor, detNorm_of_mem_maxK long_mem_maxK] at h
  have : (matMeasure (Fin m) (Fin (l+1)) ψ.haar).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : (matMeasure (Fin m) (Fin (l+1)) ψ.haar).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  exact h.comp ((Measure.measurePreserving_neg _).comp
    ((measurePreserving_matTranspose ..).comp (measurePreserving_addRow _)))

section
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {r : Measure Z} {s : ℂ} {z : Mer}

lemma equiv_prod_left [SFinite μ] [SFinite ν] [SFinite r] {F : X × Z → ℂ} {G : Y × Z → ℂ}
    (hF : Measurable F) (hG : Measurable G)
    (e : ∀ a, IntegralEquiv μ (fun x => F (x,a)) ν (fun y => G (y,a))) :
    IntegralEquiv (μ.prod r) F (ν.prod r) G :=
  let p := IntegralEquiv.measurePreserving Measure.measurePreserving_swap
    (hF.aestronglyMeasurable (μ:=μ.prod r))
  let q := IntegralEquiv.measurePreserving Measure.measurePreserving_swap
    (hG.aestronglyMeasurable (μ:=ν.prod r))
  p.trans ((IntegralEquiv.prod p.right q.right (ae_of_all _ e)).trans q.symm)

lemma Value.equiv {f : ℂ → X → ℂ} {g : ℂ → Y → ℂ}
    (h : Value μ f z s) (e : IntegralEquiv μ (f s) ν (g s)) : Value ν g z s :=
  ⟨e.integrable_iff.mp h.integrable,h.reg,h.eq.trans e.integral_eq⟩

lemma Value.slice [SFinite μ] [SFinite ν] {f : ℂ → X × Y → ℂ} {g : ℂ → X → ℂ}
    (h : Value (μ.prod ν) f z s) (e : ∀ x, (∫ y, f s (x,y) ∂ν) = g s x) :
    Value μ g z s := by
  constructor
  · rw [← funext e]; exact h.integrable.integral_prod_left
  · exact h.reg
  · rw [h.eq, integral_prod _ h.integrable, ← funext e]

end

variable [IsUltrametricDist K] {d : ℕ}
  {ψ : AddCharacter K} {μ : Measure (MGL m K)}
  {π : SmRep (MGL (m+d) K)} {τ : SmRep (MGL m K)} {W'}

/-- Flip the quotient variable. -/
lemma Tests.dual_equiv {W : MGL (m+d) K → ℂ} {Φ} (t : Tests ψ π τ W W' Φ)
    (hψ : ψ ≠ 1) (hμ : IsMeasure μ) (s : ℂ) :
    IntegralEquiv (dualMeasure ψ μ d) (dual W W' Φ s)
      (dualMeasure ψ μ d) (fun p => dual W W' Φ s (flip p.1,p.2)) := by
  have := hμ.sigmaFinite
  have hm := (t.dual_lc s).continuous.measurable
  exact equiv_prod_left hm
    (hm.comp ((continuous_flip.comp continuous_fst).prodMk continuous_snd).measurable)
    fun _ => (hμ.inv (hm.comp (measurable_id.prodMk measurable_const)) (t.dual_inv hψ s _)).symm
end OAI.NumberTheory.Langlands.FiniteRS
