module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.Gauge
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.ChartDefs

/-!
# Spectral bounds on a cylinder

Definitions for three-dimensional applications (on Euclidean
space, typically with some periodicities):
* the vertical scale of gauges;
* the low-pass projection by finite horizontal quadrature.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.VortexLayer.Spec

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Vertical gauge -/

section

def slice (f : R3 → E) (z : ℝ) (x : R2) : E := f (put x z)

def vdiff (d h : ℝ) (f : R3 → E) (x : R3) : E :=
  (d / h) • (f (x + h • ez) - f x)

/--
`(Vert w d q).Bounds f A`: each horizontal slice of `f` is bounded by `A` in `Hor w`,
including after vertical differences through order `q`, each scaled by `d` and
divided by step size. We use differences to avoid regularity assumptions, take
integrals etc. For smooth functions, the same bounds are equivalent to derivative
bounds.
-/
def Vert (w : Weight) (d : ℝ) : ℕ → Gauge R3
  | 0 => (Hor w).lift (fun z x => put x z) (fun j : Empty => j.elim) ⟨0⟩
      (fun y => ⟨_, _, put_hor y⟩)
  | q + 1 => (Vert w d q).lift (fun h : ℝ => fun x => x + h • ez)
      (fun h => ⟨0, h, d / h⟩) ⟨0⟩
      (fun y => ⟨0, y, by simp⟩)

variable {w : Weight} {d : ℝ} {q : ℕ} {A : ℝ} {f : R3 → E}

theorem vert_loss : (Vert w d q).loss = 2 ^ (q + 1) := by
  induction q with
  | zero =>
    rw [Vert]
    change (2 : ℝ) * 1 = _
    simp
  | succ q ih =>
    rw [Vert, pow_succ', ← ih]
    rfl

theorem vert_zero : (Vert w d 0).Bounds f A ↔ ∀ z, (Hor w).Bounds (slice f z) A := by
  rw [Vert]
  exact ⟨fun h => h.1, fun h => ⟨h, fun j => j.elim⟩⟩

private theorem vert_succ_aux :
    (Vert w d (q + 1)).Bounds f A ↔
      (∀ h : ℝ, (Vert w d q).Bounds (fun x => f (x + h • ez)) A) ∧
      (∀ h, (Vert w d q).Bounds (vdiff d h f) A) := by
  rw [Vert]
  change (_ ∧ ∀ h, (Vert w d q).Bounds
    (fun x => (d / h) • (f (x + h • ez) - f (x + (0 : ℝ) • ez))) A) ↔ _
  simp only [zero_smul, add_zero]
  rfl

theorem Gauge.Bounds.vert_shift (hf : (Vert w d q).Bounds f A) (y : R3) :
    (Vert w d q).Bounds (fun x => f (x + y)) A := by
  induction q generalizing f with
  | zero =>
    rw [vert_zero] at *
    intro z
    exact ((hf (z + y 2)).hor_shift (hor y)).congr fun x => by
      unfold slice
      congr 1
      exact (putCLM.map_add (x, z) (hor y, y 2)).trans (congrArg _ (put_hor y))
  | succ q ih =>
    rw [vert_succ_aux] at hf ⊢
    constructor
    · intro h
      exact (ih (hf.1 h)).congr fun x => congrArg f (add_right_comm ..)
    · intro h
      exact (ih (hf.2 h)).congr fun x => by
        dsimp [vdiff]
        rw [add_right_comm x y]

theorem vert_succ :
    (Vert w d (q + 1)).Bounds f A ↔
      (Vert w d q).Bounds f A ∧ ∀ h, (Vert w d q).Bounds (vdiff d h f) A := by
  rw [vert_succ_aux]
  exact and_congr_left' ⟨fun h => by simpa using h 0, fun h _ => h.vert_shift _⟩

theorem Gauge.Bounds.vert_le {q' : ℕ} (hf : (Vert w d q).Bounds f A) (hle : q' ≤ q) :
    (Vert w d q').Bounds f A := by
  induction q, hle using Nat.le_induction with
  | base => exact hf
  | succ q _ ih => exact ih (vert_succ.mp hf).1

theorem Gauge.Bounds.vert_slice (hf : (Vert w d q).Bounds f A) (z : ℝ) :
    (Hor w).Bounds (slice f z) A :=
  vert_zero.mp (hf.vert_le q.zero_le) z

theorem Gauge.Bounds.vert_diff (hf : (Vert w d (q + 1)).Bounds f A) (h : ℝ) :
    (Vert w d q).Bounds (vdiff d h f) A := (vert_succ.mp hf).2 h

theorem vert_trivial :
    (Vert Weight.trivial d 0).Bounds f A ↔ ∀ x, ‖f x‖ ≤ A :=
  ⟨fun hf => hf.norm_le, fun h =>
    vert_zero.mpr fun _ => hor_trivial.mpr fun _ => h _⟩

theorem vdiff_apply (d h : ℝ) (f : R3 → E) (x : R3) :
    vdiff d h f x = (d / h) • (f (x + h • ez) - f x) := rfl

theorem vdiff_slice (d h : ℝ) (f : R3 → E) (z : ℝ) (x : R2) :
    slice (vdiff d h f) z x = (d / h) • (slice f (z + h) x - slice f z x) := by
  dsimp [slice, vdiff]
  have : put x z + h • ez = put x (z + h) := by ext i; fin_cases i <;> simp
  rw [this]

theorem Gauge.Bounds.vert_rescale (hf : (Vert w d q).Bounds f A)
    {d' C : ℝ} (hC : 1 ≤ C) (hd : 0 < d) (hd' : |d'| ≤ C * d) :
    (Vert w d' q).Bounds f (C ^ q * A) := by
  induction q generalizing f with
  | zero => simpa only [vert_zero, pow_zero, one_mul] using hf
  | succ q ih =>
    have hA := hf.nonneg
    have hn : 0 ≤ C := zero_le_one.trans hC
    rw [pow_succ', mul_assoc]
    rw [vert_succ] at hf ⊢
    refine ⟨(ih hf.1).mono (le_mul_of_one_le_left (by positivity) hC), fun h => ?_⟩
    refine (((ih (hf.2 h)).csmul (d' / d)).congr ?_).mono ?_
    · intro x
      rw [vdiff_apply, vdiff_apply, smul_smul, ← mul_div_assoc, div_mul_cancel₀ _ hd.ne']
    · exact mul_le_mul_of_nonneg_right
        (by rwa [abs_div, abs_of_pos hd, div_le_iff₀ hd]) (by positivity)

theorem Gauge.Bounds.vert_shrink (hf : (Vert w d q).Bounds f A)
    {d' : ℝ} (hd' : 0 < d') (hle : d' ≤ d) : (Vert w d' q).Bounds f A := by
  simpa only [one_pow, one_mul] using hf.vert_rescale (d' := d') le_rfl
    (hd'.trans_le hle) (by rwa [abs_of_pos hd', one_mul])

end


open scoped Real RealInnerProductSpace

/-- Discrete quadrature rule. -/
structure Quadrature (s : Finset R2) where
  Index : Type
  [finiteIndex : Fintype Index]
  [nonemptyIndex : Nonempty Index]
  pt : Index → R2
  cancels : ∀ k ∈ s, k ≠ 0 → ∀ φ, ∑ i, wave k φ (pt i) = 0

attribute [instance] Quadrature.finiteIndex Quadrature.nonemptyIndex

theorem Quadrature.exists (s : Finset R2) : Nonempty (Quadrature s) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨{ Index := Unit, pt := 0, cancels := by simp }⟩
  | insert k s _ ih =>
    obtain ⟨q⟩ := ih
    -- Add a copy offset by half a wavelength.
    let h := (π / ‖k‖ ^ 2) • k
    refine ⟨{
      Index := Bool × q.Index
      pt := fun (b, i) => if b then q.pt i + h else q.pt i
      cancels := ?_
    }⟩
    intro l hl hn φ
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    change (∑ i, wave l φ (q.pt i + h)) + (∑ i, wave l φ (q.pt i)) = 0
    simp_rw [wave_shift]
    rcases Finset.mem_insert.mp hl with rfl | hl
    · have : ⟪l, h⟫ = π := by
        unfold h
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))]
      rw [this, add_comm π, ← Finset.sum_add_distrib]
      simp [wave, ← add_assoc]
    · rw [q.cancels l hl hn, q.cancels l hl hn, add_zero]

namespace Weight

open scoped Pointwise

def sums (w : Weight) : Finset R2 := by
  classical
  exact w.low + w.low

def quad (w : Weight) : Quadrature w.sums :=
  Classical.choice (Quadrature.exists _)

/-- Sampling a cosine coefficient. -/
def testCoeff (w : Weight) (k : R2) (φ : ℝ) (f : R2 → E) : E :=
  (Fintype.card w.quad.Index : ℝ)⁻¹ •
    ∑ i, wave k φ (w.quad.pt i) • f (w.quad.pt i)

def mode (w : Weight) (k : R2) (f : R2 → E) (x : R2) : E :=
  wave k 0 x • w.testCoeff k 0 f + wave k (π / 2) x • w.testCoeff k (π / 2) f

/-- Bound on projection cost and on cost of horizontal differentiation
after projection. -/
def size (w : Weight) : ℝ :=
  (1 + (w.low.card : ℝ)) * (1 + (w.low.sup nnnorm).toReal)

theorem one_le_size (w : Weight) : 1 ≤ w.size := by
  unfold size
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))

end Weight

/-- Horizontal low-pass projection by finite sampling.

Note we sum over all low frequencies, including both k and -k
(and no special case needed for 0). -/
def project (w : Weight) (f : R2 → E) (x : R2) : E :=
  ∑ k ∈ w.low, w.mode k f x

/-- Project in every horizontal slice. -/
def lowpass (w : Weight) (f : R3 → E) (x : R3) : E :=
  project w (slice f (x 2)) (hor x)

/-- Band-limited: fixed point of `lowpass`. -/
def Low (w : Weight) (f : R3 → E) : Prop := lowpass w f = f

end VorticityPreparation.VortexLayer.Spec

end

end OAI.MathematicalPhysics.NavierStokes
