module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Trunc
public import OAI.NumberTheory.Langlands.BlochKato.TP.Projector.Glue

/-!
# Projector gluing clock for packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum

variable {R : Type} [CommRing R] (A : Spectrum R)

/-- The projector-gluing clock on the through-one ring. -/
def clock : Projector.Clock A.Trunc where
  cut := A.onTrunc.cut
  one x := Trunc.ext x.below
  twice _ _ x := A.onTrunc.cut_cut _ _ x
  delay ha hb _ _ hx hy := A.onTrunc.mul_above_nonneg ha.le hb.le hx hy
  left ha _ hx y := by
    simpa only [add_zero] using A.onTrunc.mul_above_nonneg ha.le le_rfl hx
      (A.onTrunc.cut_nonpos le_rfl y)
  right ha _ hy x := by
    simpa only [zero_add] using A.onTrunc.mul_above_nonneg le_rfl ha.le
      (A.onTrunc.cut_nonpos le_rfl x) hy

@[simp] theorem clock_cut (r : ℝ) : A.clock.cut r = A.onTrunc.cut r := rfl

open Projector Projector.Clock

variable {d ι : Type} [Fintype d] [DecidableEq d]

theorem clock_matrix_cut_eq_zero {γ : ℝ} {h : Matrix d d A.Trunc} :
    A.clock.matrix.cut γ h = 0 ↔ ∀ j k, A.Above γ (h j k).val := by
  constructor
  · intro hz j k
    exact congrArg Trunc.val (A.clock.matrix_entry_zero hz j k)
  · exact fun hz => Matrix.ext fun j k => Trunc.ext (hz j k)

/-- Matrix glue in through-one truncation, with entrywise ambient constraints.
`step` can use the additional fact that the interpoland itself has high support. -/
theorem clock_glue {γ : ℝ} (F : AddSubgroup R) (K : ι → AddSubgroup R)
    (cf : ∀ a x, x ∈ F → A.cut a x ∈ F)
    (ck : ∀ i a x, x ∈ K i → A.cut a x ∈ K i)
    (p : Matrix d d A.Trunc) (q : ι → Matrix d d A.Trunc)
    (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hpq : ∀ i, Same p (q i)) (hd : ∀ i, A.clock.matrix.cut γ (p - q i) = 0)
    (step : ∀ h : Matrix d d A.Trunc,
      (∀ j k, (h j k).val ∈ F) → A.clock.matrix.cut γ h = 0 →
      ∀ j k, (∀ i, A.Above γ (interpoland p (q i) h j k).val) →
        Interpolates F K (fun i => (interpoland p (q i) h j k).val)) :
    ∃ h : Matrix d d A.Trunc, (∀ j k, (h j k).val ∈ F) ∧
      A.clock.matrix.cut γ h = 0 ∧
      ∀ i, ∃ y : Matrix d d A.Trunc, (∀ j k, (y j k).val ∈ K i) ∧
        A.clock.matrix.cut γ y = 0 ∧ p - adjust p h = q i + adjust (q i) y := by
  apply A.clock.matrix.glue (F.comap A.truncVal).matrix
    (fun i => ((K i).comap A.truncVal).matrix) _ _ p q hγ hγ' hpq hd
  · intro h hf hz
    refine Interpolates.matrix fun j k => ?_
    let v i := interpoland p (q i) h j k
    obtain ⟨x, hx, hy⟩ := step h hf hz j k (fun i => A.clock_matrix_cut_eq_zero.mp
      (A.clock.matrix.through_interpoland hγ (hd i) hz) j k)
    refine ⟨A.truncate x, cf 1 x hx, fun i => ?_⟩
    change ((v i).val - A.cut 1 x) ∈ K i
    rw [← (v i).below.eq, ← map_sub]
    exact ck i 1 _ (hy i)
  · exact Closed.matrix fun a _ _ _ => cf a _
  · exact fun i => Closed.matrix fun a _ _ _ => ck i a _

end OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum
