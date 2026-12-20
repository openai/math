module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.SlotDefs
import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Axis

/-!
# Detection using just the W marks

Trade Y order for W order via the meromorphic unit y/w.
-/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open BFlag Surf Jet

variable {k : Type} [Field k] {d n : ℕ}

private lemma trade {M : ℤ} (r : ℕ) {z z' : Jet k (Mark d) n}
    (hz : z.Hor (-M)) (hw : (lamp .W * z).Hor (2*r - M))
    (e : prodAxis ^ r * z' = axis .Y ^ (2*r) * z) :
    z'.Hor (r - M) := by
  suffices (prodAxis ^ r * z').Hor (2*r - M) from
    ((hor_prodAxis_pow_mul r _).mp this).mono (by omega)
  have split : z = lamp .Y * z + lamp .W * z := by rw [← add_mul, lamp_Y_add_W, one_mul]
  rw [e, split, mul_add]
  refine Bound.add ?_ (hw.mul_left (((hor_axis .Y).pow (2*r)).mono (by simp)))
  have : lamp .Y * axis .Y ^ (2*r) =
      lamp .Y * (t 1 : Jet k (Mark d) n) ^ (2*r) := by
    apply (lamp_mul_eq_iff _).mpr
    intro s hs
    simp [hs]
  rw [← mul_assoc, mul_comm _ (lamp .Y), this]
  exact (((hor_t.pow (2*r)).mul_left (bound_lamp .Y)).mul hz).mono (by omega)

variable [IsAlgClosed k] (P : Panel k d)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem detect_of_separated {E : (P.D n).TB ι} {K : ℤ}
    (move : ∀ (r : ℕ), ∀ z ∈ P.mer E, ∃ z' ∈ P.mer E,
      (prodAxis : Jet k (Mark d) n) ^ r • z' =
        (axis .Y : Jet k (Mark d) n) ^ (2*r) • z)
    (sep : ∀ z ∈ P.mer E, (∀ i, (z i).Hor K) → z = 0)
    {M : ℤ} {m : ι → ℤ} (hm : ∀ i, m i ≤ M)
    {w : ℕ} (hw : 2 * (M + K) ≤ w) :
    P.WDetect m w E := by
  intro z hz hi h
  let r := (M + K).toNat
  obtain ⟨z', hz', e⟩ := move r z hz
  have W : tip m w ((lamp .W : Jet k (Mark d) n) • z) = 0 := by
    rw [tip_smul w (bound_lamp _) hi, paint_lamp]
    exact funext h
  rw [tip_eq_zero w (smul_inside (bound_lamp _) hi)] at W
  have e' : z' = 0 := by
    apply sep z' hz'
    intro i
    have := hm i
    exact (trade r ((hi i).mono (neg_le_neg this))
      ((W i).mono (by dsimp [r]; omega)) (congrFun e i)).mono (by dsimp [r]; omega)
  rw [e', smul_zero] at e
  exact ((axis_isUnit .Y).pow (2*r)).smul_eq_zero.mp e.symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
