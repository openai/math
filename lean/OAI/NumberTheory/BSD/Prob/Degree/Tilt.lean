module

public import OAI.NumberTheory.BSD.Prob.Degree.Basic
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Flags.Calculus

/-!
# Tilting degrees

Add a pairing against any L² flag. No degree hypothesis on the flag
and no finite-level condition are needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR ShaFiniteness

variable {L : Type*} [RankLat L] (D : Degree L)

/-- Add a pairing against an arbitrary L² flag. -/
def tilt (x : F L) : Degree L :=
  D.addRegular (fun a => pair (indic a) x)
    (by rw [show indic (⊥ : L) = 0 from ind_bot, pair_zero_left])
    (fun a b => by
      have h := pair_supermod (indic a) (indic b) x
      rw [← ind_inf, ← ind_sup] at h
      exact h)
    ⟨Real.sqrt (total L) * size x, fun a => (pair_le ..).trans
      (mul_le_mul_of_nonneg_right
        (Real.le_sqrt_of_sq_le ((size_sq_ind _).trans_le (len_le_total _)))
        (size_nonneg x))⟩

@[simp] lemma reg_tilt (x : F L) : (D.tilt x).reg = D.reg := rfl

lemma d_tilt {a : L} (ha : D.reg a) (x : F L) :
    (D.tilt x).d a = D.d a + pair (indic a) x :=
  D.d_addRegular ha

lemma Closed.tilt {D : Degree L} (h : D.Closed) (x : F L) :
    (D.tilt x).Closed :=
  h.addRegular ((continuous_ind (X := F L)).pair continuous_const)

@[simp] lemma tilt_zero : D.tilt 0 = D := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) (fun a ha => ?_)
  rw [D.d_tilt ha, pair_zero_right, add_zero]

lemma tilt_comm (x y : F L) : (D.tilt x).tilt y = (D.tilt y).tilt x := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) (fun a ha => ?_)
  change D.reg a at ha
  simp (disch := simpa) only [d_tilt]
  exact add_right_comm ..

lemma tilt_shift (x : F L) (s : ℝ) :
    D.tilt (HeckeWeil.AR.shift x s) = (D.tilt x).shift s := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) (fun a ha => ?_)
  rw [D.d_tilt ha, (D.tilt x).d_shift ha, D.d_tilt ha, pair_shift_right, indic, len_ind, add_assoc]

lemma tilt_anchor (s : ℝ) : D.tilt (anchor s) = D.shift s := by
  rw [anchor, tilt_shift, tilt_zero]

lemma shift_tilt (s : ℝ) (x : F L) :
    (D.shift s).tilt x = (D.tilt x).shift s := by
  rw [← tilt_anchor, tilt_comm, tilt_anchor]

lemma scale_tilt {c : ℝ} (hc : 0 ≤ c) (x : F L) :
    (D.tilt x).scale c = (D.scale c).tilt (dil c x) := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) (fun a ha => ?_)
  rw [d_scale _ hc, D.d_tilt ha, (D.scale c).d_tilt ha, d_scale _ hc,
      pair_dil_right hc, mul_add]

end OAI.NumberTheory.BSD.Degree
