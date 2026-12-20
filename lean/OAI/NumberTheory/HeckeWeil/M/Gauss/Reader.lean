module
public import OAI.NumberTheory.HeckeWeil.M.Gauss.Tilt

/-! Events readable from a set of observables. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.M.Gauss

open MeasureTheory

variable {ι J K : Type*} {A B : Set (Sample ι)}

/-- Sigma algebra of events readable from a family. -/
@[implicit_reducible] def sees (X : J → RV ι) : MeasurableSpace (Sample ι) :=
  .comap (fun ω j => X j ω) inferInstance

variable (S T : Model ι) (X : J → RV ι)

lemma sees_eval (j : J) : Measurable[sees X] (X j) :=
  (measurable_pi_apply j).comp (show Measurable[sees X] (fun ω j => X j ω) from
    fun _ h => ⟨_, h, rfl⟩)

lemma sees_le {m : MeasurableSpace (Sample ι)} (h : ∀ j, Measurable[m] (X j)) : sees X ≤ m := by
  rintro _ ⟨E, he, rfl⟩
  exact (measurable_pi_iff.mpr h : Measurable[m] (fun ω j => X j ω)) he

lemma sees_le_full : sees X ≤ (inferInstance : MeasurableSpace (Sample ι)) :=
  sees_le X (fun _ => RV.measurable _)

/-- Sigma algebra of events readable from coordinate subset. -/
@[implicit_reducible] def fields (Q : Set ι) : MeasurableSpace (Sample ι) :=
  sees (fun i : Q => coord i.val)

variable {Q R : Set ι}

lemma fields_eval {i : ι} (hi : i ∈ Q) :
    Measurable[fields Q] (fun ω => ω i) := sees_eval (fun j : Q => coord j.val) ⟨i, hi⟩

lemma fields_mono (h : Q ⊆ R) : fields Q ≤ fields R :=
  sees_le _ (fun i => fields_eval (h i.property))

lemma fields_le_full : fields Q ≤ (inferInstance : MeasurableSpace (Sample ι)) := sees_le_full _

namespace Model

/-- Transfer probabilities between models on `sees X` given covariance agreement. -/
lemma agree (h : ∀ i j, S.c (X i) (X j) = T.c (X i) (X j))
    (hA : MeasurableSet[sees X] A) : S.P.real A = T.P.real A := by
  obtain ⟨_, e, rfl⟩ := hA
  rw [measureReal_def, (S.families T X X h).measure_mem_eq e]
  rfl

lemma independent (Y : K → RV ι) (h : ∀ i j, S.c (X i) (Y j) = 0)
    (hA : MeasurableSet[sees X] A) (hB : MeasurableSet[sees Y] B) :
    S.P.real (A ∩ B) = S.P.real A * S.P.real B := by
  obtain ⟨_, a, rfl⟩ := hA
  obtain ⟨_, b, rfl⟩ := hB
  simp only [measureReal_def, (S.indep X Y h).measure_inter_preimage_eq_mul _ _ a b,
    ENNReal.toReal_mul]

lemma shift_iff (Y : RV ι) (h : ∀ i, S.c (X i) Y = 0)
    (hA : MeasurableSet[sees X] A) (ω : Sample ι) :
    S.shift Y ω ∈ A ↔ ω ∈ A := by
  obtain ⟨_, _, rfl⟩ := hA
  simp [h]

end Model
end OAI.NumberTheory.HeckeWeil.M.Gauss
