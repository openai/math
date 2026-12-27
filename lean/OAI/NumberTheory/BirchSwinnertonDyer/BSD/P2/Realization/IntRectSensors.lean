module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalLength
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Eye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectTest

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Sensor systems

Both the ambient prime-power eyes and the normalized complete
length tests measure the rank. It even suffices to test at the
powers of any fixed prime.
-/

namespace BSD.P2.Realization

open Log P3 SharedCat

variable (R : Realization)

abbrev TestIndex := {m : ℕ // 1 < m}

instance (m : TestIndex) : NeZero m.val :=
  ⟨(zero_lt_one.trans m.property).ne'⟩

@[instance_reducible]
def tests : SensorSystem R.A (fun m : TestIndex => R.TestCat m) where
  len m := (Length.std _).ofReal
  eval m := R.test m
  additive _ := by infer_instance

lemma tests_len (m : TestIndex) (X : R.TestCat m) :
    R.tests.len m X = ENNReal.ofReal (len X) := rfl

lemma tests_rk (m : TestIndex) {X Y : R.TestCat m} (f : X ⟶ Y) :
    (R.tests.len m).rk f = ENNReal.ofReal (rk f) := rfl

lemma tests_faithful : R.tests.Faithful :=
  fun _ => (Length.std _).faithful_ofReal Length.faithful

variable {X Y : Raw R.A}

section
variable (m : ℕ) [NeZero m]

lemma elen_eval_cyc (X : Raw R.A) :
    elen ((R.eval.obj (CoeffMod.cyc m)).obj X) =
      ENNReal.ofReal (R.rankA.raw (𝟙 X) * Real.log m) := by
  rw [elen_eval_obj, show Nat.card (CoeffMod.cyc m) = m from Nat.card_zmod m]

lemma erk_eval_cyc_le (f : X ⟶ Y) :
    erk ((R.eval.obj (CoeffMod.cyc m)).map f) ≤
      ENNReal.ofReal (R.rankA.raw f * Real.log m) := by
  have h := R.erk_eval_le (CoeffMod.cyc m) f
  rwa [show Nat.card (CoeffMod.cyc m) = m from Nat.card_zmod m] at h

lemma len_test_eq (hm : 1 < m) (X : Raw R.A) :
    len ((R.test m).obj X) = R.rankA.raw (𝟙 X) := by
  rw [len_test, elen_eval_cyc, ← testLog_eq hm,
    ENNReal.toReal_ofReal (mul_nonneg (R.rankA.raw_nonneg _) (testLog_pos m).le),
    mul_div_cancel_right₀ _ (testLog_pos _).ne']

lemma rk_test_le (hm : 1 < m) (f : X ⟶ Y) :
    rk ((R.test m).map f) ≤ R.rankA.raw f := by
  apply le_of_mul_le_mul_right _ (testLog_pos m)
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (R.rankA.raw_nonneg _) (testLog_pos _).le),
    ← erk_eval, testLog_eq hm]
  exact R.erk_eval_cyc_le _ _

lemma rk_test_ratio (f : X ⟶ Y) :
    erk ((R.eval.obj (CoeffMod.cyc m)).map f) / ENNReal.ofReal (testLog m) =
      ENNReal.ofReal (rk ((R.test m).map f)) := by
  rw [erk_eval, ENNReal.ofReal_mul (rk_nonneg _),
    ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr (testLog_pos _)).ne'
      ENNReal.ofReal_ne_top]

end

lemma rk_test_lower (f : X ⟶ Y) :
    ∃ C : ℝ, ∀ (m : ℕ) [NeZero m], 1 < m →
      R.rankA.raw f - C / Real.log m ≤ rk ((R.test m).map f) := by
  obtain ⟨C,h⟩ := R.erk_eval_lower f
  refine ⟨C, fun m _ hm => ?_⟩
  apply le_of_mul_le_mul_right _ (testLog_pos m)
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (rk_nonneg _) (testLog_pos m).le),
    ← erk_eval, ← testLog_eq hm, sub_mul, div_mul_cancel₀ _ (testLog_pos m).ne', testLog_eq hm]
  exact h m hm

open Filter Topology

lemma tendsto_rk_test (f : X ⟶ Y) {I : Type*} {l : Filter I}
    (m : I → ℕ) [∀ i, NeZero (m i)] (h : Tendsto m l atTop) :
    Tendsto (fun i => rk ((R.test (m i)).map f)) l (𝓝 (R.rankA.raw f)) := by
  obtain ⟨C,c⟩ := R.rk_test_lower f
  have lim : Tendsto (fun i => R.rankA.raw f - C / Real.log (m i)) l (𝓝 (R.rankA.raw f)) := by
    simpa using tendsto_const_nhds (x := R.rankA.raw f) |>.sub
      (tendsto_const_nhds (x := C) |>.div_atTop
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
    ((h.eventually (eventually_gt_atTop 1)).mono (fun i hi => c _ hi))
    ((h.eventually (eventually_gt_atTop 1)).mono (fun i hi => R.rk_test_le _ hi _))

lemma tendsto_tests (f : X ⟶ Y) {I : Type*} {l : Filter I}
    (m : I → TestIndex) (h : Tendsto (fun i => (m i).val) l atTop) :
    Tendsto (fun i => (R.tests.len (m i)).rk ((R.tests.eval (m i)).map f))
      l (𝓝 (ENNReal.ofReal (R.rankA.raw f))) :=
  ENNReal.tendsto_ofReal (R.tendsto_rk_test f _ h)

lemma tests_measures : R.tests.Measures R.rankA := by
  intro X Y f
  apply le_antisymm
  · exact iSup_le fun m => ENNReal.ofReal_le_ofReal (R.rk_test_le _ m.property _)
  · let m : ℕ → TestIndex := fun n => ⟨n + 2, by omega⟩
    apply le_of_tendsto (R.tendsto_tests f m (tendsto_atTop_mono (f := id)
      (fun n => Nat.le_add_right _ _) tendsto_id))
    unfold SensorSystem.size
    exact Eventually.of_forall fun n => le_iSup_of_le (m n) le_rfl

section
variable (p : Nat.Primes) (n : ℕ)

lemma elen_eye (X : Raw R.A) :
    elen ((R.eye p n).obj X) =
      ENNReal.ofReal (R.rankA.raw (𝟙 X) * (n * Real.log p.val)) := by
  rw [eye, elen_eval_cyc,Nat.cast_pow,Real.log_pow]

lemma erk_eye_le (f : X ⟶ Y) :
    erk ((R.eye p n).map f) ≤
      ENNReal.ofReal (R.rankA.raw f * (n * Real.log p.val)) := by
  rw [← Real.log_pow, ← Nat.cast_pow]
  exact R.erk_eval_cyc_le _ _

lemma eyes_rk_test (f : X ⟶ Y) (hn : n ≠ 0) :
    (R.eyes.len (p,n)).rk ((R.eye p n).map f) =
      ENNReal.ofReal (rk ((R.test (p.val ^ n)).map f)) := by
  rw [R.eyes_rk,eye,eyeUnit_log p hn,
    ← testLog_eq (one_lt_pow₀ p.prop.one_lt hn), R.rk_test_ratio]

lemma eyes_rk_le (f : X ⟶ Y) :
    (R.eyes.len (p,n)).rk ((R.eye p n).map f) ≤
      ENNReal.ofReal (R.rankA.raw f) := by
  by_cases hn : n = 0
  · subst n
    rw [eyes_rk, (R.eye_zero p X).eq_of_src ((R.eye p 0).map f) 0, erk_zero, ENNReal.zero_div]
    exact bot_le
  rw [R.eyes_rk_test _ _ _ hn]
  exact ENNReal.ofReal_le_ofReal (R.rk_test_le _ (one_lt_pow₀ p.prop.one_lt hn) _)

lemma tendsto_eyes (f : X ⟶ Y) :
    Tendsto (fun n => (R.eyes.len (p,n)).rk ((R.eye p n).map f)) atTop
      (𝓝 (ENNReal.ofReal (R.rankA.raw f))) := by
  refine (ENNReal.tendsto_ofReal (R.tendsto_rk_test f _
    (tendsto_pow_atTop_atTop_of_one_lt p.prop.one_lt))).congr' ?_
  exact (eventually_gt_atTop 0).mono fun _ h => (R.eyes_rk_test _ _ _ h.ne').symm

lemma iSup_eyes (f : X ⟶ Y) :
    ⨆ n, (R.eyes.len (p,n)).rk ((R.eye p n).map f) =
      ENNReal.ofReal (R.rankA.raw f) := by
  refine le_antisymm (iSup_le fun _ => R.eyes_rk_le ..) ?_
  apply le_of_tendsto (R.tendsto_eyes p f)
  exact Eventually.of_forall fun n => le_iSup_of_le n le_rfl

end

lemma eyes_measures : R.eyes.Measures R.rankA := by
  intro X Y f
  apply le_antisymm
  · exact iSup_le fun ⟨p,n⟩ => R.eyes_rk_le ..
  · rw [← R.iSup_eyes ⟨2,Nat.prime_two⟩]
    exact iSup_le fun n => le_iSup_of_le (⟨2,Nat.prime_two⟩,n) le_rfl

lemma joint_eye (p : Nat.Primes) (f g : X ⟶ Y)
    (h : ∀ n, (R.eye p n).map f = (R.eye p n).map g) : f = g := by
  rw [← sub_eq_zero, ← R.eyes_measures.size_eq_zero, R.eyes_measures, ← R.iSup_eyes p]
  simp [h]

lemma eye_finite (p : Nat.Primes) (n : ℕ) (X : Raw R.A) :
    elen ((R.eye p n).obj X) ≠ ⊤ :=
  R.eval_finite _ _

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
