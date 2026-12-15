module

public import OAI.NumberTheory.Beal.Sensor.BaseReading

/-! Lifting the sensor mix. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open NumberField

/-! ## Reductions at one stage -/

private def Codes (L : ScaledModel v κ) (k : L.ι) (x : L.B) (y : L.R k) : Prop :=
  x ∈ (L.lab k.1).S k.2 ∧ L.red k x = y

private theorem Codes.add {k : L.ι} {x x' : L.B} {y y' : L.R k}
    (h : Codes L k x y) (h' : Codes L k x' y') : Codes L k (x + x') (y + y') :=
  ⟨add_mem h.1 h'.1, ((L.lab k.1).red_add h.1 h'.1).trans (congrArg₂ _ h.2 h'.2)⟩

private theorem Codes.mul {k : L.ι} {x x' : L.B} {y y' : L.R k}
    (h : Codes L k x y) (h' : Codes L k x' y') : Codes L k (x * x') (y * y') :=
  ⟨mul_mem h.1 h'.1, ((L.lab k.1).red_mul h.1 h'.1).trans (congrArg₂ _ h.2 h'.2)⟩

private theorem codes_zero {k : L.ι} : Codes L k 0 0 :=
  ⟨zero_mem _, (L.lab k.1).red_zero _⟩

private theorem codes_sum {k : L.ι} {ι : Type} {x : ι → L.B} {y : ι → L.R k}
    {s : Finset ι} (h : ∀ j, Codes L k (x j) (y j)) :
    Codes L k (∑ j ∈ s, x j) (∑ j ∈ s, y j) := by
  induction s using Finset.induction_on with
  | empty => simpa using (codes_zero (k := k))
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j).add ih

private theorem codes_glob (k : L.ι) (x : 𝓞 K) :
    Codes L k (R.σ (R.e x)) (L.glob k x) := by
  rw [← RingHom.comp_apply, R.emb]
  exact ⟨L.emb_mem x _ _, L.red_emb ..⟩

private theorem eventually_seed :
    ∀ᶠ k in L.U, ∀ x : Seed (R.b k.1),
      Codes L k (R.σ (Seed.value R.F x)) (R.noise k x) := by
  rw [L.eventually_iff]
  apply Eventually.of_forall
  intro m
  dsimp only
  refine eventually_all.mpr fun x => ?_
  have h := (L.lab m).mem_O_of_isIntegral ((Seed.value_integral R.F x).map R.σ.toIntAlgHom)
  exact ((L.lab m).eventually_mem_S h).mono fun _ hk => ⟨hk, rfl⟩

private theorem eventually_phase (i : D) :
    ∀ᶠ k in L.U, ∀ t, Codes L k (R.phase i t k.1) (L.red k (R.phase i t k.1)) := by
  rw [L.eventually_iff]
  exact .of_forall fun m => eventually_all.mpr fun t =>
    ((L.lab m).eventually_mem_S (R.phase_O i t m)).mono fun _ hk => ⟨hk, rfl⟩

/-! ## Sensor polynomials -/

variable [Fintype J] [Fintype D]

def sensed (i : D) (m : L.I) : P.Assign (R.b m) → L.B :=
  (R.hardware m).signal R.σ (R.z m) i

def lifted (i : D) (k : L.ι) : R.Data k → L.B :=
  (R.hardware k.1).signal R.σ (fun j t => R.phase j t k.1) i

theorem sensed_integral (i : D) (m : L.I) (x : P.Assign (R.b m)) :
    (L.lab m).av (R.sensed i m x) ≤ 1 := by
  refine ((R.hardware m).av_signal_lt (L.lab m).toPriceAt R.σ (R.z m) i zero_lt_one
    (fun t => ?_) x).le
  rw [R.av, Real.exp_lt_one_iff, neg_neg_iff_pos]
  exact div_pos ((P.floorScore_pos S.pos R.ok.t_pos i).trans (R.ok.score_gt i t)) (L.b_pos m)

theorem scaled (i : D) (k : L.ι) (x : R.Data k) :
    R.gauge i k.1 * R.lifted i k x = R.sensed i k.1 x := by
  rw [lifted, PowerPrice.Rig.signal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_assoc, phase, mul_div_cancel₀ _ (R.gauge_ne i k.1)]

theorem typed_lifted (i : D) (k : L.ι) :
    (R.env k).Typed (P.win i).cut.I (R.lifted i k) :=
  (R.hardware k.1).signal_typed (P.rig_typed _ _ _ _ _) _ _ _

theorem lift (i : D) :
    ∀ᶠ k in L.U, ∀ x,
      R.lifted i k x ∈ (L.lab k.1).S k.2 ∧ L.red k (R.lifted i k x) = R.mix i k x := by
  filter_upwards [R.eventually_seed, R.eventually_phase i] with k hs hp x
  change Codes L k _ _
  rw [lifted, PowerPrice.Rig.signal]
  unfold Term
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option]
  rw [Finset.sum_add_distrib, mix]
  refine Codes.add ?_ ?_
  · rw [Fin.sum_univ_castSucc]
    have hz : (R.hardware k.1).coeff i (Fin.last _, none) x = 0 := by
      simp [hardware, rig, coefficient, carrier]
    rw [hz, map_zero, mul_zero, add_zero]
    refine codes_sum fun j => Codes.mul (hp _) ?_
    change Codes L k (R.σ (R.e (P.carrier _ _ _ _))) _
    rw [carrier, sig]
    split
    · rw [Fin.lastCases_castSucc]
      exact R.codes_glob ..
    · change Codes L k (R.σ (R.e 0)) _
      rw [map_zero, map_zero]
      exact codes_zero
  · rw [Finset.sum_comm]
    refine codes_sum fun a => codes_sum fun j => ?_
    change Codes L k (_ * R.σ (R.e (P.win i).d * _)) _
    rw [map_mul, ← mul_assoc]
    exact ((hp _).mul (R.codes_glob ..)).mul (hs _)

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
