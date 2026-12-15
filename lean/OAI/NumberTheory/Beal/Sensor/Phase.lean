module

public import OAI.NumberTheory.Beal.Sensor.Readings

/-! Valuations, typing, level bounds. -/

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

variable (i : D) (t : P.Term i) (k : L.I)

theorem gauge_ne : R.gauge i k ≠ 0 :=
  (L.lab k).lab.scl_ne_zero _

theorem av_gauge :
    (L.lab k).av (R.gauge i k) = Real.exp (-(P.floorScore S.h T i / L.b k)) :=
  (L.lab k).lab.av_scl _

def gap (_R : S.Run T L) (i : D) (t : P.Term i) :=
  P.score S.h T S.δ S.β i t - P.floorScore S.h T i

theorem gap_pos : 0 < R.gap i t := sub_pos.mpr (R.ok.score_gt _ _)

theorem av_phase :
    (L.lab k).av (R.phase i t k) = Real.exp (-(R.gap i t / L.b k)) := by
  rw [phase, map_div₀, R.av, R.av_gauge, ← Real.exp_sub, gap, sub_div, neg_sub']

theorem phase_O : R.phase i t k ∈ (L.lab k).O := by
  apply (L.lab k).mem_O_of_lt
  rw [av_phase, Real.exp_lt_one_iff, neg_neg_iff_pos]
  exact div_pos (R.gap_pos i t) (L.b_pos k)

theorem val_phase :
    L.Val (fun j => L.red j (R.phase i t j.1)) (R.gap i t) := by
  refine ⟨R.phase i t, .of_forall fun k => ⟨R.phase_O i t k, ?_⟩, .of_forall fun _ => rfl, ?_⟩
  · exact ne_zero_of_map ((R.av_phase i t k).trans_ne (Real.exp_pos _).ne')
  · refine tendsto_const_nhds.congr (fun k => ?_)
    rw [av_phase, Real.log_exp, neg_neg, mul_div_cancel₀ _ (L.b_pos k).ne']

theorem val_sigCoeff (j : Fin N) :
    L.Val (R.sigCoeff i j) ((S.port T i).slope j) := by
  have e : (S.port T i).slope j = R.gap i (j.castSucc, none) := by
    simp [port, η, gap, score, add_sub_assoc]
  rw [e]
  exact R.val_phase ..

theorem val_noiseCoeff (j : Fin (N+1)) (a : P.Piece i) :
    L.Val (R.noiseCoeff i j a) ((S.curve T i a).slope j) := by
  have e : (S.curve T i a).slope j =
      R.gap i (j, some a) + (P.win i).slope v κ := by
    simp [curve, Mux.curve, γ, gap, score, add_assoc]
  rw [e]
  exact (R.val_phase ..).mul (L.val_glob (P.win i).ne)

theorem sig_typed : ∀ᶠ j in L.U, A.Typed (P.win i).cut.I (R.sig i j) := by
  refine .of_forall fun j x y h => ?_
  rw [sig, sig, (P.win i).typed h]

theorem noise_typed (u : P.Noise) :
    ∀ᶠ j in L.U, (R.atom u j).Typed u.2.2.val (R.noise j) :=
  .of_forall fun _ => Env.typed_atom

theorem sigMix_typed [Fintype J] :
    ∀ᶠ j in L.U, (R.pageEnv j).Typed (P.win i).cut.I (R.sigMix i j) := by
  filter_upwards [R.sig_typed i] with j h
  intro x y e
  exact Finset.sum_congr rfl fun n _ => congrArg (_ * ·) (h (e _))

theorem mix_typed [Fintype J] [Fintype D] :
    ∀ᶠ j in L.U, (R.env j).Typed (P.win i).cut.I (R.mix i j) := by
  filter_upwards [R.sigMix_typed i] with j h
  intro x y e
  rw [mix, mix, h e.1]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold noiseMix
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [e.2 ⟨i,n,a⟩ (focus P i a).le]

include R

theorem raise_nonneg (s : J) : 0 ≤ S.raiseBy T s :=
  (mul_pos (P.off_pos _) (mul_pos S.pos R.ok.t_pos)).le

omit [NumberField K] R in
theorem at_slot (j : Fin N) :
    S.raiseBy T (P.page i j) = (S.port T i).level j := by
  rw [raiseBy, P.page_off]
  rfl

theorem level_nonneg (u : P.Noise) : 0 ≤ P.level S.h T u :=
  (R.ok.curve u.1 u.2.2).level u.2.1

theorem radial_full (a : P.Piece i) : Radial 0 (R.full i a) :=
  (R.ok.curve i a).radial_full

theorem radial_cap (a : P.Piece i) : Radial 0 (R.cap i a) :=
  (R.ok.curve i a).radial_cap

theorem radial_extra (u : P.Noise) : Radial 0 (R.extraMode u) :=
  (R.ok.curve u.1 u.2.2).radial_comp u.2.1

theorem radial_win (u : P.Noise) : Radial 0 (R.winMode u) :=
  R.radial_full u.1 u.2.2

theorem radial_ear (u : P.Noise) {f : ℝ → ℝ} (hf : Radial 0 f) :
    Radial 0 (R.ear u f) :=
  radial_listen (R.level_nonneg u) ((R.ok.curve u.1 u.2.2).slope _) hf

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
