module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Probe

/-! Per-rack laws of long-probe volume: tensor, stacks and analytic disks. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row Filter Topology
open scoped Classical

open scoped _root_.Matrix Kronecker
variable {I J K L A B C D : Type} {lam : ℝ}
variable {s : Finset Base} {p q : Base}
variable {R : Rack I} {S : Rack J}

open Long
variable [Fintype A] [Fintype B] [Fintype I] [Fintype J]
variable {X : Matrix A I ℂ} {Y : Matrix B J ℂ}

namespace Long.Full

omit [Fintype A] [Fintype B]

theorem kron (hx : Full X) (hy : Full Y) :
    Full (X ⊗ₖ Y) := by
  obtain ⟨M,e⟩ := hx
  obtain ⟨N,f⟩ := hy
  exact iff.mpr ⟨M ⊗ₖ N,by rw [← Matrix.mul_kronecker_mul,e,f,Matrix.one_kronecker_one]⟩

theorem sum (hx : Full X) (hy : Full Y) :
    Full (Matrix.fromBlocks X 0 0 Y) := by
  obtain ⟨M,e⟩ := hx
  obtain ⟨N,f⟩ := hy
  exact iff.mpr ⟨Matrix.fromBlocks M 0 0 N,
    by simp [Matrix.fromBlocks_multiply,e,f,Matrix.fromBlocks_one]⟩

end Long.Full

namespace Price.Sharp

variable {P : Price Base lam} (hp : P.Sharp)
include hp

theorem mass_kron (d) (R : Rack I) (S : Rack J)
    (hx : Full X) (hy : Full Y) :
    P.mass d (R.prod S) (X ⊗ₖ Y) =
      P.mass d R X * (Nat.card B) + (Nat.card A) * P.mass d S Y := by
  have e := hp.expansion d 0 (R.prod S) (hx.kron hy)
  simp only [P.tensor_kron,Nat.card_prod,Nat.cast_mul] at e
  exact e.unique ((hp.expansion d 0 R hx).add (hp.expansion d 0 S hy))

theorem mass_mono (d) {R : Rack I} {S : Rack J} {Y : Matrix A J ℂ}
    (hx : Full X) (hy : Full Y)
    (h : ∀ᶠ t in atTop, P (R.tensor X (hub d t 0)) ≤ P (S.tensor Y (hub d t 0))) :
    P.mass d R X ≤ P.mass d S Y :=
  (hp.expansion d 0 R hx).compare (hp.expansion d 0 S hy) h

theorem mass_slack (d) {R : Rack I} {S : Rack J} {Y : Matrix A J ℂ}
    (hx : Full X) (hy : Full Y) {c : ℝ}
    (h : ∀ᶠ t in atTop, P (R.tensor X (hub d t 0)) ≤ P (S.tensor Y (hub d t 0)) + c) :
    P.mass d R X ≤ P.mass d S Y + Nat.card A * c :=
  (hp.expansion d 0 R hx).slack (hp.expansion d 0 S hy) h

theorem mass_sum_lower (d) (R : Rack I) (S : Rack J)
    (hx : Full X) (hy : Full Y) :
    P.mass d R X + P.mass d S Y ≤
      P.mass d (R.sum S) (Matrix.fromBlocks X 0 0 Y) := by
  have e := hp.expansion d 0 (R.sum S) (hx.sum hy)
  rw [Nat.card_sum,Nat.cast_add] at e
  apply ((hp.expansion d 0 R hx).stack (hp.expansion d 0 S hy)).compare e
  filter_upwards with h
  rw [P.tensor_sum]
  exact lseTwo_mono ((width_price hp).hub_lower (R.zero_mem_tags S) d h) le_rfl le_rfl

theorem mass_sum_upper (d) (R : Rack I) (S : Rack J)
    (hx : Full X) (hy : Full Y)
    {ρ} (hr : 0 ≤ ρ) (hv : Long.Thin ρ (R.tags S)) :
    P.mass d (R.sum S) (Matrix.fromBlocks X 0 0 Y) ≤
      P.mass d R X + P.mass d S Y + (Nat.card (A ⊕ B)) * (2 * ρ) := by
  apply (hp.expansion d 0 (R.sum S) (hx.sum hy)).slack
  · rw [Nat.card_sum,Nat.cast_add]
    exact (hp.expansion d 0 R hx).stack (hp.expansion d 0 S hy)
  · filter_upwards [eventually_ge_atTop (0:ℝ), (tariff_top lam).eventually (eventually_gt_atTop 0)]
      with h hh hp'
    rw [P.tensor_sum]
    exact lseTwo_slack hp' (by positivity)
      ((width_price hp).hub_upper (R.zero_mem_tags S) hr hv d hh) _ _

theorem mass_triangular (d) (R : Rack I) (S : Rack J)
    (hx : Full X) (hy : Full Y) (Z)
    (hf : Full (Matrix.fromBlocks X Z 0 Y)) :
    P.mass d (R.sum S) (Matrix.fromBlocks X 0 0 Y) ≤
      P.mass d (R.sum S) (Matrix.fromBlocks X Z 0 Y) :=
  hp.mass_mono d (hx.sum hy) hf (Eventually.of_forall fun _ => P.triangular ..)

omit hp [Fintype I] in
theorem continuousAt_probe (P : Price Base lam) (d y) (R : Rack I) (h)
    {X : Matrix A I ℂ} (hx : Nonempty A → X ≠ 0) :
    ContinuousAt (fun Y => P.probe d y R Y h) X := by
  cases isEmpty_or_nonempty A
  · simp; exact continuousAt_const
  unfold Price.probe
  refine ContinuousAt.sub ?_ continuousAt_const
  apply Price.tendsto_real_tensor tendsto_const_nhds _
    ((R.tensor_nz X _).mpr (hx ‹_›))
  apply tendsto_pi_nhds.mpr
  rintro ⟨a,i⟩
  simp only [Rack.tensor_val]
  by_cases hi : i ∈ Set.range R.code
  · obtain ⟨j,rfl⟩ := hi
    simp only [Rack.pad_code]
    exact (show Continuous (fun Y : Matrix A I ℂ => Y a j) by fun_prop).tendsto _
  · simp [Rack.pad_of_not _ _ _ hi]

theorem usc_mass (d) (R : Rack I) :
    UpperSemicontinuousOn (fun X : Matrix A I ℂ => P.mass d R X) {X | Full X} := by
  intro X hx
  change Full X at hx
  intro c hc
  obtain ⟨h,hh⟩ := ((tendsto_order.mp
    ((hp.tendsto_probe d 0 R hx).const_mul (Nat.card A : ℝ))).2 c hc).exists
  have e := (continuousAt_probe P d 0 R h (fun _ => hx.ne_zero)).continuousWithinAt
    (s:={X | Full X})
  filter_upwards [(tendsto_order.mp (e.tendsto.const_mul _)).2 c hh,
    eventually_mem_nhdsWithin] with Y hY hy
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (hp.long_le d 0 R hy h) (Nat.cast_nonneg _)) hY

open Metric

theorem disk_mass (d) (R : Rack I)
    (M : ℂ → Matrix A I ℂ) (g : ℂ → ℂ)
    (hm : ∀ z, ‖z‖ ≤ 1 → ∀ a i, DifferentiableAt ℂ (fun t => M t a i) z)
    (hg : ∀ z, ‖z‖ ≤ 1 → DifferentiableAt ℂ g z)
    (hr : ∀ z, ‖z‖ ≤ 1 → Full (M z)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      P.mass d R (M 0) - (g 0).re ≤ P.mass d R (M z) - (g z).re := by
  let D := ball (0:ℂ) 1
  have mem {z : ℂ} (hz : z ∈ closure D) : ‖z‖ ≤ 1 := by
    simpa [D, closure_ball _ one_ne_zero] using hz
  have dg : DiffContOnCl ℂ g D := DifferentiableOn.diffContOnCl
    (fun z hz => (hg z (mem hz)).differentiableWithinAt)
  have h0 : (0:ℂ) ∈ closedBall (0:ℂ) 1 := by simp
  have hr0 := hr 0 (by simp)
  cases isEmpty_or_nonempty A
  · let := Fintype.ofFinite (Box.unit Base).I
    obtain ⟨z,hz,-,he⟩ := P.real_disk (b := Box.unit _) zero_lt_one
      (f := fun _ _ => 1) (differentiable_const _).diffContOnCl dg h0
      (by intro e; exact one_ne_zero (congrFun e ()))
    exact ⟨z,by simpa using hz,by simp [Price.mass]; linarith⟩
  let k : ℝ := Nat.card A
  have hk : 0 < k := by unfold k; exact_mod_cast Nat.card_pos
  let target := P.mass d R (M 0) - (g 0).re
  let f h z := k * P.probe d 0 R (M z) h - (g z).re
  have peak (h) : ∃ z ∈ sphere (0:ℂ) 1, target ≤ f h z := by
    let b := (Box.leg (hub d h 0) A).prod R.box
    let := Fintype.ofFinite b.I
    let X (z : ℂ) (a : b.I) := R.pad (M z) a.1 a.2
    have dx : DiffContOnCl ℂ X D := by
      refine DifferentiableOn.diffContOnCl ?_
      intro z hz
      apply DifferentiableAt.differentiableWithinAt
      rw [differentiableAt_pi]
      rintro ⟨a,i⟩
      unfold X
      by_cases hi : i ∈ Set.range R.code
      · obtain ⟨i,rfl⟩ := hi
        simp only [Rack.pad_code]
        exact hm z (mem hz) _ _
      · simp [Rack.pad_of_not _ _ _ hi]
    have dg' : DiffContOnCl ℂ (fun z => g z / k) D :=
      DifferentiableOn.diffContOnCl (fun z hz =>
        ((hg z (mem hz)).div_const _).differentiableWithinAt)
    obtain ⟨z,hz,-,he⟩ := P.real_disk zero_lt_one dx dg' h0 (hr0.nz R (hub d h 0))
    refine ⟨z,hz,le_trans (b := f h 0) ?_ ?_⟩
    · exact sub_le_sub (mul_le_mul_of_nonneg_left (hp.long_le d 0 R hr0 h) hk.le) le_rfl
    replace he := mul_le_mul_of_nonneg_left he hk.le
    simp only [Complex.div_ofReal_re,mul_sub,mul_div_cancel₀ _ hk.ne'] at he
    unfold f Price.probe
    rw [mul_sub,mul_sub, sub_right_comm, sub_right_comm (k * P.real (R.tensor (M z) _))]
    exact sub_le_sub he le_rfl
  choose u hu hupeak using (fun n : ℕ => peak n)
  obtain ⟨z,hz,φ,hφ,hzlim⟩ := (isCompact_sphere _ _).tendsto_subseq hu
  have hz' : ‖z‖ = 1 := by simpa using hz
  have hx := hr z hz'.le
  refine ⟨z,hz', ge_of_tendsto
    (((hp.tendsto_probe d 0 R hx).const_mul k).sub_const _) ?_⟩
  refine Eventually.of_forall fun h => ?_
  have cm : ContinuousAt M z := tendsto_pi_nhds.mpr fun a =>
    tendsto_pi_nhds.mpr (fun i => (hm z hz'.le a i).continuousAt)
  have cf : ContinuousAt (f h) z :=
    (continuousAt_const.mul
      ((continuousAt_probe P d 0 R h (fun _ => hx.ne_zero)).comp cm)).sub
        (Complex.continuous_re.continuousAt.comp (hg z hz'.le).continuousAt)
  apply ge_of_tendsto (cf.tendsto.comp hzlim)
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually
    (eventually_ge_atTop h)] with n hn
  exact (hupeak (φ n)).trans (sub_le_sub
    (mul_le_mul_of_nonneg_left (P.probe_antitone d 0 R (M (u (φ n))) hn) hk.le)
    le_rfl)

end Price.Sharp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
