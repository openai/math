module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Machine.DetectAPI
import OAI.NumberTheory.Langlands.BlochKato.Transverse.WeakENN.Weak

/-!
# Detector extraction

Take weak limits over finite interrogations asking eventually each
question. Probe densities are captured by comparison to level sets.

Then pure-lift to enforce the algebraic laws everywhere.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse.Machine

open Probability.Langlands

open Filter MeasureTheory Topology
open scoped ENNReal

variable {Ω D F : Type} [MeasurableSpace Ω] [AddCommMonoid D] [Lattice F]
variable {A : Motion D F} {g : Sensor A}
variable (M : Machine Ω g) (μ : Measure Ω)

private def U : Ultrafilter (Finset M.Q) := Ultrafilter.of atTop

private lemma eventually_mem (q : M.Q) :
    ∀ᶠ s in (M.U : Filter (Finset M.Q)), q ∈ s.toList :=
  Ultrafilter.of_le atTop ((eventually_ge_atTop {q}).mono fun _ h =>
    Finset.mem_toList.mpr (h (Finset.mem_singleton_self q)))

private def sampleAt (s : Finset M.Q) : Ω → Sensor A :=
  (M.sample μ s.toList).choose

private lemma spec (s : Finset M.Q) :
    M.Sample μ Set.univ g s.toList (M.sampleAt μ s) :=
  (M.sample μ s.toList).choose_spec

private def field (x y : F) (s : Finset M.Q) (z) :=
  (M.sampleAt μ s z).gap x y

variable [IsFiniteMeasure μ]

private def weak (x y : F) := WeakENN.lim μ M.U (M.field μ x y)

private lemma meas_weak (x y : F) : Measurable (M.weak μ x y) := WeakENN.measurable ..

private lemma budget_weak (x y) : ∫⁻ z, M.weak μ x y z ∂μ ≤ g.gap x y :=
  WeakENN.lintegral_le _ _ _ (fun s => (M.spec μ s).meas ..)
    (fun s => by simpa [field] using (M.spec μ s).budget x y)

private lemma same_weak {x y x' y'}
    (h : ∀ s z, (M.sampleAt μ s z).gap x y = (M.sampleAt μ s z).gap x' y') :
    M.weak μ x y = M.weak μ x' y' :=
  congrArg (WeakENN.lim μ M.U) (funext fun s => funext (h s))

private lemma add_weak {x y v : F} (hy : y ≤ x) (hv : v ≤ y) :
    M.weak μ x v =ᵐ[μ] M.weak μ x y + M.weak μ y v := by
  have e : M.field μ x v = M.field μ x y + M.field μ y v :=
    funext fun s => funext fun z => ((M.sampleAt μ s z).gap.add hy hv).symm
  rw [weak, e]
  exact WeakENN.add ..

private lemma off_weak (q : M.Q) (x) :
    ∀ᵐ z ∂μ, z ∉ M.yes q → M.weak μ x (A.cut (M.test q).val x) z ≤ 0 := by
  refine WeakENN.le _ _ _ (M.meas q).compl _ ?_
  filter_upwards [M.eventually_mem q] with s hs
  filter_upwards [(M.spec μ s).leaf] with z hz hn
  obtain ⟨t,b,hb,h⟩ := hz trivial
  rw [field, h, Sensor.scale_gap, hb.off q hs hn, zero_mul]

private lemma probe_weak {x y f} (p : M.Probe μ x y f) :
    M.weak μ x y =ᵐ[μ] f := by
  refine WeakENN.capture _ _ _ f p.meas (fun c => ?_)
  have h : ∀ᶠ s in (M.U : Filter (Finset M.Q)), ∀ z t b,
      M.Leaf μ Set.univ g s.toList z t b → ∀ w ∈ t, (c < f z ↔ c < f w) := by
    change ∀ᶠ s in _, ∀ z t b, _ → ∀ w ∈ t, (z ∈ {z | c < f z} ↔ w ∈ {z | c < f z})
    rcases p.level c with e|e|⟨q,e⟩
    · simp [e]
    · simp [e]
    rw [← e]
    filter_upwards [M.eventually_mem q] with s hs z t b h w hw
    exact ⟨fun hz => h.yes q hs hz hw, not_imp_not.mp (fun hz => h.no q hs hz hw)⟩
  filter_upwards [h] with s hs
  filter_upwards [(M.spec μ s).leaf] with z hz
  obtain ⟨t,b,hb,h⟩ := hz trivial
  rw [field, h, Sensor.scale_gap, p.reads hb.meas hb.carries hb.le]
  have e : (∫⁻ _ in t, c ∂μ) * (μ t)⁻¹ = c := by
    rw [setLIntegral_const, ENNReal.mul_inv_cancel_right hb.pos.ne' (measure_ne_top _ _)]
  constructor
  · intro hz
    exact le_trans (mul_le_mul_left (setLIntegral_mono' hb.meas
      (fun w hw => not_lt.mp (mt (hs _ _ _ hb w hw).mpr hz.not_gt))) _) e.le
  · intro hz
    exact e.ge.trans (mul_le_mul_left (setLIntegral_mono' hb.meas
      (fun w hw => ((hs _ _ _ hb w hw).mp hz).le)) _)

variable {μ} (L : PointLift μ)

private def read (z : Ω) (x y : F) : ℝ≥0∞ :=
  ((L z).map (M.weak μ x y)).lim

private lemma tendsto (z x y) :
    Tendsto (M.weak μ x y) (L z) (𝓝 (M.read L z x y)) :=
  ((L z).map _).le_nhds_lim

private lemma ae (x y) :
    M.weak μ x y =ᵐ[μ] (fun z => M.read L z x y) := by
  filter_upwards [L.ae_tendsto (M.meas_weak μ x y).aemeasurable] with z hz
  exact tendsto_nhds_unique hz (M.tendsto L z x y)

private lemma zero (z) {x y} (h : x ≤ y) : M.read L z x y = 0 := by
  have e : M.weak μ x y =ᵐ[μ] fun _ => 0 := M.probe_weak μ
    (M.probe_const μ fun _ _ _ => by rw [zero_mul]; exact Section.Gap.zero _ h)
  exact tendsto_nhds_unique ((M.tendsto L z x y).congr' (e.filter_mono (L.le_ae z)))
    tendsto_const_nhds

private lemma same (z) {x y x' y'}
    (h : ∀ s w, (M.sampleAt μ s w).gap x y = (M.sampleAt μ s w).gap x' y') :
    M.read L z x y = M.read L z x' y' := by
  rw [read, read, M.same_weak μ h]

private def signal (z : Ω) : Sensor A where
  gap := {
    run := M.read L z
    zero := M.zero L z
    add := fun {x y v} hy hv => tendsto_nhds_unique ((M.tendsto L z x y).add (M.tendsto L z y v))
      ((M.tendsto L z x v).congr' ((M.add_weak μ hy hv).filter_mono (L.le_ae z)))
    sup := fun _ _ => M.same L z (fun _ _ => Section.Gap.sup ..)
    inf := fun _ _ => M.same L z (fun _ _ => Section.Gap.inf ..)
  }
  cut _ _ _ := M.same L z (fun _ _ => Sensor.cut ..)

private lemma exists_reads : ∃ S, M.Reads L S := by
  refine ⟨M.signal L, ?_⟩
  exact {
    meas := fun x y => (M.meas_weak μ x y).aemeasurable.congr (M.ae L x y)
    cost := fun x y => (lintegral_congr_ae (M.ae L x y)).symm.trans_le (M.budget_weak μ x y)
    sym := fun hf z => ⟨hf.comm, fun x y =>
      M.same L z (fun _ _ => ((M.spec μ _).sym hf _).inv x y)⟩
    off := fun z q hn x => le_zero_iff.mp (le_of_tendsto (M.tendsto L z _ _)
      (Eventually.mp hn ((M.off_weak μ q x).filter_mono (L.le_ae z))))
    capture := fun p z => (M.tendsto L z _ _).congr' ((M.probe_weak μ p).filter_mono (L.le_ae z))
  }

public theorem api : API := ⟨exists_reads⟩

end OAI.NumberTheory.Langlands.BlochKato.Transverse.Machine
