module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.SkySamples
import OAI.NumberTheory.Langlands.CompactFourierBasic
import OAI.NumberTheory.Langlands.Matrix.Frobenius
import OAI.Analysis.Langlands.Integral
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.Analysis.Langlands.ConvApprox
import OAI.Analysis.Langlands.Conv

/-!
# Soft approximate identities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

namespace SpecSky

open Analysis.Langlands Langlands

open scoped Frobenius Topology ContDiff Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
variable {s : SpecSky E S h}

structure Tiny (d : ℕ → Profile G) : Prop where
  prob (n) : (d n).mass = 1
  shrinks : ∀ U ∈ 𝓝 (1:TimeGroup G), ∀ᶠ n in atTop, support (d n) ⊆ U

structure Delta (d : ℕ → Profile G) : Prop where
  prob (n) : (d n).mass = 1
  shrinks : ∀ U ∈ 𝓝 (0:ℝ), ∀ᶠ n in atTop, ∀ z ∈ support (d n), z.1.toAdd ∈ U
  soft : ∃ a, Tiny a ∧ Tendsto (fun n ↦ dist (d n) (a n)) atTop (𝓝 0)

variable {d : ℕ → Profile G}

lemma Tiny.delta (hd : Tiny d) : Delta d where
  prob := hd.prob
  shrinks _ h := hd.shrinks _ (continuous_fst.toAdd.tendsto _ h)
  soft := ⟨d,hd,by simp⟩

def Approx (f : ℕ → Profile G) (g : Profile G) : Prop :=
  Tendsto f atTop (𝓝 g) ∧
    ∃ K, IsCompact K ∧ ∀ᶠ n in atTop, support (f n) ⊆ K

lemma Delta.support (hd : Delta d) :
    ∃ K, IsCompact K ∧ ∀ᶠ n in atTop, Function.support (d n) ⊆ K := by
  have hp : IsProperMap (fun z : TimeGroup G ↦ z.1.toAdd) := isProperMap_fst_of_compactSpace
  exact ⟨_, hp.isCompact_preimage (isCompact_closedBall (0:ℝ) 1),
    hd.shrinks _ (Metric.closedBall_mem_nhds _ zero_lt_one)⟩

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]
variable {f : TimeGroup G → V}

private lemma int_weighted (hf : Continuous f) (hb : ∃ C, ∀ z, ‖f z‖ ≤ C)
    (p : Profile G) : Integrable (fun z ↦ p z • f z) (kappa G) :=
  let ⟨C,hC⟩ := hb
  (p.integrable.mul_const C).mono (p.integrable.1.smul hf.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ by
      rw [norm_smul, p.norm_apply]
      exact (mul_le_mul_of_nonneg_left (hC _) (p.nonneg _)).trans (le_abs_self _))

variable [CompleteSpace V]

lemma Tiny.weak (hd : Tiny d) (hf : Continuous f) (hb : ∃ C, ∀ z, ‖f z‖ ≤ C) :
    Tendsto (fun n ↦ ∫ z, d n z • f z ∂kappa G) atTop (𝓝 (f 1)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hd.shrinks _ (hf.tendsto 1 (Metric.ball_mem_nhds _ (half_pos he)))] with n hn
  have heq : (∫ z, d n z • f 1 ∂kappa G) = f 1 := by
    rw [integral_smul_const, ← Profile.mass, hd.prob, one_smul]
  rw [dist_eq_norm, ← heq, ← integral_sub (int_weighted hf hb _)
    ((d n).integrable.smul_const _)]
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  have h : (∫ z, d n z * (ε/2) ∂kappa G) = ε/2 := by
    rw [integral_mul_const, ← Profile.mass, hd.prob, one_mul]

  rw [← h]
  refine norm_integral_le_of_norm_le ((d n).integrable.mul_const _)
    (ae_of_all _ fun z ↦ ?_)
  rw [← smul_sub, norm_smul, Profile.norm_apply, ← dist_eq_norm]
  by_cases hz : d n z = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left
      (Metric.mem_ball.mp (hn (show z ∈ support (d n) from hz))).le ((d n).nonneg _)

lemma Delta.weak (hd : Delta d) (hf : Continuous f) (hb : ∃ C, ∀ z, ‖f z‖ ≤ C) :
    Tendsto (fun n ↦ ∫ z, d n z • f z ∂kappa G) atTop (𝓝 (f 1)) := by
  obtain ⟨a,ha,h⟩ := hd.soft
  obtain ⟨C,hC⟩ := hb
  refine (ha.weak hf ⟨_,hC⟩).congr_dist ?_
  refine squeeze_zero (fun _ ↦ dist_nonneg) (g := fun n ↦ dist (d n) (a n) * C)
    (fun n ↦ ?_) (by simpa using h.mul_const C)
  rw [dist_comm, dist_eq_norm, ← integral_sub (int_weighted hf ⟨_,hC⟩ _)
      (int_weighted hf ⟨_,hC⟩ _), Profile.dist_eq, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (((d n).integrable.sub (a n).integrable).norm.mul_const C)
    (ae_of_all _ fun z ↦ ?_)
  rw [← sub_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _)

end

lemma spec_eq_integral (f : Profile G) (p : StarIndex G) :
    spec f p = ∫ z, f z • TimeMode.ρ p z⁻¹ ∂kappa G := by
  change sample (color f) _ _ = _
  rw [sample_eq_integral (color_signal f).integrable]
  simp [color_apply]

lemma Delta.spec_point (hd : Delta d) (p : StarIndex G) :
    Tendsto (fun n ↦ spec (d n) p) atTop (𝓝 1) := by
  let X := TimeMode.urep p
  have h := hd.weak (X.continuous_ρ.comp continuous_inv)
    ⟨_, fun _ ↦ (X.frobenius_ρ _).le⟩
  simpa [spec_eq_integral] using h

lemma spec_contract {f : Profile G} (hf : f.mass = 1) (p : StarIndex G) (A : p.1.Mat) :
    ‖spec f p * A‖ ≤ ‖A‖ := by
  let X := TimeMode.urep p
  have hi : Integrable (fun z ↦ f z • TimeMode.ρ p z⁻¹) (kappa G) :=
    int_weighted (X.continuous_ρ.comp continuous_inv) ⟨_, fun _ ↦ (X.frobenius_ρ _).le⟩ f
  rw [spec_eq_integral, ← integral_matrix_mul_right hi]
  have h : (∫ z, f z * ‖A‖ ∂kappa G) = ‖A‖ := by
    rw [integral_mul_const, ← Profile.mass, hf, one_mul]
  refine le_trans (norm_integral_le_of_norm_le (f.integrable.mul_const ‖A‖)
    (ae_of_all _ fun z ↦ ?_)) h.le
  rw [smul_mul_assoc, norm_smul, f.norm_apply]
  exact le_of_eq (congrArg _ (Matrix.frobenius_norm_unitary_mul (X.unitary _) A))

lemma Delta.drifts (hd : Delta d) (s : SpecSky E S h) :
    s.Drifts atTop (fun n ↦ spec (d n)) 1 where
  point p _ := hd.spec_point p
  bound := ⟨fun X ↦ ‖(1:X.Mat)‖,Eventually.of_forall fun n p ↦ by
    simpa using spec_contract (hd.prob n) p 1⟩



lemma Approx.const (f : Profile G) : Approx (fun _ ↦ f) f :=
  ⟨tendsto_const_nhds,_,f.hasCompactSupport,Eventually.of_forall fun _ ↦ subset_tsupport _⟩

variable [SecondCountableTopology G]

lemma dist_stir_left (f g k : Profile G) :
    dist (stir f k) (stir g k) ≤ dist f g * k.mass := by
  rw [Profile.dist_eq, Profile.dist_eq]
  simpa [-Real.norm_eq_abs, Profile.mass, coe_stir, sub_mulConv f.isSignal g.isSignal k.isSignal]
    using integral_norm_mulConv_le (μ := kappa G) (f.isSignal.sub g.isSignal) k.isSignal

lemma dist_stir_right (f g k : Profile G) :
    dist (stir f g) (stir f k) ≤ f.mass * dist g k := by
  rw [Profile.dist_eq, Profile.dist_eq]
  simpa [-Real.norm_eq_abs, Profile.mass, coe_stir, mulConv_sub f.isSignal g.isSignal k.isSignal]
    using integral_norm_mulConv_le (μ := kappa G) f.isSignal (g.isSignal.sub k.isSignal)

variable [T2Space G]

lemma Tiny.approximate (hd : Tiny d) (f : Profile G) :
    Tendsto (fun n ↦ stir f (d n)) atTop (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨U,hU,h⟩ := exists_nhds_one_integral_norm_mulConv_sub_le_right
    (μ := kappa G) f.isSignal (half_pos he)
  filter_upwards [hd.shrinks U hU] with n hn
  rw [Profile.dist_eq]
  exact lt_of_le_of_lt (h _ (d n).isSignal (d n).nonneg (hd.prob n) hn) (half_lt_self he)

lemma Approx.stir_delta {f : ℕ → Profile G} {g : Profile G} (hf : Approx f g)
    (hd : Delta d) :
    Approx (fun n ↦ stir (f n) (d n)) g := by
  obtain ⟨K,hK,h1⟩ := hf.2
  obtain ⟨L,hL,h2⟩ := hd.support
  refine ⟨?_,_,hK.mul hL,(h1.and h2).mono fun _ ⟨h1,h2⟩ ↦
    (support_mulConv _ _ _).trans (Set.mul_subset_mul h1 h2)⟩
  obtain ⟨a,ha,h⟩ := hd.soft
  refine (ha.approximate g).congr_dist ?_
  have ht := (tendsto_iff_dist_tendsto_zero.mp hf.1).add (h.const_mul g.mass)
  rw [mul_zero, add_zero] at ht
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ht
  rw [dist_comm]
  refine (dist_triangle _ (stir g (d n)) _).trans (add_le_add ?_ (dist_stir_right ..))
  simpa [hd.prob] using dist_stir_left (f n) g (d n)

end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections
