module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Substitute

/-!
# Matching on the band

Continue the Frobenius transition identity analytically and combine with
the substitution lemma. Then truncate.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open FF Filter Topology
open scoped Analysis.Langlands.MNA

namespace Controlled

variable {R A : Type*} [NormedCommRing R]

lemma entry [NormedAddCommGroup A] [Module R A] [IsBoundedSMul R A] [CompleteSpace A]
    {d : Type*} [Fintype d] {r} {a : ℕ → Matrix d d A} (ha : Controlled r a)
    {z : R} (hz : ‖z‖ < r) (i j : d) :
    ev a z i j = ev (fun n ↦ a n i j) z :=
  let f : Matrix d d A →ₗ[R] A :=
    ⟨⟨fun x ↦ x i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  (ha.ev_map f (show Continuous (fun x : Matrix d d A ↦ x i j) by fun_prop) hz).symm

lemma pair_error [NormedRing A] [Algebra R A] [IsBoundedSMul R A]
    [CompleteSpace A] [IsUltrametricDist A] {r} {a b : ℕ → A}
    (ha : Controlled r a) (hb : Controlled r b) (N : ℕ) {M K : ℝ} (hM : 0 < M)
    (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : R), ‖z‖ < r → ∀ (δ : ℝ), ‖z‖ ≤ K * δ →
      ∀ u v : A, ‖u‖ ≤ M → ‖v‖ ≤ M → ev a z * u = ev b z * v →
      ‖∑ n ∈ Finset.range N, z ^ n • (a n * u - b n * v)‖ ≤ C * δ ^ N := by
  obtain ⟨C, hc, hC⟩ := ha.error (R := R) N
  obtain ⟨D, hd, hD⟩ := hb.error (R := R) N
  refine ⟨max C D * K ^ N * M, by positivity, fun z hz δ hδ u v hu hv e ↦ ?_⟩
  rw [mul_right_comm _ M, mul_assoc _ (K ^ N), ← mul_pow]
  simp only [smul_sub, ← smul_mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [← sub_add_sub_cancel _ (ev a z * u)]
  have nn := mul_nonneg (show 0 ≤ max C D by positivity)
    (pow_nonneg ((norm_nonneg z).trans hδ) N)
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [norm_sub_rev, ← sub_mul]
    exact (norm_mul_le ..).trans (mul_le_mul ((hC _ hz).trans (mul_le_mul
      (le_max_left ..) (pow_le_pow_left₀ (norm_nonneg _) hδ _) (by positivity)
      (by positivity))) hu (norm_nonneg _) nn)
  · rw [e, ← sub_mul]
    exact (norm_mul_le ..).trans (mul_le_mul ((hD _ hz).trans (mul_le_mul
      (le_max_right ..) (pow_le_pow_left₀ (norm_nonneg _) hδ _) (by positivity)
      (by positivity))) hv (norm_nonneg _) nn)

end Controlled

variable [Theory] {p : ℕ} [Fact p.Prime] {b : Band p}
  {d : Type} [Fintype d] [DecidableEq d] {v : Rep p d}

namespace Model

open Analysis.Langlands NumberTheory.Langlands

variable [Estimates] (m : Model b v)

def disk := min m.radius m.scalar.rad

lemma disk_pos : 0 < m.disk := lt_min m.control.1 m.scalar.pos

/-- Images of the frame action series. -/
def along (f : b.R →ₐ[ℚ_[p]] b.S) (n : ℕ) : Matrix d d b.S :=
  f.mapMatrix (m.frame.U n)

lemma res_control : Controlled m.disk (m.along b.res) :=
  (m.control.mono m.disk_pos (min_le_left ..)).image zero_le_one fun _ ↦
    (b.res_norm _).trans (one_mul _).ge

lemma phi_control : Controlled m.disk (m.along b.phi) :=
  (m.control.mono m.disk_pos (min_le_left ..)).image zero_le_one fun _ ↦
    (b.phi_norm _).trans (one_mul _).ge

lemma along_act (f : b.R →ₐ[ℚ_[p]] b.S) (hc : Continuous f)
    (hf : ∀ (g : Gp p) y, f (g • y) = g • f y) :
    ∀ᶠ z : ℚ_[p] in 𝓝 0, ∀ g, param g = z →
      ev (m.along f) z = (v.cyc b.J).act g (f.mapMatrix m.x) := by
  have hmat : Continuous (f.mapMatrix (m := d)) := by
    change Continuous (fun y : Matrix d d b.R ↦ y.map f)
    fun_prop
  filter_upwards [(continuous_norm.tendsto _).eventually
    (gt_mem_nhds (by rw [norm_zero]; exact m.control.1)), m.ev_frame] with z hz h
  intro g hg
  refine (m.control.ev_map f.mapMatrix hmat hz).trans ?_
  rw [h g hg, Cocy.act_apply, map_mul, Cocy.act_apply]
  exact congrArg₂ _ (Matrix.ext fun _ _ ↦ f.commutes _) (Matrix.ext fun _ _ ↦ hf g _)

/-- Action series on transition matrix entrywise. -/
def move (n : ℕ) : Matrix d d b.S :=
  Matrix.of fun i j ↦ m.σ ⟨_, m.trans i j⟩ n

lemma move_control : Controlled m.disk m.move := by
  refine Controlled.mono (r := m.scalar.rad) ?_ m.disk_pos (min_le_right ..)
  obtain ⟨C, hc, h⟩ := m.scalar.bound
  apply Controlled.of_bound m.scalar.pos (C := C * ‖b.transition m.x‖)
  intro n
  have hr := m.scalar.pos
  rw [← le_div_iff₀ (pow_pos hr _)]
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j ↦ ?_
  rw [le_div_iff₀ (pow_pos hr _)]
  exact (h n ⟨_, m.trans i j⟩).trans
    (mul_le_mul_of_nonneg_left (MNA.entry_le (b.transition m.x) i j) hc.le)

/-- Continued transition identity. -/
lemma continued {z : b.S} (hz : ‖z‖ < m.disk) :
    ev (m.along b.phi) z = ev (m.along b.res) z * ev m.move z := by
  refine m.res_control.transfer_mul (K := ℚ_[p]) m.move_control m.phi_control ?_ hz
  filter_upwards [m.along_act b.phi B.continuous_phi (fun g y ↦ B.phi_smul g y _ _),
    m.along_act b.res B.continuous_res (fun g y ↦ B.res_smul g y _),
    m.σ_eval, (continuous_norm.tendsto _).eventually
      (gt_mem_nhds (by rw [norm_zero]; exact m.disk_pos)), near_realize] with w hp hr hm hw hg
  obtain ⟨g, hg⟩ := hg
  have e : ev m.move w = g • b.transition m.x :=
    Matrix.ext fun i j ↦ (m.move_control.entry hw i j).trans (hm g hg ⟨_, m.trans i j⟩)
  rw [hp g hg, hr g hg, e, ← Cocy.act_mul, b.transition_eq]

def movedInv (ψ : Twist p) : Matrix d d b.R :=
  (ψ.map b.I).mapMatrix (m.x⁻¹).val

omit [Estimates] in
lemma movedInv_norm (ψ : Twist p) : ‖m.movedInv ψ‖ ≤ ‖(m.x⁻¹).val‖ :=
  MNA.norm_map_le _ fun y ↦ (B.norm_le_iff ..).mpr fun _ hs ↦
    (B.gauss_map_le hs y).trans (B.gauss_le_norm y hs)

lemma exact_glue (hb : Boundary b) :
    ∀ᶠ h : ℕ in atTop, ∀ ψ : Twist p, ψ.Small h → ‖ψ.z b‖ < m.disk ∧
      ev (m.along b.phi) (ψ.z b) * b.phi.mapMatrix (m.movedInv ψ) =
      ev (m.along b.res) (ψ.z b) * b.res.mapMatrix (m.movedInv ψ) := by
  filter_upwards [hb.eventually (Metric.ball_mem_nhds _ m.disk_pos), m.substitute hb]
    with h hd hs ψ hψ
  have hz : ‖ψ.z b‖ < m.disk := by simpa using hd ψ hψ
  refine ⟨hz, ?_⟩
  let F := (ψ.map b.J).mapMatrix (m := d)
  have e : ev m.move (ψ.z b) = F (b.transition m.x) :=
    Matrix.ext fun i j ↦ (m.move_control.entry hz i j).trans (hs ψ hψ ⟨_, m.trans i j⟩)
  have ep : F (b.phi.mapMatrix (m.x⁻¹).val) = b.phi.mapMatrix (m.movedInv ψ) :=
    Matrix.ext fun _ _ ↦ B.map_phi _
  have er : F (b.res.mapMatrix (m.x⁻¹).val) = b.res.mapMatrix (m.movedInv ψ) :=
    Matrix.ext fun _ _ ↦ B.map_res _
  rw [m.continued hz, mul_assoc, e, ← ep, ← er, ← map_mul, Band.transition,
    mul_assoc (b.res.mapMatrix _), ← map_mul, Units.mul_inv, map_one, mul_one]

theorem matching (hb : Boundary b) : Matching v.ρ m.frame where
  galois := m.galois
  twist N := by
    obtain ⟨K, hK, hk⟩ := hb.bound
    obtain ⟨C, hc, hC⟩ := m.phi_control.pair_error (R := b.S) m.res_control N
      (show 0 < max ‖(m.x⁻¹).val‖ 1 by positivity) hK
    refine ⟨C, hc, ?_⟩
    filter_upwards [m.exact_glue hb, hk] with h he hkh ψ hψ
    obtain ⟨hz, he⟩ := he ψ hψ
    have hm := (m.movedInv_norm ψ).trans (le_max_left _ 1)
    refine le_trans ?_ (hC _ hz _ (hkh ψ hψ).2 _ _
      ((b.phi_norm _).trans hm) ((b.res_norm _).trans hm) he)
    simp only [along, ← map_mul]
    exact le_rfl

end Model
end OAI.ArithmeticGeometry.Langlands.Sen.CC
