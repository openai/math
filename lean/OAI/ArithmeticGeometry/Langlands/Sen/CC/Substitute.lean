module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Boundary
public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Model.Action

/-!
# Substitution in the scalar series at the lower boundary

For a small motion, evaluating the action series at the corresponding
relative displacement gives the motion itself.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open Filter Topology

namespace Controlled

variable {A R K : Type*}

lemma transfer_mul [NormedRing A] [IsUltrametricDist A] [CompleteSpace A]
    [NontriviallyNormedField K] [NormedAlgebra K A]
    [NormedCommRing R] [Algebra R A] [IsBoundedSMul R A]
    {r} {a b c : ℕ → A} (ha : Controlled r a) (hb : Controlled r b) (hc : Controlled r c)
    (h : ∀ᶠ z : K in 𝓝 0, ev c z = ev a z * ev b z) {z : R} (hz : ‖z‖ < r) :
    ev c z = ev a z * ev b z := by
  have e : c = cauchy a b :=
    hc.unique (K := K) (ha.convolution hb) (by
      filter_upwards [h, (continuous_norm.tendsto _).eventually
        (gt_mem_nhds (by rw [norm_zero]; exact ha.1))] with w he hw
      rw [he, ha.ev_mul hb hw])
  rw [e, ha.ev_mul hb hz]

variable [NormedAddCommGroup A]

private def affine (x y : A) : ℕ → A
  | 0 => x
  | 1 => y
  | _ => 0

private lemma ev_affine [NormedRing R] [Module R A] (x y : A) (z : R) :
    ev (affine x y) z = x + z • y := by
  rw [ev, tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, affine]
  · intro n hn
    match n with
    | 0 | 1 => simp at hn
    | _+2 => simp [affine]

lemma transfer_affine [CompleteSpace A] [NontriviallyNormedField K] [NormedSpace K A]
    [NormedRing R] [Module R A]
    {r} {a : ℕ → A} (ha : Controlled r a) {x y : A}
    (h : ∀ᶠ z : K in 𝓝 0, ev a z = x + z • y) (z : R) :
    ev a z = x + z • y := by
  rw [ha.unique (b := affine x y) ?_ (h.mono (fun w he ↦ he.trans (ev_affine _ _ w).symm)),
    ev_affine]
  apply of_bound ha.1 (C := max ‖x‖ (‖y‖ * r))
  intro n
  match n with
  | 0 | 1 => simp [affine]
  | _+2 => simp [affine]

end Controlled

namespace Model

open NumberTheory.Langlands

open FF

variable [Theory] [Estimates] {p : ℕ} [Fact p.Prime] {b : Band p}
  {d : Type} [Fintype d] [DecidableEq d] {v : Rep p d} (m : Model b v)

def σ (x : m.S) (n : ℕ) : b.S := (m.scalar.coeff n x).val

lemma σ_control (x : m.S) : Controlled m.scalar.rad (m.σ x) :=
  let ⟨_, _, h⟩ := m.scalar.bound
  Controlled.of_bound m.scalar.pos (fun n ↦ h n x)

lemma σ_eval :
    ∀ᶠ z : ℚ_[p] in 𝓝 0, ∀ g, param g = z → ∀ x : m.S, ev (m.σ x) z = g • x.val := by
  filter_upwards [m.scalar_orbit, (continuous_norm.tendsto _).eventually
    (gt_mem_nhds (by rw [norm_zero]; exact m.scalar.pos))] with z h hz
  intro g hg x
  rw [← h g hg]
  apply HasSum.tsum_eq
  exact (m.scalar.hasSum hz x).map m.S.val continuous_subtype_val

def σlin {z : b.S} (hz : ‖z‖ < m.scalar.rad) : m.S →ₗ[ℚ_[p]] b.S where
  toFun x := ev (m.σ x) z
  map_add' x y := by
    apply HasSum.tsum_eq
    exact (((m.σ_control x).hasSum hz).add ((m.σ_control y).hasSum hz)).congr_fun
      (fun n ↦ by simp [σ, mul_add])
  map_smul' c x := by
    apply HasSum.tsum_eq
    exact (((m.σ_control x).hasSum hz).const_smul c).congr_fun
      (fun n ↦ by simp [σ])

def σalg {z : b.S} (hz : ‖z‖ < m.scalar.rad) : m.S →ₐ[ℚ_[p]] b.S :=
  AlgHom.ofLinearMap (m.σlin hz)
    (by
      have h : ∀ᶠ w : ℚ_[p] in 𝓝 0, ev (m.σ 1) w = 1 + w • (0 : b.S) := by
        filter_upwards [m.σ_eval, near_realize] with w h ⟨g, hg⟩
        rw [h g hg]; simp
      change ev (m.σ 1) z = 1
      simpa using (m.σ_control 1).transfer_affine h z)
    (fun x y ↦
      (m.σ_control x).transfer_mul (K := ℚ_[p]) (m.σ_control y) (m.σ_control (x*y)) (by
        filter_upwards [m.σ_eval, near_realize] with w h ⟨g, hg⟩
        rw [h g hg, h g hg, h g hg]
        exact smul_mul' ..) hz)

lemma continuous_σalg {z : b.S} (hz : ‖z‖ < m.scalar.rad) : Continuous (m.σalg hz) := by
  obtain ⟨C, -, h⟩ := m.scalar.bound
  exact ((m.σlin hz).mkContinuous C (fun x ↦
    Controlled.norm_ev_le (a := m.σ x) m.scalar.pos (fun n ↦ h n x) hz.le)).continuous

lemma σalg_τ {z : b.S} (hz : ‖z‖ < m.scalar.rad) :
    m.σalg hz (τ p b.J m.level) = t p (Cp p) b.J + z * t p (Cp p) b.J :=
  (m.σ_control _).transfer_affine (K := ℚ_[p]) (by
    filter_upwards [m.σ_eval, near_realize] with w h ⟨g, hg⟩
    rw [h g hg, m.highJ.val_τ, smul_t, ← hg, param, sub_smul, one_smul]
    abel) z

lemma substitute (hb : Boundary b) :
    ∀ᶠ h : ℕ in atTop, ∀ ψ : Twist p, ψ.Small h →
      ∀ x : m.S, ev (m.σ x) (ψ.z b) = ψ.map b.J x.val := by
  have hr : ‖(0 : b.S)‖ < m.scalar.rad := by simpa using m.scalar.pos
  let y₀ := y p b.J m.level
  let s := Metric.ball (Y p b.J m.level) (pExpRadius p)
  have hs : s ∈ 𝓝 (Y p b.J m.level) := Metric.ball_mem_nhds _ (pExpRadius_pos p)
  have ht : Tendsto (ev (m.σ y₀)) (𝓝 (0 : b.S)) (𝓝 (Y p b.J m.level)) := by
    have t := ((m.σ_control y₀).continuousAt hr).tendsto
    rw [Controlled.ev_zero, σ, Taylor.zero] at t
    exact t
  filter_upwards [hb.eventually ((continuous_norm.tendsto (0 : b.S)) (gt_mem_nhds hr)),
    hb.eventually (ht hs), eventually_Y b.J m.level hs] with h h₁ h₂ h₃ ψ hψ x
  have hz : ‖ψ.z b‖ < m.scalar.rad := h₁ ψ hψ
  let g := (ψ.map b.J).comp m.S.val
  have cg : Continuous g := B.continuous_map.comp continuous_subtype_val
  refine m.highJ.τ_ext (m.continuous_σalg hz) cg ?_ ?_ ?_ x
  · rw [← dist_eq_norm]; exact h₂ ψ hψ
  · rw [← dist_eq_norm]; exact h₃ ψ hψ
  · change _ = ψ.map b.J (τ ..).val
    rw [m.σalg_τ, m.highJ.val_τ, Twist.z, mul_assoc, Ring.inverse_mul_cancel _ hb.unit,
      mul_one, Twist.delta]
    abel

end Model
end OAI.ArithmeticGeometry.Langlands.Sen.CC
