module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Smooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Phase.Cyclic.Cyclic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Gauge

/-!
Translation cost on a hot quantum ghost, controlled by the phase test.
Basic case (full cycle sized k) and amplified case
(shorter cycle but testing a much fainter signal).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky

open Phase.Cyclic Info

variable {S : World} {X : Type} [Finite X] [Nonempty X]

/-- Cost of subtracting on a hot quantum ghost. -/
@[expose] def toll {G : Type} [Finite G] [AddCommGroup G]
    (x : S.Sky X) (j : X → G) : ℝ :=
  x.cost 1 (fun a => MatU.perm (Equiv.subRight (j a)))

variable {N : ℕ} [NeZero N]
variable (x : S.Sky X) (j : X → ZMod N)

private def charge (v : ZMod N → ℂ) : ℝ :=
  x.cost 1 (fun a => gate (j a) v)

private theorem toll_eq : x.toll j = charge x j goal := by
  let f (a) := MatU.perm (Equiv.addLeft (j a))
  have h : x.toll j = x.cost 1 f := by
    rw [toll, ← cost_inv x 1 f]
    congr 1
    funext a
    simp only [Pi.inv_apply, f, ← MatU.perm_symm]
    congr 1
    ext b
    simp [sub_eq_add_neg, add_comm]
  obtain ⟨U,hu,e⟩ := exists_conj (N:=N)
  rw [h, charge, ← cost_conj x _ _ U⁻¹ hu.inv]
  simp only [inv_inv,e]
  exact (x.cost_kron_one _ f).symm

private theorem charge_add (u v) :
    charge x j (u+v) ≤ charge x j u + charge x j v := by
  simp only [charge, gate_add]
  exact x.cost_mul_le _ (fun a => gate (j a) u) _

private theorem start {z : ℂ} (hz : z ≠ 0)
    (v : ZMod N → ℂ) (h : ∀ g, ‖v g‖ * N ≤ S.k * ‖z‖) :
    charge x j v ≤ x.test (fun a => z * ((j a).val / (N:ℂ))) := by
  have hk := S.k_pos
  have hn := NeZero.pos N
  let w (g) := v g * N / (S.k * z)
  refine le_trans ?_ (x.phase_le_test _ w ?_)
  · apply le_of_eq
    rw [charge, phase]
    congr 1
    funext a
    unfold gate tone modulate
    refine congrArg _ (funext ?_)
    rintro ⟨g,t⟩
    dsimp [w]
    congr 1
    have : (S.k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  · intro g
    simp only [w, norm_div, norm_mul, Complex.norm_natCast]
    exact (div_le_one (by positivity)).mpr (h g)

theorem toll_basic {z : ℂ} (hz : (N:ℝ) ≤ S.k * ‖z‖) :
    x.toll j ≤ 8 * x.test (fun a => z * ((j a).val / (N:ℂ))) := by
  have hn := NeZero.pos N
  rw [toll_eq]
  refine cost_basic _ (charge_add x j) fun v hv => start x j ?_ _ fun g => ?_
  · rintro rfl; simp [hn.ne'] at hz
  · exact (mul_le_of_le_one_left (by positivity) (hv g)).trans hz

theorem toll_amp_of_smooth (hs : (x.fog _ 1).Smooth (special X (ZMod N)))
    {B d D : ℕ} (hB : 0 < B) (hN : N ≤ B^D)
    (hd : N * (B:ℝ) * (d+1) ≤ S.k)
    {z : ℂ} (hz : (2^d : ℝ)⁻¹ ≤ ‖z‖) :
    x.toll j ≤ D * (x.test (fun a => z * ((j a).val / (N:ℂ))) + 24) := by
  rw [toll_eq]
  refine cost_amp S.k_pos hB hN hd _ ?_ (charge_add x j) ?_ ?_ ?_ ?_
  · simp only [charge, gate_zero]; exact (cost_one ..).le
  · intro u v h
    simp only [charge, h]
  · refine ⟨2 * dist x (S.beacon X 1), fun v R hb => ?_⟩
    have hR := (hb 0).nonneg
    rw [charge, add_comm]
    refine (x.cost_le _ _ (S.beacon X 1)).trans (add_le_add
      ((cost_beacon _ _ le_rfl).trans ?_) le_rfl)
    calc
      _ ≤ S.μ * √(R^2) := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (avg_le fun _ => (hb _).charge_le)) S.μ_pos.le
      _ = _ := by rw [Real.sqrt_sq hR]; rfl
  · intro w
    unfold charge
    refine subAt_cost hs ?_ ?_
    · intro y
      refine ⟨fun a g => MatU.spin (expU (w g * y * (j a).val)), ?_, fun _ _ => MatU.det_spin _⟩
      simp only [MatU.spin_expU, MatU.block_diag]
      rfl
    · intro a i k
      by_cases e : i = k
      · cases i; subst k
        simp [gate]
        fun_prop
      · simp [gate,e]
  · intro v hv
    have hk := S.k_pos
    refine start x j (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hz)) v fun g => ?_
    calc
      _ ≤ (S.k:ℝ) / 2^d := (le_div_iff₀ (by positivity)).mpr (by linarith [hv g])
      _ ≤ _ := by rw [div_eq_mul_inv]; gcongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
