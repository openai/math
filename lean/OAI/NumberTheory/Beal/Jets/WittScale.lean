module

public import OAI.NumberTheory.Beal.Jets.LateGhost
public import OAI.NumberTheory.Beal.Jets.WittView
public import OAI.NumberTheory.Beal.ScaledModel.Padic
import OAI.NumberTheory.Transcendence.Arith.Local.Basic

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ScaledModel

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter
open OAI.NumberTheory.ABC.Witt Jets

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (L : ScaledModel v κ)
local notation "p" => v.resPrime.val
variable {x : ℂ_[v.resPrime.val]}

/-- Section with arbitrary precision choice as a function of the stage precision. -/
private def sample (f : ℕ → ℕ) (x : ℂ_[p]) (j : L.ι) : L.R j :=
  L.red j (L.cp j.1 (f (LocalModel.prec j.2)) x)

private lemma cp_ne (h : x ≠ 0) (i n) : L.cp i n x ≠ 0 := by
  intro h0
  have hp : (0:ℝ) < ‖x‖ ^ L.t i := by positivity
  rwa [← L.av_cp i n, h0, map_zero, lt_self_iff_false] at hp

private lemma sample_dvd (hx : ‖x‖ ≤ 1) (h : x ≠ 0) (f g : ℕ → ℕ) :
    ∀ᶠ j in L.U, sample L f x j ∣ sample L g x j := by
  rw [L.eventually_iff]
  refine Eventually.of_forall fun i => ?_
  let c (n : ℕ) := L.cp i (g n) x / L.cp i (f n) x
  have hc (n : ℕ) : c n ∈ (L.lab i).O := by
    refine (L.lab i).mem_O_of_alg ?_ ?_
    · unfold c
      rw [map_div₀, L.av_cp, L.av_cp]
      exact div_self_le_one _
    · unfold c
      rw [div_eq_mul_inv]
      exact (L.cp_alg ..).mul (L.cp_alg ..).inv
  filter_upwards [(L.lab i).eventually_mem_S_seq c hc,
    (L.lab i).eventually_mem_S_seq (fun n => L.cp i (f n) x) (fun n => L.cp_mem_O i (f n) hx)] with k hc hk
  refine ⟨(L.lab i).red k (c (LocalModel.prec k)), ?_⟩
  unfold sample red; dsimp
  rw [← LocalModel.red_mul _ hk hc]
  simp [c, mul_div_cancel₀ _ (cp_ne L h _ _)]

lemma val_associated_sec (hx : ‖x‖ ≤ 1) (h : x ≠ 0) :
    ∃ y, L.Val y (κ * (-Real.log ‖x‖)) ∧
      (∀ᶠ j in L.U, y j ∣ L.sec x j) ∧ (∀ᶠ j in L.U, L.sec x j ∣ y j) := by
  refine ⟨sample L (fun _ => 0) x, ?_, sample_dvd L hx h _ id, sample_dvd L hx h id _⟩
  refine ⟨fun i => L.cp i 0 x, Eventually.of_forall fun _ => ⟨L.cp_mem_O _ _ hx, cp_ne L h _ _⟩,
    Eventually.of_forall fun _ => rfl, ?_⟩
  apply (L.tendsto_bt.mul_const _).congr
  intro i
  rw [L.av_cp, Real.log_rpow (norm_pos_iff.mpr h), mul_assoc, mul_neg]

variable {L} [WindowLaws L]
variable {c : Cut} {a : ℝ} {f : ℝ → ℝ}
variable {n : ℕ} {Ω : World L.series}

lemma view_pull_witt_dvd (hf : Radial a f) {x y : ∀ j, L.R j}
    (h : ∀ᶠ j in L.U, x j ∣ y j) :
    (L.view c (W.shape p n) a f).pull (up a) (fun j => .mulLeft (W.teich (y j))) ≤
      (L.view c (W.shape p n) a f).pull (up a) (fun j => .mulLeft (W.teich (x j))) := by
  obtain ⟨z,hz⟩ : ∃ z : ∀ j, L.R j, ∀ᶠ j in L.U, y j = x j * z j := by
    choose! z hz using fun j (h : x j ∣ y j) => h
    exact ⟨z,h.mono hz⟩

  rw [Probe.le_iff]
  intro Ω u
  rw [World.has_pull, World.has_pull]
  rintro ⟨ht,hu⟩
  refine ⟨ht, (has_view_bilin_const hf (W.mul_op p n) (fun j => W.teich (z j)) hu).congr ?_⟩
  filter_upwards [hz] with j hj
  funext ω
  change W.teich (z j) * (W.teich (x j) * u j ω) = W.teich (y j) * u j ω
  rw [hj, mul_comm (x j), map_mul, mul_assoc]

lemma view_pull_witt_sec (hf : Radial a f) (hx : ‖x‖ ≤ 1) (h : x ≠ 0) :
    (L.view c (W.shape p n) a f).pull (up a) (fun j => .mulLeft (W.teich (L.sec x j))) =
      L.view c (W.shape p n) a (fun r => max a (f r - (κ * (-Real.log ‖x‖)) / r)) := by
  obtain ⟨_,hv,h₁,h₂⟩ := val_associated_sec L hx h
  rw [le_antisymm (view_pull_witt_dvd hf h₁) (view_pull_witt_dvd hf h₂)]
  exact view_pull_scale hf hv

omit [WindowLaws L] in
private lemma pow_root (L : ScaledModel v κ) (n : ℕ) :
    ∃ y, L.Val y (κ * (Real.log p / (p : ℝ)^n)) ∧
      ∀ᶠ j in L.U, y j ^ (p ^ n) ∣ (p : L.R j) := by
  have hp := pow_pos v.resPrime.prop.pos n
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) hp
  have hx₀ : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne'] at hx
    exact (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero) hx.symm
  have hx₁ : ‖x‖ ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg x) hp.ne', ← norm_pow, hx]
    exact (Local.norm_p_lt_one ..).le
  obtain ⟨y,hv,hd,_⟩ := val_associated_sec L hx₁ hx₀
  refine ⟨y, ?_, ?_⟩
  · have he := congrArg (fun x => Real.log ‖x‖) hx
    rw [norm_pow, Real.log_pow, Nat.cast_pow, Local.norm_p, Real.log_inv] at he
    have hp' : 0 < (p : ℝ)^n := by exact_mod_cast hp
    rwa [show Real.log p / (p : ℝ)^n = -Real.log ‖x‖ from
      (div_eq_iff hp'.ne').mpr (by rw [neg_mul, mul_comm, he, neg_neg])]
  · filter_upwards [hd,L.sec_pow hx₁ (p^n)] with j hd he
    rw [hx, sec_natCast] at he
    rw [he]
    exact pow_dvd_pow_of_dvd hd _

lemma has_view_witt_kernel (hf : Radial a f)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * (Real.log p / (p : ℝ)^n))
    {z} (hz : Ω.Has (Probe.tap (up a) :
      Probe L.series c.I (fun j => W p n (L.R j))) z)
    (hk : ∀ j ω, W.map (Red.mk p) (z j ω) = 0) :
    Ω.Has (L.view c (W.shape p n) a f) z := by
  obtain ⟨_,hv,hd⟩ := pow_root L n
  obtain ⟨ht,ha⟩ := World.has_tap.mp hz
  refine has_view_of_range hf hv he ht ha (hd.mono fun j hd ω => ?_)
  obtain ⟨y,hy⟩ := W.teich_dvd_of_reduction hd _ (hk j ω)
  exact ⟨y,hy.symm⟩

lemma has_view_scalar_kernel (hf : Radial a f)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * (n * Real.log p))
    {z} (hz : Ω.Has (Probe.tap (up a) : Probe L.series c.I L.R) z)
    (hk : ∀ j ω, Red.mk (p^n) (z j ω) = 0) :
    Ω.Has (L.view c .id a f) z := by
  obtain ⟨ht,ha⟩ := World.has_tap.mp hz
  refine has_view_of_dvd hf (L.val_p.pow n) (by rwa [mul_left_comm]) ht ha
    (Eventually.of_forall fun j ω => ?_)
  simpa only [Nat.cast_pow] using Red.mk_eq_zero.mp (hk j ω)

end OAI.NumberTheory.Beal.ScaledModel
