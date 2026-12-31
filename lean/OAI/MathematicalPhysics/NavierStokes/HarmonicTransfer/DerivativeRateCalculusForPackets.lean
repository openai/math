module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketFieldsAndMoments

/-!
# Derivative-rate calculus for packets

A companion to the macro-symbol calculus in `Pack`, for preserving
regularity in additional directions through the lane equations
(Paper II A8, A15). The algebra property is for the actual packet
coefficients — no modulation required — and applies especially
to vertical variables.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set
open scoped FastPack

variable [Scale]

/-! ## Rates along vertical coordinates -/

theorem Band.rateOK {b : Band} (h : 1 ≤ b.len) {r : ℝ} (hr : 1 ≤ r) :
    b.tile.RateOK 1 (fun _ => r) := by
  have hp := zero_lt_one.trans_le hr
  refine Tile.rateOK_interval b.ordConnected b.lo_mem b.hi_mem hp ?_
  exact (inv_le_one_of_one_le₀ hr).trans (by simpa [Band.len] using norm_mono zero_le_one h)

theorem rate_y {r : ℝ} (hr : 1 ≤ r) : ySlab.RateOK (0, 1) (fun _ => r) :=
  (Band.rateOK (b := yBand) (by change (1 : 𝓡) ≤ 1 - 0; norm_num) hr).right

theorem rate_q {r : ℝ} (hr : 1 ≤ r) : qSlab.RateOK (0, 1) (fun _ => r) :=
  (Band.rateOK (b := qBand) (by change (1 : 𝓡) ≤ 4 - 1 / 2; norm_num) hr).right

theorem rate_q_B : qSlab.RateOK (0, 1) (fun _ => ‖B‖) :=
  rate_q (by rw [norm_cpowN, Real.one_le_exp_iff]; norm_num)

theorem yRateOK : ySlab.RateOK (0, 1) (fun _ => 1) :=
  rate_y le_rfl

theorem qyRateOK : qSlab.RateOK ((0, 1), 0) (fun _ => 1) :=
  yRateOK.left

/-! ## The packet rates -/

/-- A directional derivative rate for each coefficient.
If the profile satisfies `RateOK`, then derivatives admit sharp
bounds by interpolation and this condition is closed. -/
def Packet.Rate {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] {b : Tile X}
    (v : X) (r : X → ℝ) (f : Packet b) : Prop :=
  ∀ i, TrigonometricField.Rate v r (f i)

abbrev Ypk.YRate (f : Ypk) : Prop := Packet.Rate (0, 1) (fun _ => 1) f

abbrev Qpkt.YRate (f : Qpkt) : Prop := Packet.Rate ((0, 1), 0) (fun _ => 1) f

namespace Packet

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {b : Tile X}
  {v : X} {ρ : X → ℝ} {f g : Packet b}

theorem isClosed_rate (ok : b.RateOK v ρ) :
    IsClosed {f : Packet b | Rate v ρ f} :=
  Pack.isClosed_coeff (fun _ => TrigonometricField.Rate v ρ)
    (fun _ => TrigonometricField.isClosed_rate ok)

theorem pd_iter_apply (v : X) (n : ℕ) (f : Packet b) (i) :
    (pd v)^[n] f i = TrigonometricField.pdn v n (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', TrigonometricField.pdn_succ', ← ih]; rfl

namespace Rate

theorem zero : Rate v ρ (0 : Packet b) := fun _ => .zero

theorem add (hf : Rate v ρ f) (hg : Rate v ρ g) : Rate v ρ (f + g) :=
  fun i => (hf i).add (hg i)

theorem neg (hf : Rate v ρ f) : Rate v ρ (-f) := fun i => (hf i).neg

theorem sub (hf : Rate v ρ f) (hg : Rate v ρ g) : Rate v ρ (f - g) :=
  fun i => (hf i).sub (hg i)

theorem star (hf : Rate v ρ f) : Rate v ρ (star f) := fun i => (hf (-i)).star

theorem csmul (hf : Rate v ρ f) (c : 𝓒) : Rate v ρ (c • f) :=
  fun i => (hf i).smul _

theorem smul (hf : Rate v ρ f) (c : 𝓡) : Rate v ρ (c • f) := by
  rw [← algebraMap_smul 𝓒 c f]
  exact hf.csmul _

theorem part (hf : Rate v ρ f) (p : Label → Prop) : Rate v ρ (f.part p) := by
  intro i
  obtain ⟨_, h⟩ := part_coeff p f i
  exact h.symm ▸ (hf i).smul _

theorem scale (hf : Rate v ρ f) {a : Label → 𝓒} {C : ℝ} (ha : ∀ i, ‖a i‖ ≤ C) :
    Rate v ρ (Pack.scale a ha f) := fun i => (hf i).smul _

theorem da (hf : Rate v ρ f) : Rate v ρ (da f) := hf.scale _
theorem mean (hf : Rate v ρ f) : Rate v ρ (mean f) := hf.part _
theorem pane (hf : Rate v ρ f) : Rate v ρ (pane f) := hf.part _
theorem kp (hf : Rate v ρ f) : Rate v ρ (kp f) := hf.part _
theorem boost (hf : Rate v ρ f) : Rate v ρ (boost f) := hf.scale _
theorem relax (hf : Rate v ρ f) : Rate v ρ (relax f) := hf.scale _

theorem sum {ι : Type*} {s : Finset ι} {u : ι → Packet b}
    (h : ∀ i ∈ s, Rate v ρ (u i)) : Rate v ρ (∑ i ∈ s, u i) :=
  Finset.sum_induction u _ (fun _ _ => add) zero h

theorem tsum {ι : Type*} {u : ι → Packet b} (h : ∀ i, Rate v ρ (u i)) (ok : b.RateOK v ρ) :
    Rate v ρ (∑' i, u i) :=
  tsum_induction (p := Rate v ρ) zero (fun _ _ => add) (isClosed_rate ok) h

theorem one (ok : b.RateOK v ρ) : Rate v ρ (1 : Packet b) :=
  Pack.single_coeff (fun _ => TrigonometricField.Rate v ρ) (fun _ => .zero)
    (.one fun _ hx => (ok.pos _ hx).le)

theorem mul (hf : Rate v ρ f) (hg : Rate v ρ g) (ok : b.RateOK v ρ) : Rate v ρ (f * g) :=
  fun _ => Pack.mul_apply_mem .zero (fun _ _ => TrigonometricField.Rate.add)
    (TrigonometricField.isClosed_rate ok)
    (fun j k _ => (hf j).mul (hg k))

theorem pow (hf : Rate v ρ f) (n : ℕ) (ok : b.RateOK v ρ) : Rate v ρ (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one ok
  | succ n ih => rw [pow_succ]; exact ih.mul hf ok

theorem inverse (hf : Rate v ρ f) (h : ‖f - 1‖ < 1) (ok : b.RateOK v ρ) :
    Rate v ρ (Ring.inverse f) := by
  have geo := (hasSum_geom_series_inverse (1 - f) (by rwa [norm_sub_rev])).tsum_eq
  rw [sub_sub_cancel] at geo
  rw [← geo]
  exact tsum (fun n => ((one ok).sub hf).pow n ok) ok

theorem of_pd_eq_zero (h : pd v f = 0) (ok : b.RateOK v ρ) : Rate v ρ f :=
  fun i => .of_pd_eq_zero (fun x hx => (ok.pos x hx).le) (DFunLike.congr_fun h i)

variable {r : ℝ}

theorem norm_pd_iter_le (hf : Rate v (fun _ => r) f) (n : ℕ) (ok : b.RateOK v (fun _ => r)) :
    ‖(pd v)^[n] f‖ ≤ ‖f‖ * r ^ n :=
  norm_le fun i x hx => by
    rw [pd_iter_apply]
    exact ((hf i).rateAt ok hx n).trans (mul_le_mul_of_nonneg_right (Pack.norm_apply_le f i)
      (pow_nonneg (ok.pos x hx).le _))

/-- Commuting through an operator. No rate cost from the operator norm. -/
theorem of_commute {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] {c : Tile Y} {w : Y} {P : Packet b → Prop}
    (hf : Rate v (fun _ => r) f) (ok : b.RateOK v (fun _ => r))
    (hp : P f) (step : ∀ g, P g → P (pd v g))
    (L : Packet b →L[𝓒] Packet c)
    (h : ∀ g, P g → pd w (L g) = L (pd v g)) :
    Rate w (fun _ => r) (L f) := by
  refine fun i => ⟨‖L‖ * ‖f‖, fun y _ n => ?_⟩
  have aux (k : ℕ) : P ((pd v)^[k] f) ∧ (pd w)^[k] (L f) = L ((pd v)^[k] f) := by
    induction k with
    | zero => exact ⟨hp, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨step _ ih.1, (congrArg (pd w) ih.2).trans (h _ ih.1)⟩
  rw [← pd_iter_apply, (aux n).2, mul_assoc]
  exact (norm_at_le ..).trans ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hf.norm_pd_iter_le n ok) (norm_nonneg _)))

theorem pdn (hf : Rate v ρ f) (w) (n : ℕ) (ok : b.RateOK v ρ) :
    Rate v ρ ((pd w)^[n] f) := by
  intro i
  rw [pd_iter_apply]
  exact (hf i).pdn ok w n

theorem pd (hf : Rate v ρ f) (w) (ok : b.RateOK v ρ) : Rate v ρ (pd w f) :=
  fun i => (hf i).pd ok _

variable [Frame X]

theorem dt (hf : Rate v ρ f) (ok : b.RateOK v ρ) : Rate v ρ (dt f) := hf.pd _ ok

theorem dz (hf : Rate v ρ f) (ok : b.RateOK v ρ) : Rate v ρ (dz f) := hf.pd _ ok

theorem red (hf : Rate v ρ f) (ok : b.RateOK v ρ) : Rate v ρ (red f) := by
  rw [red_eq]
  exact (hf.mean.dz ok).relax.add hf.pane

theorem gz (hf : Rate v ρ f) (ok : b.RateOK v ρ) : Rate v ρ (gz f) := by
  rw [gz_eq]
  exact hf.mean.boost.add (hf.pane.dz ok)

end HarmonicTransfer.Packet.Rate

end

end OAI.MathematicalPhysics.NavierStokes
