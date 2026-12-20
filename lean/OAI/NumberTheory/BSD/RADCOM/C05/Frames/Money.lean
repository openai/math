module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Perturb
public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Compress
public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Diagonal

/-!

# The penalty

Perturbation certificate with explicit money required, pleasant
under column choice; this penalty also covers slopes and envelope
from calibration. Show that for suitably slow dial growth, expected
money goes to zero.

-/

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast Matrix Matrix.Norms.Frobenius Gauss.SignMetric MatMeasure

variable {κ : Bool → ℝ}

namespace Dial

variable (d : Dial) {A : Arena κ} {r : ℕ}
  (p : Plan A r)

def errLoss (w : Col r d.m) := d.lossAvg p.h (design p.cxy w)

def errMass (w : Col r d.m) := d.mass (design p.cxy w)

def money (w : Col r d.m) :=
  (p.compress w).E + p.slopeCap w +
    (d.budget (p.slopeCap w) (d.errLoss p w) (d.errMass p w) / d.n^2 +
      d.δ * (2 * (p.compress w).hatS))

@[fun_prop] theorem ple_errMass : Pleasant (d.errMass p) := by
  unfold errMass mass; fun_prop

variable [A.Valid]

@[fun_prop] theorem ple_errLoss : Pleasant (d.errLoss p) := by
  unfold errLoss lossAvg; fun_prop

@[fun_prop] theorem ple_money : Pleasant (d.money p) := by
  unfold money budget; fun_prop

theorem money_nn (w) : 0 ≤ d.money p w :=
  add_nonneg (add_nonneg ((p.compress w).E_nn) (p.slopeCap_nn w))
    (d.bound_nn (p.compress w) _ (p.slopeCap_nn w))

theorem spend (u : Line) (w : Col r d.m) {ε : ℝ} (he : 0 < ε) :
    let q := p.compress w
    ∃ h', Nonempty (A.Move p.h h') ∧
      q.E + q.slope ^ 2 + ((q.grade h').hatOff / 2 + (q.grade h').slope ^ 2) ≤
        d.money p w + ε := by
  obtain ⟨h', t, hh⟩ := d.perturb _ _ u (p.compatible w) he
  refine ⟨h', t, ?_⟩
  unfold money
  rw [add_assoc (_ + p.slopeCap w)]
  have h := p.cmp_slope d.mp w
  exact add_le_add (add_le_add le_rfl h)
    (hh.trans (add_le_add (d.bound_mono _ _ h) le_rfl))

theorem avg_errLoss :
    avg (gauss _) (d.errLoss p) ≤ p.lossCap d.m (5 * Real.sqrt d.m) := by
  unfold errLoss lossAvg
  rw [avg_comm (by fun_prop), ← avg_const d.μ (p.lossCap ..)]
  apply avg_mono_ae (by fun_prop) (by fun_prop)
  refine d.law.support.mono fun X hX => p.avg_loss d.mp hX.1 ?_
  apply (norm_sub_le ..).trans
  have h : ‖X‖ ≤ 4 * Real.sqrt d.m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num only; exact hX.2
  rw [← Real.sqrt_sq (norm_nonneg (1 : Mat d.m)), mat_one_sq]
  linarith only [h]

omit [A.Valid] in
theorem avg_errMass :
    avg (gauss _) (d.errMass p) ≤ 16 * d.m * p.S := by
  unfold errMass mass
  rw [avg_comm (by fun_prop), ← avg_const d.μ (16 * d.m * p.S)]
  apply avg_mono_ae (by fun_prop) (by fun_prop)
  refine d.law.support.mono fun X hX => ?_
  rw [p.avg_design]
  exact mul_le_mul_of_nonneg_right hX.2 p.S_nn

end Dial

/-- Choose dial sequences. -/
theorem HasNoise.dials (h : HasNoise) :
    ∃ d : ℕ → Dial, Tendsto (fun n => (d n).n) atTop atTop ∧
      Tendsto (fun n => (d n).δ) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨fun n => ⟨n+1, Nat.succ_pos _, δ (n+1),
    (h _ (Nat.succ_pos _)).1, (h _ (Nat.succ_pos _)).2.some⟩,
    tendsto_add_atTop_nat 1, hδ.comp (tendsto_add_atTop_nat 1)⟩

variable {A : ℕ → Arena κ} [∀ n, (A n).Valid]
  {r : ℕ → ℕ} {u : Line} {p : Plans A r}

structure Slow (u : Line) (p : Plans A r) (d : ℕ → Dial) : Prop extends Balanced u p where
  grow : Tendsto (fun n => (d n).n) u.l atTop
  shift : u.g (fun n => (d n).δ) ≺ 1
  zero : u.g (fun n => (p n).lossCap (d n).m 0) ≺ 1
  loss : u.g (fun n => (d n).m * (p n).lossCap (d n).m (5 * Real.sqrt (d n).m)) ≺ 1
  fast : u.g (fun n => (d n).m * ((p n).calibration false + (p n).calibration true)) ≺ 1

theorem Balanced.slow (b : Balanced u p) (h : HasNoise) :
    ∃ d, Slow u p d := by
  obtain ⟨d, hg, hs⟩ := h.dials
  have : ∀ᶠ k in u.diag atTop, Slow u p (fun n => d (k n)) := by
    have hl (m : ℕ) :
        u.g (fun n => m * (p n).lossCap m (5 * Real.sqrt m)) ≺ 1 := by
      gtrop u [b.lossCap m (5 * Real.sqrt m)]
    have hf (m : ℕ) :
        u.g (fun n => m * ((p n).calibration false + (p n).calibration true)) ≺ 1 := by
      gtrop u [b.cal false, b.cal true]
    filter_upwards [u.diag_self atTop,
      u.diag_much (.of_forall fun i => b.lossCap (d i).m 0),
      u.diag_much (.of_forall fun i => hl (d i).m),
      u.diag_much (.of_forall fun i => hf (d i).m)] with k hk hz hl' hf'
    exact ⟨b, hg.comp hk, u.much_iff.mpr (hs.comp hk), hz, hl', hf'⟩
  obtain ⟨k,hk⟩ := this.exists
  exact ⟨_, hk⟩

theorem Line.much_of_le (u : Line) {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : ∀ n, f n ≤ g n) {t : u.K} (hg : u.g g ≺ t) : u.g f ≺ t := by
  gtrop u [hf, h, hg]

theorem Line.grow_of_le (u : Line) {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : ∀ n, f n ≤ g n) {t : u.K} (hg : u.g g ≼ t) : u.g f ≼ t := by
  gtrop u [hf, h, hg]

namespace Slow

variable {d : ℕ → Dial} (h : Slow u p d)
include h

omit [∀ n, (A n).Valid] in
theorem grow_m : Tendsto (fun n => (d n).m) u.l atTop :=
  (tendsto_pow_atTop (by decide)).comp h.grow

theorem avg_E :
    u.g (fun n => avg (gauss (Col (r n) (d n).m)) (fun w => ((p n).compress w).E)) ≺ 1 := by
  have hm : u.g (fun n => avg (gauss (Half (d n).m)) (fun x => radial x ^ 4)) ≈ᵢ u.c 1 :=
    u.limit_iff.mpr ((tendsto_avg_radial 4).comp h.grow_m)
  refine u.much_of_le
    (fun _ => ann _ fun _ => Shape.E_nn _) (fun n => (p n).avg_cmp_E) ?_
  gtrop u [hm, h.env]

theorem avg_slope :
    u.g (fun n => avg (gauss (Col (r n) (d n).m)) (p n).slopeCap) ≼
      (u.g (fun n => (d n).m))⁻¹ := by
  refine u.grow_of_le (fun n => ann _ ((p n).slopeCap_nn))
    (fun n => (p n).avg_slopeCap (d n).mp) ?_
  gtrop u [u.infinite h.grow_m, h.zero, h.fast, h.S]

theorem avg_loss :
    u.g (fun n => avg (gauss _) ((d n).errLoss (p n))) ≺
      (u.g (fun n => (d n).m))⁻¹ := by
  refine u.much_of_le (fun n => ann _ (fun _ => (d n).lossAvg_nn ..) ((d n).ple_errLoss (p n)))
    (fun n => (d n).avg_errLoss (p n)) ?_
  gtrop u [u.infinite h.grow_m, h.loss]

omit [∀ n, (A n).Valid] in
theorem avg_mass :
    u.g (fun n => avg (gauss _) ((d n).errMass (p n))) ≼
      u.g (fun n => (d n).m) := by
  refine u.grow_of_le
    (fun n => ann _ (fun _ => (d n).mass_nn _) ((d n).ple_errMass (p n)))
    (fun n => (d n).avg_errMass (p n)) ?_
  gtrop u [h.S]

theorem avg_money :
    u.g (fun n => avg (gauss _) ((d n).money (p n))) ≺ 1 := by
  unfold Dial.money
  gtrop u [u.infinite h.grow, h.avg_slope, h.avg_loss, h.avg_mass, h.avg_E, h.shift,
    fun n => (p n).avg_cmp_hatS (d n).mp, h.S]
    with [Dial.budget, Dial.τ, avg_pull, Dial.m, Nat.cast_pow]

end Slow

end OAI.NumberTheory.BSD.RADCOM.Frames
