module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Sweep

/-!
# Etching the sharp band lattice, rank convergence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Sweep

open Real Set Digit Measurements MeasureTheory Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime] (w : Sweep p)
variable {D : Type} [AddCommGroup D]
variable (rs : List (Row p D))

structure Banded (U : DShell p D) : Prop where
  shell : IsShellOn U w.lo (w.lo+logP p)
  bounds : BetweenOn 0 w.h U w.lo (w.lo+logP p)

variable [Finite D] [PPower p D] [PeriodAPI]

lemma banded {d : ℝ → ℝ} (h : Measurable d)
    (hd : ∀ u, 0 ≤ d u) (hd' : ∀ u, d u ≤ w.sharp u) : w.Banded (field rs d) where
  shell := rows_shell fun r hr => by
    apply Digit.Row.shell r (B := w.b*w.h)
    · rw [lined rs hr]; exact h.aemeasurable
    · rw [lined rs hr]
      intro u _
      rw [abs_of_nonneg (hd u)]; exact (hd' u).trans (w.bound u)
  bounds := by
    intro u _
    rw [zero_mul]
    exact rows_between (mul_nonneg w.nonneg (exp_pos _).le) (fun r hr => by
      rw [lined rs hr]; exact (hd' u).trans (w.sharp_le u))

lemma core : w.Banded (field rs w.sharp) :=
  w.banded rs w.meas w.sharp_nonneg fun _ => le_rfl

lemma edge (s) : w.Banded (field rs (w.shape s)) :=
  w.banded rs (w.cont s).measurable (w.shape_nonneg s) (w.shape_le s)

variable {w}
local notation "ph" => physical p D

lemma Banded.window {U : DShell p D} (h : w.Banded U) :
    (ph).Window 0 w.h (periodize w.lo U) :=
  (h.bounds.periodize _ _).window h.shell.periodize

local notation "F" => fiber p (DA p D)

lemma gap {U V : ℕ → DShell p D} (h : ∀ s, w.Banded (U s)) (k : ∀ s, w.Banded (V s))
    (e : ∀ᵐ u, ∀ᶠ s in atTop, U s u = V s u) :
    Tendsto (fun s => (ph).gap (periodize w.lo (U s)) (periodize w.lo (V s)))
      atTop (𝓝 0) := by
  simp_rw [gap_periodize (h _).shell (k _).shell, gapOn]
  let μ := volume.restrict (Ioc w.lo (w.lo+logP p))
  rw [show 0 = ∫ (_ : ℝ), (0:ℝ) ∂μ by simp]
  unfold μ
  refine tendsto_integral_of_dominated_convergence (fun _ => w.h*(F).mass)
    (fun s => (ShellFacts.integrable_gap (h s).shell (k s).shell).aestronglyMeasurable)
    (integrable_const _) (fun s => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have h1 := ((h s).bounds hu).window
    have h2 := ((k s).bounds hu).window
    have g := h1.gap_le h2
    rw [zero_mul, sub_zero, max_eq_left (mul_nonneg w.nonneg (exp_pos _).le)] at g
    change ‖exp u * (F).gap _ _‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le ((F).gap_nonneg h1.valid h2.valid))]
    refine (mul_le_mul_of_nonneg_left g (exp_pos u).le).trans_eq ?_
    rw [exp_neg]; field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae e] with u hu he
    refine tendsto_const_nhds.congr' (he.mono fun s hs => ?_)
    change 0 = exp u * (F).gap (U s u) (V s u)
    rw [hs, (F).gap_self ((k s).bounds hu).window.valid, mul_zero]

variable (w)

lemma converge :
    Tendsto (fun s => (ph).rank (periodize w.lo (field rs (w.shape s))) (w.target rs))
      atTop (𝓝 0) := by
  have e : ∀ᵐ u, ∀ᶠ s in atTop, field rs (w.shape s) u = field rs w.sharp u :=
    w.focused.mono fun _ h => h.mono fun _ => field_congr rs
  have h := gap (w.edge rs) (fun _ => w.core rs) e
  have k := gap (fun _ => w.core rs) (w.edge rs) (e.mono fun _ h => h.mono fun _ => Eq.symm)
  exact (add_zero (0:ℝ)) ▸ h.add k

lemma plate {m} (hm : 0 ≤ m) :
    Plate (w.take m rs) (delta m (w.target rs)) where
  valid := w.valid rs hm
  window := ⟨m+w.h, ((w.core rs).window.delta m).mono (by simpa) le_rfl,
    fun s => ((w.edge rs s).window.delta m).mono (by simpa) le_rfl⟩
  approx := (w.converge rs).congr fun s =>
    ((ph).rank_delta_delta m (w.edge rs s).window.valid (w.core rs).window.valid).symm

variable {N : Type} [Nontrivial N] [VerticalSystem] [TestAPI]

lemma etch (r : Epoch p N) {m} (hm : 0 ≤ m) :
    r.Etch (r.sketch (w.take m rs)) (delta m (w.target rs)) where
  sketch := ⟨_,w.plate rs hm,rfl⟩
  mosaic := by
    filter_upwards [reach_top.eventually (eventually_ge_atTop m), steep_reach m w.h]
      with s h hs
    refine r.mosaic_sketch s (w.valid rs hm s) ⟨h,?_⟩
    intro r hr
    rw [w.depth rs hr]
    exact peak_le hm w.nonneg (steep_ge s) le_rfl hs _ _

end Sweep
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
