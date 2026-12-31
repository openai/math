module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.LyricPrism
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Sparks
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeLemmas

/-!
# Return from a proxy to a low-gauge pulse in the ordinary comparison box

Feed the proxy and triangular discount to SeamWard; at critical
width recover a small pulse. Joint stability descends the comparison
to the comparison box.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Light Slot Filter Pad ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {w : Widths} {z : ℕ}
variable {d : Type} [Fintype d] {χ : Chime K d} {M : ℕ}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases]
variable {W : World (Chart.little K) w χ.weight}

def Seat.Solved (s : Seat R w z) (W : World (Chart.little K) w χ.weight) (A : ℝ)
    (a : Pulse W.B (J M)) : Prop :=
  ∃ c ∈ queue W M s.box, W.B.Gauge s.box A c ∧ a-c ∈ s.kernel W M s.box

namespace Scene
variable [NeZero M] (h : Scene R W) (s : Seat R w z)
include h

variable {a b : Pulse W.B (J M)} {r H : ℝ}

private theorem lyric_return (hz : w.b z = 1) (hr : 0 < r) (hH : 1 < H)
    (pr : s.Proxy W a b)
    (disc : (s.prism W).score.Discount s.crit (tack K z (dock false)) s.air
      ((r / M)^2) b 0) :
    ∃ c ∈ W.B.pulse (J M) s.crit,
      (∃ t : ℝ, c-b ∈ (s.prism W).score.pulse (J M) (s.crit + t • s.air) (3/4)) ∧
      W.E.Force (192 * s.vol / H)
        (fun g => W.B.Gauge s.crit (400*H*(100*H*r)) (g • c)) := by

  have sep : Pole.pin K (Pin.base s.v) ⊓ badge K (berth s.v) 1 = 0 := by
    have u := badge_inf K (berth_ne s.v) zero_le_one zero_le_one
    rw [badge,one_smul] at u
    exact u
  have vert := h.assembly.vertical M s.xy s.v s.h4 sep (width_badge ..) s.fair4.1
  rw [coin_badge,s.moment4] at vert

  have v0 : (Chart.little K).vol w s.crit = s.vol :=
    tandem_vol K s.xy s.hx.2 s.hy.2 s.h4 s.m4
  have spare := spare_badge w s.crit z ((tandem_off K s.hx.1 s.hy.1).trans hz) (dock false)
  have paid := vert z s.hx.1 s.hy.1 _ _ _ spare
    ((tandem_first K s.xy s.hx.2).trans (width_badge ..).symm)
    (tandem_second K s.xy s.hy.2)
    H r hH hr b
  -- rewrite aux increments
  have wind (x : ℕ) (v) : poi x (badge K v 1) = tack K x v := by rw [poi_badge,one_smul]
  simp only [wind,v0] at paid
  refine paid ?_ disc

  have hc := W.excellent.radial.closed
  obtain ⟨t,mem,-⟩ := pr.2.exists
  have le : 0 + t • s.air ≤ s.crit + (1+t) • s.air := by
    rw [add_smul 1 t s.air,one_smul,← add_assoc]
    exact add_le_add s.crit_fly le_rfl
  exact ⟨_,(Budget.mem_slot hc).mp (Budget.slot_mono hc le mem)⟩

variable [RadAPI] [W.B.Scalar]

theorem lyric_ward (hz : w.b z = 1) (hr : 0 < r) (hH : 1 < H)
    {A : ℝ} (high : 400*H*(100*H*r) ≤ A)
    (pr : s.Proxy W a b)
    (disc : (s.prism W).score.Discount s.crit (tack K z (dock false)) s.air
      ((r / M)^2) b 0) :
    W.E.Force (192*s.vol/H) fun m => s.Solved W A (m • a) := by
  obtain ⟨c,hc,⟨t,tri⟩,pay⟩ := h.lyric_return s hz hr hH pr disc
  have cl := W.excellent.radial.closed
  have box := Budget.slot_mono cl s.crit_box ((Budget.mem_slot (E := W.E) cl).mpr hc)

  have eq : a-c ∈ s.kernel W M s.box := by
    obtain ⟨u,⟨hu,tu⟩,_,pair⟩ := (((eventually_ge_atTop 0).and
      (eventually_ge_atTop t)).and pr.2).exists
    have le : s.crit + t • s.air ≤ s.back u :=
      add_le_add s.crit_box (smul_le_smul_of_nonneg_right tu s.air_nn)
    apply (h.stable s.xy s.fair.1 s.slip s.peg_wide hu).le
    refine ⟨sub_mem pr.1 box,?_⟩
    rw [← sub_sub_sub_cancel_right a c b]
    exact sub_mem pair (h.lyric_score s le tri)
  apply pay.imp
  intro m gauge
  refine ⟨m • c,Submodule.smul_mem _ (Point.R.gen m) box,
    (gauge.mono cl high).larger cl s.crit_box,?_⟩
  rw [← smul_sub]
  exact Submodule.smul_mem _ (Point.R.gen m) eq

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
