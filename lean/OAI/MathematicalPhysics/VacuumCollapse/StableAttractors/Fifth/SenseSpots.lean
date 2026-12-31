module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SenseProbe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Frequencies and spot grids

For triples we need a grid of frequencies, times and splits.
For edges, a two-dimensional grid encoded by one frequency parameter:
after frequency dilation by the arc parameter (the denominator of
`freq`), we get the desired grid in radial and arc parameters.
See also `grid` in `Probe`, for the other five axes.

The spot times here are in scaled coordinates. To ensure good
separation even when otherwise reusing the same time, we perturb
at the 1/log K scale, preserving the asymptotic grid.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

noncomputable section
open scoped Price
set_option autoImplicit false

@[expose] section
section
namespace Probe
open Sense

variable [Epoch]

/-- Frequency ratio |ξ_v|/Q requested at launch. -/
def freq (p : Probe) (K : ℝ) : ℝ :=
  match p with
  | .triple _ n => 0.999 + 0.002 * Poly.node _ (n .freq)
  | .edge _ n =>
    (1 + 0.001 * K ^ (-Ep.j) * Poly.node _ (n .radial)) /
    (0.999 + 0.002 * Poly.node _ (n .freq))

theorem freq_mem (p : Probe) {K : ℝ} (hK : 1 ≤ K) :
    p.freq K ∈ Set.Icc (0.98 : ℝ) 1.02 := /-impl-/ by
  cases p with
  | triple _ n =>
    rw [freq]
    price only [Poly.node_mem _ (n .freq)]
  | edge _ n =>
    have hj : 0 < Ep.j := Epoch.tiny_pos _
    have hpow : K ^ (-Ep.j) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.rpow_nonneg (zero_le_one.trans hK) _,
       Real.rpow_le_one_of_one_le_of_nonpos hK (neg_nonpos.mpr hj.le)⟩
    rw [freq]
    price only [hpow, Poly.node_mem _ (n .radial), Poly.node_mem _ (n .freq)]

/-- Split grid offset; the first two spots in a triple use independent
coordinates. The third spot (and edge spots) can use arbitrary offsets. -/
def offset (p : Probe) (s : Fin 3) : X 2 :=
  match p with
  | .triple _ n => fun j => Poly.node _ (n (.split (s != 0) j))
  | .edge .. => 0

theorem offset_mem (p : Probe) (s : Fin 3) (j : Fin 2) :
    p.offset s j ∈ Set.Icc (0 : ℝ) 1 := /-impl-/ by
  cases p with
  | triple => apply Poly.node_mem
  | edge => exact ⟨le_rfl, zero_le_one⟩

/-- Unperturbed time parameter. -/
def u₀ (p : Probe) (s : Fin 3) : ℝ :=
  match p with
  | .triple _ n => -0.9 + 0.3 * Poly.node _ (n (.u (s != 0)))
  | .edge .. => -0.7

/-- Time parameter; `b` separates the two doubles in an edge. -/
def u (p : Probe) (b : Bool) (s : Fin 3) (K : ℝ) : ℝ :=
  p.u₀ s + Encodable.encode (p, b, s) / Real.log K

end Probe
end

namespace Sense

/-- Planner column index (unrelated to the circuit cells).
Enumerates as many columns as the real sample dimension:
* false = current epoch, true = previous;
* probe;
* detector leg;
* false = real, true = imaginary.

In the actual planner, as we solve for a basis, columns will no longer
have this literal interpretation.
-/
abbrev Cell [Epoch] := Bool × Probe × Bool × Bool

end Sense

end

namespace Probe

open Filter Topology

variable [Epoch]

theorem u_lim (K : Scale) (p : Probe) (b : Bool) (s : Fin 3) :
    Tendsto (fun i => p.u b s (@K.val i)) curU (𝓝 (p.u₀ s)) := /-impl-/ by
  simpa only [u, add_zero] using
    (tendsto_const_nhds (x := p.u₀ s)).add
      ((tendsto_const_nhds (x := (Encodable.encode (p, b, s) : ℝ))).div_atTop K.log_tendsto)

theorem u_mem (K : Scale) (p : Probe) (b : Bool) (s : Fin 3) :
    Ev (p.u b s K.val ∈ Set.Ioo (-1 : ℝ) (-0.5)) := /-impl-/ by
  refine (u_lim K p b s).eventually (isOpen_Ioo.mem_nhds ?_)
  cases p with
  | triple _ n => rw [u₀]; price +defeq only [Poly.node_mem _ (n (.u (s != 0)))]
  | edge => rw [u₀]; price only

theorem u_sep (K : Scale) {p q : Probe} {b c : Bool} {s t : Fin 3}
    (h : (p, b, s) ≠ (q, c, t)) :
    K.Mag 0 (p.u b s K.val - q.u c t K.val) := /-impl-/ by
  by_cases he : p.u₀ s = q.u₀ t
  · have hn : (Encodable.encode (p, b, s) : ℝ) - Encodable.encode (q, c, t) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne (Encodable.encode_injective.ne h))
    have hg := (K.const_mag hn).div K.log_mag
    simpa only [u, he, add_sub_add_left_eq_sub, ← sub_div, sub_zero] using hg
  · exact Scale.Mag.of_tendsto ((u_lim ..).sub (u_lim ..)) (sub_ne_zero.mpr he)

theorem u_mem_all (K : Scale) :
    Ev (∀ (p : Probe) b s, p.u b s K.val ∈ Set.Ioo (-1 : ℝ) (-0.5)) := /-impl-/ by
  simp only [Ev.forall_finite]
  exact u_mem K

theorem u_lo (K : Scale) {p q : ℋ Probe} {b c : ℋ Bool} {s t : ℋ (Fin 3)}
    (h : Ev ((p, b, s) ≠ (q, c, t))) :
    K.Lo 0 (p.u b s K.val - q.u c t K.val) := /-impl-/ by
  intro e he
  have ha : Ev (∀ (p q : Probe) b c s t, (p, b, s) ≠ (q, c, t) →
      K.val ^ e ≤ ‖p.u b s K.val - q.u c t K.val‖) := by
    simp only [Ev.forall_finite]
    intro p q b c s t
    rw [Ev.imp_iff, Ev.const_iff]
    exact fun hne => (u_sep K hne).lo _ he
  evt [ha, h]
  exact ha _ _ _ _ _ _ h

end Probe

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
