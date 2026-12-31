module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Stability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Spaces

/-!
# Sobolev smoothing of the gas renderer

`SmoothingAPI`: uniformly local Sobolev gain for secants and for the
linearized stress. The equation uses one derivative of the metric,
but for its moment one gets a little back (cf. V.C1.5). Here and in
the nonlinear iteration we can afford the launch in a higher C norm.

Also records estimates on the nonlinear remainder in these spaces.
No top-order Lipschitz assumption is needed in the iteration: the
size estimate for the remainder works at the top slot itself; the
two-input estimate is used on a weaker slot when we have additional
input regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Ultra Cyl Damping Set Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Input gauges -/

def srcH (s : ℝ) : Gauge Seed :=
  (hLoc (s+1)).prod (phaseGauge 1 (⌈s⌉₊+15))

/-- A stronger metric norm; the launch norm is unchanged. -/
def srcHPlus (s : ℝ) : Gauge Seed :=
  (hLoc (s+21)).prod (phaseGauge 1 (⌈s⌉₊+15))

variable {s : ℝ}

theorem srcH_valid (hp : (hLoc (s+1) : Gauge Tensor).Valid) : (srcH s).Valid :=
  hp.prod phaseGauge_valid

theorem srcHPlus_valid (hp : (hLoc (s+21) : Gauge Tensor).Valid) : (srcHPlus s).Valid :=
  hp.prod phaseGauge_valid

structure SobGate (s : ℝ) (d : Hy Seed) : Prop where
  nonneg : 0 ≤ s
  modeled : Modeled (Gentle (gasBudget ⌈s⌉₊)) d.1
  src : d ≲g[srcG 1 (⌈s⌉₊+15)] 1

variable {k l j : ℕ} {d d' : Hy Seed} {K : Set Seed}

theorem SobGate.of_higher (hs : 0 ≤ s) (hm : Modeled (Gentle k) d.1)
    (hd : d ≲g[srcG 1 l] 1) (hsk : gasBudget ⌈s⌉₊ ≤ k) (hsl : ⌈s⌉₊+15 ≤ l) :
    SobGate s d :=
  ⟨hs, lower_modeled hm hsk, lower_src hd hsl⟩

theorem SobGate.gate (h : SobGate s d) (hj : j ≤ ⌈s⌉₊+7) : Gate 1 j d := by
  refine .of_higher (.inl rfl) h.modeled h.src ?_ (by omega)
  rw [gasBudget_eq]
  have : ⌈s⌉₊ + 100 ≤ (⌈s⌉₊ + 100)^3 := Nat.le_self_pow (by decide) _
  omega

theorem SobGate.low (h : SobGate s d) : Gate 1 4 d :=
  h.gate (by omega)

theorem SobGate.of_close (h : SobGate s d) (hd : d' - d ≺₀g[srcG 1 (⌈s⌉₊+15)] 1) :
    SobGate s d' where
  nonneg := h.nonneg
  modeled := modeled_of_close h.modeled (src_fst (lower_src hd (i := 2) (by omega)))
  src := (srcG_valid.evValid.add hd.bound h.src).congr (.of_forall (sub_add_cancel ..))

theorem Harbor.sobGate [TransferAPI] (h : Harbor k 1 l K) (hs : 0 ≤ s)
    (hsk : gasBudget ⌈s⌉₊ ≤ k) (hsl : ⌈s⌉₊+15 ≤ l) (hd : Ev (d ∈ K)) :
    SobGate s d :=
  .of_higher hs (h.modeled hd (by omega)) (h.src hd) hsk hsl

/-! ## API -/

def err (d e : Seed) : Tensor :=
  stressSeed (d + e) - stressSeed d - dStressSeed d e

class SmoothingAPI : Prop where
  linear {s : ℝ} {d e : Hy Seed} {r : Hy ℝ} :
    SobGate s d → Ev ((srcG 1 12).mem e) → e ≲g[srcH s] r →
    dStressSeed d e ≲g[hLoc (s + 1/1000)] r
  secant {s : ℝ} {d e : Hy Seed} {r : Hy ℝ} :
    SobGate s d → e ≺₀g[srcG 1 12] 1 → e ≲g[srcH s] r →
    stressSeed (d + e) - stressSeed d ≲g[hLoc (s + 1/1000)] r
  err_little {s : ℝ} {d e : Hy Seed} {r : Hy ℝ} :
    SobGate s d → 100 ≤ s → e ≺₀g[srcH s] 1 → e ≲g[srcH s] r →
    err d e ≺₀g[hLoc s] r
  err_diff {s : ℝ} {d x y : Hy Seed} {r : Hy ℝ} :
    SobGate s d → 100 ≤ s →
    x ≺₀g[srcHPlus s] 1 → y ≺₀g[srcHPlus s] 1 → x - y ≲g[srcH s] r →
    err d x - err d y ≺₀g[hLoc s] r

namespace SobGate

export SmoothingAPI (linear secant err_little err_diff)

end SobGate

/-- Classical uniform version of the linear estimate. -/
theorem Harbor.smoothing [TransferAPI] [SmoothingAPI] (h : Harbor k 1 l K) (hs : 0 ≤ s)
    (hsk : gasBudget ⌈s⌉₊ ≤ k) (hsl : ⌈s⌉₊+15 ≤ l)
    (hq : (hLoc (s + 1/1000) : Gauge Tensor).Valid) :
    ∃ C : ℝ, 0 < C ∧ ∀ d e r, d ∈ K → (srcG 1 12).mem e → srcH s e r →
      hLoc (s + 1/1000) (dStressSeed d e) (C * r) := by
  obtain ⟨N, hN, hp, _⟩ := exists_large_scale
  have hb : Ev (∀ d e r, d ∈ K → (srcG 1 12).mem e → srcH s e r →
      hLoc (s + 1/1000) (dStressSeed d e) (N * r)) := by
    refine ev_forall.mpr fun d => ev_forall.mpr fun e => ev_forall.mpr fun r =>
      ev_imp.mpr fun hd => ev_imp.mpr fun he => ev_imp.mpr fun hr => ?_
    obtain ⟨C, _, hc⟩ := hq.evValid.bound_iff.mp
      ((h.sobGate hs hsk hsl hd).linear he (.of_ball hr))
    filter_upwards [hc, hr, hN C] with i hc hr hn
    have hr₀ := phaseGauge_valid.nonneg hr.2
    rw [abs_of_nonneg hr₀] at hc
    exact hq.mono hc (mul_le_mul_of_nonneg_right hn hr₀)
  apply ev_const.mp
  exact filter_all _ => ⟨N, ¡hp, ¡hb⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas
