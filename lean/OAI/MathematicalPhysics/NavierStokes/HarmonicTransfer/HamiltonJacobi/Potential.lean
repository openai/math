module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HamiltonJacobiMotion
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InverseSweeps.Zero
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve

/-!
# A small nonlinear solver for detuned lanes

Use the sweep of `InverseSweeps.op` (by an axial speed `d`) to solve a
Hamilton–Jacobi equation by fixed point:

    ∂t φ + u·x + x·Ax = f,    x = p ∇φ.

That is:

    x = N[f - w·x - x·Ax],

where N = p∇ composed with the sweep and w = u - axial(d)/p.
We need a multiplier bound on w: x ↦ N(w·x) small. Key point:
on narrow packets N can be much cheaper than its factors.

Common to fast and slow problems. Includes pure transport
(A=0): used in particular preprocessing material coordinates.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.HamiltonJacobi

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale]

def quad (w : V) (A : M) (x : V) : Qpkt :=
  dot w x + dot x (mv A x)

theorem quad_zero (u x) : quad u 0 x = dot x u := by
  rw [quad, zero_mv, dot_zero, add_zero, dot_comm]

/-- Narrow price of N. -/
abbrev cheap := ‖emissionTimescale‖ * ‖sig‖

/-- Contraction constant. -/
abbrev ratio : ℝ := Real.exp (-Ex.b / 100)

/-! ## Fixed point in VGood -/

open Filter
open scoped Topology Pointwise

/-- The image on a ball stays close to a fixed anchor: convergence. -/
theorem vfixed {F : V → V} {w : Width} (hr : RigOn F {x | VGood w x})
    {a : V} {m : ℝ} (ha : VGood w a) (hb : ‖a‖ ≤ m)
    (h : ∀ ⦃x⦄, VGood w x → ‖x‖ ≤ m → VGood w (F x) ∧ ‖F x - a‖ ≤ ratio * m) :
    let y := limUnder atTop (fun n => F^[n] 0)
    Tendsto (fun n => F^[n] 0) atTop (𝓝 y) ∧ VGood w y ∧ ‖y‖ ≤ m ∧ F y = y := by
  let S := {x | VGood w x ∧ ‖x‖ ≤ m}
  have s : IsBox S := {
    zero := ⟨.zero, norm_zero.trans_le ((norm_nonneg _).trans hb)⟩
    add _ _ x y := ⟨x.1.add y.1, (IsUltrametricDist.norm_add_le_max ..).trans (max_le x.2 y.2)⟩
    smul _ _ b x := ⟨x.1.smul _, (norm_smul ..).trans_le
      ((mul_le_of_le_one_left (norm_nonneg _) b).trans x.2)⟩
    isClosed := (isClosed_good.prod isClosed_good).inter
      (isClosed_le continuous_norm continuous_const)
    isBounded := (Metric.isBounded_closedBall (x := 0) (r := m)).subset
      (fun _ x => mem_closedBall_zero_iff.mpr x.2) }
  obtain ⟨t, ht⟩ : ∃ t : 𝓡, ‖t‖ = ratio := ⟨_, norm_cpowN _⟩
  have hp : 0 < ‖t‖ := by rw [ht]; positivity
  have hl : ‖t‖ < 1 := by rw [ht]; tfast
  have small {x} (hx : x ∈ S) : F x - a ∈ t • S := by
    have ⟨g, b⟩ := h hx.1 hx.2
    refine ⟨_, ⟨(g.sub ha).smul t⁻¹, ?_⟩, smul_inv_smul₀ (norm_pos_iff.mp hp) _⟩
    rwa [norm_smul, norm_inv, inv_mul_le_iff₀ hp, ht]
  have maps : Set.MapsTo F S S := by
    intro x hx
    rw [← sub_add_cancel (F x) a]
    exact s.add (s.smul_subset hl.le (small hx)) ⟨ha, hb⟩
  have diff (x) (hx : x ∈ S) : F x - F 0 ∈ t • S := by
    rw [← sub_sub_sub_cancel_right _ _ a]
    exact (s.scale t).sub (small hx) (small s.zero)
  obtain ⟨_, y, eq, lim⟩ := s.fixed (hr.mono (fun _ x => x.1)) hl maps diff
  simp only [(lim 0 s.zero).limUnder_eq]
  exact ⟨lim 0 s.zero, y.1, y.2, eq⟩

/-! ## Solver -/

structure Sweep where
  p : Qpkt
  d : TrigonometricField qSlab
  base : V

namespace Sweep
variable (r : Sweep)

def N := (pgrad r.p).comp (InverseSweeps.op r.d)

def gap (u : V) := u - r.base

structure Sound : Prop where
  p : RMacro .narrow r.p
  ok : ∃ c, InverseSweeps.OK c r.d ∧ Pack.single 0 c = r.p
  base : r.p • r.base = axial (Pack.single 0 r.d)

structure Mult (w : V) : Prop where
  «macro» : VMacro .narrow w
  bound : ∀ {x}, VGood .narrow x → ‖r.N (dot w x)‖ ≤ ratio * ‖x‖

structure Ready (u : V) (A : M) (f : Qpkt) (m : ℝ) : Prop where
  mult : r.Mult (r.gap u)
  mat : MMacro .narrow A
  quad : cheap * (‖A‖ * m) ≤ ratio
  good : Good .narrow f
  bound : ‖r.N f‖ ≤ m

def step (u : V) (A : M) (f : Qpkt) (x : V) : V :=
  r.N (f - quad (r.gap u) A x)

open Filter in
def solve (u : V) (A : M) (f : Qpkt) : V :=
  limUnder atTop fun n => (r.step u A f)^[n] 0

/-- Solve ∂t φ + quad u A (p ∇φ) = f. -/
def potential (u : V) (A : M) (f : Qpkt) : Qpkt :=
  InverseSweeps.op r.d (f - quad (r.gap u) A (r.solve u A f))

variable {r} {u w : V} {f : Qpkt} {m : ℝ}

theorem Mult.add (hw : r.Mult w) (hu : r.Mult u) : r.Mult (w + u) :=
  ⟨hw.macro.add hu.macro, fun hx => by
    rw [add_dot, ContinuousLinearMap.map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hw.bound hx) (hu.bound hx))⟩

theorem Mult.ready (h : r.Mult (r.gap u)) (hf : Good .narrow f) (hb : ‖r.N f‖ ≤ m) :
    r.Ready u 0 f m :=
  ⟨h, .zero, by rw [norm_zero, zero_mul, mul_zero]; exact (Real.exp_pos _).le, hf, hb⟩

namespace Sound
variable (h : r.Sound)
include h

theorem good (hf : Good .narrow f) : VGood .narrow (r.N f) := by
  obtain ⟨_, a, _⟩ := h.ok
  exact h.p.vmul_good (a.law.good hf).grad

theorem bound (hf : Good .narrow f) : ‖r.N f‖ ≤ cheap * ‖f‖ := by
  obtain ⟨_, a, e⟩ := h.ok
  rw [N, ← e]
  exact max_le (a.law.pdz hf.macro hf.silent) (a.law.pda hf.macro hf.silent)

theorem mult (hw : VMacro .narrow w) (hb : cheap * ‖w‖ ≤ ratio) :
    r.Mult w := by
  refine ⟨hw, fun {x} hx => (h.bound (hw.dot_good hx)).trans ?_⟩
  apply (mul_le_mul_of_nonneg_left (norm_dot_le le_rfl le_rfl) (by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

end Sound

private theorem disc_source {u x : 𝓡 → V} {A : 𝓡 → M} {f : 𝓡 → Qpkt}
    (hu : Disc u) (ha : Disc A) (hf : Disc f) (hx : Disc x) :
    Disc (fun z => f z - quad (r.gap (u z)) (A z) (x z)) :=
  hf.sub ((Asymptotic.Disc.dot_pair (hu.sub (.const _)) hx).add
    (Asymptotic.Disc.dot_pair hx (Asymptotic.Disc.mv ha hx)))

namespace Ready

variable {A : M} (hr : r.Ready u A f m)
include hr

private theorem source {x} (g : VGood .narrow x) :
    Good .narrow (f - HamiltonJacobi.quad (r.gap u) A x) :=
  hr.good.sub ((hr.mult.macro.dot_good g).add (g.rm.dot_good (hr.mat.mv_good g)))

variable (h : r.Sound)
include h

private theorem converges :
    let x := r.solve u A f
    Tendsto (fun n => (r.step u A f)^[n] 0) atTop (𝓝 x) ∧
      VGood .narrow x ∧ ‖x‖ ≤ m ∧ r.step u A f x = x := by
  refine vfixed ?_ (h.good hr.good) hr.bound (fun x g b => ⟨h.good (hr.source g), ?_⟩)
  · exact fun _ d _ => (disc_source (.const _) (.const _) (.const _) d).cmap _
  simp only [step, HamiltonJacobi.quad, map_sub, map_add, sub_sub_cancel_left, norm_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity))
  apply max_le (hr.mult.bound g)
  apply (h.bound (g.rm.dot_good (hr.mat.mv_good g))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hr.quad (norm_nonneg x))
  rw [mul_assoc cheap, mul_comm _ ‖x‖]
  gcongr
  exact norm_dot_le le_rfl (norm_mv_le le_rfl b)

theorem result :
    let y := r.potential u A f
    Good .narrow y ∧ ‖pgrad r.p y‖ ≤ m ∧ dt y + HamiltonJacobi.quad u A (pgrad r.p y) = f := by
  intro y
  obtain ⟨_, gx, bx, eq⟩ := hr.converges h
  change pgrad r.p y = r.solve u A f at eq
  obtain ⟨_, ok, _⟩ := h.ok
  refine ⟨ok.law.good (hr.source gx), (congrArg norm eq).trans_le bx, ?_⟩
  have e : dt y + Pack.single 0 r.d * dz y = f - HamiltonJacobi.quad (r.gap u) A (r.solve u A f) :=
    ok.law.right (hr.source gx).silent
  have base : dot r.base (pgrad r.p y) = Pack.single 0 r.d * dz y := by
    rw [pgrad_apply, dot_smul, ← smul_dot, h.base]
    simp [axial, dot]
  rw [← eq, HamiltonJacobi.quad, gap, sub_dot, base, sub_add_eq_add_sub, sub_sub_eq_add_sub,
    ← sub_add_eq_add_sub] at e
  exact eq_sub_iff_add_eq.mp (add_right_cancel e)

end Ready

theorem disc (h : r.Sound) {u : 𝓡 → V} {A : 𝓡 → M} {f : 𝓡 → Qpkt}
    (hu : Disc u) (ha : Disc A) (hf : Disc f)
    (hr : ∀ z, ‖z‖ < 1 → ∃ m, r.Ready (u z) (A z) (f z) m) :
    Disc (fun z => r.potential (u z) (A z) (f z)) := by
  refine (disc_source hu ha hf ?_).cmap _
  let F (z) := r.step (u z) (A z) (f z)
  have ht z (hz : ‖z‖ < 1) :
      Tendsto (fun n => (F z)^[n] 0) atTop (𝓝 (r.solve (u z) (A z) (f z))) :=
    (hr z hz).elim fun _ a => (a.converges h).1
  exact disc_iter ht (fun _ => True) trivial fun _ ih _ =>
    ⟨(disc_source hu ha hf ih).cmap _, fun _ _ => trivial⟩

end Sweep
end HarmonicTransfer.HamiltonJacobi

end

end OAI.MathematicalPhysics.NavierStokes
