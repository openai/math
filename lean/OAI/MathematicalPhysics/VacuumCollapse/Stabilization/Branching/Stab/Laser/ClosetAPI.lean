module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi.Stack
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar.Credit
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.ClosetAPI

/-!
# Putting near trials in the stack

Here stacking means taking a cube across trials, with prerequisites for applying
tame estimates. The `Credit` obtained at the (pre-correction) center lets us
do this uniformly on suitably small cubes with vertices near the center,
before the actual correction. Used for the high-order residual estimates
of Hm. In particular this uses the trial hypotheses as-is; no need to
produce an exact solution at this stage (there would be circularity), nor
costs for complicated mixed orders in parameter derivatives.
-/

set_option autoImplicit false

public section
noncomputable section

open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open SmoothBranching.Ultra Set Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable [Cusp.Engine]

set_option synthInstance.maxSize 2048 in
theorem stack {θ : Turf} {W : Scale} {base : Take θ} {u : Hy (Ground (Ten ℝ))}
    {r : Gear.Rack} {p : Hy Props} {B : Hy Ultra.Box} {s : HC (Take θ)}
    (h : base.Live ⊤) (c : Solar.Credit W base u r p)
    (dim : Ev (B.dim ≤ 16))
    (fixed : Ev (B.At (s.P = base.P ∧ s.scene = base.scene ∧ s.damp = base.damp ∧
      s.k = 0 ∧ s.cut = base.cut)))
    (basic : Ev (B.At s.Basic)) (tune : Ev (B.At (s.tune r = 0)))
    (tiny : ∀ v : Hy (Finset ℕ), Ev (v ⊆ B.axes) →
      (vertex v s).u - u ≺₀g[W.poly, Ground.Iso 500001 univ] 1)
    (low : s.u ≲g[W.poly, (Phi.Low θ θ.xlo univ).box B] 1)
    (rates : s.rates ≲g[W.poly, Gauge.ofNorm.box B] 1)
    (slots : s.slots ≲g[W.poly, (Gauge.ofNorm.cube 2 univ).box B] 1)
    (sleeve : Cusp.Sleeve B univ base.cut s.tip)
    (tape : ∃ R : ℝ, 0 < R ∧ s.tape ≲g[W.poly, (Page.ink (θ.S ^ 4) R).box B] 1) :
    Phi.Stack W.poly B p s := by
  have valid := h.valid
  have big : 40 ≤ θ.xt := by unfold Turf.xt; upar at valid.tower
  have cut := fixed.mono (q := B.At (s.cut = base.cut)) fun f _ hv => (f hv).2.2.2.2
  have setup : Ev (B.At (s.setup = base.setup)) :=
    fixed.mono fun f _ hv => congrArg Ha.Scene.setup (f hv).2.1
  have trial (v : Hy (Finset ℕ)) (hv : Ev (v ⊆ B.axes)) : Solar.Trial W base u (vertex v s) := by
    have g := ev_at.mp fixed v hv
    refine ⟨g.mono fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, ?_, tiny v hv⟩
    filter_upwards [ev_at.mp basic v hv, g] with _ b f
    change (vertex v s).Basic at b
    have e : (vertex v s).P = base.P := f.1
    rw [← e]
    exact ⟨b.per, b.period⟩
  have report (v : Hy (Finset ℕ)) (hv : Ev (v ⊆ B.axes)) :=
    c.report (trial v hv) (((ev_at.mp basic v hv).mono fun b => b.toLive).and (ev_at.mp tune v hv))
  refine {
    valid := valid
    dim := dim.mono fun h => h.trans (by upar at valid.tower)
    level := by unfold Turf.pct; omega
    slow := c.slow
    period := ⟨_, h.one, fixed.mono fun f _ hv => (f hv).1⟩
    damp := ⟨_, fixed.mono fun f _ hv => (f hv).2.2.1⟩
    cut := ⟨_, h.reg.pos, cut⟩
    two := fixed.mono fun f => ⟨0, 0, fun _ hv => Or.inl (f hv).2.2.2.1⟩
    freq := ?_
    shrink := basic.mono fun b _ hv => (b hv).shrink
    keys := ⟨base.setup, setup.mono fun g _ hv => by
      beta_reduce
      rw [g hv]
      exact ⟨rfl, rfl, rfl, rfl⟩⟩
    studio := basic.mono fun b _ hv => (b hv).studio.weaken le_top
    wires := by
      have hm : (Ha.Setup.iso (2 * θ.S)).mem base.setup.wires :=
        (h.studio.weaken le_top).setup.iso
      have hc := (Ha.Setup.iso_valid.bound_const hm).const_box
        (Ev.of_forall Ha.Setup.iso_valid) B
      exact hc.box_congr (setup.mono fun g _ hv => congrArg Ha.Setup.wires (g hv).symm)
    ready := ev_at.mpr fun v hv => by
      obtain ⟨_, _, g⟩ := (report v hv).check
      exact g.mono fun g => g.ready
    smooth := basic.mono fun b _ hv => (b hv).smooth.of_le (by omega)
    per := basic.mono fun b _ hv => (b hv).per
    low := low
    values := fun v t x hv => (c.values (trial v hv) t x).1
    touch := ⟨base.setup.locus,
      setup.mono fun g _ hv => by beta_reduce; rw [g hv]; exact fun _ hz => Or.inl hz,
      fun v z hv => c.sensor (trial v hv) z⟩
    periodic := basic.mono fun b _ hv => (b hv).toLive.period
    report := report
    basic := basic
    seat := {
      reg := basic.mono fun b _ hv => (b hv).reg
      law := basic.mono fun b _ hv => (b hv).law
      slots := basic.mono fun b _ hv => (b hv).slots.of_le (by omega)
      foot := basic.mono fun b _ hv => (b hv).foot
      rates := rates
      band := slots
      sleeve := ⟨_, cut, sleeve⟩
    }
    tape := tape
  }
  have vz : EvValid (Gauge.ofNorm (E := ℝ)) := Ev.of_forall Gauge.ofNorm_valid
  exact (vz.box B).zero.box_congr (fixed.mono fun f _ hv => by
    beta_reduce
    rw [(f hv).2.2.2.1, inv_zero]
    rfl)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.ClosetAPI
