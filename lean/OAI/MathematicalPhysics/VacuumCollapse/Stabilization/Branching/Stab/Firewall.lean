module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPolicyLicense
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Weak
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Firewall condition through a laser

Ho4, especially Ho4.2 (and analogous protection of marks during the reverse
laser).

This is a property of the auxiliary policy used by stabilization. A laser
applies its hardest treatment on the shrinking side; the policy looks
reassuringly to the other side. However, we cannot in general say that the
laser perturbation will have low frequencies throughout the other chamber.
Following the manuscript we exploit high-frequency control **up to and a
little past the horizon**, from inside (inside in that chamber).

More specifically, we will be able to compare the resulting shell to a
slow proxy which agrees on this region, a region described in terms of the
**initial** horizon, with width tending to zero but large compared with the
slow changes. `Fireproof` demands that the east meters (and the policy
requirements when we recalibrate) are protected by this comparison, for
specially chosen devices as permitted by the policy license.

No vacuum equations assumed of either shell. No weak transfer assumptions
to transfer *meter readings*; we include weak transfer assumptions when
preserving the auxiliary policy requirements themselves.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab

open Filter Set SmoothBranching.Ultra Cal
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Firewall

/-- Order of control for slow moves. -/
@[upar_def] def depth (e : Env) : ℕ := e.θ.L / 2

/-- Protected region. Coordinates are on the shrinking side of the *mirror*,
i.e., the expanding chamber with reversed time. -/
def collar (b : Shell) (δ : ℝ) : Set (V 4) :=
  {z | b.rev.sheet.gap z < δ}

variable [SiteCore]

/-- Input hypotheses before confirming that the horizons agree. Period
unchanged. -/
structure Cover (e : Env) (b : Shell) (a g : Hy Shell) (δ : Hy ℝ) : Prop where
  depth_eq : e.design.J = e.θ.J
  header : Header e.farm (cap false) b
  cd : Cyl.IsCd (depth e) b.g
  actual_header : Ev (Header e.farm (cap false) a)
  actual_p : Ev (a.p = b.p)
  actual_cd : Ev (Cyl.IsCd (depth e) a.g)
  low : TendsCOn 1 uf (fun _ => a.e) b.e eastWindow
  slow_move : Ev (g = b.move g.g)
  slow_echo : Ev (Cyl.Echo b.p g.g)
  slow_cd : Ev (Cyl.IsCd (depth e) g.g)
  pos : Ev (0 < δ)
  tiny : Near (𝓝 0) δ
  pace : TendsCOn (depth e) uf (fun _ => δ⁻¹ • (g.g - b.g)) 0 Cyl.X
  agree : Ev (EqOn a.rev.i g.rev.i (collar b δ))
  agree_f : Ev (EqOn a.rev.fi g.rev.fi (collar b δ))
  dirty : Ev (a.rev.dirty = b.rev.dirty)

end Firewall

variable [SiteCore]

/-- The firewall, with the geometry conclusions to be established from
`Cover`. -/
structure Firewall (e : Env) (b : Shell) (a g : Hy Shell) (δ : Hy ℝ) : Prop
    extends Firewall.Cover e b a g δ where
  slow : TendsCOn (Firewall.depth e) uf (fun _ => g.g) b.g Cyl.X
  strong : StrongShell e.farm uf @g b
  slow_header : Ev (Header e.farm (cap false) g)
  shelters : Ev ({z | g.rev.sheet.gap z ≤ 0} ⊆ interior (Firewall.collar b δ))
  sheet_eq : Ev (a.rev.sheet = g.rev.sheet)

namespace Firewall

/-- Consequences for the east meters. The site policy requirements are
asked only in case of yielding a zero and with extra tracking hypotheses.
For the site data: `record` from the device itself; the new *west* program
is immaterial. -/
structure Protected (e : Env) (s : Site) (d : EastDevice)
    (a g : Hy Shell) (k : Hy (Hb.Knob → ℝ)) : Prop where
  live : Ev (d.Live a.e k)
  val : Ev (EqOn (d.val a.e k) (d.val g.e k) ↑d.rows)
  preserves {c ci : Hy Bichar.Corr}
      (ht : HeaderLimit e.farm (cap false) a.rev c ci s.shell.rev)
      (hz : Ev (d.Zero a.e k))
      {t : Hy Site} (hs : Ev (t.shell = a))
      (hr : Ev (t.record = d.update a.e k s.record)) :
    Ev (e.policy.Supports t ∧ e.policy.Mount t d k)

end Firewall

/-- The policy protection law used during the laser (additional to
`PolicyLicense`). -/
def Fireproof (e : Env) : Prop :=
  ∀ {s : Site} {d : EastDevice} {k₀},
    EastMount e s d k₀ → e.policy.Special s d k₀ →
    ∀ {a g : Hy Shell} {δ : Hy ℝ} {k : Hy (Hb.Knob → ℝ)},
      Firewall e s.shell a g δ → MR.AtKeys ↑d.keys uf @k k₀ →
      Firewall.Protected e s d a g k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
