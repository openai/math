module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeviceWorks
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Data
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.East
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

/-!
# East policy requirements

The stabilization machinery can preserve an abstract auxiliary policy
imposed by readings in the opposite, expanding chamber. This is the part of
the interface sufficient for a **strong** move, repetition or re-keying. For
the laser a further firewall law is needed (separate from the license).

The policy's devices may change at a calibrated site. We require no explicit
coordinate compatibility formula. Instead, `CanTarget` is a one-way condition
from one device to another, enough for the triangular meter rank argument.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching

/-- Measurement depth; also used for continuation in east policy. -/
def Cal.Env.eastDepth (e : Cal.Env) : ℕ := 6 + (e.design.J + 4 * e.θ.a + 150)

namespace Stab
open scoped VacuumCollapse.Extensions.Matrix
open SmoothBranching.Stab

open Filter Set Cal SmoothBranching.Bichar SmoothBranching.Ultra
open scoped Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace EastDevice

/-- All the east readings have joint rank wrt regular variations of the
physical metric in the east window and the device knobs. -/
def Submersive (d : EastDevice) (n : ℕ) (P : ℝ) (g : Met) (k : Hb.Knob → ℝ) : Prop :=
  ∀ b : ℕ → ℝ, ∃ h dk,
    MR.Form n eastWindow P h ∧ EqOn (d.dval g k h dk) b ↑d.rows

/-- Pull desired measurements at `d'` back to targets at `d`, up to
re-choosing the knob variations. The test variations need only be taken at
the original (shorter) period. -/
def CanTarget (d : EastDevice) (n : ℕ) (P : ℝ) (g : Met) (k : Hb.Knob → ℝ)
    (d' : EastDevice) (k' : Hb.Knob → ℝ) : Prop :=
  ∀ b' : ℕ → ℝ, ∃ b, ∀ {h dk},
    MR.Form n eastWindow P h → EqOn (d.dval g k h dk) b ↑d.rows →
    ∃ dk', EqOn (d'.dval g k' h dk') b' ↑d'.rows

end EastDevice

/-- Device installed at a site. -/
structure EastMount (e : Env) (s : Site) (d : EastDevice) (k : Hb.Knob → ℝ) : Prop where
  supports : e.policy.Supports s
  mount : e.policy.Mount s d k
  disjoint : Disjoint (e.job s.P).keys d.keys
  works : d.Works e.eastDepth
  live : d.Live s.e k
  zero : d.Zero s.e k
  update : d.update s.e k s.record = s.record

variable [SiteCore]

structure PolicyGrade (e : Env) (s : Site) : Prop where
  header : ∃ r, Header e.farm r s.shell
  cd : Cyl.IsCd e.eastDepth s.g

structure PolicyLicense (e : Env) : Prop where
  repeatable {s} (hg : PolicyGrade e s) (ha : e.policy.Supports s)
      {m : ℕ} (hm : 0 < m) : e.policy.Supports (s.rep m)
  install {s} (hg : PolicyGrade e s) (ha : e.policy.Supports s) :
    ∃ (d : EastDevice) (k : Hb.Knob → ℝ), ∀ k', EqOn k k' ↑d.keys →
      e.policy.Mount s d k' ∧ e.policy.Special s d k'
  valid {s} (hg : PolicyGrade e s) (ha : e.policy.Supports s)
      {d k} (h : e.policy.Mount s d k) : EastMount e s d k
  transition {s} (hg : PolicyGrade e s) {m : ℕ} (hm : 0 < m)
      {d k} (h : EastMount e s d k) {d' k'} (h' : EastMount e (s.rep m) d' k')
      (hsub : d.Submersive e.eastDepth s.P s.e k) :
    d.CanTarget e.eastDepth s.P s.e k d' k'
  drift {s} (hg : PolicyGrade e s) {d k} (h : EastMount e s d k)
      {t : Hy Site} {z : Hy (Hb.Knob → ℝ)}
      (hm : Ev (t.shell = s.shell.move t.g))
      (hc : Ev (PolicyGrade e t))
      (ht : TendsCOn e.eastDepth uf (fun _ => t.g) s.g Cyl.X)
      (hk : MR.AtKeys ↑d.keys uf @z k)
      (hr : Ev (t.record = d.update t.e z s.record))
      (hz : Ev (d.Zero t.e z)) :
    Ev (e.policy.Supports t ∧ e.policy.Mount t d z)

end Stab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
