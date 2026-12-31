module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Mirror.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNMirror
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCorePlacement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Safety
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteAssets

/-!
# Through the two placements

Here is an internal contract for using the placement constructions,
taking rank surgery separately.

* We start at a ranked host, with a disk tuning just the pin (when pinned).
* At each placement, consider a little sleeve along its family,
  with opposite pin tests on two faces. If the family is suitable
  for joint probes at successes, we ask for a successful program
  with a joint tuning disk (possibly at a new point of the sleeve),
  or the barrier for degree.
* Then we can go from the host through both placements, getting a
  joint tuning disk at a top-tier success. Not yet asking for spin
  separation.

See Xl and Ag.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Mirror

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Cal Cyl Hb Set Filter TopologicalSpace
open scoped Topology

/-- Compact family, faces, and sleeve radius. -/
structure Patch (X : Type) where
  K : Set X
  pin : X → ℝ
  p : ℕ
  s : X → Shell
  j : ℕ
  η : ℝ
  r : ℝ

/-- In the sleeve over x. -/
def Patch.On {X : Type} (d : Patch X) (x : X) (s : Shell) : Prop :=
  ∃ g : Probe.Cell d.p d.j,
    dist g (Cyc.lift d.p d.j (d.s x).g) < d.η ∧
    Render.Reg (cut d.r) d.p g.val ∧
    s = (d.s x).move g.val

section
variable [SiteCore]

/-- Starting point. -/
def Host (φ : Farm) (h : ℕ) : Prop :=
  ∃ (s : Shell) (D : Pin.Device) (e : Bichar.Phase) (u : ℝ → Probe.Cell s.p h),
    Heart φ 0.2019 s ∧
    s.g = s.f ∧
    (φ.pinned = true → Pin.Tangency s.e s.P φ.K e) ∧
    (φ.pinned = true → D.Centered s.e s.P (Pin.cage φ.K) e) ∧
    (u 0).val = s.g ∧
    ContDiffAt ℝ 1 u 0 ∧
    ∀ᶠ t in 𝓝 0, Render.Reg (cut 0.2019) s.p (u t).val ∧
      (φ.pinned = true → D.read (ge (u t).val) s.P = t)

/-- Assets at successes, suitable for joint rank surgery.
Only asking for winding after the second placement. -/
structure Assets (m : Brief) (t : Tier) (s : Site) : Prop where
  marked : Marked m t s.shell s.program
  safety : ∃ S : Safety, S.Stable m.φ s.shell
  ports : Spare m.c s.i s.program {z | Port m.φ s.shell z}
  winds : t = .top → s.shell.Winds

/-- Joint conclusion at some stage. -/
structure Medal (m : Brief) (h : ℕ) (t : Tier) (r : ℝ) (s : Site) : Prop where
  heart : Heart m.φ r s.shell
  assets : Assets m t s
  disk : Disk m.φ r h (m.job t s.p) s

namespace Patch

variable {X : Type} [TopologicalSpace X] (d : Patch X)

structure Basis (φ : Farm) (h J : ℕ) : Prop where
  compact : IsCompact d.K
  cont : ContinuousOn d.pin d.K
  pos : 0 < d.p
  range : d.j ∈ Icc J h
  radius : 0 < d.η
  period : ∀ x ∈ d.K, (d.s x).p = d.p
  cap : d.r ∈ Icc 0.193 0.202
  dwells : ∀ x ∈ d.K, Dwells φ d.r (d.s x)
  tracks : Tracks (d.j + Probe.toll) d.K (Shell.g ∘ d.s)
  tracks_f : Tracks (d.j + Probe.toll) d.K (Shell.f ∘ d.s)
  minus : ∀ x ∈ d.K, d.pin x = -1 → Clear φ.zone d.p (d.s x).g
  plus : ∀ x ∈ d.K, d.pin x = 1 → PlusAccess φ.zone φ.anchor d.p (d.s x).g
  robust : ∃ r' ∈ Ioc d.r 0.202, ∀ x ∈ d.K, ∀ s, d.On x s → Header φ r' s

end Patch

/-- Surgery hypothesis. The successful programs are specified by P;
they come with assets, though no a priori tuning disks. -/
def Surgeon (m : Brief) (h J : ℕ) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [MetrizableSpace X]
    [SecondCountableTopology X] [Nonempty X] (d : Patch X),
    d.Basis m.φ h J →
    ∀ (t : Tier) (P : X → Shell → Program → Prop),
    (∀ x ∈ d.K, ∀ s, d.On x s → ∀ q, P x s q → Assets m t ⟨s, q⟩) →
    (∃ x ∈ d.K, ∃ s, Medal m h t d.r s ∧ d.On x s.shell ∧
        IsCd d.j s.f ∧ P x s.shell s.program) ∨
    (∃ b : Bad X, b.Legal m.φ d.r d.p m.order d.K d.pin P ∧
        ∀ y ∈ b.T, d.On (b.σ y) (b.shell y))

end

/-! ## Placement thresholds and transition -/

structure High (m : Brief) (J : ℕ) : Prop where
  order : m.order + 100 ≤ J
  length : 1000000001 ≤ J

structure Supply (m : Brief) (h j I : ℕ) : Prop where
  le : j ≤ I
  top : I + 1 ≤ h
  placement : ∃ k ≤ h, Placement.Supply j 1000000 I k m.θ.S (· + Probe.toll)

class TransitionAPI [SiteCore] : Prop where
  reach (m : Brief) (h J Iw Is : ℕ)
    (hm : m.Valid) (high : High m J)
    (weak : Supply m h J Iw) (strong : Supply m h Iw Is)
    (host : Host m.φ h) (surgeon : Surgeon m h J) :
    ∃ s, Medal m h .top 0.196 s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Mirror
