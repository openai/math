module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.BankKick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Ready
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial

/-!
# Funds vocabulary: license

A solution of the currency requirements, ignoring extra motion probes.
In particular we can activate symmetries of the solver. See ADS
`rell`, `rattach`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Packet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Rotate Marshal
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

/-- The transformation respects the patch and pivot. -/
structure Preserves (d : Docket) (v w : K) (i : Iso) : Prop where
  alpha (x) : d.alpha (w, i.pos x) = d.alpha (v, x)
  wall (x) : d.wall (w, i.pos x) = i.m * d.wall (v, x) * i.mᵀ
  pivot (x) : d.pivot (w, i.pos x) = i.m * d.pivot (v, x) * i.mᵀ

variable [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Inset]
variable (p : Packet) (k : Case) (τ : K → K → Prop)

/-- Symmetry grants: through an echo frame for continuous motions,
by direct comparison for reversal. -/
structure Kicker : Prop where
  echo (v u t z) : k.kick τ u t z → (p.docket k).EchoFrame v (v + u) (.az t z)
  rev : k.round → ∀ v, ∃ flip, (p.docket k).Facing v v .rev flip
  preserves (v u t z) : k.kick τ u t z → Preserves (p.docket k) v (v + u) (.az t z)
  preserves_rev : k.round → ∀ v, Preserves (p.docket k) v v .rev

structure License : Prop where
  ready : (p.docket k).Ready
  bedside : (p.docket k).Bedside
  kicker : Kicker p k τ
  valid : (p.roster k).Valid
  pivotFit : Crew.Fit p.y.year.crewWidth (p.docket k).pivot
  alpha : UniformZ (k.toll p.y).charge (p.docket k).alpha
  wall : UniformZ (k.toll p.y).charge (p.docket k).wall

/-! ## Using turn actions -/

open Radial

def Beats (k : Case) (τ : K → K → Prop) (g : Turn) : Prop :=
  ∀ v, (∃ u z, k.kick τ u (g.time v) z ∧ g.O = AxK.rotM z ∧ g.spectator v = v + u) ∨
    (k.round ∧ g.O = AxK.revM ∧ g.spectator v = v ∧ g.time v = 0)

def Rotation (k : Case) (τ : K → K → Prop) (group : Set Turn) : Prop :=
  ∀ g ∈ group, Beats k τ g

omit [Request] [Design] [Forecast] [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Inset] in
theorem Beats.time {k : Case} {τ : K → K → Prop} {g : Turn}
    (h : g.O = 1) (ht : k.upper → ∀ v, τ (g.spectator v - v) (g.time v)) :
    Beats k τ g :=
  fun v => .inl ⟨_, 0, ⟨fun a => ht a v, fun _ => rfl⟩,
    by rw [h, ← Iso.azMat_eq_rotM, Iso.azMat_zero],
    (add_sub_cancel ..).symm⟩

variable {p k τ}

theorem Kicker.motion (h : p.Kicker k τ) {g : Turn} (hb : Beats k τ g) (v) :
    ((p.docket k).EchoFrame v (g.spectator v) (pose g v) ∨
      (k.round ∧ ∃ flip, (p.docket k).Facing v (g.spectator v) (pose g v) flip)) ∧
    Preserves (p.docket k) v (g.spectator v) (pose g v) := by
  rcases hb v with ⟨u,z,hk,ho,hs⟩|⟨hr,ho,hs,ht⟩
  · have e : pose g v = .az (g.time v) z := by
      apply Iso.ext
      · rw [Iso.m_az, Iso.azMat_eq_rotM]
        exact ho
      · funext i
        fin_cases i <;> simp
    rw [hs,e]
    exact ⟨.inl (h.echo _ _ _ _ hk), h.preserves _ _ _ _ hk⟩
  · have e : pose g v = .rev := by
      apply Iso.ext
      · exact ho
      · rw [Iso.a_rev]
        simp [ht]
    rw [hs,e]
    exact ⟨.inr ⟨hr,h.rev hr v⟩, h.preserves_rev hr v⟩

variable {group : Set Turn}

theorem Kicker.pivot (h : p.Kicker k τ) (hg : Rotation k τ group) :
    invariant group (p.docket k).pivot :=
  fun _ h' x => (h.motion (hg _ h') x.1).2.pivot x.2

theorem Kicker.rotary_ink (h : p.Kicker k τ) {i} (hg : Rotation k τ group)
    (hi : k.round → i = 0)
    (ht : ∀ g ∈ group, ∀ v,
      (p.docket k).Turns i v (g.spectator v) (pose g v) (fun _ _ => false)) :
    (p.docket k).Rotary i group where
  aligned g hh v := by
    rcases (h.motion (hg _ hh) v).1 with e | ⟨r, flip, f⟩
    · exact .inr ⟨e, ht g hh v⟩
    · rw [hi r]
      exact .inl ⟨flip, f, .zero _ _ _ _ _⟩
  patch := Docket.patch_invariant
    (fun _ hh x => (h.motion (hg _ hh) x.1).2.alpha x.2)
    (fun _ hh x _ => (h.motion (hg _ hh) x.1).2.wall x.2)

theorem Kicker.rotary (h : p.Kicker k τ) (hg : Rotation k τ group) :
    (p.docket k).Rotary 0 group :=
  h.rotary_ink hg (fun _ => rfl) fun _ _ _ => .zero _ _ _ _ _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Packet
