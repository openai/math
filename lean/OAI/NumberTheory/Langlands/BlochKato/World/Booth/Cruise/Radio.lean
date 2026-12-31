module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Signal
public import OAI.NumberTheory.Langlands.BlochKato.World.Echo
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Channel

/-!
# Pairing the external Gleams and atmospheric lines
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Booth

open Section ArithmeticIntersections Packet Mark

open Square Viewer MarkerBridge

attribute [local instance] World.good

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}
  [LMS.CompletionTheory.{0}]
  {b : W.Booth T} {i : Bool} {p : T.Bad} {h : Heat W.Ext}
  {R : b.Room i p → W.Sea p.val → Prop}

namespace Cruise

variable (c : Cruise b i p h R)

private def link (R : b.Room i p → W.Sea p.val → Prop)
    (x : b.Room i p) (z : W.Bulk p.val) : Prop :=
  ∃ y, R x y ∧ y.pt = z

include c

private theorem closed_link : IsClosed {v : b.Room i p × W.Bulk p.val | link R v.1 v.2} := by
  let f (v : b.Room i p × W.Sea p.val) := (v.1, v.2.pt)
  have hf : Isometry f := by
    refine isometry_iff_dist_eq.mpr ?_
    intro x y
    simp [f,Prod.dist_eq, Mega.Cell.dist_pt]
  have e := hf.isClosedEmbedding.isClosedMap _ c.t.closed
  suffices {v : b.Room i p × W.Bulk p.val | link R v.1 v.2} = f '' {v | R v.1 v.2} by
    rw [this]
    exact e
  refine Set.ext ?_
  rintro ⟨x,z⟩
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨(x,y),h,rfl⟩
  · rintro ⟨⟨a,b⟩,h,k⟩
    cases k
    exact ⟨b,h,rfl⟩

private theorem half_link {x y z w} (a : link R x z) (d : link R y w) :
    link R (interp x y (1/2)) (interp z w (1/2)) := by
  obtain ⟨u,a,rfl⟩ := a
  obtain ⟨v,d,rfl⟩ := d
  exact ⟨_, c.t.interp_mem c.t.convex a d (by norm_num) (by norm_num), Mega.Cell.pt_interp ..⟩

variable [Cart.WindowAPI] [Fam.BasicAPI] [Scope.SunAPI]
variable [BT.AptAPI.{0}] [Scope.RoomAPI]

private theorem pair (m : W.SmokeMirror) (x) :
    link R (b.signal i p h x) (m.echo p.val x) := by
  refine c.gleam_signal.pair (m.gleam_echo _) _ c.closed_link c.half_link ?_ ?_ x
  · rw [c.signal_zero, m.echo_zero]
    exact ⟨_, c.zero, by simp⟩
  · intro u t ht
    rw [c.signal_ind u ht.le, m.echo_ind _ u ht.le]
    exact ⟨_, c.t.ext _ t ht.le, rfl⟩

theorem sails (m : W.SmokeMirror) (air : W.AtmosphereOK h p.val)
    (q) (hq : IsReg q) (a) :
    Moored R ((b.cart h).bar (b.F.farScope i p) q a)
      ((W.atmosphere h p.val).line q a) := by
  have k := c.pair m (h.line q a).val
  rw [c.signal_heat, m.echo_line _ c.l.heat air hq] at k
  obtain ⟨y,r,e⟩ := k
  refine ⟨c.heat_mem_horn _ _, ?_⟩
  rwa [← Mega.Cell.ext e]

end Cruise

end OAI.NumberTheory.Langlands.BlochKato.World.Booth
