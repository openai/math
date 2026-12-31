module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Raw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Theory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Relay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Flow.ScaleAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SimultaneousScale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Roll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Scale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Carrying

/-!
# Movement of the raw generators in emitter orientation

Paper 1 simultaneous conclusions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite

open Arith Mixed Reel
set_option autoImplicit false

open Persistence Filter

namespace Raw

variable [HaveSun] {B : Base} [Full B.R] {T : PlaceTower}

/-- Persistence along change of scale (target equality for explicitly
scaled components; physical transport in the sense of `Resizes`). -/
structure Scales (c : PosReal) [Full (B.scale c).R]
    (x : Raw B T) (y : Raw (B.scale c) T) : Prop where
  eq : y = ⟨x.spindle.scale c, x.flow.scale c, y.physical, x.archive.scale c⟩
  physical : Nonempty (Portable.Resizes c x.physical y.physical)
  marking : Marking.Resizes B c x.marking y.marking

/-- Retention of the generators under passage: spindle passes with
thread on which motion follows pointwise, physical transport (`Transfer`),
literal transport (`Roll`), marking lifts. -/
structure Passes [GoodModelAPI] {I : Type} {U : UFrame I}
    {A : I → Base} [∀ i, Full (A i).R] {Ts : I → PlaceTower}
    (r : Base.Relay U A B) (x : ∀ i, Raw (A i) (Ts i)) (y : Raw B T) : Prop where
  spindle : ∃ k : Spindle.Thread r.p (fun i => (x i).spindle) y.spindle Set.univ,
    y.flow = Flow.along r k (fun i => (x i).flow)
  physical : Nonempty (Portable.Transfer r (fun i => (x i).physical) y.physical)
  literal : Archive.Roll r (fun i => (x i).archive) y.archive
  marking : Marking.Lifts r (fun i => (x i).marking) y.marking

end Raw

structure Movement : Prop where
  scale [HaveSun] {B : Base} [Full B.R] [B.Regular]
    (c : PosReal) [Full (B.scale c).R] [(B.scale c).Regular]
    {T : PlaceTower} {x : Raw B T} (hx : x.Valid) :
    ∃ y : Raw (B.scale c) T, y.Valid ∧ Raw.Scales c x y
  pass [HaveSun] [GoodModelAPI]
    {I : Type} {U : UFrame I} {A : I → Base} {B : Base} [∀ i, Full (A i).R] [Full B.R]
    [∀ i, (A i).Regular] [B.Regular]
    {Ts : I → PlaceTower} {T : PlaceTower} (r : Base.Relay U A B) (hr : r.Paths Ts T)
    {x : ∀ i, Raw (A i) (Ts i)} (hx : ∀ i, (x i).Valid) :
    ∃ y : Raw B T, y.Valid ∧ Raw.Passes r x y

lemma movement_proof [Persistence.Theory] [PaintAPI] [RollingAPI]
    [Flow.ScaleAPI] [Flow.RelayAPI] [HubTransferAPI] [SpindleTransferAPI]
    [Marking.TransportAPI] [Marking.ScaleAPI] :
    Movement where
  scale := by
    intro _ B _ _ c _ _ T x hx
    obtain ⟨q,hq,wq,kq⟩ := Persistence.Theory.scale c _ hx.physical
    obtain ⟨hd,kd⟩ := Flow.ScaleAPI.good c hx.spindle hx.flow
    let y : Raw (B.scale c) T := ⟨_,x.flow.scale c,q,x.archive.scale c⟩
    have km : Marking.Resizes B c x.marking y.marking :=
      (hx.archive.resizes c).sup (kd.sup kq)
    exact ⟨y, ⟨hx.spindle.scale c, hd, hq, hx.archive.scale c, km.joint hx.joint⟩, rfl, wq, km⟩
  pass := by
    intro _ _ I U A B _ _ _ _ Ts T r hr x hx
    have hv := fun i => (hx i).spindle
    let k := Spindle.relayThread r (s := fun i => (x i).spindle) (Eventually.of_forall hv)
    have hs := Spindle.Valid.thread r (Eventually.of_forall hv) k
    obtain ⟨hd,kd⟩ := Flow.RelayAPI.persists r k hr hv (d := fun i => (x i).flow)
      (fun i => (hx i).flow)
    obtain ⟨q,hq,wq,kq⟩ := Persistence.Theory.relay r hr (fun i => (x i).physical)
      (fun i => (hx i).physical)
    obtain ⟨a,ha,wa⟩ := Archive.exists_roll r (a := fun i => (x i).archive)
      (fun i => (hx i).archive)
    let y : Raw B T := ⟨_,Flow.along r k (fun i => (x i).flow),q,a⟩
    have ka := wa.along.lifts (fun i => (hx i).archive) ha
    have km : Marking.Lifts r (fun i => (x i).marking) y.marking := ka.sup (kd.sup kq)
    exact ⟨y, ⟨hs,hd,hq,ha,km.joint (.of_forall fun i => (hx i).joint)⟩, ⟨k,rfl⟩, wq, wa, km⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite
