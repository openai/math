module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Seed
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Shortening
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Det
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.MarkSteps
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.Complete

/-!
# Producing vertical markers by pencil completion

The action on all rational walls completes to a positive definite pencil
in the restriction sheet. The packet-system detection theorem applies
both generically and locally.
-/

namespace OAI.NumberTheory.BSD.RADCOM

namespace VMark
open HMat

variable {T : Tower} {h : Color} {W : Coh} [W.Coords] {Ps : GoodSet} [W.RRegular Ps]
variable {v : VMark T h W Ps} {m : MarkMap T (W.R Ps)} {y : Finset ℕ}
variable {A D : HMat ℕ} {c K : ℝ}
variable (hh : v.q.toWallRep.WallPencil m y v.V)
variable (hm : v.q.Marked y m)
include hh

private theorem map_wall (ha : A.WallPD y) (had : (A+D).WallPD y) {s} (hs : s ∈ T.H D) :
    v.V.map A (A+D) s = m D A s := by
  simpa using hh.map ha had (x := s) (by simpa using hs)

include hm

private theorem wide : v.Wide y where
  obj_wall := hh.obj
  map_packet_wall := by
    intro A A' s x ha ha' hs hx B w g b
    change ((W.gv Ps (.slot B w)).arr (v.V.map A A' s)).map _ ≤ _
    rw [hh.map ha ha' hs]
    simpa using hm.map_cut ha.valid (ha'.valid.sub ha.valid) hs hx trivial B w g b

private theorem upgrade [T.BasicLaws] [PacketRF.Shortening]
    (hq : v.q.Full y c K) : v.Strong y c K where
  full := hq
  pd := hh.toPD
  toWide := wide hh hm
  obj ha := hh.obj ha.wallPD
  map_packet ha ha' hs hi :=
    (wide hh hm).map_packet_wall ha.wallPD ha'.wallPD hs (.axis hi)
  detect_packet := by
    intro A i r s t b ha hi hr hp _ B w g
    have h := ha.wallPD
    have h' := h.step hi hr.le
    dsimp only [Pen.Detect, Pen.gen, vertical, Pen.push]
    rw [map_wall hh h h' hp.left, map_wall hh h h' hp.right]
    exact (hq.detect hm h.valid (.axis hi) (by simpa using h'.valid.sub h.valid)
      ((Step.axis i).rat_smul hr.le) hp B w g b).le
  detect_spec_packet := by
    intro p d A i r s t b hp hd ha hi hr hst _ B w g
    have h := ha.wallPD
    have h' := h.step hi hr.le
    dsimp only [Pen.Detect, Pen.spec, Pen.red, vertical, Pen.push]
    rw [map_wall hh h h' hst.left, map_wall hh h h' hst.right, hh.obj h', hh.obj h]
    exact (hq.detect_spec hm h.valid (.axis hi) (by simpa using h'.valid.sub h.valid)
      ((Step.axis i).rat_smul hr.le) hst hp hd B w g b).le

end VMark

namespace PacketRF

public theorem vMarkSeed [Pen.Laws] [WallDetTheory] [Shortening] : VMarkSeed where
  strong hq hm := by
    refine VMark.upgrade ?_ hm hq
    exact hm.laws.wallPencil hm.linear hm.cover
      (hq.wall.markLex (WallDom.markClosed_rat _ (Finset.Subset.refl _))
        (WallDom.markSteps_axes ..) hm.laws hm.cover) hq.wall

end PacketRF
end OAI.NumberTheory.BSD.RADCOM
