module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Studio
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Combine
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateRight
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.PadSteps
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.StdOps
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Shift

/-!
# Standard wall systems from padding a lane
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP WallDom

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

private theorem block {C : Sheet} [C.Length] {s t : Finset ℕ} {A c} {r : WallRep C ℤ}
    (h : r.IsStd (s ∪ t) false c) (a : (rat s).Valid A) (d : Disjoint s t) :
    (r.shift A).IsStd t false (c * (A.restr s).detP) := by
  have sh : (rat t).Shift (rat (s ∪ t)) A :=
    ⟨fun b => valid_union a b,fun x => x.mono Finset.subset_union_right,id⟩
  refine { laws := h.laws.shift sh, cover := h.cover.shift sh, rk := ?_ }
  intro B b
  rw [WallRep.shift_X,h.rk (sh.valid b), a.on.detP_restr_add_union b.on d,mul_assoc]

namespace State

def padWall (d : State W P E) (M : Meter W) (s : Finset ℕ) (l : M.Q.Lane) :
    WallRep (W.R P) ℤ where
  X A := (d.atWidth M (offset s A)).ob l
  d p A := d.atStep M (.wall p) (offset s A) l

namespace Valid

variable {d : State W P E} {c : ℝ} (h : d.Valid c)
include h

theorem std [PacketRF.Transport] (M : Meter W) (s : Finset ℕ) (l : M.Q.Lane) :
    ∃ k, (d.padWall M s l).IsStd s false k := by
  let x := l.1
  let f := x.arity.up
  let z := d.right (M.coeff.ob l.2)
  have e : d.padWall M s l =
      ((z.window (x.win s)).toWallRep.shift x.width).preRen f := by
    apply WallRep.ext
    · funext A
      exact congrArg z.ob (x.offset_combine ..).symm
    · funext p A
      exact congrArg (z.arrow (.wall (p.ren f))) (x.offset_combine ..).symm
  rw [e]
  have b := block ((h.right (M.coeff.ob l.2)).basic _).wall
    x.width_valid (x.arity.disjoint s)
  have bij : Set.BijOn f s (s.image f : Finset ℕ) := by
    rw [Finset.coe_image]
    exact f.injective.injOn.bijOn_image
  exact ⟨_,b.preRen bij⟩

theorem into (M : Meter W) {s A} {p : Wall ℤ}
    (a : (rat s).Valid A) (hp : (rat s).Step p) :
    (d.atWidth M (offset s (A-p.wt))).Hom (d.atWidth M (offset s A))
      (fun l => (d.padWall M s l).into p A) := by
  have hom := h.atStep M (u := .wall p) (allowed_of_step hp) (offset_width (a.back hp))
  rw [Atom.go_wall, ← offset_add, sub_add_cancel] at hom
  exact hom

end Valid
end State
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
