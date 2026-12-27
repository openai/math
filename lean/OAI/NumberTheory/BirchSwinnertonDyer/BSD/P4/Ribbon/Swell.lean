module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Board
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dock

/-!
# A current on a pane, and its pulses
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open _root_.CategoryTheory CategoryTheory SharedCat P2 P3.Raw P5 PF

/-- Single active leaf. -/
structure Solo (X : Ribbon) (C : Context) (j : ℝ) : Prop where
  valid : X.Valid C
  scalar : X.coeff = 1
  one : X.leaves = {j}
  nn : 0 ≤ X.width j

/-- A packet splitting current, specified by its inflow and two equations. -/
structure Current (C : Context) (H : Ribbon) (z : Zone) where
  X : Ribbon
  j : ℝ
  solo : X.Solo C j
  pane : X.pane = H
  le : (X.star.spoke j).mass ≤ X.width j
  inflow : H.bandObj C z ⟶ X.bandObj C z
  A : Ribbon
  B : Ribbon
  a : X.Shrink A
  b : X.Shrink B
  va : A.Valid C
  vb : B.Valid C
  yes : inflow ≫ bandRes C X A z = bandRes C H A z
  no : inflow ≫ bandRes C X B z = 0
  gain : Cut Pole
  ok : Eligible ⟨A.star.spoke j,B.star.spoke j,gain⟩ (X.star.spoke j) z.mark

variable {C : Context} {z : Zone} {H L X Y : Ribbon} {j : ℝ}

structure Pulse (w : Current C H z) where
  Y : Ribbon
  solo : Y.Solo C w.j
  lift : Y.Reset w.X z.v.spare
  lt : Y.width w.j < (w.X.star.spoke w.j).mass

namespace Solo
variable (x : X.Solo C j)
include x

lemma mem : j ∈ X.leaves := by rw [x.one]; exact Finset.mem_singleton_self _
lemma ne : j ≠ X.star.root := (X.mem_leaves.mp x.mem).2

lemma board : X.pane.Board C := by
  refine ⟨x.valid.pane (x.valid.passive ?_),rfl,x.scalar⟩
  intro i hi; rw [x.one,Finset.mem_singleton] at hi; exact hi ▸ x.nn

lemma apply_direct (lt : X.width j < (X.star.spoke j).mass) (v) :
    (Branch.direct X j v).Applies X X.pane where
  fresh := by simpa [Branch.direct] using x.ne
  face := by
    rw [face_pane]
    suffices X.star.face = insert X.star.root X.leaves by
      simpa [Branch.direct,x.one,Finset.pair_comm] using this
    exact (Finset.insert_erase X.star.root_mem).symm
  root := rfl
  spoke i h := (X.no_leaf_pane _ h).elim
  hook_mem := X.pane.star.root_mem
  atCenter _ := le_rfl
  atLeaf h := (h rfl).elim
  valid := x.valid.spoke x.mem
  width := lt
  coeff := rfl
  base := rfl

lemma shrink (s : X.Shrink Y) (y : Y.Valid C) : Y.Solo C j :=
  ⟨y,s.coeff ▸ x.scalar,s.leaves ▸ x.one,s.width ▸ x.nn⟩

lemma rise_pane {v} (r : X.Reset Y v) (le : X.width j ≤ Y.width j) :
    PaneInc X.pane Y.pane := by
  refine ⟨rfl,rfl, by simp [r.star],r.fixed _ (fun t => (X.mem_leaves.mp t).2 rfl),r.coeff,fun i => ?_⟩
  rw [base_pane,base_pane]
  by_cases h : i = j
  · rw [h, r.shift]; exact le_add_of_nonneg_right (smul_nonneg
      (sub_nonneg.mpr le) (Pole.atBase_nonneg _))
  exact (r.fixed i (by rwa [x.one, Finset.mem_singleton])).le

lemma rise {v} (r : X.Reset Y v) (le : X.width j ≤ Y.width j) :
    X.Restrict Y := ⟨r.star.le,by rw [r.star],r.coeff,(x.rise_pane r le).base⟩

lemma redraw (v) (n : ℝ) (nn : 0 ≤ n) :
    ∃ Y : Ribbon, Y.Solo C j ∧ Y.Reset X v ∧ Y.width j = n := by
  let u := Function.update X.width j n
  have k i (a : i ∉ X.leaves) : u i = X.width i :=
    Function.update_of_ne (fun (e : i=j) => a (e ▸ x.mem)) ..
  have e : (X.reset v u).width j = n := by simp [u]
  refine ⟨_, ⟨x.valid.reset v u (fun i h => k i (fun t => h (X.mem_leaves.mp t).1)),
    x.scalar,x.one,e.ge.trans' nn⟩,(Reset.reset _ _ _ k).symm,e⟩

end Solo

lemma Shrink.ret (h : X.Shrink Y) : X.Restrict Y := ⟨h.le,h.root,h.coeff,h.base.le⟩
lemma Shrink.paneEq (h : X.Shrink Y) : X.pane = Y.pane :=
  (pane_iff ..).mpr ⟨h.root,h.base,h.coeff⟩

variable (w : Current C H z)
namespace Current

abbrev spoke := w.X.star.spoke w.j

def request : Request := ⟨w.A.star.spoke w.j,w.B.star.spoke w.j,w.gain⟩

lemma front (P : Ribbon → Prop) (h : P w.X.pane) : P H := w.pane ▸ h
include w in
lemma board : H.Board C := w.pane ▸ w.solo.board
lemma root : w.X.star.root = H.star.root := congrArg (·.star.root) w.pane
lemma ne : w.j ≠ H.star.root := w.root ▸ w.solo.ne
lemma width : w.X.width w.j = H.width w.j := congrArg (·.width w.j) w.pane
lemma reach : H.Restrict w.X := w.front (·.Restrict w.X) (Restrict.pane _)
lemma visit : H.Restrict w.A := w.reach.trans w.a.ret

lemma plump : w.X.Plump := by
  intro i; by_cases hi : i ∈ w.X.leaves
  · rw [w.X.target_leaf hi]
    rw [w.solo.one,Finset.mem_singleton] at hi; rw [hi]; exact w.le
  rw [w.X.target_off hi]

lemma openPane : PaneInc (w.X.mirror z.v) H :=
  w.front (PaneInc _) (w.plump.inc _)

/-- The critical endomorphism. -/
def wave : End (H.bandObj C z) :=
  w.inflow ≫ eqToHom ((w.solo.valid.mirror_coincide _).obj z).symm ≫
    bandRes C (w.X.mirror z.v) H z

lemma pulse_at (n : ℝ) (nn : 0 ≤ n) (lt : n < w.spoke.mass) :
    ∃ p : Pulse w, p.Y.width w.j = n := by
  obtain ⟨Y,y,r,e⟩ := w.solo.redraw z.v.spare n nn
  exact ⟨⟨Y,y,r,e.trans_lt lt⟩,e⟩

end Current

variable {w}

namespace Pulse
variable (p : Pulse w)

abbrev n := p.Y.width w.j
abbrev branch := Branch.direct p.Y w.j z.v.spare

lemma spoke : p.Y.star.spoke w.j = w.spoke := by rw [p.lift.star]
lemma root : p.Y.star.root = H.star.root := by rw [p.lift.star]; exact w.root

lemma applies : p.branch.Applies p.Y p.Y.pane :=
  p.solo.apply_direct (p.spoke.symm ▸ p.lt) _

lemma run : p.branch.Run C p.Y p.Y.pane :=
  p.applies.run p.solo.valid p.solo.board.valid

lemma up : Coincide C p.Y w.X z.v :=
  p.lift.coincide p.solo.valid w.solo.valid

lemma rise : p.Y.Restrict w.X :=
  p.solo.rise p.lift (p.lt.le.trans w.le)

lemma exit : PaneInc p.Y.pane H :=
  w.front (PaneInc _) (p.solo.rise_pane p.lift (p.lt.le.trans w.le))

def inLow : H.bandObj C z ⟶ p.Y.bandObj C z :=
  w.inflow ≫ eqToHom (p.up.obj z).symm

abbrev spill : p.Y.bandObj C z ⟶ p.Y.pane.bandObj C z :=
  (Clear.remove p.run z.v.spare_ne.symm).run z

/-- Pulse on the pane, based on direct removal. -/
def out : End (H.bandObj C z) :=
  p.inLow ≫ p.spill ≫ bandRes C p.Y.pane H z

def shoot : Shoot := ⟨w.spoke,z.v.spare,p.n,w.X.width w.j,p.solo.nn,p.lt,w.le⟩

def plan := p.shoot.plan w.request

@[reassoc]
lemma restore : p.inLow ≫ bandRes C p.Y w.X z = w.inflow := by
  simp [inLow,p.up.eq z]

lemma yes : p.inLow ≫ bandRes C p.Y w.A z = bandRes C H w.A z := by
  rw [← p.up.tight.comp z (w.a.ret.tight w.solo.valid w.va _),p.restore_assoc,w.yes]

/-- B test at the low width. -/
def brake : Ribbon := { p.Y with star := w.B.star }

lemma brake_shrink : p.Y.Shrink p.brake :=
  ⟨by rw [p.lift.star]; exact w.b.face, by rw [p.lift.star]; exact w.b.root,
    rfl,rfl,rfl,fun i h => by
      rw [p.lift.star]
      exact w.b.spoke _ (p.lift.leaves ▸ h)⟩

lemma brake_valid : p.brake.Valid C := p.brake_shrink.good p.solo.valid w.vb.arithmetic

lemma no : p.inLow ≫ bandRes C p.Y p.brake z = 0 := by
  have r : Reset p.brake w.B z.v.spare := by
    refine ⟨rfl,p.lift.coeff.trans w.b.coeff,fun i h => ?_,fun i => ?_⟩
    · rw [← w.b.base]
      exact p.lift.fixed _ (p.brake_shrink.leaves.symm ▸ h)
    rw [← w.b.base,← w.b.width]
    exact p.lift.shift i
  have t := r.coincide p.brake_valid w.vb
  have := t.iso z
  rw [← cancel_mono (bandRes C p.brake w.B z),Category.assoc,
    (p.brake_shrink.ret.tight p.solo.valid p.brake_valid _).comm z t.tight p.up.tight
      (w.b.ret.tight w.solo.valid w.vb _),
    p.restore_assoc,w.no, Limits.zero_comp]

end Pulse
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
