module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Festival.Hyp.TicketOffice

/-! Program right and wharf completion. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN
open Studio CMP Local ENV BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {F : Festival A p I}

open scoped NNReal
namespace Festival.Hyp
variable (h : F.Hyp)
  {b : Board} {D : ℝ≥0} (g : (F.bench b D).Cool (F.pass b))

local notation "Q" => F.bench b D

open Wald Function
open scoped Tower
variable (j : Office F)
local notation "N" => h.net j b D
local notation "P" => Bench.Net.wire (h.net j b D)
open Bench

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma bp {q : Bench A p I} {X x L} (s : q.Site X x L) :
    Base X x L := ⟨s.root,s.cut⟩

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma cut_self {X Y : Warp A.E.R (Paint K)} {L r} (a : X.CoOp Y L r) :
    a.cut Set.Subset.rfl = a := by
  ext m : 1
  change (a.op m).cut Set.Subset.rfl = _
  rw [Fabric.Op.cut,Fabric.Op.restrict_refl]

lemma complete (n : b.Fine) (s : 16*b.τ < F.h) :
    (P).Complete g F.h where
  narrow := s
  through := h.signal.through
  runs {X x L r k} u _ d :=
    ((N).stack X x r L k).runs p
      (fun m => (h.stronger b D j (bp u) _ d m).1)
      (fun m => (h.stronger b D j (bp u) _ d m).2.1)
  rich u hu d f := (N).rich (u.handle g.toRig hu)
    ((h.stronger b D j (bp u) _ d 1).2.2 (f _ 1 (by decide)))
  up u _ _ _ := h.same j (bp u) _
  crop u t le _ _ c := h.clip j (bp u) (bp t) le
    (t.room.short g.ready g.card s) c _
  restore x {d} _ v z := by
    rw [(Q).restore_jump]
    exact h.lift j (bp (Site.vertex («Q» := Q) x)) n.a_lt_C.le d v z
  enter e {d} _ := h.lift j (bp (Site.long («Q» := Q) e)) n.c_lt_B.le d

  veer t u k z := by
    have sx := Site.long («Q» := Q) t.j
    have sy := Site.tree («Q» := Q) t
    have w := h.drift j (bp sx) (bp sy)
      (t.le_j g.ready g.card) (sy.room.short g.ready g.card s)
      (E := side K (b.pane t.i t.p)) (congrArg (side K) (t.win_i b))
      (Set.singleton_subset_iff.mpr ((Q).near_member t))
      (h.pane_price n g.access.cold t.i t.p)
      k u (g.toRig.turn_tri t u.u)
      ((Q).veer t _ _) (k.shear p _ _) rfl rfl z
    exact w
  leaf e {d d'} _ _ i u z := by
    have sx := Site.vertex («Q» := Q) e.y
    have sy := Site.long («Q» := Q) e
    have w := h.drift j (bp sx) (bp sy)
      (e.fan_y _)
      (sy.room.short g.ready g.card s)
      (E := b.ribbon K e) rfl Set.Subset.rfl (h.priced n i e)
      (Node.crop_subset (Set.empty_subset _)) u
      (g.toRig.turn e .c u.u) ((Q).travel e d d')
      ((((Q).rightX e d).tail u.u e.y).L p)
      rfl (by erw [cut_self (A := A)]; rfl) z
    exact w


def reflect (h : F.Hyp) :=
  h.signal.o.Reflected h.scene F.v h.ink F.J ⟨arch,h.infinity⟩

lemma sunny : (N).Sunny g.night := by
  have hu : g.night.u.v = arch := Mode.night_place p g.infinity
  have eq : (Q).day g.night.u.v = 0 := by
    rw [hu,Route.day,Finsupp.sub_apply,Finsupp.single_eq_same,(Q).cold_eq g.infinity,sub_self]
  have ne : g.night.u.v ≠ (rat p).toPlace := by
    rw [hu]
    intro e; cases e
  intro x m
  have sx := bp (Site.vertex («Q» := Q) x)
  unfold Net.shineDay
  rw [h.into_f b D j sx]
  refine ⟨j.flows.injective sx b.C b.C (Q).day rfl m,?_⟩
  exact ((j.flows.range sx b.C b.C (Q).day (u := g.night.u) rfl ne m).trans
    (congrArg _ eq)).ge

lemma right (s : 16*b.τ < F.h) :
    (N).program.Right g.night h.reflect :=
  (N).right g h.width h.checked.detects s
    ((Q).ModeIndex.apply_symm_apply _) (h.sunny g j)

end Festival.Hyp

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
