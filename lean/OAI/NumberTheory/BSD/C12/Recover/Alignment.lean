module

public import OAI.NumberTheory.BSD.C12.Recover.Series
import OAI.NumberTheory.BSD.C12.Action.Descent
import OAI.NumberTheory.BSD.C06.Split.MulRel
import OAI.NumberTheory.BSD.C12.Amp.Lex

/-!
# Alignment and generic action

The frame observable acts on the pair space. On the first
space with a spectator this recovers not only the roster but
also the frame change: the latter is a product of the change on
the spectator with the inverse observable rotation. By descent
we don't need the spectator for action on the generic family.
-/

public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C12.Recover.Core
open LexMod

variable {C : Stage} [C.Full] [C.Tensor] {a : ℕ} (c : Core C a)

lemma exact_F : c.F.Exact :=
  Iso.exact c.l (c.exact_n.push c.view)

lemma pos_F : 0 < c.F.base.vol := by rw [c.l₀.vol]; exact c.pos

lemma rank_F : c.F.HomRank := c.exact_F.homRank c.lines

lemma rank_H : c.H.HomRank := c.exact_H.homRank c.lines₂

private lemma yrel : c.l₀.relLabel c.fr.Y c.Y := rfl
private lemma urel : c.l₀.relLabel c.u c.U := rfl
private lemma orel : (c.l₀.tens c.l₀).relLabel c.fr.obs c.obs := rfl

variable [C.TensorVol]

private lemma fst : c.obs.Has (c.Y.left c.F.base) Prod.fst :=
  c.orel.has (c.yrel.left _) ⟨measurable_fst.aemeasurable, c.fr.fst⟩

private lemma snd : c.obs.Has (c.Y.right c.F.base) (fun p => p.2.1) :=
  c.orel.has (c.yrel.right _) ⟨by fun_prop, c.fr.snd⟩

private lemma rotation : c.obs.Has c.U.coboundary (fun p => p.2.2) :=
  c.orel.has
    (((c.urel.left _).pair (c.urel.right _) (Label.comm_left_right _ _)).map
      (measurable_fst.inv.mul measurable_snd))
    ⟨by fun_prop, c.split.symm⟩

private lemma mulRel :
    (c.U.left c.F.base).MulRel c.U.coboundary (c.U.right c.F.base) :=
  (Label.comm_left_right _ _).solveRight_iff.mp rfl

private lemma comm_left :
    (c.Y.left c.F.base).Comm (c.U.left c.F.base) := by
  apply Label.Comm.symm
  exact c.mulRel.all_left (Label.closed_comm _) (c.rotation.comm c.fst)
    (c.Y.comm_left_right c.U).symm

lemma comm : c.Y.Comm c.U :=
  haveI := c.F.base.scales_tensRight.faithful c.pos_F.ne'
  ((Label.rel_left ..).comm_iff (Label.rel_left ..)).mp c.comm_left

lemma left_all {P : Cell (c.F.base ⊗ₒ c.F.base).Cut → Prop}
    (hc : Cell.Closed P)
    (ho : c.obs.All P)
    (hu : (c.U.right c.F.base).All P) :
    (c.snap.left c.F.base).All P := by
  have e : c.snap.left c.F.base = (c.Y.left c.F.base).pair (c.U.left c.F.base) :=
    (Label.rel_left ..).unique ((Label.rel_left ..).pair (Label.rel_left ..) c.comm)
  rw [e]
  exact c.comm_left.all_pair hc (c.fst.covers.all ho)
    (c.mulRel.all_left hc (c.rotation.covers.all ho) hu)

private lemma photo_eq : c.snap₂.map photo = c.obs₂ := by
  let X := c.F.base
  let sum := (c.snap.left X).pair (c.snap.right X)
  have l : sum.Has (c.snap.left X) Prod.fst :=
    (Label.comm_left_right _ _).has_fst
  have r : sum.Has (c.snap.right X) Prod.snd :=
    (Label.comm_left_right _ _).has_snd
  have y₁ := l.trans ((Label.rel_left ..).has (Label.rel_left ..) c.comm.has_fst)
  have y₂ := r.trans ((Label.rel_right ..).has (Label.rel_right ..) c.comm.has_fst)
  have u₁ := l.trans ((Label.rel_left ..).has (Label.rel_left ..) c.comm.has_snd)
  have u₂ := r.trans ((Label.rel_right ..).has (Label.rel_right ..) c.comm.has_snd)
  have hphoto : sum.map photo = c.obs :=
    (y₁.pair (y₂.pair ((u₁.pair u₂).map
      (measurable_fst.inv.mul measurable_snd)))).map_eq.trans
      ((c.fst.pair (c.snd.pair c.rotation)).unique c.obs.has_self)
  have hr : c.snap₂.iso c.xp.base = sum := c.xp.labelPair_iso ..
  have he := ((c.snap₂.rel_iso c.xp.base).map continuous_photo.measurable)
  rw [hr, hphoto] at he
  exact (Label.iso_eq_iff ..).mp (he.unique (Label.rel_iso ..)).symm

/-- The combined labels act on the generic. -/
lemma act (h : c.H.Act c.obs₂) : c.F.Act c.snap := by
  have := C.tensorFlat_of_vol
  apply (act_tensRight_iff c.lines c.exact_F c.pos_F _).mp
  have ho := c.xp.act_first h c.rank_H
  rw [obs₂, Label.iso_symm_iso] at ho
  exact c.left_all
    (HomRank.closed_cellAct ((c.exact_F.tensRight _).homRank c.lines))
    ho (Act.spectatorRight _ _)

/-- The observable on H acting suffices to align the Core. -/
lemma aligned (h : c.H.Act c.obs₂) : c.Aligned where
  roster := c.comm.fst
  photo := c.photo_eq
  frame := frameLaw_of_fst
    (c.comm.has_fst.mass.map_eq.trans c.yrel.mass) c.fr.compact
    (fun _ hy => c.fr.indep hy) (by
      rw [MeasureTheory.Measure.measure_univ_ne_zero.symm,
          Label.mass_univ, HeckeWeil.AR.total, Obj.len_top]
      exact (ENNReal.ofReal_pos.mpr c.pos_F).ne')
  mass := by
    rw [snap₂, ← Label.mass_iso _ c.xp.base, XP₂.labelPair_iso, Label.mass_pair_left_right]
  shared V s := by
    have := c.view.faithful_of_vol
    have hs : c.l₀.relLabel (c.fr.Y.pair c.u) c.snap :=
      c.yrel.pair c.urel ((c.yrel.comm_iff c.urel).mp c.comm)
    have ha := (c.l.act_iff c.lines c.exact_n hs).mp (c.act h)
    exact ⟨_, ((ha.label_link_rel (c.exact_n.homRank c.lines)
      c.rank_F c.l hs V).ev s).eq⟩

end OAI.NumberTheory.BSD.C12.Recover.Core
