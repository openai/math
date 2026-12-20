module

public import OAI.NumberTheory.BSD.C12.Action.Defs
public import OAI.NumberTheory.BSD.C06.Lex.Tensor
public import OAI.NumberTheory.BSD.C06.Lex.Push
public import OAI.NumberTheory.BSD.C06.Split.Defs
public import OAI.NumberTheory.BSD.Cat.ScaleDefs
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import OAI.NumberTheory.BSD.C06.Split.LabelAction
import OAI.NumberTheory.BSD.Prob.Label.Joint

/-!
# Transport of acting cells and labels

An acting cell or label on the base pushes along a Link, and the
transported cell/label identifications commute with this push. Likewise
for precomposition by exact bundle functors. Also tensor-with-coefficient
and the action of spectator labels from that coefficient.

Use `CellAct.link`, `cell_link`; `Act.link`, `label_link`. Versions using
rel hypotheses (`link_rel`, `cell_link_rel` etc), isomorphisms (`iso`,
`cell_iso`), precomposition (`pre`, `cell_pre`), `tensLeft`, `tensRight`.
For spectator label from the coefficient, not on the original family:
`Act.spectatorLeft`, `HomRank.label_spectatorLeft`, etc.

Also detection lemmas (on positive-rank VBs), retracts, and
joint labels (`Act.pair`, `Act.label_pair`, `Act.joint`, `Act.label_joint`).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.LexMod
open AG

variable {S T : LexChart} {C D : Stage}
variable {F F' : LexMod S C} {G : LexMod S D}

/-- Base map of a Link, as an object Link (for the iso `l.base`). -/
abbrev Link.eventBaseLink {P : AddFun C D} [P.LExact] (l : Link P F G) :
    P.Link F.base G.base :=
  l.link _

lemma HomRank.iso (hr : F.HomRank) (e : F.Iso F') : F'.HomRank := by
  intro _ t U
  rw [← (e.app U).rk_pre, ← e.base.rk_pre t.base]
  exact hr (t.comp e.hom) U

variable [C.Full] [D.Full]

/-- Iso on cells across a VB iso. -/
lemma CellAct.mapIso {p : Cell F.base.Cut} (hp : F.CellAct p) (hr : F.HomRank)
    (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) :
    (F.cell p U).iso (F.mapIso U V e) = F.cell p V :=
  (Cell.iso_eq_iff_intertwines ..).mpr (hp.intertwines hr U V _)

namespace CellAct

variable {p : Cell F.base.Cut} {q : Cell G.base.Cut}

section
variable {P : AddFun C D} [P.LExact]

lemma link_rel (hp : F.CellAct p)
    (l : Link P F G) (h : l.eventBaseLink.relCell p q) : G.CellAct q := by
  obtain ⟨t, ht⟩ := hp
  exact ⟨l.map l t, (l.rel_map l t _).congr_eq h.proj ht⟩

lemma link (hp : F.CellAct p)
    (l : Link P F G) : G.CellAct (l.eventBaseLink.cell p) :=
  hp.link_rel l (l.eventBaseLink.rel_cell p)

lemma rel_extend (hp : F.CellAct p)
    (hs : G.HomRank) (l : Link P F G) (h : l.eventBaseLink.relCell p q) :
    l.relHom l (F.extend F p.proj) (G.extend G q.proj) := by
  rw [Link.relHom_iff]
  apply hs.base_injective
  rw [(hp.link_rel l h).extends_proj.extend_base]
  exact (l.rel_map l _ _).congr_eq h.proj hp.extends_proj.extend_base

lemma cell_link_rel (hp : F.CellAct p) (hr : F.HomRank) (hs : G.HomRank)
    (l : Link P F G) (h : l.eventBaseLink.relCell p q) (U : S.Obj) :
    (l.link U).relCell (F.cell p U) (G.cell q U) := by
  apply AddFun.Link.relCell.of_proj
  rw [hp.proj hr, (hp.link_rel l h).proj hs]
  exact hp.rel_extend hs l h U

lemma cell_link (hp : F.CellAct p) (hr : F.HomRank) (hs : G.HomRank)
    (l : Link P F G) (U : S.Obj) :
    G.cell (l.eventBaseLink.cell p) U = (l.link U).cell (F.cell p U) :=
  (hp.cell_link_rel hr hs l (l.eventBaseLink.rel_cell p) U).eq.symm

end

lemma iso (hp : F.CellAct p) (e : F.Iso F') : F'.CellAct (p.iso e.base) :=
  hp.link_rel (P := AddFun.id C) e (p.rel_iso e.base)

lemma cell_iso (hp : F.CellAct p) (hr : F.HomRank) (e : F.Iso F') (U : S.Obj) :
    F'.cell (p.iso e.base) U = (F.cell p U).iso (e.app U) :=
  (hp.cell_link_rel (P := AddFun.id C) hr (hr.iso e) e (p.rel_iso e.base) U).unique
    ((F.cell p U).rel_iso (e.app U))

section
variable (P : AddFun C D) [P.LExact]

lemma push (hp : F.CellAct p) : (F.push P).CellAct (P.cell p) :=
  hp.link_rel (F.rootLink P) (p.rel_functor P)

lemma cell_push (hp : F.CellAct p) (hr : F.HomRank) (hs : (F.push P).HomRank)
    (U : S.Obj) :
    (F.push P).cell (P.cell p) U = P.cell (F.cell p U) :=
  (hp.cell_link_rel hr hs (F.rootLink P) (p.rel_functor P) U).root_eq.symm

end

section

variable (k : LexChart.Pre T S)

lemma pre (hp : F.CellAct p) (hr : F.HomRank) :
    (F.pre k).CellAct (F.cell p (k.obj (.ofVB (Line.vb 0)))) :=
  .of_family (fun U => F.cell p (k.obj U))
    (fun U V f => hp.intertwines hr _ _ (k.map U V f)) rfl

lemma rel_extend_pre (hp : F.CellAct p) (hr : F.HomRank) (hs : (F.pre k).HomRank) :
    (F.pre k).extend _ (F.cell p (k.obj (.ofVB (Line.vb 0)))).proj =
      (F.extend F p.proj).pre k := by
  apply hs.base_injective
  rw [(hp.pre k hr).extends_proj.extend_base, hp.proj hr]
  rfl

lemma cell_pre (hp : F.CellAct p) (hr : F.HomRank) (hs : (F.pre k).HomRank) (U : T.Obj) :
    (F.pre k).cell (F.cell p (k.obj (.ofVB (Line.vb 0)))) U = F.cell p (k.obj U) := by
  apply Cell.proj_injective
  rw [(hp.pre k hr).proj hs, hp.rel_extend_pre k hr hs, hp.proj hr]
  rfl

end

section
variable [C.Tensor]
variable (X : C.Obj) [hf : X.tensLeft.Exact]

lemma tensLeft (hp : F.CellAct p) : (F.tensLeft X).CellAct (p.right X) :=
  hp.push X.tensLeft

lemma cell_tensLeft (hp : F.CellAct p) (hr : F.HomRank)
    (hs : (F.tensLeft X).HomRank) (U : S.Obj) :
    (F.tensLeft X).cell (p.right X) U = (F.cell p U).right X :=
  hp.cell_push X.tensLeft hr hs U

lemma tensRight (hp : F.CellAct p) : (F.tensRight X).CellAct (p.left X) :=
  haveI := Obj.Flat.rightExact hf
  hp.push X.tensRight

lemma cell_tensRight (hp : F.CellAct p) (hr : F.HomRank)
    (hs : (F.tensRight X).HomRank) (U : S.Obj) :
    (F.tensRight X).cell (p.left X) U = (F.cell p U).left X :=
  haveI := Obj.Flat.rightExact hf
  hp.cell_push X.tensRight hr hs U

end

end CellAct

/-! Spectator on constant left/right. -/

section
variable [C.Tensor] {X : C.Obj} [X.tensLeft.Exact]

variable (F) in
lemma CellAct.spectatorLeft (p : Cell X.Cut) :
    (F.tensLeft X).CellAct (p.left F.base) :=
  ⟨F.mapTensLeft p.proj, (p.proj_left _).symm⟩

lemma HomRank.extend_spectatorLeft (hr : (F.tensLeft X).HomRank) (p : Cell X.Cut) :
    (F.tensLeft X).extend _ (p.left F.base).proj = F.mapTensLeft p.proj := by
  apply hr.base_injective
  rw [(CellAct.spectatorLeft F p).extends_proj.extend_base]
  exact p.proj_left _

lemma HomRank.cell_spectatorLeft (hr : (F.tensLeft X).HomRank)
    (p : Cell X.Cut) (U : S.Obj) :
    (F.tensLeft X).cell (p.left F.base) U = p.left (F.obj U) := by
  apply Cell.proj_injective
  rw [(CellAct.spectatorLeft F p).proj hr, hr.extend_spectatorLeft]
  exact (p.proj_left _).symm

variable (F) in
lemma CellAct.spectatorRight (p : Cell X.Cut) :
    (F.tensRight X).CellAct (p.right F.base) :=
  ⟨F.mapTensRight p.proj, (p.proj_right _).symm⟩

lemma HomRank.extend_spectatorRight (hr : (F.tensRight X).HomRank) (p : Cell X.Cut) :
    (F.tensRight X).extend _ (p.right F.base).proj = F.mapTensRight p.proj := by
  apply hr.base_injective
  rw [(CellAct.spectatorRight F p).extends_proj.extend_base]
  exact p.proj_right _

lemma HomRank.cell_spectatorRight (hr : (F.tensRight X).HomRank)
    (p : Cell X.Cut) (U : S.Obj) :
    (F.tensRight X).cell (p.right F.base) U = p.right (F.obj U) := by
  apply Cell.proj_injective
  rw [(CellAct.spectatorRight F p).proj hr, hr.extend_spectatorRight]
  exact (p.proj_right _).symm

end

/-! ## Retracts -/

section
variable (i : F.Hom F') (r : F'.Hom F)

lemma CellAct.of_retract_in {p : Cell F.base.Cut} {q : Cell F'.base.Cut}
    (e : r.base.comp i.base = F.base.id)
    (hq : F'.CellAct q) (h : p.Intertwines i.base q) :
    F.CellAct p := by
  rw [CellAct]
  have hp : r.base.comp (q.proj.comp i.base) = p.proj := by
    rw [← h.square, ← Obj.Hom.assoc, e, Obj.Hom.id_comp]
  rw [← hp]
  exact r.base_extends.comp (hq.extends_proj.comp i.base_extends)

lemma CellAct.of_retract_out {p : Cell F.base.Cut} {q : Cell F'.base.Cut}
    (e : r.base.comp i.base = F.base.id)
    (hq : F'.CellAct q) (h : q.Intertwines r.base p) :
    F.CellAct p := by
  rw [CellAct]
  have hp : (r.base.comp q.proj).comp i.base = p.proj := by
    rw [h.square, Obj.Hom.assoc, e, Obj.Hom.comp_id]
  rw [← hp]
  exact (r.base_extends.comp hq.extends_proj).comp i.base_extends

variable {α : Type*} [MeasurableSpace α]
variable {x : Label F.base.Cut α} {z : Label F'.base.Cut α}

lemma Act.of_retract_in (e : r.base.comp i.base = F.base.id)
    (hz : F'.Act z) (h : x.Intertwines i.base z) :
    F.Act x :=
  fun s => (hz s).of_retract_in i r e (h.cell s)

lemma Act.of_retract_out (e : r.base.comp i.base = F.base.id)
    (hz : F'.Act z) (h : z.Intertwines r.base x) :
    F.Act x :=
  fun s => (hz s).of_retract_out i r e (h.cell s)

end

/-! ## Detection at nonzero-rank bundles -/

section
open HeckeWeil.AR

variable {p q : Cell F.base.Cut}

lemma CellAct.cell_gap (hp : F.CellAct p) (hq : F.CellAct q) (hr : F.HomRank) (U : S.Obj) :
    gap (F.cell p U).yes (F.cell q U).yes = U.vb.rank * gap p.yes q.yes := by
  have g {X : C.Obj} (a b : Cell X.Cut) :
      gap a.yes b.yes = (bᶜ.proj.comp a.proj).rk := by
    rw [Obj.Hom.rk_comp_gap, Cell.range_proj, Cell.ker_proj]
    rfl
  rw [g, g p q, ← hq.cell_compl hr, hq.compl.proj hr, hp.proj hr, ← Hom.comp_app]
  rw [hr _ U]
  congr 1
  exact congrArg Obj.Hom.rk
    (congrArg₂ Obj.Hom.comp hq.compl.extends_proj.extend_base hp.extends_proj.extend_base)

lemma CellAct.cell_dist_yes (hp : F.CellAct p) (hq : F.CellAct q)
    (hr : F.HomRank) (U : S.Obj) :
    dist (F.cell p U).yes (F.cell q U).yes = U.vb.rank * dist p.yes q.yes := by
  rw [dist_eq_d1, d1_eq, hp.cell_gap hq hr, hq.cell_gap hp hr, ← mul_add,
      ← d1_eq, ← dist_eq_d1]

lemma CellAct.cell_dist (hp : F.CellAct p) (hq : F.CellAct q)
    (hr : F.HomRank) (U : S.Obj) :
    dist (F.cell p U) (F.cell q U) = U.vb.rank * dist p q := by
  have h := hp.compl.cell_dist_yes hq.compl hr U
  rw [hp.cell_compl hr, hq.cell_compl hr] at h
  rw [Cell.dist_eq_max, Cell.dist_eq_max, mul_max_of_nonneg _ _ (by positivity),
      hp.cell_dist_yes hq hr]
  exact congrArg (max _) h

variable {U : S.Obj}

lemma HomRank.eq_app_iff (hr : F.HomRank) (hu : U.vb.rank ≠ 0)
    {s t : F.Hom F'} : s.app U = t.app U ↔ s.base = t.base := by
  rw [← dist_eq_zero, hr.dist_app, mul_eq_zero, Nat.cast_eq_zero, or_iff_right hu, dist_eq_zero]

lemma CellAct.cell_yes_le_iff (hp : F.CellAct p) (hq : F.CellAct q)
    (hr : F.HomRank) (hu : U.vb.rank ≠ 0) :
    (F.cell p U).yes ≤ (F.cell q U).yes ↔ p.yes ≤ q.yes := by
  rw [← gap_eq_zero, hp.cell_gap hq hr, mul_eq_zero, Nat.cast_eq_zero, or_iff_right hu,
      gap_eq_zero]

lemma CellAct.cell_yes_eq_iff (hp : F.CellAct p) (hq : F.CellAct q)
    (hr : F.HomRank) (hu : U.vb.rank ≠ 0) :
    (F.cell p U).yes = (F.cell q U).yes ↔ p.yes = q.yes := by
  rw [le_antisymm_iff, hp.cell_yes_le_iff hq hr hu, hq.cell_yes_le_iff hp hr hu,
      ← le_antisymm_iff]

lemma CellAct.cell_eq_iff (hp : F.CellAct p) (hq : F.CellAct q)
    (hr : F.HomRank) (hu : U.vb.rank ≠ 0) :
    F.cell p U = F.cell q U ↔ p = q := by
  rw [← dist_eq_zero, hp.cell_dist hq hr, mul_eq_zero, Nat.cast_eq_zero, or_iff_right hu,
      dist_eq_zero]

lemma CellAct.intertwines_app_iff {r : Cell F'.base.Cut}
    (hp : F.CellAct p) (hq : F'.CellAct r)
    (hr : F.HomRank) (hs : F'.HomRank) (hu : U.vb.rank ≠ 0)
    (t : F.Hom F') :
    (F.cell p U).Intertwines (t.app U) (F'.cell r U) ↔ p.Intertwines t.base r := by
  rw [Cell.intertwines_iff, Cell.intertwines_iff, hp.proj hr, hq.proj hs,
      ← Hom.comp_app, ← Hom.comp_app, hr.eq_app_iff hu]
  exact iff_of_eq (congrArg₂ Eq (congrArg t.base.comp hp.extends_proj.extend_base)
    (congrArg (·.comp t.base) hq.extends_proj.extend_base))

lemma CellAct.cell_comm_iff (hp : F.CellAct p) (hq : F.CellAct q)
    (hr : F.HomRank) (hu : U.vb.rank ≠ 0) :
    (F.cell p U).Comm (F.cell q U) ↔ p.Comm q := by
  have hc {X : C.Obj} (a b : Cell X.Cut) : a.Comm b ↔ b.Intertwines a.proj b := by
    rw [Cell.comm_iff_commute, Cell.intertwines_iff]
    rfl
  rw [hc, hp.proj hr, hq.intertwines_app_iff hq hr hr hu,
      hp.extends_proj.extend_base, ← hc]

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Nonempty α] [Nonempty β]
variable {x : Label F.base.Cut α} {y : Label F.base.Cut β}

lemma Act.label_ev_le_iff (hx : F.Act x) (hy : F.Act y) (hr : F.HomRank)
    (hu : U.vb.rank ≠ 0) (s : Set α) (t : Set β) :
    (F.label x U).ev s ≤ (F.label y U).ev t ↔ x.ev s ≤ y.ev t := by
  rw [← Label.yes_cell, ← Label.yes_cell, hx.label_cell hr, hy.label_cell hr]
  exact (hx s).cell_yes_le_iff (hy t) hr hu

lemma Act.label_ev_eq_iff (hx : F.Act x) (hy : F.Act y) (hr : F.HomRank)
    (hu : U.vb.rank ≠ 0) (s : Set α) (t : Set β) :
    (F.label x U).ev s = (F.label y U).ev t ↔ x.ev s = y.ev t := by
  rw [← Label.yes_cell, ← Label.yes_cell, hx.label_cell hr, hy.label_cell hr]
  exact (hx s).cell_yes_eq_iff (hy t) hr hu

lemma Act.label_eq_iff {z : Label F.base.Cut α} (hx : F.Act x) (hz : F.Act z) (hr : F.HomRank)
    (hu : U.vb.rank ≠ 0) :
    F.label x U = F.label z U ↔ x = z := by
  refine ⟨fun h => Label.ext_cell fun s _ => ?_, by rintro rfl; rfl⟩
  apply ((hx s).cell_eq_iff (hz s) hr hu).mp
  rw [← hx.label_cell hr, ← hz.label_cell hr, h]

lemma Act.intertwines_app_iff {z : Label F'.base.Cut α}
    (hx : F.Act x) (hz : F'.Act z)
    (hr : F.HomRank) (hs : F'.HomRank) (hu : U.vb.rank ≠ 0)
    (t : F.Hom F') :
    (F.label x U).Intertwines (t.app U) (F'.label z U) ↔ x.Intertwines t.base z := by
  refine ⟨fun h => Label.intertwines_iff_rel.mpr (fun s _ => ?_),
    fun h => hx.intertwines_app hz hr hs t h U⟩
  apply ((hx s).intertwines_app_iff (hz s) hr hs hu t).mp
  rw [← hx.label_cell hr, ← hz.label_cell hs]
  exact h.cell s

lemma Act.label_comm_iff (hx : F.Act x) (hy : F.Act y)
    (hr : F.HomRank) (hu : U.vb.rank ≠ 0) :
    (F.label x U).Comm (F.label y U) ↔ x.Comm y := by
  refine ⟨fun h s t => ?_, fun h => hx.label_comm hy hr h U⟩
  apply ((hx s).cell_comm_iff (hy t) hr hu).mp
  rw [← hx.label_cell hr, ← hy.label_cell hr]
  exact h s t

end

/-! ## Transport of labels -/

variable {α : Type*} [MeasurableSpace α]
variable {x : Label F.base.Cut α} {y : Label G.base.Cut α}

/-- Iso on labels across a VB iso. -/
lemma Act.mapIso [Nonempty α] (hx : F.Act x) (hr : F.HomRank)
    (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) :
    (F.label x U).iso (F.mapIso U V e) = F.label x V :=
  (Label.iso_eq_iff_intertwines ..).mpr (hx.intertwines hr U V _)

namespace Act

section
variable {P : AddFun C D} [P.LExact] [P.RExact] [P.Scaling]

lemma link_rel (hx : F.Act x)
    (l : Link P F G) (h : l.eventBaseLink.relLabel x y) : G.Act y :=
  fun s => (hx s).link_rel l (h.cell s)

lemma link (hx : F.Act x)
    (l : Link P F G) : G.Act (l.eventBaseLink.label x) :=
  hx.link_rel l (l.eventBaseLink.rel_label x)

variable [Nonempty α]

lemma label_link_rel (hx : F.Act x) (hr : F.HomRank) (hs : G.HomRank)
    (l : Link P F G) (h : l.eventBaseLink.relLabel x y) (U : S.Obj) :
    (l.link U).relLabel (F.label x U) (G.label y U) := by
  apply Label.ext_cell
  intro s _
  apply ((l.link U).rel_label _ |>.cell s).unique
  rw [hx.label_cell hr, (hx.link_rel l h).label_cell hs]
  exact (hx s).cell_link_rel hr hs l (h.cell s) U

lemma label_link (hx : F.Act x) (hr : F.HomRank) (hs : G.HomRank)
    (l : Link P F G) (U : S.Obj) :
    G.label (l.eventBaseLink.label x) U = (l.link U).label (F.label x U) :=
  (hx.label_link_rel hr hs l (l.eventBaseLink.rel_label x) U).eq.symm

end

lemma iso (hx : F.Act x) (e : F.Iso F') : F'.Act (x.iso e.base) :=
  hx.link_rel (P := AddFun.id C) e (x.rel_iso e.base)

lemma label_iso [Nonempty α] (hx : F.Act x) (hr : F.HomRank) (e : F.Iso F') (U : S.Obj) :
    F'.label (x.iso e.base) U = (F.label x U).iso (e.app U) :=
  (hx.label_link_rel (P := AddFun.id C) hr (hr.iso e) e (x.rel_iso e.base) U).unique
    ((F.label x U).rel_iso (e.app U))

section
variable (P : AddFun C D) [P.LExact] [P.RExact] [P.Scaling]

lemma push (hx : F.Act x) : (F.push P).Act (P.label x) :=
  hx.link_rel (F.rootLink P) (x.rel_functor P)

lemma label_push [Nonempty α] (hx : F.Act x) (hr : F.HomRank) (hs : (F.push P).HomRank)
    (U : S.Obj) :
    (F.push P).label (P.label x) U = P.label (F.label x U) :=
  (hx.label_link_rel hr hs (F.rootLink P) (x.rel_functor P) U).root_eq.symm

end

section

variable [Nonempty α] (k : LexChart.Pre T S)

lemma pre (hx : F.Act x) (hr : F.HomRank) :
    (F.pre k).Act (F.label x (k.obj (.ofVB (Line.vb 0)))) :=
  .of_family (fun U => F.label x (k.obj U))
    (fun U V f => hx.intertwines hr _ _ (k.map U V f)) rfl

lemma label_pre (hx : F.Act x) (hr : F.HomRank) (hs : (F.pre k).HomRank) (U : T.Obj) :
    (F.pre k).label (F.label x (k.obj (.ofVB (Line.vb 0)))) U = F.label x (k.obj U) := by
  exact label_eq_of_family (F := F.pre k)
    (x := F.label x (k.obj (.ofVB (Line.vb 0)))) (fun U => F.label x (k.obj U))
    (fun U V f => hx.intertwines hr _ _ (k.map U V f)) rfl hs U

end

section
variable [C.Tensor] [C.TensorVol]
variable (X : C.Obj) [hf : X.tensLeft.Exact]

lemma tensLeft (hx : F.Act x) : (F.tensLeft X).Act (x.right X) :=
  hx.push X.tensLeft

lemma label_tensLeft [Nonempty α] (hx : F.Act x) (hr : F.HomRank)
    (hs : (F.tensLeft X).HomRank) (U : S.Obj) :
    (F.tensLeft X).label (x.right X) U = (F.label x U).right X :=
  hx.label_push X.tensLeft hr hs U

lemma tensRight (hx : F.Act x) : (F.tensRight X).Act (x.left X) :=
  haveI := Obj.Flat.rightExact hf
  hx.push X.tensRight

lemma label_tensRight [Nonempty α] (hx : F.Act x) (hr : F.HomRank)
    (hs : (F.tensRight X).HomRank) (U : S.Obj) :
    (F.tensRight X).label (x.left X) U = (F.label x U).left X :=
  haveI := Obj.Flat.rightExact hf
  hx.label_push X.tensRight hr hs U

end

end Act

/-! Spectator on constant left/right. -/

section
variable [C.Tensor] [C.TensorVol] {X : C.Obj} [X.tensLeft.Exact]

variable (F) in
lemma Act.spectatorLeft (z : Label X.Cut α) :
    (F.tensLeft X).Act (z.left F.base) := by
  intro s
  rw [Label.cell_left]
  exact CellAct.spectatorLeft F _

lemma HomRank.label_spectatorLeft [Nonempty α] (hr : (F.tensLeft X).HomRank)
    (z : Label X.Cut α) (U : S.Obj) :
    (F.tensLeft X).label (z.left F.base) U = z.left (F.obj U) := by
  refine Label.ext_cell fun s _ => ?_
  rw [(Act.spectatorLeft F z).label_cell hr, Label.cell_left, Label.cell_left,
      hr.cell_spectatorLeft]

variable (F) in
lemma Act.spectatorRight (z : Label X.Cut α) :
    (F.tensRight X).Act (z.right F.base) := by
  intro s
  rw [Label.cell_right]
  exact CellAct.spectatorRight F _

lemma HomRank.label_spectatorRight [Nonempty α] (hr : (F.tensRight X).HomRank)
    (z : Label X.Cut α) (U : S.Obj) :
    (F.tensRight X).label (z.right F.base) U = z.right (F.obj U) := by
  refine Label.ext_cell fun s _ => ?_
  rw [(Act.spectatorRight F z).label_cell hr, Label.cell_right, Label.cell_right,
      hr.cell_spectatorRight]

end

/-! ## Joint labels -/

namespace Act

variable {β : Type*} [MeasurableSpace β]
variable [StandardBorelSpace α] [StandardBorelSpace β]
variable {w : Label F.base.Cut β}

lemma pair (hx : F.Act x) (hw : F.Act w) (hr : F.HomRank)
    (hc : x.Comm w) : F.Act (x.pair w) :=
  hc.all_pair hr.closed_cellAct hx hw

lemma label_pair [Nonempty α] [Nonempty β]
    (hx : F.Act x) (hw : F.Act w) (hr : F.HomRank)
    (hc : x.Comm w) (U : S.Obj) :
    F.label (x.pair w) U = (F.label x U).pair (F.label w U) := by
  have hm := hx.pair hw hr hc
  exact Label.eq_pair (by rw [← hm.label_map hr measurable_fst, hc.fst])
    (by rw [← hm.label_map hr measurable_snd, hc.snd])

variable {ι : Type*} {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
variable [∀ i, StandardBorelSpace (A i)]
variable {u : (i : ι) → Label F.base.Cut (A i)}

lemma joint (hu : ∀ i, F.Act (u i)) (hr : F.HomRank)
    (hc : ∀ i j, (u i).Comm (u j)) :
    F.Act (Label.joint u) :=
  Label.Compatible.all_joint hc hr.closed_cellAct hu

lemma label_joint [∀ i, Nonempty (A i)]
    (hu : ∀ i, F.Act (u i)) (hr : F.HomRank)
    (hc : ∀ i j, (u i).Comm (u j)) (U : S.Obj) :
    F.label (Label.joint u) U = Label.joint (fun i => F.label (u i) U) :=
  Label.eq_joint fun i => by
    rw [← (joint hu hr hc).label_map hr (measurable_pi_apply i), Label.Compatible.eval hc]

end Act

end OAI.NumberTheory.BSD.LexMod
