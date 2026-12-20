module

public import OAI.NumberTheory.BSD.C06.Decor.Extends
public import OAI.NumberTheory.BSD.C12.Action.HomRank
public import OAI.NumberTheory.BSD.Prob.Label.Proj

/-!
# Label actions on section modules

* `F.CellAct p`: a projection on the base extends to a natural transformation.
* `F.Act x`: all projections of a label on the base extend.
* `F.cell p U`, `F.label x U`: transport to evaluation at a VB.

The condition respects Boolean operations of commuting cells. Under
`F.HomRank` (obtained for exact functors by amplification under a
line generation hypothesis), the condition is rank-closed. Moreover the
transport is the unique one intertwining the LexMod maps; labels at every
evaluation really are countably additive, with mass the original mass scaled
by VB rank.

Most lemmas are under `CellAct`, `Act`, taking the action hypothesis first,
then `hr : F.HomRank` if needed.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.HeckeWeil.AR
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD.LexMod
open AG

variable {S : LexChart} {C : Stage} [C.Full]
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

section
variable (F : LexMod S C)

def CellAct (p : Cell F.base.Cut) : Prop :=
  F.Extends F p.proj

def Act (x : Label F.base.Cut α) : Prop :=
  x.All F.CellAct

def cell (p : Cell F.base.Cut) (U : S.Obj) : Cell (F.obj U).Cut :=
  Cell.ofProj ((F.extend F p.proj).app U)

/-- Transport label (junk if hypotheses fail). -/
def label [Nonempty α] (x : Label F.base.Cut α) (U : S.Obj) : Label (F.obj U).Cut α :=
  Label.choose (x.Rel fun p q => q = F.cell p U) (fun _ => inferInstance)
end

variable {F G : LexMod S C}
variable {p q : Cell F.base.Cut}
variable {x : Label F.base.Cut α} {y : Label F.base.Cut β}

namespace CellAct

lemma extends_proj (hp : F.CellAct p) : F.Extends F p.proj := hp

@[simp] lemma top (F : LexMod S C) : F.CellAct ⊤ := by
  rw [CellAct, Cell.proj_top]
  exact .id F

@[simp] lemma bot (F : LexMod S C) : F.CellAct ⊥ := by
  rw [CellAct, Cell.proj_bot]
  exact .zero ..

private def oneSub (t : F.Hom F) : F.Hom F where
  app U := 1 - t.app U
  naturality := by
    intros
    ext
    simp [Hom.naturality_apply]

lemma compl (hp : F.CellAct p) : F.CellAct pᶜ := by
  obtain ⟨t, ht⟩ := hp
  rw [CellAct, Cell.proj_compl, ← ht]
  exact ⟨oneSub t, rfl⟩

lemma meet (hp : F.CellAct p) (hq : F.CellAct q) (hc : p.Comm q) :
    F.CellAct (p.meet q) := by
  rw [CellAct, hc.proj_meet]
  exact hp.extends_proj.comp hq

lemma join (hp : F.CellAct p) (hq : F.CellAct q) (hc : p.Comm q) :
    F.CellAct (p.join q) :=
  (hp.compl.meet hq.compl hc.compl_left.compl_right).compl

lemma cell_base (hp : F.CellAct p) : F.cell p (.ofVB (Line.vb 0)) = p := by
  change Cell.ofProj (F.extend F p.proj).base = p
  rw [hp.extends_proj.extend_base, Cell.ofProj_proj]

lemma idem (hp : F.CellAct p) (hr : F.HomRank) : (F.extend F p.proj).Idem := by
  apply hr.base_injective
  change (F.extend F p.proj).base * (F.extend F p.proj).base = (F.extend F p.proj).base
  rw [hp.extends_proj.extend_base, p.proj_sq]

lemma proj (hp : F.CellAct p) (hr : F.HomRank) (U : S.Obj) :
    (F.cell p U).proj = (F.extend F p.proj).app U :=
  Cell.proj_ofProj (hp.idem hr |>.app U)

lemma intertwines (hp : F.CellAct p) (hr : F.HomRank)
    (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (F.cell p U).Intertwines (F.map U V f) (F.cell p V) := by
  rw [Cell.intertwines_iff, hp.proj hr, hp.proj hr, Hom.naturality]

lemma len_cell (hp : F.CellAct p) (hr : F.HomRank) (U : S.Obj) :
    len (F.cell p U).yes = U.vb.rank * len p.yes := by
  rw [← Cell.rk_proj, hp.proj hr, hr _ U, hp.extends_proj.extend_base, p.rk_proj]

lemma proj_eq (hp : F.CellAct p) (hr : F.HomRank)
    (t : F.Hom F) (ht : t.base = p.proj) (U : S.Obj) :
    (F.cell p U).proj = t.app U := by
  rw [hp.proj hr, hr.base_injective (hp.extends_proj.extend_base.trans ht.symm)]

lemma cell_compl (hp : F.CellAct p) (hr : F.HomRank) (U : S.Obj) :
    F.cell pᶜ U = (F.cell p U)ᶜ := by
  apply Cell.proj_injective
  rw [Cell.proj_compl, hp.proj hr]
  refine hp.compl.proj_eq hr (oneSub (F.extend F p.proj)) ?_ U
  change 1 - (F.extend F p.proj).base = _
  rw [hp.extends_proj.extend_base, Cell.proj_compl]

/-- Any natural transformation intertwining at base still intertwines. -/
lemma intertwines_app {r : Cell G.base.Cut}
    (hp : F.CellAct p) (hq : G.CellAct r) (hr : F.HomRank) (hs : G.HomRank)
    (t : F.Hom G) (h : p.Intertwines t.base r) (U : S.Obj) :
    (F.cell p U).Intertwines (t.app U) (G.cell r U) := by
  have he : t.comp (F.extend F p.proj) = (G.extend G r.proj).comp t := by
    apply hr.base_injective
    change t.base.comp (F.extend F p.proj).base = (G.extend G r.proj).base.comp t.base
    rw [hp.extends_proj.extend_base, hq.extends_proj.extend_base, h.square]
  rw [Cell.intertwines_iff, hp.proj hr, hq.proj hs, ← Hom.comp_app, ← Hom.comp_app, he]

lemma cell_comm (hp : F.CellAct p) (hq : F.CellAct q) (hr : F.HomRank)
    (hc : p.Comm q) (U : S.Obj) : (F.cell p U).Comm (F.cell q U) := by
  have hi : q.Intertwines (F.extend F p.proj).base q := by
    rw [hp.extends_proj.extend_base, Cell.intertwines_iff]
    exact hc.commute
  rw [Cell.comm_iff_commute, hp.proj hr]
  exact (hq.intertwines_app hq hr hr (F.extend F p.proj) hi U).square

lemma cell_meet (hp : F.CellAct p) (hq : F.CellAct q) (hr : F.HomRank)
    (hc : p.Comm q) (U : S.Obj) :
    F.cell (p.meet q) U = (F.cell p U).meet (F.cell q U) := by
  apply Cell.proj_injective
  rw [(hp.cell_comm hq hr hc _).proj_meet, hp.proj hr, hq.proj hr]
  refine (hp.meet hq hc).proj_eq hr
    ((F.extend F p.proj).comp (F.extend F q.proj)) ?_ U
  change (F.extend F p.proj).base * (F.extend F q.proj).base = _
  rw [hp.extends_proj.extend_base, hq.extends_proj.extend_base, hc.proj_meet]

lemma cell_mono (hp : F.CellAct p) (hq : F.CellAct q) (hr : F.HomRank)
    (h : p ≤ q) (U : S.Obj) :
    F.cell p U ≤ F.cell q U := by
  have hc := Cell.comm_of_le h
  have he : p.meet q = p :=
    le_antisymm hc.meet_le_left (hc.le_meet.mpr ⟨le_rfl, h⟩)
  have hi := (hp.cell_comm hq hr hc U).meet_le_right
  rwa [← hp.cell_meet hq hr hc, he] at hi

end CellAct

namespace HomRank

lemma closed_cellAct (hr : F.HomRank) : Cell.Closed F.CellAct where
  top := .top F
  compl := CellAct.compl
  meet hc hp hq := hp.meet hq hc
  isClosed := hr.isClosed_range_base.preimage Cell.continuous_proj

lemma cell_top (hr : F.HomRank) (U : S.Obj) : F.cell ⊤ U = ⊤ := by
  apply Cell.proj_injective
  rw [Cell.proj_top]
  exact (CellAct.top F).proj_eq hr F.id (by rw [Cell.proj_top]; rfl) U

lemma cell_bot (hr : F.HomRank) (U : S.Obj) : F.cell ⊥ U = ⊥ := by
  apply Cell.proj_injective
  rw [Cell.proj_bot]
  exact (CellAct.bot F).proj_eq hr 0 (by rw [Cell.proj_bot]; rfl) U

end HomRank

/-! ### Acting labels -/

namespace Act

lemma all (hx : F.Act x) : x.All F.CellAct := hx

lemma of_meas (h : ∀ s, MeasurableSet s → F.CellAct (x.cell s)) : F.Act x :=
  Label.all_of_meas h

lemma of_generateFrom (hr : F.HomRank)
    {d : Set (Set α)} (hgen : ‹MeasurableSpace α› = MeasurableSpace.generateFrom d)
    (h : ∀ s ∈ d, F.CellAct (x.cell s)) : F.Act x :=
  Label.all_of_generateFrom hgen hr.closed_cellAct h

lemma const (F : LexMod S C) (a : α) : F.Act (Label.const a) := by
  classical
  refine of_meas fun s hs => ?_
  rw [Label.cell_const hs]
  split <;> simp

lemma map' (hx : F.Act x) {f : α → β} (hf : AEMeasurable f x.mass) : F.Act (x.map f) :=
  hx.all.map' hf

lemma map (hx : F.Act x) {f : α → β} (hf : Measurable f) : F.Act (x.map f) :=
  hx.map' hf.aemeasurable

variable [Nonempty α]

private lemma spec (hx : F.Act x) (hr : F.HomRank) (U : S.Obj) :
    x.Rel (fun p q => q = F.cell p U) (F.label x U) := by
  let z : Label (F.obj U).Cut α :=
    { mass := (U.vb.rank : ℝ≥0∞) • x.mass
      raw := fun s _ => F.cell (x.cell s) U
      len_raw := by
        intro s _
        rw [(hx s).len_cell hr, x.yes_cell, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, x.ofReal_len_ev, Measure.smul_apply, smul_eq_mul]
      raw_mono := fun {s t _ _} h => (hx s).cell_mono (hx t) hr (x.cell_mono h) _
      raw_univ := by rw [x.cell_univ, hr.cell_top]
      raw_compl := fun {s} hs => by rw [x.cell_compl hs, (hx s).cell_compl hr] }
  unfold label
  exact Label.choose_spec ⟨z, fun s hs => (z.raw_eq hs).symm⟩

lemma label_cell (hx : F.Act x) (hr : F.HomRank) (U : S.Obj) (s : Set α) :
    (F.label x U).cell s = F.cell (x.cell s) U :=
  (hx.spec hr U).all s

lemma label_proj (hx : F.Act x) (hr : F.HomRank) (U : S.Obj) (s : Set α) :
    (F.label x U).proj s = (F.extend F (x.proj s)).app U := by
  rw [Label.proj, hx.label_cell hr, (hx s).proj hr, Label.proj]

lemma label_base (hx : F.Act x) (hr : F.HomRank) : F.label x (.ofVB (Line.vb 0)) = x :=
  Label.ext_cell fun s _ => (hx.label_cell hr _ s).trans (hx s).cell_base

lemma intertwines (hx : F.Act x) (hr : F.HomRank)
    (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (F.label x U).Intertwines (F.map U V f) (F.label x V) := by
  rw [Label.intertwines_iff_rel]
  intro s _
  rw [hx.label_cell hr, hx.label_cell hr]
  exact (hx s).intertwines hr U V f

lemma intertwines_app {z : Label G.base.Cut α}
    (hx : F.Act x) (hz : G.Act z) (hr : F.HomRank) (hs : G.HomRank)
    (t : F.Hom G) (h : x.Intertwines t.base z) (U : S.Obj) :
    (F.label x U).Intertwines (t.app U) (G.label z U) := by
  rw [Label.intertwines_iff_rel]
  intro s _
  rw [hx.label_cell hr, hz.label_cell hs]
  exact (hx s).intertwines_app (hz s) hr hs t (h.cell s) U

lemma label_mass (hx : F.Act x) (hr : F.HomRank) (U : S.Obj) :
    (F.label x U).mass = (U.vb.rank : ℝ≥0∞) • x.mass := by
  suffices ∀ s, (F.label x U).mass s = ((U.vb.rank : ℝ≥0∞) • x.mass) s from
    Measure.ext fun s _ => this s
  intro s
  rw [← Label.ofReal_len_ev, ← Label.yes_cell, hx.label_cell hr, (hx s).len_cell hr,
    Label.yes_cell, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    x.ofReal_len_ev, Measure.smul_apply, smul_eq_mul]

lemma label_mass_ac (hx : F.Act x) (hr : F.HomRank) (U : S.Obj) :
    (F.label x U).mass ≪ x.mass := by
  rw [hx.label_mass hr]
  intro s hs
  rw [Measure.smul_apply, hs, smul_zero]

lemma label_mass_of_rank_one (hx : F.Act x) (hr : F.HomRank)
    {U : S.Obj} (hU : U.vb.rank = 1) :
    (F.label x U).mass = x.mass := by
  rw [hx.label_mass hr, hU, Nat.cast_one, one_smul]

lemma label_comm [Nonempty β] (hx : F.Act x) (hy : F.Act y)
    (hr : F.HomRank) (hc : x.Comm y) (U : S.Obj) :
    (F.label x U).Comm (F.label y U) := by
  intro s t
  rw [hx.label_cell hr, hy.label_cell hr]
  exact (hx s).cell_comm (hy t) hr (hc s t) _

lemma label_map' [Nonempty β] (hx : F.Act x) (hr : F.HomRank)
    {f : α → β} (hf : AEMeasurable f x.mass) (U : S.Obj) :
    F.label (x.map f) U = (F.label x U).map f := by
  have hf' : AEMeasurable f (F.label x U).mass := hf.mono_ac (hx.label_mass_ac hr U)
  refine Label.ext_cell fun s hs => ?_
  rw [(hx.map' hf).label_cell hr, x.cell_map' hf hs, Label.cell_map' _ hf' hs, hx.label_cell hr]

lemma label_map [Nonempty β] (hx : F.Act x) (hr : F.HomRank)
    {f : α → β} (hf : Measurable f) (U : S.Obj) :
    F.label (x.map f) U = (F.label x U).map f :=
  hx.label_map' hr hf.aemeasurable U

end Act

lemma HomRank.label_const [Nonempty α] (hr : F.HomRank)
    (a : α) (U : S.Obj) : F.label (Label.const a) U = Label.const a := by
  classical
  refine Label.ext_cell fun s hs => ?_
  rw [(Act.const F a).label_cell hr, Label.cell_const hs, Label.cell_const hs]
  split
  · exact hr.cell_top U
  · exact hr.cell_bot U

/-! ### Criterion by a full intertwining family

This is often used from an already constructed family on a larger chart.
-/

section cells

variable (c : ∀ U, Cell (F.obj U).Cut)
variable (hn : ∀ (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb), (c U).Intertwines (F.map U V f) (c V))
variable (hb : c (.ofVB (Line.vb 0)) = p)
include hn hb

private lemma exists_family_extends :
    ∃ t : F.Hom F, t.base = p.proj ∧ ∀ U, t.app U = (c U).proj := by
  subst p
  exact ⟨⟨(fun U => (c U).proj), fun U V f => (hn U V f).square.symm⟩, rfl, fun _ => rfl⟩

lemma CellAct.of_family : F.CellAct p := by
  obtain ⟨t, ht, -⟩ := exists_family_extends c hn hb
  exact ⟨t, ht⟩

lemma cell_eq_of_family (hr : F.HomRank) (U : S.Obj) : F.cell p U = c U := by
  obtain ⟨t, ht, ht'⟩ := exists_family_extends c hn hb
  exact Cell.proj_injective (((CellAct.of_family c hn hb).proj_eq hr t ht U).trans (ht' U))

end cells

section labels

variable (z : ∀ U, Label (F.obj U).Cut α)
variable (hn : ∀ (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb), (z U).Intertwines (F.map U V f) (z V))
variable (hb : z (.ofVB (Line.vb 0)) = x)
include hn hb

lemma Act.of_family : F.Act x :=
  fun s => CellAct.of_family (fun U => (z U).cell s)
    (fun U V f => (hn U V f).cell s)
    (congrArg (·.cell s) hb)

lemma label_eq_of_family [Nonempty α] (hr : F.HomRank) (U : S.Obj) :
    F.label x U = z U := by
  refine Label.ext_cell fun s _ => ?_
  rw [(Act.of_family z hn hb).label_cell hr]
  exact cell_eq_of_family (fun V => (z V).cell s)
    (fun U V f => (hn U V f).cell s)
    (congrArg (·.cell s) hb) hr U

end labels

lemma act_iff [Nonempty α] (hr : F.HomRank) :
    F.Act x ↔ ∃ z : ∀ U, Label (F.obj U).Cut α,
      (∀ (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb), (z U).Intertwines (F.map U V f) (z V)) ∧
      z (.ofVB (Line.vb 0)) = x := by
  refine ⟨fun hx => ⟨_, hx.intertwines hr, hx.label_base hr⟩, ?_⟩
  rintro ⟨z, hn, hb⟩; exact .of_family z hn hb

end OAI.NumberTheory.BSD.LexMod
