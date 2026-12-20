module

public import OAI.NumberTheory.BSD.C11.F.Opt.Interface
public import OAI.NumberTheory.BSD.AG.Rel.Serre
public import OAI.NumberTheory.BSD.AG.End.Turn
public import OAI.NumberTheory.BSD.C11.C.Lift.Interface
public import OAI.NumberTheory.BSD.C05.Energy.Grad.API
import OAI.NumberTheory.BSD.C11.C.Lift.Propagate
import OAI.NumberTheory.BSD.C09.Chart.Split
import OAI.NumberTheory.BSD.C11.F.Opt.Flats
import OAI.NumberTheory.BSD.C11.F.Opt.Synopsis
import OAI.NumberTheory.BSD.C11.F.Resolve.Map
import OAI.NumberTheory.BSD.C11.F.Cone
import OAI.NumberTheory.BSD.Prob.Label.Embed
import OAI.NumberTheory.BSD.Prob.Label.Joint
import OAI.NumberTheory.BSD.C06.LexCut.Exact

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness Stage AG AuxGeom Pad HeckeWeil.AR MeasureTheory
open scoped Quaternion AuxFast

local instance (priority := high) {ι : Type} [Finite ι] : NormedAddCommGroup (Score ι) := inferInstance
local instance (priority := high) {ι : Type} [Finite ι] : NormedSpace ℝ (Score ι) := inferInstance
local instance (priority := high) {ι : Type} [Finite ι] : FiniteDimensional ℝ (Score ι) := inferInstance
local instance (priority := high) {ι : Type} [Finite ι] : MeasurableSpace (Score ι) := inferInstance
local instance (priority := high) {ι : Type} [Finite ι] : BorelSpace (Score ι) := inferInstance
local instance (priority := high) {ι : Type} [Finite ι] : StandardBorelSpace (Score ι) := inferInstance

variable {ι : Type} [Fintype ι] {G : Stage} [G.Full] {P : Palette G}
    {β : Set.Ioc (0 : ℝ) 1} {F : LexMod (powChart (ι × Fin 2)) G}

namespace Serene

variable {D : QChart (ι × Fin 2) P} {A : F.Rep D.domain} (h : Serene β D A)

include h in
lemma homRank : F.HomRank := h.exact.homRank h.lines

lemma embed_obj (U) : Embed (U.vb.rank : ℝ) (fun x : h.Flat => x.cut.obj U) where
  top := rfl
  inf _ _ := rfl
  nonneg := Nat.cast_nonneg _
  mono _ _ e := e U
  len_eq x := h.exact.len_obj h.lines x.cut U

variable {α : Type} [MeasurableSpace α]

section Action

variable (x : Label h.Flat α)

/-- Push to the base. -/
abbrev downstairs : Label F.base.Cut α := x.embed (h.eval_embed 0)

lemma mass_down : (h.downstairs x).mass = x.mass := by
  simp [downstairs, Label.mass_embed]

lemma natural (U V) (f) :
    (x.embed (h.embed_obj U)).Intertwines (F.map U V f) (x.embed (h.embed_obj V)) := by
  intro s _
  rw [Label.ev_embed, Label.ev_embed]
  exact (x.ev s).cut.map_le _ _ f

lemma act : F.Act (h.downstairs x) :=
  .of_family _ (h.natural x) rfl

lemma label_sec [Nonempty α] (L) :
    F.label (h.downstairs x) (.ofVB L.vb) = x.embed (h.eval_embed L) :=
  LexMod.label_eq_of_family _ (h.natural x) rfl h.homRank _

lemma splits_base (p) :
    (h.downstairs x).All ((D.wd A.base).probe p).Splits := by
  have ht := (h.level.neutral.probe p).top
  have hd (a) : ((D.wd A.base).probe p).d (h.eval 0 a) = 0 := by
    rw [QDegree.d_probe, eval, a.still.base, QHerm.eval_zero]
  refine Label.all_of_meas fun s hs => Degree.splits_iff.mpr ?_
  rw [Label.yes_cell, Label.no_cell _ hs, downstairs, Label.ev_embed, Label.ev_embed,
    hd, hd, ht]
  exact ⟨h.eval_reg ..,h.eval_reg ..,zero_add _⟩

lemma splits [Nonempty α] (U) (p) :
    (F.label (h.downstairs x) U).All ((D.wd (A.obj U)).probe p).Splits := by
  intro s
  have ha := h.act x
  obtain ⟨t,ht⟩ := (ha s).extends_proj
  rw [ha.label_cell h.homRank, ← D.win_d, ← QChart.d_probe, Chart.splits_iff, (ha s).proj_eq h.homRank t ht]
  have hb := h.splits_base x p s
  rw [← D.win_d, ← QChart.d_probe, Chart.splits_iff, ← ht] at hb
  exact (h.valid p).integral_nt (h.valid p) h.lines t 0 hb U

lemma lifts (y : Label F.base.Cut α) (hy : F.Act y)
    (sy : ∀ p, y.All ((D.wd A.base).probe p).Splits) :
    ∃ w, h.downstairs w = y := by
  refine Label.exists_embed (h.eval_embed 0) zero_lt_one (fun s _ => ?_)
  obtain ⟨t, ht⟩ := (hy s).extends_proj
  have e : t.image.base = (y.cell s).yes :=
    (h.exact.image_obj h.lines t _).trans
      ((congrArg Obj.Hom.range ht).trans (Cell.range_proj _))
  refine ⟨⟨t.image,(h.still_iff _).mpr ?_⟩, e⟩
  rw [e]
  refine ⟨(sy 0 s).yes, QHerm.ext_eval fun p => ?_⟩
  rw [QHerm.eval_zero, ← QDegree.d_probe]
  have hn := h.level.neutral.probe p
  exact (hn.nonpos _).antisymm ((hn.top.symm.trans (sy p s).d_add.symm).trans_le
    (add_le_of_nonpos_right (hn.nonpos _)))

end Action

lemma resolves {x} (hx : Synopsis h.value x) (f : Frame2) (M N : Double ι) (z) :
    let L := (f.pure M N).line
    ((D.wd (A.sec L)).probe (colProbe f.x z)).Resolved
      (F.label (h.downstairs x) (.ofVB L.vb)) (Score.test z M) := by
  classical
  intro L
  rw [h.label_sec]
  refine hx.resolved _ _ _ _ (h.eval_len L) (x.embed_spec _) (h.eval_reg L)
    (fun a => h.probe_pure a.still z f M N) ?_
  refine call_le_of_padded _ (fun c => D.pdg A (c • z) f.x L) _
    (fun _ => rfl) ?_ ?_
  · intro c a
    rw [QChart.pdg_d,padded_smul,inner_add_right,real_inner_smul_right,QHerm.inner_rankOne,
      QDegree.d_probe,QChart.pdg_d,zero_smul]
  intro c t
  have e := h.eval_pdg_opt (c • z) f M N 0 ⊥ t
  simpa only [Degree.bonus_zero] using e

lemma exists_synopsis [Paints.GradeTheory] [Nonempty ι] [TransverseLift]
    [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.CubeAPI] [Curve.TurnAPI] : ∃ x, Synopsis h.value x := by
  classical
  refine Synopsis.exists_of_tests _ (fun i : (ι → ℍ) × (ι → ZI) => weighted i.1 (.of i.2))
    (fun _ hv => weighted_separating _ (fun z u => hv (z,u))) ?_
  rintro ⟨z,u⟩
  exact ⟨h.mass z u,fun _ => rfl,h.checked z u⟩

lemma joint [StandardBorelSpace α]
    (y : Label F.base.Cut α) (hy : F.Act y)
    (sy : ∀ p, y.All ((D.wd A.base).probe p).Splits)
    {x} (hx : Synopsis h.value x) :
    ∃ w : Label h.Flat (Score ι × α),
      (h.downstairs w).map Prod.fst = h.downstairs x ∧ (h.downstairs w).map Prod.snd = y := by
  obtain ⟨y,rfl⟩ := h.lifts y hy sy
  have hc : x.Comm y := fun s _ => ⟨hx.preserves _ s,hx.preserves _ s⟩
  refine ⟨x.pair y,?_,?_⟩
  · rw [downstairs,Label.map_embed _ _ measurable_fst, hc.fst]
  · rw [downstairs,Label.map_embed _ _ measurable_snd, hc.snd]

end Serene

variable {X : G.Obj} {D : QColumn (ι × Fin 2) X} {A : F.Rep D.domain}

lemma Serene.assembled (h : Serene β D.chart A)
    {γ : Type} [MeasurableSpace γ] [Nonempty γ]
    (w : Label h.Flat γ)
    {g : γ → Score ι} (hg : Measurable g)
    {x} (hx : Synopsis h.value x)
    (hm : (h.downstairs w).map g = h.downstairs x) :
    FResolved D A (h.downstairs w) g := by
  have he : (h.downstairs w).mass.map g = x.mass := by
    rw [← Label.mass_map _ hg, hm, h.mass_down]
  refine ⟨h.homRank,h.act w,h.splits w,?_,hg,?_,?_⟩
  · have hi : Integrable (fun z => z) ((h.downstairs w).mass.map g) :=
      he.symm ▸ hx.integrable
    exact hi.comp_measurable hg
  · rw [← ae_map_iff hg.aemeasurable IsScore.isClosed.measurableSet, he]
    exact hx.ae IsScore.isClosed (fun c hc u => (h.score u).smul hc)
  · intro f M N z
    apply Degree.Resolved.of_map (g := Score.test z M) hg (h.splits w _ _)
    rw [← (h.act w).label_map h.homRank hg, hm]
    exact h.resolves hx f M N z

public theorem pureResolution [Paints.GradeTheory] [TransverseLift] [Serre]
    [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.CubeAPI] [Curve.TurnAPI] :
    PureResolution := by
  constructor
  intro ι _ _ G _ X β D F A hv α _ _ _ y hy sy
  classical
  have hl : (powChart (ι × Fin 2)).X.HasLines := by
    intro V
    obtain ⟨m,n,f,hf⟩ := ((Serre.standard (ι × Fin 2)).embed V).exists
    exact ⟨_,n,f,hf⟩
  have h := (hv.calm hl).serene
  obtain ⟨x,hx⟩ := h.exists_synopsis
  obtain ⟨w,hw,hy⟩ := h.joint y hy sy hx
  exact ⟨_,hy,h.assembled w measurable_fst hx hw⟩

end OAI.NumberTheory.BSD.C11
