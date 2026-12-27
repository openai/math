module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Studio.Funded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Lifted
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Calibre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonDawn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.StrictPane

/-!
# The small arity step

* Glazed bands are concrete in every layout.
* Therefore we can answer the Studio tests on any precisely laid-out
  family: undo in the VP category and take the cross-readout.
* Hence Compact frame tame by locality.
* In light windows even the high sections are strictly captured.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Log BSD.Bound

variable {C : Context} {W : WX C} {p : W.Pose}

namespace Ribbon.Studio

variable {I : Type} {u u' : I → ℝ}

lemma Clip.Cool.mono {c : I → Clip} (h : Cool u c) (e : Lin u' u) :
    Cool u' c :=
  ⟨h.v.mono e,h.k.mono e,h.l.mono e⟩
lemma Stop.Cool.mono {s : I → Stop} (h : Cool u s) (e : Lin u' u) :
    Cool u' s :=
  ⟨h.v.mono e,h.a.mono e,h.b.mono e⟩

lemma Funded.switch {r : I → Ribbon} {X : I → Reels C} (h : Funded r u X)
    (l : Lin u u') (e : Poly u' u) :
    Funded r u' X where
  band hc := (h.band (hc.mono l)).mono e
  cross hs hc t := by
    obtain ⟨f,hf,p⟩ := h.cross (hs.mono l) (hc.mono l) t
    exact ⟨f,hf.mono e,p⟩

lemma Span.Undo.atPoint {X Y : W.vp} {f : X ⟶ Y} {g : Y ⟶ X} {d : Span}
    (h : d.Undo f g) (i) : d.Undo (f.raw i) (g.raw i) := by
  cases d
  · exact congrArg (fun z => VP.Hom.raw z i) (show _ ≫ _ = 𝟙 _ from h)
  · exact congrArg (fun z => VP.Hom.raw z i) (show _ ≫ _ = 𝟙 _ from h)

lemma Cheap.of_glass {X Y : W.vp} (f : X ⟶ Y) (hx : X.IsConcrete) (hy : Y.IsConcrete)
    {s : W.α → Set ℝ} (he : ∀ i, W.support i = C.model.spread (s i)) :
    Cheap C W.b.u s f.raw :=
  ⟨fun i => by unfold Context.inBlock; rw [← he]; exact f.over i,
    f.good.goodMap hx hy⟩

lemma aisle_cool {Y : I → Reels C} (fl : ExpLin u (fun i => (Y i).floor))
    {v : I → Site} {b : I → Height} (hv : Light u v) (hb : Thin u b) :
    Stop.Cool u (fun i => aisle (Y i) (v i) (b i)) :=
  ⟨hv, hb.update hv (((fl.sub hb.degree).add (hb.eval v)).min (hb.eval v)), hb⟩

lemma desk_cool {Y : I → Reels C} (fl : ExpLin u (fun i => (Y i).floor))
    {b : I → Height} (hb : Thin u b) :
    Stop.Cool u (fun i => desk (Y i) (b i)) :=
  aisle_cool fl (.const ..) hb

end Ribbon.Studio

open Ribbon Studio

namespace WX.Pose.Lays

variable {X : W.α → Ribbon} (h : p.Lays X)

theorem glassB (v : W.Plc) (k l : W.Depth) :
    (h.records.B v k l).IsConcrete :=
  (Ribbon.luminous C).strictB h v k l
    ((h.mirror v).strict_pane rfl (fun i => (X i).pane_mirror _) v k l)

include h

theorem running (he : ∀ i, W.support i = C.model.spread ((X i).axes C)) :
    Running C W.b.u X where
  band {c} hc :=
    (h.glassB ⟨_,hc.v⟩ ⟨_,hc.k⟩ ⟨_,hc.l⟩).goodObj
  cross {s c d} hs hc t := by
    let v : W.Plc := ⟨_,hs.v⟩
    let a : W.Cap := ⟨_,hs.a⟩
    let b : W.Cap := ⟨_,hs.b⟩
    have hb := (h.records.high b).mpr (fun i => (t i).high)
    have e : v.Bump a b := fun i => (t i).bump
    let r := h.records.read v (-v.get a) hb le_rfl
    have : ∃ g, d.Undo r g := by
      cases d
      · have ha := (h.records.high a).mpr (fun i => (t i).start)
        obtain ⟨q⟩ := h.records.splits_bump ha e
        exact ⟨q.s,q.s_p⟩
      · have ha := (h.records.low a).mpr (fun i => (t i).start)
        obtain ⟨⟨q⟩⟩ := h.records.detect_isSplitMono ha hb e
        exact ⟨q.retraction,q.id⟩
    obtain ⟨g,hg⟩ := this
    let d := h.records.read ⟨_,hc.v⟩ ⟨_,hc.l⟩ hb (k:=⟨_,hc.k⟩) (fun i => (t i).fits)
    exact ⟨_,Cheap.of_glass (g ≫ d) (h.glassB ..) (h.glassB ..) he,
      fun i => ⟨g.raw i,hg.atPoint i,rfl⟩⟩

end WX.Pose.Lays

namespace Ribbon.Compact

variable {I : Type} {u : I → ℝ} {X : I → Ribbon}

theorem running (k : Compact C X) (cx : Ctrl C u X) :
    Running C u X := by
  apply Running.locally
  refine k.local cx ?_
  intro V r W _ _ e p h
  exact (h.running e).switch W.b.v_lin (Budget.light_basic _).u_poly

theorem pass (k : Compact C X) (cx : Ctrl C u X) :
    Pass X u (run C X) :=
  Studio.pass cx (fun a _ => (k.reindex a).running)

theorem pass_frame (k : Compact C X) (cx : Ctrl C u X) :
    Wide.Frame.Tame C.tame Place.sizeR u (fun i => (X i).frame C) :=
  Studio.frame_tame cx (fun a _ => (k.reindex a).running)

end Ribbon.Compact

namespace WX.Pose.Lays

variable {X : W.α → Ribbon} (h : p.Lays X)

theorem glassE (light : W.b.Light) (b : W.Cap) (hb : h.wireBox.High b) :
    (h.records.E b hb).IsConcrete := by
  apply VP.Saturated.concrete (h.records.capturesE b hb).saturated
  have e : ∀ i, (run C X i).High (b i) := (h.records.high b).mp hb
  let p := h.compact.pass h.ctrl
  have de := desk_cool (Y:=run C X) h.ctrl.floor b.poleCtrl
  let v : W.Plc := ⟨_,de.v⟩
  let a : W.Cap := ⟨_,de.a⟩
  have ha := (h.records.low a).mpr (fun i => (desk_ticket (e i)).start)
  have j : v.Bump a b := fun i => (desk_ticket (e i)).bump
  have hy := h.glassB v (-v.get b) (-v.get a)
  have d := p.default_strict b.poleCtrl.smallPole e
  exact VP.RelaxedStrict.of_split _ (h.records.detect_isSplitMono ha hb j)
    hy.relaxedStrict ((Raw.goodMaps_iff light d.1 hy.goodObj).mpr d.2.1)
    _ ((Raw.goodMaps_iff light hy.goodObj d.1).mpr d.2.2)
    (fun i => ((p.online i).stamp (e i)).left)

theorem glass (light : W.b.Light) : h.records.Strict :=
  ⟨h.glassE light,h.glassB⟩

end WX.Pose.Lays
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
