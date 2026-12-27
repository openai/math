module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Slant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dichro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Office
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Delivery
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps

/-! # Comparable trips: reduction to one color -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Haul Log BSD.Bound
open scoped SharedCat.Cut

variable {α β I : Type} {b : Budget α} {C : Context}
variable {B : α → AxBlock ℝ I} {t : Trip b.loose I} {s : I → α → ℝ}
def CloseBy (c d : α → ℝ) : Prop := ∃ K : ℝ, ∀ i, c i ≤ d i + K ∧ d i ≤ c i + K

lemma CloseBy.pull {c d : α → ℝ} (h : CloseBy c d) (r : β → α) : CloseBy (c ∘ r) (d ∘ r) :=
  h.imp fun _ g _ => g _

lemma CloseBy.slate {c d : α → ℝ} (h : CloseBy c d) {u} {w : Ctrl u ℝ} :
    Slate c w ↔ Slate d w :=
  let ⟨_,g⟩ := h
  ⟨fun hw => hw.shift _ (fun i => (g i).1), fun hw => hw.shift _ (fun i => (g i).2)⟩

structure Walk (C : Context) (b : Budget α) (B : α → AxBlock ℝ I)
    (t : Trip b.loose I) (s : I → α → ℝ) : Prop where
  src : Bill C t.A b B t.y t.d
  tgt : Bill C t.A b B t.x t.c
  stunt : t.Stunt s
  nearx : CloseBy t.c (s t.x)
  neary : CloseBy t.d (s t.y)
  cheap : t.On s t.fee.width

namespace Walk
variable (w : Walk C b B t s)

abbrev room := w.src.margin ⊔ w.tgt.margin

lemma small : t.On s w.room := by
  classical
  apply Track.On.sup
  · intro v _
    rw [w.src.margin_apply v]
    split
    · next h => exact h ▸ w.neary.slate.mp (.mult ..)
    · exact .zero
  · intro v _
    rw [w.tgt.margin_apply v]
    split
    · next h => exact h ▸ w.nearx.slate.mp (.mult ..)
    · exact .zero

include w in
lemma pull [Finite I] (r : β → α) :
    Walk C (b.comp r) (fun i => B (r i)) (t.pull r) (fun v => s v ∘ r) where
  src := w.src.pull r
  tgt := w.tgt.pull r
  stunt := w.stunt.pull r
  nearx := w.nearx.pull r
  neary := w.neary.pull r
  cheap := by
    intro v hv
    rw [t.pull_fee]
    change Slate _ ((t.fee.reindex ..).width v)
    rw [Twist.width_reindex]
    exact (w.cheap v hv).reindex r _

variable (F : Level) (g : F.G)

include w in
lemma paint : Walk C b B (t.paint F g) s :=
  ⟨w.src,w.tgt,w.stunt.paint F g,w.nearx,w.neary,w.cheap⟩

variable [Finite I] [LinearOrder I]

abbrev eval : Sat (QSlot w.src.X t.cuts) (QSlot w.tgt.X t.cuts) t.fee :=
  w.src.table.eval t.cuts t.fee t.op

include w in
lemma works : t.Good C.model B :=
  t.deliver ⟨b.loose_light,w.src.allows⟩

lemma has : w.src.table.Has t.cuts t.fee t.op :=
  w.works.has

abbrev Paid : Prop :=
  (w.src.dress.slot t.cuts).Paid (w.tgt.dress.slot t.cuts) w.eval

private lemma descends :
    ∃ a k, w.eval.descend a k = (w.paint F g).eval := by
  let v := w.paint F g
  have x := v.has.src
  have y := v.has.tgt
  have h : w.src.table.Restr t.cuts (t.paint F g).cuts :=
    Station.restr_shrink (t.cut_paint_le F g)
  refine ⟨x.restr h,y.restr h,Station.ext_shows x y fun j => ?_⟩
  exact ((w.has.shows j ((t.single _).fits (t.paint_fits F g _))).descend x y h).compared
    (v.has.shows_gate (t.paint F g).single j)
    (j.accurate_gate (.ord ..) (t.paint F g).wf) (fun _ _ => rfl)

lemma src_pair : Paired w.src.margin w.src.dress.Y :=
  ⟨w.src.frame,w.src.pmat⟩

lemma tgt_pair : Paired w.tgt.margin w.tgt.dress.Y :=
  ⟨w.tgt.frame,w.tgt.pmat⟩

lemma src_pm (p) : IsPMat (blankRays b I) (w.src.dress.slot [p]).Y :=
  w.src.pmat.qslot (w.src_pair.single p)

lemma tgt_pm (p) : IsPMat (blankRays b I) (w.tgt.dress.slot [p]).Y :=
  w.tgt.pmat.qslot (w.tgt_pair.single p)

lemma paid_of_hue
    (h : ∀ F g, (t.paint F g).Hue → (w.paint F g).Paid) : w.Paid := by
  obtain ⟨F,a,g,k,ne,all⟩ := exists_level_two
  obtain ⟨l,m,r⟩ := w.descends F g
  obtain ⟨l',m',r'⟩ := w.descends F k
  refine Dress.paid_of_pair w.src_pm w.tgt_pm (congrArg ([·]) (t.cut_paint_add F g k ne all).symm)
    (w.tgt.frame.regular_contact w.tgt.pmat.toIsSheaf (t.contact_paint F k g ne.symm))
    (a := l) (b := m) (k := l') (l := m') ?_ ?_
  · erw [r]
    exact h F g (t.hue_paint a g)
  · erw [r']
    exact h F k (t.hue_paint a k)

end Walk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
