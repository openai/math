module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Studio.Funded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpectatorMove
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Compact.CompactTame

/-!
# Sparse ribbons

If the active star arity stays bounded, peel off spectators.
Ticket tests transfer cheaply because we already have canonical band
coordinates. Thus funding extends from compact to sparse.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon

open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Studio

variable {C : Context} {I : Type} {u : I → ℝ} {s : I → Set ℝ}

namespace Studio

variable {X : I → Ribbon}

/-- Effective control and tameness, within this footprint. -/
structure Ready (C : Context) (u : I → ℝ) (s : I → Set ℝ) (X : I → Ribbon)
    : Prop extends Ctrl C u X where
  axes : ∀ i, (X i).axes C ⊆ s i
  tame : Wide.Frame.Tame C.tame Place.sizeR u (fun i => (X i).frame C)

namespace Ready

variable (h : Ready C u s X)
variable {v : I → Site} {a b : I → Height} {c : I → Clip}

include h

lemma reindex {J} (r : J → I) : Ready C (u ∘ r) (s ∘ r) (X ∘ r) :=
  ⟨h.toCtrl.comp r,fun _ => h.axes _,h.tame.reindex r⟩

lemma mono {u'} (e : Lin u' u) : Ready C u' s X :=
  ⟨h.toCtrl.mono e,h.axes,h.tame.mono e.poly⟩

lemma widen {t} (e : ∀ i, s i ⊆ t i) : Ready C u t X :=
  ⟨h.toCtrl,fun i => (h.axes i).trans (e i),h.tame⟩

lemma over (i) : ((X i).frame C).Over (C.inBlock (s i)) :=
  (h.valid i).frame_over.mono (C.inBlock_mono (h.axes i))

lemma E (ma : Safe u a) (ha : ∀ i, (run C X i).High (a i)) :
    C.tame.GoodObj u (fun i => (run C X i).E (a i)) :=
  h.tame.obj.here.E ma ha

lemma idE (ma : Safe u a) (ha : ∀ i, (run C X i).High (a i)) :
    Cheap C u s (fun i => 𝟙 ((run C X i).E (a i))) :=
  Cheap.id (fun i => (h.over i).obj.E (ha i)) (h.E ma ha)

lemma inc (ma : Safe u a) (mb : Safe u b)
    (ha : ∀ i, (run C X i).High (a i)) (ab : ∀ i, a i ≤ b i) :
    Cheap C u s (fun i => (run C X i).inc (ha i) (ab i)) :=
  ⟨fun i => (h.over i).obj.inc (ha i) (ab i),h.tame.obj.here.inc ma mb ha ab⟩

lemma read (ma : Safe u a) (mc : Clip.Small u c)
    (ha : ∀ i, (run C X i).High (a i)) (hc : ∀ i, (c i).Fits (a i)) :
    Cheap C u s (fun i => (c i).read (ha i) (hc i)) :=
  ⟨fun i => (h.over i).obj.read _ _ (ha i) (hc i),h.tame.obj.here.read mc.v ma mc.k mc.l ha hc⟩

lemma lift (mv : Free u v) (ma : Safe u a) (mb : Safe u b)
    (ha : ∀ i, (run C X i).High (a i)) (ab : ∀ i, Wide.Bump (v i) (a i) (b i)) :
    Cheap C u s (fun i => (((X i).frame C).bump (ha i) (ab i)).s) :=
  ⟨fun i => ((h.over i).bump ..).s,(h.tame.here.bump mv ma mb ha ab).s⟩

lemma retract (mv : Free u v) (ma : Safe u a) (mb : Safe u b)
    (ha : ∀ i, (run C X i).Low (a i)) (hb : ∀ i, (run C X i).High (b i))
    (ab : ∀ i, Wide.Bump (v i) (a i) (b i)) :
    Cheap C u s (fun i => (((X i).frame C).detect (ha i) (hb i) (ab i)).retraction) :=
  ⟨fun i => (h.over i).detect (ha i) (hb i) (ab i),h.tame.here.detect mv ma mb ha hb ab⟩

lemma undo {x : I → Stop} {d : Span} (mx : Stop.Small u x)
    (e : ∀ i, Eligible (run C X i) (x i) d) :
    ∃ g, Cheap C u s g ∧ ∀ i, d.Undo ((x i).read (e i).high) (g i) := by
  cases d
  · exact ⟨_,h.lift mx.v mx.a mx.b (fun i => (e i).start) (fun i => (e i).bump),
      fun i => Wide.Splitting.s_p _⟩
  · exact ⟨_,h.retract mx.v mx.a mx.b (fun i => (e i).start) (fun i => (e i).high)
      (fun i => (e i).bump),fun i => SplitMono.id _⟩

end Ready

lemma Ready.running (h : Ready C u (Stage C X) X) :
    Running C u X where
  band mc := h.toCtrl.good_B mc.small.v mc.small.k mc.small.l
  cross mx mc t := by
    obtain ⟨g,hg,e⟩ := h.undo mx.small (fun i => (t i).toEligible)
    exact ⟨_,hg.comp (h.read mx.small.b mc.small (fun i => (t i).high)
      (fun i => (t i).fits)),fun i => ⟨g i,e i,rfl⟩⟩

abbrev Clip.peel (c : Clip) (C : Context) (x : Ribbon) (d : C.R.Rect) (y : Ribbon) :=
  x.peelB C d y c.v c.k c.l

structure Tie (C : Context) (u : I → ℝ) (s : I → Set ℝ)
    {A P E : I → Raw C.R.A} (K : ∀ i, Knot (A i) (P i) (E i)) : Prop where
  over : ∀ i, (K i).Over (C.inBlock (s i))
  tame : Knot.Tame C.R.plot (.basic u) K
  spec : Cheap C u s (fun i => 𝟙 (P i))

namespace Tie

variable {A B P Q E F : I → Raw C.R.A}
variable {K : ∀ i, Knot (A i) (P i) (E i)} (k : Tie C u s K)

include k

lemma widen {t} (e : ∀ i, s i ⊆ t i) : Tie C u t K :=
  ⟨fun i => (k.over i).mono (C.inBlock_mono (e i)), k.tame, k.spec.widen e⟩

lemma map₂ {L : ∀ i, Knot (B i) (Q i) (F i)} (l : Tie C u s L)
    {f : ∀ i, A i ⟶ B i} {g : ∀ i, P i ⟶ Q i}
    (hf : Cheap C u s f) (hg : Cheap C u s g) :
    Cheap C u s (fun i => (K i).map (L i) (f i) (g i)) :=
  ⟨fun i => (k.over i).map (l.over i) (hf.over i) (hg.over i),
    k.tame.goodMap l.tame hf.tame hg.tame⟩

lemma map {L : ∀ i, Knot (B i) (P i) (F i)} (l : Tie C u s L)
    {f : ∀ i, A i ⟶ B i} (hf : Cheap C u s f) :
    Cheap C u s (fun i => (K i).map (L i) (f i) (𝟙 _)) :=
  k.map₂ l hf k.spec

end Tie

variable {Y : I → Ribbon} {D : I → C.R.Rect} (hy : Ctrl C u Y)
variable (h : ∀ i, More C (X i) (D i) (Y i))

include hy h in
lemma cheap_specs : Cheap C u (Stage C Y) (fun i => 𝟙 (C.specs.obj (D i))) :=
  (Cheap.id (fun i => (h i).over_specs) (hy.good_specs h)).widen (fun i => (h i).right)

include hy h in
lemma tieB {c : I → Clip} (mc : Clip.Small u c) :
    Tie C u (Stage C Y) (fun i => (c i).peel C (X i) (D i) (Y i)) :=
  ⟨fun i => (h i).overB ..,hy.peelB h mc.v mc.k mc.l,cheap_specs hy h⟩

include h in
lemma tieE {t} (hx : Ready C u s X) (ry : Ready C u t Y)
    {a} (ma : Safe u a) (ha : ∀ i, (run C X i).High (a i)) :
    Tie C u (Stage C Y) (fun i => (X i).peelE C (D i) (Y i) (a i)) :=
  ⟨fun i => (h i).overE (ha i),More.detect h (fun i => (h i).label)
    hx.tame.here ry.tame.here (ry.toCtrl.good_specs h) ma ha,cheap_specs ry.toCtrl h⟩

end Studio

namespace More

variable {X Y : Ribbon} {D : C.R.Rect} (h : More C X D Y)

include h

lemma ticket {x d c} (t : Ticket (Y.wide C) x d c) : Ticket (X.wide C) x d c :=
  ⟨⟨t.bump,h.high_iff.mp t.high,by
    cases d
    · exact h.high_iff.mp t.start
    · exact h.low_iff.mp t.start⟩,t.fits⟩

lemma peel_read {a} (c : Studio.Clip) (ha : (X.wide C).High a) (hc : c.Fits a) :
    (X.peelE C D Y a).map (c.peel C X D Y) (c.read ha hc) (𝟙 _) =
      c.read (h.high ha) hc :=
  h.laws.read _ _ ha hc

lemma push_cross {x d c} (t : Ticket (Y.wide C) x d c)
    {f} (hf : Studio.Cross (h.ticket t) f) :
    Studio.Cross t ((x.clip.peel C X D Y).map (c.peel C X D Y) f (𝟙 _)) := by
  obtain ⟨g,eg,rfl⟩ := hf
  have a := (h.ticket t).high
  have o (c : Studio.Clip) (hc : c.Fits x.b) :
      (c.read a hc).over (C.inBlock (X.axes C)) :=
    h.src.wide_over.read _ _ a hc
  refine ⟨(x.clip.peel C X D Y).map (X.peelE C D Y x.b) g (𝟙 _),?_,?_⟩
  · unfold Stop.read
    rw [← h.peel_read _ a]
    cases d
    · show _ ≫ _ = 𝟙 _
      rw [(h.tightE a).map_right (h.tightB ..) h.cross
        (h.src.over_E a) h.over_specs _ _ (o x.clip le_rfl)]
      rw [show g ≫ x.clip.read a le_rfl = _ from eg]
      exact (h.tightB ..).map_id
    · show _ ≫ _ = 𝟙 _
      rw [(h.tightB ..).map_comp _ _ h.cross (h.src.over_B _ _ _)
        (o x.clip le_rfl) h.over_specs.id,Category.id_comp,
        show x.clip.read a le_rfl ≫ g = _ from eg]
      exact (h.tightE a).map_id
  · rw [← h.peel_read _ a,(h.tightE a).map_right (h.tightB ..) h.cross
      (h.src.over_E a) h.over_specs _ _ (o c t.fits)]

end More

namespace Studio

variable {X Y : I → Ribbon}

lemma Running.more (hx : Running C u X) (hy : Ctrl C u Y)
    {D : I → C.R.Rect} (h : ∀ i, More C (X i) (D i) (Y i)) : Running C u Y where
  band mc := hy.good_B mc.small.v mc.small.k mc.small.l
  cross mx mc t := by
    obtain ⟨f,hf,p⟩ := hx.cross mx mc (fun i => (h i).ticket (t i))
    exact ⟨_,(tieB hy h mx.small.clip).map (tieB hy h mc.small)
        (hf.widen (fun i => (h i).left)),
      fun i => (h i).push_cross (t i) (p i)⟩

end Studio

variable {X : I → Ribbon}

lemma Compact.ready (k : Compact C X) (h : Ctrl C u X) :
    Ready C u (Studio.Stage C X) X :=
  ⟨h,fun _ => .rfl,k.frame_tame h⟩

lemma Compact.of_crop (k : BoundedCard s) (e : ∀ i, ((X i).star.face : Set ℝ) ⊆ s i) :
    Compact C (fun i => (X i).crop C (s i)) :=
  k.mono (fun i => by rw [axes_crop _ _ (e i)]; exact Set.inter_subset_right)

namespace Sparse

lemma running (k : Sparse X) (h : Ctrl C u X) : Running C u X :=
  ((Compact.of_crop k.face (fun _ => .rfl)).ready (h.crop _)).running.more h
    (fun i => (h.valid i).more .rfl)

lemma frame_tame (k : Sparse X) (h : Ctrl C u X) :
    Wide.Frame.Tame C.tame Place.sizeR u (fun i => (X i).frame C) :=
  Studio.frame_tame h (fun r _ => (k.reindex r).running)

lemma ready (k : Sparse X) (h : Ctrl C u X) :
    Ready C u (Studio.Stage C X) X :=
  ⟨h,fun _ => .rfl,k.frame_tame h⟩

end Sparse

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
