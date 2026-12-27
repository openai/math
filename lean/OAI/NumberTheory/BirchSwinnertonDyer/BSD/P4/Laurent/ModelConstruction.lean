module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Loom.Weft

/-!
# Tameness of the Laurent section splitting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Loom
open Wide
open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
open Category Limits Preadditive

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {V : Type} {P : Pack C}
  {T : TameSys C} [T.Law] [T.Packs P]
  {I : Type} {h : V → ℝ} {u : I → ℝ} {D : I → Setup V P}

structure Bounded (T : TameSys C) (h : V → ℝ) (u : I → ℝ) (D : I → Setup V P) : Prop where
  hc : Coords.Tame T h u (fun i => (D i).c)
  hF : Frame.Tame T h u (fun i => (D i).F)
  ms : SmallSet h u (fun i => (D i).s)
  ma : SmallPole h u (fun i => (D i).a)

namespace Bounded
variable (m : Bounded T h u D)
include m

omit m [T.Law] [T.Packs P] in
lemma test [T.Law] [T.Packs P] {I : Type} {h : V → ℝ} {u : I → ℝ}
    {D : I → Setup V P} (m : Bounded T h u D)
    {J} {w : J → ℝ} (r : J → I) (e : Poly w fun j => u (r j)) :
    Bounded T h w (fun j => D (r j)) :=
  ⟨m.hc.test r e, (m.hF.reindex r).mono e, (m.ms.comp r).mono e, (m.ma.comp r).mono e⟩

omit m [T.Law] [T.Packs P] in
lemma mr [T.Law] [T.Packs P] {I : Type} {h : V → ℝ} {u : I → ℝ}
    {D : I → Setup V P} (m : Bounded T h u D) : Moderate u (fun i => (D i).r) :=
  moderate_radius m.hc.obj.here.ceil m.hc.obj.here.floor
    (m.ma.fill m.ms (.const ..)).degree

omit m [T.Law] [T.Packs P] in
lemma mb [T.Law] [T.Packs P] {I : Type} {h : V → ℝ} {u : I → ℝ}
    {D : I → Setup V P} (m : Bounded T h u D)
    {n : I → ℤ} (mn : Moderate u fun i => n i) :
    SmallPole h u (fun i => (D i).b (n i)) := m.ma.fill m.ms mn

lemma A : T.GoodObj u (fun i => (D i).A) :=
  m.hc.obj.here.E (m.mb m.mr) (fun i => (D i).high)

omit m [T.Law] [T.Packs P] in
lemma L [T.Law] [T.Packs P] {I : Type} {h : V → ℝ} {u : I → ℝ}
    {D : I → Setup V P} (m : Bounded T h u D) : RTame T u (fun i => (D i).L) := m.hc.LA m.ms

lemma hub : Hub.Sound T u (fun i => (D i).hub) where
  A := m.A
  put := m.hc.inParts P m.ms (m.mb m.mr.int_neg) (m.mb m.mr)
    (fun i => (D i).bp _) (fun i => (D i).bm)
  get := m.hc.outParts P m.ms (m.mb m.mr.int_neg) (m.mb m.mr)
    (fun i => (D i).bp _) (fun i => (D i).bm)
  i := m.hc.obj.readAll P m.ms (m.mb m.mr.int_neg) (m.mb m.mr) (fun i => (D i).high)
  q := by
    cases isEmpty_or_nonempty I
    · exact TameSys.GoodMap.zero.congr (fun i => isEmptyElim i)
    · have := (D (Classical.arbitrary I)).ne
      exact m.hF.detectAll P m.ms (m.mb m.mr.int_neg) (m.mb m.mr)
        (fun i => (D i).low) (fun i => (D i).high) (fun i => (D i).covers ..)

lemma Γ : RTame T u (fun i => (D i).Γ) := m.hub.ret.target

variable {n : I → ℤ}

lemma get (mn : Moderate u fun i => n i) :
    DSeq.Tame T u (fun i => (D i).get (n i)) :=
  m.hc.outParts P m.ms (m.mb m.mr) (m.mb mn)
    (fun i => (D i).bp _) (fun i => (D i).bp _)

lemma expn (mn : Moderate u fun i => n i) (hn : ∀ i, (D i).r ≤ n i) :
    DSeq.Tame T u (fun i => (D i).expn (hn i)) :=
  m.hc.expandAll m.ms (m.mb mn)
    (fun i => (D i).high.mono ((D i).mono (hn i)))

lemma raise (mn : Moderate u fun i => n i) (hn : ∀ i, (D i).r ≤ n i) :
    DSeq.Tame T u (fun i => (D i).raise (hn i)) := by
  have hi := fun i => (D i).high
  have ab := fun i => (D i).mono (hn i)
  have e := m.hc.obj.here.E (m.mb mn) (fun i => (hi i).mono (ab i))
  have up : DSeq.Tame T u (fun i => (D i).up (hn i)) :=
    .coreMap m.A e (m.hc.obj.here.inc (m.mb m.mr) (m.mb mn) hi ab)
  have c := m.hF.columns P m.ms (m.mb m.mr) (m.mb mn) hi ab
  have p := m.hc.obj.mixParts P m.ms (m.mb m.mr) (m.mb mn)
  exact .comp (.coreMap p e c)
    ((DSeq.Tame.id up.target).sub ((m.expn mn hn).comp (m.hub.center.comp up)))

lemma width (x : ∀ i, (D i).Γ.ι)
    (mx : Moderate u fun i => (D i).Γ.d (x i)) :
    Moderate u (fun i => (D i).layout.width (x i)) :=
  (m.mr.int_max mx.int_neg).congr fun i => by rw [(D i).layout.width_eq]

lemma col_none :
    DSeq.Tame T u (fun i => (D i).col none) := by
  exact (DSeq.Tame.id (.core m.A)).congr fun i => (D i).col_none.symm

lemma col_some (x : ∀ i, ((D i).L.restr (D i).Head).ι)
    (mx : Moderate u fun i => (D i).Γ.d (some (x i))) :
    DSeq.Tame T u (fun i => (D i).col (some (x i))) := by
  have mw := m.width _ mx
  exact ((DSeq.Tame.ιCore m.L (fun i => (x i).1) mx).comp
    ((m.get mw).comp (m.raise mw (fun i => (D i).layout.width_ge _)))).congr fun i =>
      by rw [Setup.col]

lemma col (x : ∀ i, (D i).Γ.ι)
    (mx : Moderate u fun i => (D i).Γ.d (x i)) :
    DSeq.Tame T u (fun i => (D i).col (x i)) := by
  let goal {J : Type} (r : J → I) (y : ∀ j, (D (r j)).Γ.ι) : Prop :=
    DSeq.Tame T (fun j => u (r j)) (fun j => (D (r j)).col (y j))
  apply DSeq.Tame.glue (fun i => x i = none)
  · have e : (fun i : {i // x i = none} => x i.val) = (fun _ => none) :=
      funext (fun i => i.2)
    change goal Subtype.val (fun i => x i.val)
    rw [e]
    exact (m.test Subtype.val (.refl _)).col_none
  · choose y hy using fun i : {i // ¬x i = none} => Option.ne_none_iff_exists'.mp i.2
    change goal Subtype.val (fun i => x i.val)
    rw [funext hy]
    exact (m.test Subtype.val (.refl _)).col_some y
      ((mx.comp Subtype.val).congr fun i => by rw [hy i])

lemma enter : DSeq.Tame T u (fun i => (D i).enter) := by
  apply DSeq.Tame.of_cols m.Γ m.L (.of_drop m.mr (fun i => (D i).shell.model.incl_drop))
  intro J w r e x mx
  have m' := m.test r e
  exact ((m'.col x mx).comp (m'.expn (m'.width x mx)
    (fun i => (D (r i)).layout.width_ge _))).congr fun i => ((D (r i)).ι_enter _).symm

lemma tame : Model.Tame T h u (fun i => (D i).shell.model) where
  coords := m.hc
  ms := m.ms
  ma := m.ma
  mH := m.mr
  incl := m.enter
  ret := m.hub.ret
  proj := m.hub.projection P m.enter
  sec := m.hub.sec P
  generators _ _ r e x mx :=
    ((m.test r e).col x mx).get (fun _ => ()) (fun _ => ()) (.const _ (0:ℤ)) (.const _ (0:ℤ))

end Bounded

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.make_model_builder (P : Pack C) :
    Nonempty (Model.Builder V C P) :=
  ⟨⟨fun {X} c F s a hs => (⟨X,c,F,s,a,hs⟩ : Setup V P).shell,
    fun hc hF ms ma _ => Bounded.tame ⟨hc,hF,ms,ma⟩⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Loom
