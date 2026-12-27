module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Extend.Checked
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Null
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Opposite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.WindowBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.MultiExt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Flexible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps

/-!
# Restricting ordinary systems to packet-null seams

We choose an arc system recovering the null deck in section positions
(as a curried functor in seams). This provides a common source for
working after any coefficient change. We can compare extension data
on systems which have been realized through different coefficient changes
or different blocks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Extend
open P2 Rect
attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] {I : Type}

abbrev Deck (I : Type) (C : Type*) [Category* C] :=
  Net (NS I Seam) (Net (I → Pole) C)

/-- Restrict to sections, for systems over null seams. -/
@[instance_reducible]
def secs (A : Sys I C) : Deck I C :=
  A ⋙ (Functor.whiskeringLeft _ _ _).obj sections_mono.functor

section Root

variable [Preadditive C] [Finite I]

/-- Obtaining a healthy system from section data. -/
theorem root (V : Deck I C)
    (box : ∀ s, BoxLaw s.val.offset (V.obj s))
    (sec : ∀ s t (h : s ≤ t) a, IsSplitMono ((V.go h).app a))
    (obs : ∀ s t (h : s ≤ t), ObsSplit s.val.offset t.val.offset (V.go h)) :
    ∃ A, secs A = V ∧ Healthy A := by
  obtain ⟨A,e,arc⟩ : ∃ A, secs A = V ∧ ∀ s, ArcLaw s.val.offset (A.obj s) := by
    let z (s : NS I Seam) i : Zoom Pole (s.val.offset i) := Classical.ofNonempty
    refine ⟨prolongFamily V box z, ?_, fun s => (box s).prolong_arc (z s)⟩
    refine Functor.eq_of_go (fun s => (box s).prolong_secs (z s)) fun {s t} h => ?_
    ext a
    rw [NatTrans.comp_app,NatTrans.comp_app,eqToHom_app,eqToHom_app]
    exact (Category.comp_id _).trans
      (((box s).prolongNat_sections (box t) (z s) (z t) (V.go h) a).trans
        (Category.id_comp _).symm)
  subst V
  refine ⟨A,rfl,arc,fun h a => sec _ _ h a,?_⟩
  intro s t h a
  apply obs s t h (A.go h) _ a
  exact ⟨arc s,arc t, Iso.refl _, Iso.refl _, (Category.comp_id _).trans (Category.id_comp _).symm⟩

open SharedCat

omit [Finite I] in
/-- Both image laws give all checks for a system in a test. -/
theorem all_checks_of_image {D : Type*} [Category* D] [Abelian D]
    [SubobjectComplete D] [SubobjectComplete Dᵒᵖ]
    (A : Sys I D) (ok : Healthy A) (V : Deck I D) (e : secs A = V)
    (img : ∀ s t (h : s ≤ t), ImageLaw (V.go h) (t.val - s.val))
    (dual : ∀ s t (h : s ≤ t), DualImageLaw s.val.offset t.val.offset (V.go h)
      (t.val - s.val)) :
    AllChecks A := by
  subst V
  refine AllChecks.of_image ok img fun s t h => dual s t h (A.go h) ?_
  exact ⟨ok.arc s,ok.arc t, Iso.refl _, Iso.refl _,
    (Category.comp_id _).trans (Category.id_comp _).symm⟩

end Root

section Graft

open P2.Realization

@[instance_reducible]
def keyed (s : NS I Seam) (p : I → Pole) : NT I :=
  ⟨⟨p,s.val⟩,s.property⟩

@[instance_reducible]
def deckGrid (V : NT I ⥤ C) : Deck I C :=
  grid V keyed (fun h k => ⟨k,h⟩)

def deckGridIso {V V' : NT I ⥤ C} (e : V ≅ V') :
    deckGrid V ≅ deckGrid V' := by
  let fix (s : NS I Seam) : (I → Pole) ⥤ NT I :=
    Monotone.functor (f := keyed s) (fun _ _ k => ⟨k,le_rfl⟩)
  refine NatIso.ofComponents (fun s => Functor.isoWhiskerLeft (fix s) e) ?_
  intro s t h
  exact NatTrans.ext (funext fun p => e.hom.naturality
    (homOfLE (show keyed s p ≤ keyed t p from ⟨le_rfl,h.le⟩)))

def layersOf (A : Sys I C) (F : Twist I Pole Seam ⥤ C)
    (e : deckGrid (includePred Twist.Null ⋙ F) ≅ secs A) : Layers F where
  arc := A
  iso s := e.app s
  comm h a := NatTrans.congr_app (e.hom.naturality (homOfLE h)) a

end Graft
end BSD.P3.Extend

namespace BSD.P2.Realization.RectBridge
open Log Rect P3 Extend

attribute [local instance 2000] Preorder.smallCategory

variable (R : Realization) [R.World] {I : Type} [Finite I]
  (B : AxBlock ℝ I)

abbrev Base (R : Realization) {I : Type} (B : AxBlock ℝ I) :=
  RawOver (R.palette B.s)

/-- Integral supported system on null seams. -/
structure Root (A : Sys I (Base R B)) : Prop where
  eq_grid : secs A = R.nullGrid B
  healthy : Healthy A

private theorem supported_obs :
    ∀ s t (h : s ≤ t), ObsSplit s.val.offset t.val.offset
      ((hereWin .full R.frameNull.toScalarCore B.k).go h) := by
  exact fun _ _ h => R.nullLaw.obs' B.k h

theorem exists_root : ∃ A, Root R B A := by
  obtain ⟨A,e,g⟩ := root (hereWin .full R.frameNull.toScalarCore B.k)
    (R.nullLaw.window.here B.k)
    (by
      intro s t h a
      change IsSplitMono (R.frameNull.hereMap (winKey_on (d := .full) (s := s.val) B.k s.property a)
          (winKey_on (d := .full) (s := t.val) B.k t.property a)
        (winKey_mono B.k h le_rfl))
      infer_instance)
    (supported_obs R B)
  let F := RawOver.enlarge (R.palette.mono B.range_subset)
  exact ⟨_, congrArg (post · F) e, g.post F⟩

variable {R B}

namespace Root
variable {A : Sys I (Base R B)}

/-- Anchor tests in all finite realizations. -/
theorem all_checks (h : Root R B A) (m : TestIndex) :
    AllChecks (post A (RawOver.forget _ ⋙ R.tests.eval m)) :=
  all_checks_of_image _ (h.healthy.post _) (nullTest R.frameNull (R.tests.eval m) B.k)
    (congrArg (post · (RawOver.forget _ ⋙ R.tests.eval m)) h.eq_grid)
    (fun _ _ le => (R.nullOutputs m).image B.k le)
    (fun _ _ le => (R.nullOutputs m).dual B.k le)

end Root

variable (R B) {C : Type*} [Category* C]

/-- Witness that a diagram over twists has the null restriction
and exactness needed for seam extension. The coefficient functor L
also specifies how to carry the arc systems. -/
structure Shadow (F : Twist I Pole Seam ⥤ C) (L : Base R B ⥤ C) : Prop where
  null : Nonempty (includePred Twist.Null ⋙ F ≅ R.nullDeck B ⋙ L)
  mono : Inclusions F
  pullback : SeamPullbacks F

namespace Shadow
variable {R B} {F : Twist I Pole Seam ⥤ C} {L : Base R B ⥤ C}

theorem layers (h : Shadow R B F L) {A : Sys I (Base R B)} (root : Root R B A) :
    ∃ lay : Layers F, lay.arc = post A L := by
  obtain ⟨e⟩ := h.null
  let eq : secs (post A L) = deckGrid (R.nullDeck B ⋙ L) :=
    congrArg (post · L) root.eq_grid
  exact ⟨layersOf _ _ (deckGridIso e ≪≫ eqToIso eq.symm), rfl⟩

theorem map (h : Shadow R B F L) {D : Type*} [Category* D]
    (G : C ⥤ D) [PreservesFiniteLimits G] :
    Shadow R B (F ⋙ G) (L ⋙ G) where
  null := h.null.map fun e => Functor.isoWhiskerRight e G
  mono _ _ le := by
    have := h.mono le
    change Mono (G.map (F.go le))
    infer_instance
  pullback y i j n a b ha hb sep := by
    obtain ⟨z,k,l,pb⟩ := h.pullback y i j n a b ha hb sep
    exact ⟨z,k,l,pb.map G⟩

variable [Abelian C] [L.Additive]

/-- Restriction along rectangles is faithful, even comparing
different blocks or realizations. -/
theorem faithful (h : Shadow R B F L)
    {B' : AxBlock ℝ I} {F' : Twist I Pole Seam ⥤ C} {L' : Base R B' ⥤ C} [L'.Additive]
    (h' : Shadow R B' F' L') :
    RectFaithful F F' := by
  obtain ⟨A,r⟩ := exists_root R B
  obtain ⟨A',r'⟩ := exists_root R B'
  obtain ⟨x,e⟩ := h.layers r
  obtain ⟨x',e'⟩ := h'.layers r'
  have u : Healthy x.arc := e.symm ▸ r.healthy.post L
  have v : Healthy x'.arc := e'.symm ▸ r'.healthy.post L'
  intro J u₁ v₁; exact rect_faithful (u.law x) (v.law x') (u.epi x) h'.mono

/-- Given the test criterion for representable arcs, we have fullness. -/
theorem full (h : Shadow R B F L)
    (chk : ∀ A, Root R B A → Checked (post A L)) :
    RectFull F F := by
  obtain ⟨A,r⟩ := exists_root R B
  obtain ⟨x,e⟩ := h.layers r
  have u : Healthy x.arc := e.symm ▸ r.healthy.post L
  have v : Checked x.arc := e.symm ▸ chk A r
  intro J u₁ v₁
  exact rect_full (u.epi x) (obs_criterion x v) (u.law x) (u.law x)
    (sec_criterion x v) h.mono h.pullback
end Shadow

section Matrix

open SharedCat

theorem shadow_frame [Abelian C] [LinearOrder I]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    (X : Sh I (Twist I Pole Seam) C)
    (sh : ((atlas Pole).rays I Seam).IsSheaf X)
    (fr : IsFrame 0 0 ⊥ (RΓ X))
    (L : Base R B ⥤ C)
    (iso : includePred Twist.Null ⋙ P2.Γ X ≅ R.nullDeck B ⋙ L) :
    Shadow R B (P2.Γ X) L where
  null := ⟨iso⟩
  mono _ _ h := fr.mono_Γ sh _
  pullback y i j hij a b ha hb sep := by
    have := (fr.cartSq sh (.separated (s := ⟨a,ha⟩) (t := ⟨b,hb⟩) hij sep)).sections y
    exact ⟨_, (stepR _ _).le, (stepL y (seamCut i j ⟨a,ha⟩) (seamCut i j ⟨b,hb⟩)).le, this⟩

theorem shadow_frame_Z :
    Shadow R B (P2.Γ (R.frame.mat B)) (P2.reps _) := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  exact shadow_frame R B _ (R.frame.isSheaf B) (R.frame.frame_min B) _ (R.nullΓ B)

theorem shadow_frame_mod (m : ℕ) [NeZero m] :
    Shadow R B (P2.Γ ((R.framem m).mat B)) (R.reduceOver m B.s ⋙ P2.reps _) := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  exact shadow_frame R B _ ((R.framem m).isSheaf B) ((R.framem m).frame_min B) _
    (R.nullΓm m B)

end Matrix
end BSD.P2.Realization.RectBridge

namespace BSD.P3.Extend
variable {C : Type*} [Category* C]

attribute [local instance 2000] Preorder.smallCategory

private theorem TestKernel.trivial [HasZeroMorphisms C] {X Y : C} {I : Type*} {V : I → C}
    (hz : IsZero Y) {ι : X ⟶ Y} {test : ∀ i, Y ⟶ V i} : TestKernel ι test :=
  fun _ => ⟨fun _ => by rw [hz.eq_of_tgt ι 0, zero_comp], fun _ _ => ⟨0,hz.eq_of_tgt _ _⟩⟩

theorem AllChecks.trivial [Abelian C] {I : Type} (A : Sys I C)
    (hz : ∀ s a, IsZero ((A.obj s).obj a)) :
    AllChecks A where
  direct _ _ := TestKernel.trivial (hz _ _)
  dual _ _ := TestKernel.trivial (hz _ _).op

end BSD.P3.Extend

namespace BSD.P2.Realization.RectBridge
open Log Rect P3 Extend

attribute [local instance 2000] Preorder.smallCategory

variable (R : Realization) [R.World] {I : Type} [Finite I]
  (B : AxBlock ℝ I)

/-- Evaluation on cyclic coefficients. -/
abbrev testAt (m : ℕ) : Base R B ⥤ R.sat.RAb :=
  RawOver.forget _ ⋙ R.eval.obj (CoeffMod.cyc m)

namespace Root
variable {R B} {A : Sys I (Base R B)}

theorem all_at (h : Root R B A) (m : ℕ) [NeZero m] :
    AllChecks (post A (testAt R B m)) := by
  by_cases hm : m = 1
  · subst m
    apply AllChecks.trivial
    intro s a
    let X := (RawOver.forget _).obj ((A.obj s).obj a)
    have hz : IsZero (CoeffMod.cyc 1) := by
      rw [IsZero.iff_id_eq_zero]
      simpa using CoeffMod.char 1
    exact (R.eval.flip.obj X).map_isZero hz
  have := NeZero.ne m
  let k : TestIndex := ⟨m, by omega⟩
  exact (h.all_checks k).map_sub (h.healthy.post _) (R.testIn k) fun X S => by
    obtain ⟨T,hT⟩ := (R.ambient (X := X)).surjective S
    exact ⟨T, (R.ambient_fmap T).symm.trans hT⟩

theorem checked_mod (h : Root R B A) (m : ℕ) [NeZero m] :
    Checked (post A (R.reduceOver m B.s)) :=
  Checked.of_faithful (RawOver.evaluate _) (h.healthy.post _) (h.all_at m).checked

end Root

theorem frame_mod_full (m : ℕ) [NeZero m] :
    RectFull (P2.Γ ((R.framem m).mat B)) (P2.Γ ((R.framem m).mat B)) := by
  intro J u v
  exact (shadow_frame_mod R B m).full fun _ r =>
    (r.checked_mod m).map_full (P2.reps _)

end BSD.P2.Realization.RectBridge

namespace BSD.P2.Realization.RectBridge

open Log SharedCat P3

variable (R : Realization) [R.World] {D : Type*} [Category* D] [Abelian D]
  {I : Type} [Finite I] (m : ℕ) [NeZero m] (B : AxBlock ℝ I)

theorem rect_faithful_mod (L L' : Obj (RawOver (R.paletteMod m B.s)) ⥤ D)
    [PreservesFiniteLimits L] [PreservesFiniteLimits L'] :
    RectFaithful (P2.Γ ((R.framem m).mat B) ⋙ L) (P2.Γ ((R.framem m).mat B) ⋙ L') := by
  have := L.additive_of_preserves_binary_products
  have := L'.additive_of_preserves_binary_products
  intro J u v; exact ((shadow_frame_mod R B m).map L).faithful ((shadow_frame_mod R B m).map L')

theorem rect_bijective_mod (d : I → Pole) :
    Function.Bijective (Sat.rect (F := P2.Γ ((R.framem m).mat B))
      (G := P2.Γ ((R.framem m).mat B)) (d := d)) :=
  ⟨RectFaithful.sat (by
      intro J u v; exact (shadow_frame_mod R B m).faithful (shadow_frame_mod R B m)) d,
    RectFull.sat (by intro J u v; exact frame_mod_full R B m) d⟩

end BSD.P2.Realization.RectBridge

end OAI.NumberTheory.BirchSwinnertonDyer
