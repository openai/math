module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.SupportSys
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame

/-!
# Support on wide systems

Single-point support in a subring on all pieces and operations. This
gives tameness with respect to the support-only system.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide

open CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Type*} [Ring R] {V : Type}

structure Splitting.Over {A B D : Raw R} {f : A ⟶ B} {g : B ⟶ D}
    (splt : Splitting f g) (S : Subring R) : Prop where
  r : splt.r.over S
  s : splt.s.over S

structure Band.Over (X : Band (Raw R)) (S : Subring R) : Prop where
  B (k l) : (X.B k l).over S
  tr {k l k' l'} (hk : k' ≤ k) (hl : l' ≤ l) : (X.tr hk hl).over S

structure Band.Frame.Over {X : Band (Raw R)} (F : X.Frame) (S : Subring R) : Prop where
  obj : X.Over S
  split {k l m} (hk : k ≤ l) (hl : l ≤ m) : (F.split hk hl).Over S

structure Band.Hom.Over {X Y : Band (Raw R)} (f : X ⟶ Y) (S : Subring R) : Prop where
  app {k l k' l'} (hk : f.Allows k k') (hl : f.Allows l l') :
    (f.app hk hl).over S

structure Over (X : Wide V (Raw R)) (S : Subring R) : Prop where
  E {a} (ha : X.High a) : (X.E a).over S
  band (v) : (X.band v).Over S
  inc {a b} (ha : X.High a) (hab : a ≤ b) : (X.inc ha hab).over S
  read {a k} (v l) (ha : X.High a) (hk : k ≤ -a v) : (X.read v l ha hk).over S

structure Frame.Over {X : Wide V (Raw R)} (F : X.Frame) (S : Subring R) : Prop where
  obj : X.Over S
  band (v) : (F.band v).Over S
  bump {v a b} (ha : X.High a) (hab : Bump v a b) : (F.bump ha hab).Over S
  detect {v a b} (ha : X.Low a) (hb : X.High b) (hab : Bump v a b) :
    (F.detect ha hb hab).retraction.over S

structure Hom.Over {X Y : Wide V (Raw R)} (f : X ⟶ Y) (S : Subring R) : Prop where
  localMap (v) : (f.localMap v).Over S
  onE {a b} (ha : X.High a) (hb : Y.High b) (hab : f.Allows a b) :
    (f.onE ha hb hab).over S

variable {S T : Subring R}

lemma Splitting.Over.mono {A B D : Raw R} {f : A ⟶ B} {g : B ⟶ D}
    {splt : Splitting f g} (h : splt.Over S) (e : S ≤ T) : splt.Over T :=
  ⟨fun a b => e (h.r a b), fun a b => e (h.s a b)⟩

namespace Band
variable {X Y : Band (Raw R)} {F : X.Frame} {f : X ⟶ Y}

lemma Over.mono (h : X.Over S) (e : S ≤ T) : X.Over T :=
  ⟨fun _ _ a b => e (h.B _ _ a b), fun hk hl a b => e (h.tr hk hl a b)⟩

lemma Frame.Over.mono (h : F.Over S) (e : S ≤ T) : F.Over T :=
  ⟨h.obj.mono e, fun hk hl => (h.split hk hl).mono e⟩

lemma Hom.Over.mono (h : f.Over S) (e : S ≤ T) : f.Over T :=
  ⟨fun hk hl a b => e (h.app hk hl a b)⟩

end Band

section
variable {X Y : Wide V (Raw R)} {F : X.Frame} {f : X ⟶ Y}

lemma Over.mono (h : X.Over S) (e : S ≤ T) : X.Over T :=
  ⟨fun ha a b => e (h.E ha a b),
   fun v => (h.band v).mono e,
   fun ha hab a b => e (h.inc ha hab a b),
   fun v l ha hk a b => e (h.read v l ha hk a b)⟩

lemma Frame.Over.mono (h : F.Over S) (e : S ≤ T) : F.Over T :=
  ⟨h.obj.mono e, fun v => (h.band v).mono e,
    fun ha hab => (h.bump ha hab).mono e,
    fun ha hb hab a b => e (h.detect ha hb hab a b)⟩

lemma Hom.Over.mono (h : f.Over S) (e : S ≤ T) : f.Over T :=
  ⟨fun v => (h.localMap v).mono e,
    fun ha hb hab a b => e (h.onE ha hb hab a b)⟩

end

variable {I : Type} {u : I → ℝ}

lemma Splitting.Tame.of_over {A B D : I → Raw R} {f : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ D i}
    {splt : ∀ i, Splitting (f i) (g i)} (H : ∀ i, (splt i).Over S) :
    Tame (Raw.supportSys S) u splt :=
  ⟨fun i => (H i).r, fun i => (H i).s⟩

namespace Band
variable {X Y : I → Band (Raw R)} {F : ∀ i, (X i).Frame} {f : ∀ i, X i ⟶ Y i}

lemma Tame.of_over (H : ∀ i, (X i).Over S) : Tame (Raw.supportSys S) u X :=
  fun _ _ _ _ =>
    ⟨fun _ _ _ => (H _).B _ _, fun _ _ _ _ hk hl i => (H _).tr (hk i) (hl i)⟩

lemma Frame.Tame.of_over (H : ∀ i, (F i).Over S) : Tame (Raw.supportSys S) u F :=
  fun _ _ r e =>
    ⟨Band.Tame.of_over (fun i => (H i).obj) r e,
     fun _ _ _ hk hl => .of_over (fun i => (H _).split (hk i) (hl i))⟩

lemma MapTame.of_over (H : ∀ i, (f i).Over S) : MapTame (Raw.supportSys S) u f :=
  fun _ _ _ _ => ⟨fun _ _ _ _ hk hl i => (H _).app (hk i) (hl i)⟩

end Band

section
variable {h : V → ℝ} {X Y : I → Wide V (Raw R)} {F : ∀ i, (X i).Frame}
  {f : ∀ i, X i ⟶ Y i}

lemma Tame.of_over (H : ∀ i, (X i).Over S)
    (hc : Moderate u (fun i => (X i).ceil)) (hf : Moderate u (fun i => (X i).floor)) :
    Tame (Raw.supportSys S) h u X :=
  fun _ _ r e =>
    ⟨(hc.comp r).mono e, (hf.comp r).mono e,
      fun _ ha i => (H _).E (ha i),
      fun _ => (Band.Tame.of_over (fun i => (H (r i)).band _)).here,
      fun _ _ ha hab i => (H _).inc (ha i) (hab i),
      fun _ _ _ _ ha hk i => (H _).read _ _ (ha i) (hk i)⟩

lemma Frame.Tame.of_over (H : ∀ i, (F i).Over S)
    (hc : Moderate u (fun i => (X i).ceil)) (hf : Moderate u (fun i => (X i).floor)) :
    Tame (Raw.supportSys S) h u F :=
  fun _ _ r e =>
    ⟨Wide.Tame.of_over (fun i => (H i).obj) hc hf r e,
     fun _ => (Band.Frame.Tame.of_over (fun i => (H (r i)).band _)).here,
     fun _ _ _ ha hab => .of_over (fun i => (H _).bump (ha i) (hab i)),
     fun _ _ _ ha hb hab i => (H _).detect (ha i) (hb i) (hab i)⟩

lemma MapTame.of_over (H : ∀ i, (f i).Over S) : MapTame (Raw.supportSys S) h u f :=
  fun _ _ r _ =>
    ⟨fun _ => (Band.MapTame.of_over (fun i => (H (r i)).localMap _)).here,
     fun _ _ ha hb hab i => (H _).onE (ha i) (hb i) (hab i)⟩

end

variable {h : V → ℝ}

namespace Band
variable {X Y : Band (Raw R)} {F : X.Frame} {f : X ⟶ Y}

lemma Over.tame (H : X.Over S) :
    Tame (Raw.supportSys S) u (fun _ => X) :=
  .of_over (fun _ => H)

lemma Frame.Over.tame (H : F.Over S) :
    Frame.Tame (Raw.supportSys S) u (fun _ => F) :=
  .of_over (fun _ => H)

lemma Hom.Over.tame (H : f.Over S) :
    MapTame (Raw.supportSys S) u (fun _ => f) :=
  .of_over (fun _ => H)

end Band

section
variable {X Y : Wide V (Raw R)} {F : X.Frame} {f : X ⟶ Y}

lemma Over.tame (H : X.Over S) :
    Tame (Raw.supportSys S) h u (fun _ => X) :=
  .of_over (fun _ => H) (.const ..) (.const ..)

lemma Frame.Over.tame (H : F.Over S) :
    Frame.Tame (Raw.supportSys S) h u (fun _ => F) :=
  .of_over (fun _ => H) (.const ..) (.const ..)

lemma Hom.Over.tame (H : f.Over S) :
    MapTame (Raw.supportSys S) h u (fun _ => f) :=
  .of_over (fun _ => H)

end


namespace Band

lemma Hom.Over.of_test {X Y : Band (Raw R)} {f : X ⟶ Y}
    (H : MapTest (Raw.supportSys S) (fun _ : Unit => 0) (fun _ => f)) : f.Over S :=
  ⟨fun hk hl => H.app (.const ..) (.const ..) (.const ..) (.const ..)
    (fun _ => hk) (fun _ => hl) ()⟩

lemma MapTame.over {X Y : I → Band (Raw R)} {f : ∀ i, X i ⟶ Y i}
    (H : MapTame (Raw.supportSys S) u f) (i : I) : (f i).Over S :=
  .of_test (H (fun _ => i) (.const ..))

end Band

lemma Hom.Over.of_test {X Y : Wide V (Raw R)} {f : X ⟶ Y}
    (H : MapTest (Raw.supportSys S) h (fun _ : Unit => 0) (fun _ => f)) : f.Over S :=
  ⟨fun _ => .of_test (H.localMap (.const ..)),
   fun ha hb hab => H.onE (.const ..) (.const ..)
     (fun _ => ha) (fun _ => hb) (fun _ => hab) ()⟩

lemma MapTame.over {X Y : I → Wide V (Raw R)} {f : ∀ i, X i ⟶ Y i}
    (H : MapTame (Raw.supportSys S) h u f) (i : I) : (f i).Over S :=
  .of_test (H (fun _ => i) (.const ..))

variable [Nontrivial V] {X Y : Wide V (Raw R)} {F : X.Frame} {G : Y.Frame} {f : X ⟶ Y}

lemma Hom.Over.of_onE (hF : F.Over S) (hG : G.Over S)
    (test : ∀ a (ha : X.High a), ∃ (b : Pole V) (hb : Y.High b) (hab : f.Allows a b),
      (f.onE ha hb hab).over S) : f.Over S := by
  refine of_test (h := 0) (MapTest.of_tests hF.tame hG.tame ?_)
  intro a _ ha
  obtain ⟨b, hb, hab, e⟩ := test _ (ha ())
  exact ⟨fun _ => b, .const .., fun _ => hb, fun | () => hab, fun | () => e⟩

lemma Hom.Over.of_cofinal (hF : F.Over S) (hG : G.Over S)
    (test : ∀ c, ∃ (a b : Pole V) (ha : X.High a) (hb : Y.High b) (hab : f.Allows a b),
      c ≤ a ∧ (f.onE ha hb hab).over S) : f.Over S := by
  refine of_onE hF hG fun c hc => ?_
  obtain ⟨a,b,ha,hb,hab,hca,e⟩ := test c
  exact ⟨b,hb,hab.mono hca le_rfl, by simpa only [inc_onE] using (hF.obj.inc hc hca).comp e⟩

lemma Hom.Over.comp {Z : Wide V (Raw R)} {H : Z.Frame} {g : Y ⟶ Z}
    (hf : f.Over S) (hg : g.Over S) (hF : F.Over S) (hH : H.Over S) : Over (f ≫ g) S := by
  refine of_onE hF hH fun a ha => ?_
  obtain ⟨b,hb,hab,_⟩ := f.both_high f a
  obtain ⟨c,hc,hbc,_⟩ := g.both_high g b
  exact ⟨c,hc,hab.comp hbc, by
    simpa only [onE_onE] using (hf.onE ha hb hab).comp (hg.onE hb hc hbc)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide
