module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Reach

/-!
## Testing tame action and composing tame maps

It suffices to test the action on high sections up to an arbitrary
moderate output enlargement. With a tame fee, one local band suffices.
-/

@[expose] public section
noncomputable section

universe v u₀

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P4.Wide

variable {V I J : Type} {C : Type u₀} [Category.{v} C] [Preadditive C]
variable (T : TameSys C) (h : V → ℝ) (u : I → ℝ)

variable {T h u} [T.Law]

variable {X Y Z : I → Wide V C}
variable {F : ∀ i, (X i).Frame} {G : ∀ i, (Y i).Frame} {H : ∀ i, (Z i).Frame}
variable {f p : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
variable {s t : I → Fee V}

theorem Fee.Test.mul (hs : Fee.Test h u s) (ht : Fee.Test h u t) :
    Fee.Test h u (fun i => s i * t i) :=
  ⟨fun ma => (hs.pay (ht.pay ma)).congr (by simp),
    fun mb => Fee.small_back (ht.back (hs.back mb)) fun _ => by
      rw [Fee.mul_pay]
      exact (Fee.pay_mono le_rfl (Fee.back_le _ _)).trans (Fee.back_le _ _)⟩

variable [Nontrivial V]
open Hom

namespace MapTest

/-- Test at all moderately sized high sections, allowing arbitrary
moderate output enlargement. -/
theorem of_tests (hF : Frame.Tame T h u F) (hG : Frame.Tame T h u G)
    (test : ∀ {a}, SmallPole h u a → ∀ ha : ∀ i, (X i).High (a i),
      ∃ b, SmallPole h u b ∧
        ∃ (hb : ∀ i, (Y i).High (b i)) (hab : ∀ i, (f i).Allows (a i) (b i)),
        T.GoodMap u (fun i => (f i).onE (ha i) (hb i) (hab i))) :
    MapTest T h u f where
  onE {a b} ma mb ha hb hab := by
    obtain ⟨d,md,hd,had,good⟩ := test ma ha
    let v := Classical.arbitrary V
    refine ((good.comp (hG.obj.here.inc md (mb.sup md) hd (fun _ => le_sup_right))).comp
      (hG.pull (v := fun _ => v) (Moderate.const ..) mb (mb.sup md)
        hb (fun _ => le_sup_left))).congr fun i => ?_
    rw [onE_inc, ← (f i).onE_inc _ (hb i) (hab i) le_sup_left,
        Category.assoc, SplitMono.id, Category.comp_id]
  localMap {v} mv := by
    refine ⟨fun {k l k' l'} mk ml mk' ml' hk hl => ?_⟩
    obtain ⟨a,ma,_,ha,ea,s,gs⟩ := hF.exists_lift mv mk ml (Moderate.const _ 0)
    obtain ⟨b,mb,hb,hab,good⟩ := test ma ha
    have mi := mk'.min (mb.eval v).neg
    refine (((gs.comp (good.comp
      (hG.obj.here.read mv mb mi ml' hb (fun _ => inf_le_right)))).comp
      ((hG.band mv).suffix mk' ml' mi (fun _ => inf_le_left)))).congr fun i => ?_
    rw [← (f i).read_app' (ha i) (hb i) (hab i) (v i) (ea i).le inf_le_right
      ((hk i).mono le_rfl inf_le_left) (hl i),
      (s i).id_assoc, ← ((f i).localMap _).app_tr (hk i) (hl i) inf_le_left le_rfl,
      Category.assoc, SplitMono.id, Category.comp_id]

theorem of_strict (hF : Frame.Tame T h u F) (hG : Frame.Tame T h u G)
    (ef : ∀ i, (f i).Fits 1) {q} (mq : Moderate u q)
    (test : ∀ {a}, SmallPole h u a → (∀ i, q i ≤ deg (a i)) →
      ∀ (ha : ∀ i, (X i).High (a i)) (ha' : ∀ i, (Y i).High (a i)),
        T.GoodMap u (fun i => (f i).onE (ha i) (ha' i) ((ef i).refl _))) :
    MapTest T h u f := by
  refine of_tests hF hG fun ma ha => ?_
  let v := Classical.arbitrary V
  have mb := ma.raiseTo (mq.max hG.obj.here.ceil)
    (v := fun _ => v) (Moderate.const ..)
  refine ⟨_,mb, fun _ => le_sup_right.trans (raiseTo_deg ..),
    fun i => (ef i).le (raiseTo_bump ..).le, ?_⟩
  exact ((hF.obj.here.inc ma mb ha (fun _ => (raiseTo_bump ..).le)).comp
    (test mb (fun _ => le_sup_left.trans (raiseTo_deg ..))
      (fun i => (ha i).mono (raiseTo_bump ..).le) _)).congr fun _ => inc_onE ..

/-- Given a bill, one local band suffices. It may even vary with i. -/
theorem of_one (hF : Frame.Tame T h u F) (hG : Frame.Tame T h u G)
    (ht : Fee.Test h u t) (ef : ∀ i, (f i).Fits (t i))
    {v : I → V} (mv : Moderate u (fun i => h (v i)))
    (hv : Band.MapTest T u (fun i => (f i).localMap (v i))) :
    MapTest T h u f := by
  refine of_tests hF hG fun {a} ma ha => ?_
  let b (i) := raiseTo (Y i).ceil ((t i).pay (a i)) (v i)
  have mb : SmallPole h u b := (ht.pay ma).raiseTo hG.obj.here.ceil mv
  have hb (i) : (Y i).High (b i) := raiseTo_deg ..
  have hab (i) : (f i).Allows (a i) (b i) := (ef i).allows (raiseTo_bump ..).le
  refine ⟨_,mb,hb,hab,?_⟩
  have mc := mb.lowerTo hG.obj.here.floor mv
  have mk := (ma.eval v).neg
  have ml' := (mc.eval v).neg
  have ml := (ht.toll mv).far ml'
  refine (((hF.obj.here.read mv ma mk ml ha (fun _ => le_rfl)).comp
    (hv.app mk ml (mb.eval v).neg ml' (fun i => hab i _)
      (fun i => (ef i _).allows (Toll.le_far ..)))).comp
    (hG.here.detect mv mc mb (fun _ => lowerTo_deg ..) hb (fun _ => lowerTo_bump ..))).congr
      fun i => ?_
  rw [(f i).read_app _ (hb i) (hab i), Category.assoc, SplitMono.id, Category.comp_id]

theorem of_band (hF : Frame.Tame T h u F) (hG : Frame.Tame T h u G)
    (ht : Fee.Test h u t) (ef : ∀ i, (f i).Fits (t i))
    (v : V) (hv : Band.MapTest T u (fun i => (f i).localMap v)) :
    MapTest T h u f :=
  of_one hF hG ht ef (v := fun _ => v) (Moderate.const ..) hv

theorem id (hF : Frame.Tame T h u F) : MapTest T h u (fun i => 𝟙 (X i)) :=
  of_tests hF hF fun ma ha => ⟨_,ma,ha, fun _ => Allows.id _ le_rfl,
    (hF.obj.here.E ma ha).id.congr fun _ => (onE_id_self ..).symm⟩

theorem zero : MapTest T h u (fun i => (0 : X i ⟶ Y i)) where
  localMap _ := Band.MapTest.zero
  onE _ _ _ _ _ := TameSys.GoodMap.zero.congr fun _ => (onE_zero ..).symm

theorem neg (hf : MapTest T h u f) : MapTest T h u (fun i => -f i) where
  localMap mv := (hf.localMap mv).neg
  onE ma mb ha hb hab :=
    (hf.onE ma mb ha hb (fun i => by simpa using (hab i).neg)).neg.congr
      fun _ => (onE_neg ..).symm

theorem comp (hf : MapTest T h u f) (hg : MapTest T h u g)
    (hF : Frame.Tame T h u F) (hH : Frame.Tame T h u H)
    (hs : Fee.Test h u s) (ht : Fee.Test h u t)
    (ef : ∀ i, (f i).Fits (s i)) (eg : ∀ i, (g i).Fits (t i)) :
    MapTest T h u (fun i => f i ≫ g i) :=
  let v := Classical.arbitrary V
  have mv := Moderate.const u (h v)
  of_band hF hH (ht.mul hs) (fun i => (ef i).comp (eg i)) v
    ((hf.localMap mv).comp (hg.localMap mv) (hF.band mv) (hH.band mv)
      (hs.toll mv) (ht.toll mv) (fun _ => ef _ _) (fun _ => eg _ _))

theorem add (hf : MapTest T h u f) (hp : MapTest T h u p)
    (hF : Frame.Tame T h u F) (hG : Frame.Tame T h u G)
    (ht : Fee.Test h u t)
    (ef : ∀ i, (f i).Fits (t i)) (ep : ∀ i, (p i).Fits (t i)) :
    MapTest T h u (fun i => f i + p i) :=
  let v := Classical.arbitrary V
  have mv := Moderate.const u (h v)
  of_band hF hG ht (fun i => (ef i).add (ep i)) v
    ((hf.localMap mv).add (hp.localMap mv) (hF.band mv) (hG.band mv)
      (ht.toll mv) (fun _ => ef _ _) (fun _ => ep _ _))

theorem sum (hF : Frame.Tame T h u F) (hG : Frame.Tame T h u G)
    {K : I → Type} [∀ i, Fintype (K i)] {f : ∀ i, K i → (X i ⟶ Y i)}
    (hc : Moderate u (fun i => Fintype.card (K i)))
    (hf : MapTest T h (fun j : Sigma K => u j.1) (fun j => f j.1 j.2))
    (ht : Fee.Test h u t) (ef : ∀ i j, (f i j).Fits (t i)) :
    MapTest T h u (fun i => ∑ j, f i j) := by
  let v := Classical.arbitrary V
  have mv := Moderate.const u (h v)
  refine of_band hF hG ht (fun i => Fits.sum _ _ (ef i)) v ?_
  simp only [localMap_sum]
  exact Band.MapTest.sum (hF.band mv) (hG.band mv) hc
    (hf.localMap (mv.comp Sigma.fst)) (ht.toll mv) (fun _ _ => ef _ _ _)

end MapTest

namespace MapTame

omit [T.Law] [Nontrivial V] in
theorem congr (hf : MapTame T h u f) (e : ∀ i, f i = p i) : MapTame T h u p := funext e ▸ hf

theorem of_one (hF : Frame.Tame T h u F) (hG : Frame.Tame T h u G)
    (ht : Fee.Tame h u t) (ef : ∀ i, (f i).Fits (t i))
    {v : I → V} (mv : Moderate u (fun i => h (v i)))
    (hv : Band.MapTame T u (fun i => (f i).localMap (v i))) :
    MapTame T h u f :=
  fun _ _ r e => MapTest.of_one ((hF.reindex r).mono e) ((hG.reindex r).mono e)
    (ht r e) (fun _ => ef _) ((mv.comp r).mono e) (hv r e)

theorem id (hF : Frame.Tame T h u F) : MapTame T h u (fun i => 𝟙 (X i)) :=
  fun _ _ r e => MapTest.id ((hF.reindex r).mono e)

theorem zero : MapTame T h u (fun i => (0 : X i ⟶ Y i)) :=
  fun _ _ _ _ => MapTest.zero

theorem neg (hf : MapTame T h u f) : MapTame T h u (fun i => -f i) :=
  fun _ _ r e => (hf r e).neg

theorem comp (hf : MapTame T h u f) (hg : MapTame T h u g)
    (hF : Frame.Tame T h u F) (hH : Frame.Tame T h u H)
    (hs : Fee.Tame h u s) (ht : Fee.Tame h u t)
    (ef : ∀ i, (f i).Fits (s i)) (eg : ∀ i, (g i).Fits (t i)) :
    MapTame T h u (fun i => f i ≫ g i) :=
  fun _ _ r e => (hf r e).comp (hg r e) ((hF.reindex r).mono e)
    ((hH.reindex r).mono e) (hs r e) (ht r e) (fun _ => ef _) (fun _ => eg _)

theorem add (hf : MapTame T h u f) (hp : MapTame T h u p)
    (hF : Frame.Tame T h u F) (hG : Frame.Tame T h u G)
    (ht : Fee.Tame h u t)
    (ef : ∀ i, (f i).Fits (t i)) (ep : ∀ i, (p i).Fits (t i)) :
    MapTame T h u (fun i => f i + p i) :=
  fun _ _ r e => (hf r e).add (hp r e) ((hF.reindex r).mono e)
    ((hG.reindex r).mono e) (ht r e) (fun _ => ef _) (fun _ => ep _)

theorem sub (hf : MapTame T h u f) (hp : MapTame T h u p)
    (hF : Frame.Tame T h u F) (hG : Frame.Tame T h u G)
    (ht : Fee.Tame h u t)
    (ef : ∀ i, (f i).Fits (t i)) (ep : ∀ i, (p i).Fits (t i)) :
    MapTame T h u (fun i => f i - p i) :=
  (hf.add hp.neg hF hG ht ef (fun i => (ep i).neg)).congr fun _ => (sub_eq_add_neg ..).symm

theorem sum (hF : Frame.Tame T h u F) (hG : Frame.Tame T h u G)
    {K : I → Type} [∀ i, Fintype (K i)] {f : ∀ i, K i → (X i ⟶ Y i)}
    (hc : Moderate u (fun i => Fintype.card (K i)))
    (hf : MapTame T h (fun j : Sigma K => u j.1) (fun j => f j.1 j.2))
    (ht : Fee.Tame h u t) (ef : ∀ i j, (f i j).Fits (t i)) :
    MapTame T h u (fun i => ∑ j, f i j) :=
  fun _ _ r e => MapTest.sum ((hF.reindex r).mono e) ((hG.reindex r).mono e)
    ((hc.comp r).mono e)
    (hf (fun j : Σ i, K (r i) => ⟨r j.1,j.2⟩) (e.comp Sigma.fst))
    (ht r e) (fun _ _ => ef _ _)

end MapTame

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
