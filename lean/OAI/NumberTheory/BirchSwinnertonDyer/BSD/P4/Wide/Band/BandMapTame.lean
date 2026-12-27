module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.FeeTame

/-! Tests for tame band maps. -/

@[expose] public section
noncomputable section

universe v u₀

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P4.Wide

variable {V I J : Type} {C : Type u₀} [Category.{v} C] [Preadditive C]
variable (T : TameSys C) (h : V → ℝ) (u : I → ℝ)

variable {T h u} [T.Law]


namespace Band

variable {X Y Z : I → Band C}
variable {F : ∀ i, (X i).Frame} {G : ∀ i, (Y i).Frame} {H : ∀ i, (Z i).Frame}
variable {k l k' l' : I → ℝ}

namespace Frame.Tame

variable (hF : Frame.Tame T u F)
include hF

theorem suffix (mk : Moderate u k) (ml : Moderate u l) (mk' : Moderate u k')
    (hk : ∀ i, k' i ≤ k i) :
    T.GoodMap u (fun i => ((F i).suffix (hk i) (l i)).retraction) := by
  apply TameSys.GoodMap.glue (fun i => k i ≤ l i)
  · let r := @Subtype.val I (fun i => k i ≤ l i)
    exact ((hF.reindex r).here.split (mk'.comp r) (mk.comp r) (ml.comp r)
      (fun i => hk _) (fun i => i.2)).r.congr fun i => by simp [r,BandData.Basis.suffix,i.2]
  · refine TameSys.GoodMap.zero.congr fun i => ?_
    simp [BandData.Basis.suffix,i.2]

theorem «prefix» (mk : Moderate u k) (ml : Moderate u l) (ml' : Moderate u l')
    (hl : ∀ i, l' i ≤ l i) :
    T.GoodMap u (fun i => ((F i).prefix (k i) (hl i)).section_) := by
  apply TameSys.GoodMap.glue (fun i => k i ≤ l' i)
  · let r := @Subtype.val I (fun i => k i ≤ l' i)
    exact ((hF.reindex r).here.split (mk.comp r) (ml'.comp r) (ml.comp r)
      (fun i => i.2) (fun i => hl _)).s.congr fun i => by simp [r,BandData.Basis.prefix,i.2]
  · refine TameSys.GoodMap.zero.congr fun i => ?_
    simp [BandData.Basis.prefix,i.2]

end Frame.Tame


variable {f p : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
variable {s t : I → Toll}
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom

namespace MapTest

/-- It suffices to test one rectangle for each input lower
and output upper endpoint. -/
theorem of_tests (hF : Frame.Tame T u F) (hG : Frame.Tame T u G)
    (test : ∀ {k l'}, Moderate u k → Moderate u l' →
      ∃ k' l, Moderate u k' ∧ Moderate u l ∧
        ∃ (hk : ∀ i, (f i).Allows (k i) (k' i))
          (hl : ∀ i, (f i).Allows (l i) (l' i)),
          T.GoodMap u (fun i => (f i).app (hk i) (hl i))) :
    MapTest T u f where
  app {k l k' l'} mk ml mk' ml' hk hl := by
    obtain ⟨m,n,mm,mn,hm,hn,test⟩ := test mk ml'
    refine ((hF.prefix mk (ml.max mn) ml (fun _ => le_sup_left)).comp
      (((hF.obj.here.tr mk (ml.max mn) mk mn (fun _ => le_rfl) (fun _ => le_sup_right)).comp
        (test.comp (hG.obj.here.tr mm ml' (mk'.min mm) ml'
          (fun _ => inf_le_right) (fun _ => le_rfl)))).comp
        (hG.suffix mk' ml' (mk'.min mm) (fun _ => inf_le_left)))).congr fun i => ?_
    have e := (X i).tr (le_refl (k i)) (le_sup_left (a:=l i) (b:=n i)) ≫=
      (f i).app_tr (hk i) (hl i) (inf_le_left (b:=m i)) le_rfl
    simp only [tr_app] at e
    simp only [app_tr, tr_app]
    rw [← e]
    simp only [Category.assoc, SplitEpi.id_assoc, SplitMono.id, Category.comp_id]


theorem of_toll (hF : Frame.Tame T u F) (hG : Frame.Tame T u G)
    (ht : Toll.Test u t) (h : ∀ i, (f i).Fits (t i))
    (test : ∀ {k l}, Moderate u k → Moderate u l →
      T.GoodMap u (fun i => (f i).app (h i (k i)) (h i (l i)))) :
    MapTest T u f := by
  refine of_tests hF hG fun {k l'} mk ml' =>
    ⟨_,_, ht.edge mk, ht.far ml', fun i => h i _, fun i => (h i).allows (Toll.le_far ..), ?_⟩
  exact ((test mk (ht.far ml')).comp
    (hG.obj.here.tr (ht.edge mk) (ht.edge (ht.far ml')) (ht.edge mk) ml'
      (fun _ => le_rfl) (fun _ => Toll.le_far ..))).congr fun _ => app_tr ..

theorem of_strict (hF : Frame.Tame T u F) (hG : Frame.Tame T u G)
    (h : ∀ i, (f i).Fits 1)
    (test : ∀ {k l}, Moderate u k → Moderate u l →
      T.GoodMap u (fun i => (f i).app ((h i).refl (k i)) ((h i).refl (l i)))) :
    MapTest T u f :=
  of_tests hF hG fun mk ml => ⟨_,_,mk,ml,_,_,test mk ml⟩

theorem id (hF : Frame.Tame T u F) : MapTest T u (fun i => 𝟙 (X i)) :=
  of_strict hF hF (fun _ => Fits.id _) fun mk ml =>
    (hF.obj.here.B mk ml).id.congr fun _ => (app_id_self ..).symm

/-- Composition needs no object bound on the intermediate band.
Here and below, bills (tolls or fees) need not be sharp. -/
theorem comp (hf : MapTest T u f) (hg : MapTest T u g)
    (hF : Frame.Tame T u F) (hH : Frame.Tame T u H)
    (hs : Toll.Test u s) (ht : Toll.Test u t)
    (h : ∀ i, (f i).Fits (s i)) (h' : ∀ i, (g i).Fits (t i)) :
    MapTest T u (fun i => f i ≫ g i) := by
  refine of_tests hF hH fun mk ml =>
    ⟨_,_, ht.edge (hs.edge mk), hs.far (ht.far ml),
      fun i => (h i _).comp (h' i _),
      fun i => ((h i).allows (Toll.le_far ..)).comp ((h' i).allows (Toll.le_far ..)), ?_⟩
  exact ((hf.app mk (hs.far (ht.far ml)) (hs.edge mk) (ht.far ml)
    (fun _ => h _ _) (fun _ => (h _).allows (Toll.le_far ..))).comp
    (hg.app (hs.edge mk) (ht.far ml) (ht.edge (hs.edge mk)) ml (fun _ => h' _ _)
      (fun _ => (h' _).allows (Toll.le_far ..)))).congr fun _ => app_app ..

theorem zero : MapTest T u (fun i => (0 : X i ⟶ Y i)) where
  app _ _ _ _ _ _ := TameSys.GoodMap.zero.congr fun _ => (app_zero ..).symm

theorem neg (hf : MapTest T u f) : MapTest T u (fun i => -f i) where
  app mk ml mk' ml' hk hl :=
    (hf.app mk ml mk' ml' (fun i => by simpa using (hk i).neg)
      (fun i => by simpa using (hl i).neg)).neg.congr fun _ => (app_neg ..).symm

theorem add (hf : MapTest T u f) (hp : MapTest T u p)
    (hF : Frame.Tame T u F) (hG : Frame.Tame T u G)
    (ht : Toll.Test u t)
    (h : ∀ i, (f i).Fits (t i)) (h' : ∀ i, (p i).Fits (t i)) :
    MapTest T u (fun i => f i + p i) :=
  of_toll hF hG ht (fun i => (h i).add (h' i)) fun mk ml =>
    ((hf.app mk ml (ht.edge mk) (ht.edge ml) (fun _ => h _ _) (fun _ => h _ _)).add
     (hp.app mk ml (ht.edge mk) (ht.edge ml) (fun _ => h' _ _) (fun _ => h' _ _))).congr
      fun _ => (app_add ..).symm


theorem sum (hF : Frame.Tame T u F) (hG : Frame.Tame T u G)
    {K : I → Type} [∀ i, Fintype (K i)] {f : ∀ i, K i → (X i ⟶ Y i)}
    (hc : Moderate u (fun i => Fintype.card (K i)))
    (hf : MapTest T (fun j : Sigma K => u j.1) (fun j => f j.1 j.2))
    (ht : Toll.Test u t) (h : ∀ i j, (f i j).Fits (t i)) :
    MapTest T u (fun i => ∑ j, f i j) :=
  of_toll hF hG ht (fun i => Fits.sum _ _ (h i)) fun {k l} mk ml =>
    (TameSys.GoodMap.sum (f := fun i j => (f i j).app (h i j (k i)) (h i j (l i))) hc
      (hf.app (mk.comp Sigma.fst) (ml.comp Sigma.fst)
      ((ht.edge mk).comp Sigma.fst) ((ht.edge ml).comp Sigma.fst)
      (fun _ => h _ _ _) (fun _ => h _ _ _))).congr fun _ => (app_sum ..).symm

end MapTest

namespace MapTame

omit [T.Law] in
theorem congr (hf : MapTame T u f) (e : ∀ i, f i = p i) : MapTame T u p := funext e ▸ hf

theorem id (hF : Frame.Tame T u F) : MapTame T u (fun i => 𝟙 (X i)) :=
  fun _ _ r e => MapTest.id ((hF.reindex r).mono e)

theorem zero : MapTame T u (fun i => (0 : X i ⟶ Y i)) :=
  fun _ _ _ _ => MapTest.zero

theorem neg (hf : MapTame T u f) : MapTame T u (fun i => -f i) :=
  fun _ _ r e => (hf r e).neg

theorem comp (hf : MapTame T u f) (hg : MapTame T u g)
    (hF : Frame.Tame T u F) (hH : Frame.Tame T u H)
    (hs : Toll.Tame u s) (ht : Toll.Tame u t)
    (ef : ∀ i, (f i).Fits (s i)) (eg : ∀ i, (g i).Fits (t i)) :
    MapTame T u (fun i => f i ≫ g i) :=
  fun _ _ r e => (hf r e).comp (hg r e) ((hF.reindex r).mono e)
    ((hH.reindex r).mono e) (hs r e) (ht r e) (fun _ => ef _) (fun _ => eg _)

theorem add (hf : MapTame T u f) (hp : MapTame T u p)
    (hF : Frame.Tame T u F) (hG : Frame.Tame T u G)
    (ht : Toll.Tame u t)
    (ef : ∀ i, (f i).Fits (t i)) (ep : ∀ i, (p i).Fits (t i)) :
    MapTame T u (fun i => f i + p i) :=
  fun _ _ r e => (hf r e).add (hp r e) ((hF.reindex r).mono e)
    ((hG.reindex r).mono e) (ht r e) (fun _ => ef _) (fun _ => ep _)

theorem sub (hf : MapTame T u f) (hp : MapTame T u p)
    (hF : Frame.Tame T u F) (hG : Frame.Tame T u G)
    (ht : Toll.Tame u t)
    (ef : ∀ i, (f i).Fits (t i)) (ep : ∀ i, (p i).Fits (t i)) :
    MapTame T u (fun i => f i - p i) :=
  (hf.add hp.neg hF hG ht ef (fun i => (ep i).neg)).congr fun _ => (sub_eq_add_neg ..).symm

theorem sum (hF : Frame.Tame T u F) (hG : Frame.Tame T u G)
    {K : I → Type} [∀ i, Fintype (K i)] {f : ∀ i, K i → (X i ⟶ Y i)}
    (hc : Moderate u (fun i => Fintype.card (K i)))
    (hf : MapTame T (fun j : Sigma K => u j.1) (fun j => f j.1 j.2))
    (ht : Toll.Tame u t) (ef : ∀ i j, (f i j).Fits (t i)) :
    MapTame T u (fun i => ∑ j, f i j) :=
  fun _ _ r e => MapTest.sum ((hF.reindex r).mono e) ((hG.reindex r).mono e)
    ((hc.comp r).mono e)
    (hf (fun j : Σ i, K (r i) => ⟨r j.1,j.2⟩) (e.comp Sigma.fst))
    (ht r e) (fun _ _ => ef _ _)

end MapTame

end Band
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
