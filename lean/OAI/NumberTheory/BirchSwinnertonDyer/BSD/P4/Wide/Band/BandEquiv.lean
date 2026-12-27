module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandMap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4.Wide.Band

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]




variable {X Y : Band C} {U : C}

namespace Rectangle
variable (c : X.Coords) (d : Y.Coords)
    (f : X.LA ⟶ Y.LA) {i j k l m n : ℤ}

/-! The integer rectangles of a Laurent matrix give action of
the band map on integer intervals. Restrict them to arbitrary
real intervals to get a band map with the given Laurent matrix.
-/

def box (k l m n : ℤ) : X.B k l ⟶ Y.B m n :=
  (c.incl k l ≫ f ≫ d.proj m n) () ()

@[reassoc] lemma core_box (k l m n : ℤ) :
    coreMap (box c d f k l m n) =
    c.incl k l ≫ f ≫ d.proj m n :=
  DSeq.hom_ext' (by rintro ⟨⟩ ⟨⟩; rfl)

@[reassoc] lemma proj_box (h : f.Allows k m) (h' : f.Allows l n)
    {ξ : core U ⟶ X.LA} (hx : ξ.Allows 0 k) :
    ξ ≫ c.proj k l ≫ coreMap (box c d f k l m n) = ξ ≫ f ≫ d.proj m n := by
  let w := (ξ ≫ c.proj k l) ≫ c.incl k l
  have hw : w.Allows 0 k :=
    DSeq.Hom.Allows.comp (fun _ _ _ _ => le_rfl) (c.incl_allows k l)
  have diff : DSeq.Hom.Allows (w - ξ) 0 l :=
    (c.proj_zero (hw.sub hx)).mp (by simp [w,Preadditive.sub_comp])
  have e := (d.proj_zero ((hw.sub hx).comp h)).mpr (diff.comp h')
  rw [Category.assoc,Preadditive.sub_comp,sub_eq_zero] at e
  rw [core_box]
  simpa only [w,Category.assoc] using e

@[reassoc] lemma tr_box (h : f.Allows k m) (h' : f.Allows l n)
    (a : (k:ℝ) ≤ i) (b : (l:ℝ) ≤ j) :
    X.tr a b ≫ box c d f k l m n = box c d f i j m n := by
  apply coreMap_injective
  rw [← coreMap_comp,← c.incl_proj_tr,Category.assoc,
    proj_box c d f h h' ((c.incl_allows i j).mono le_rfl (Int.cast_le.mp a)),core_box]

@[reassoc] lemma box_tr (h : f.Allows k m)
    (a : (i:ℝ) ≤ m) (b : (j:ℝ) ≤ n) :
    box c d f k l m n ≫ Y.tr a b = box c d f k l i j := by
  apply coreMap_injective
  rw [← coreMap_comp, core_box, core_box,Category.assoc,Category.assoc]
  rw [← Category.assoc (c.incl ..), d.proj_tr_col ((c.incl_allows k l).comp h), Category.assoc]

def rate (k : ℤ) : ℤ :=
  sSup {m | f.Allows k m ∧ m ≤ k}

lemma rate_spec {C : Type u₀} [Category.{v} C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {X Y : Band C} (f : X.LA ⟶ Y.LA) (k : ℤ) :
    f.Allows k (rate f k) ∧ rate f k ≤ k :=
  let ⟨_,h⟩ := f.literal.fwd k
  Int.csSup_mem (s:={m | f.Allows k m ∧ m ≤ k})
    ⟨_,h.mono le_rfl (min_le_left ..),min_le_right ..⟩
    ⟨k,fun _ e => e.2⟩

lemma le_rate {C : Type u₀} [Category.{v} C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {X Y : Band C} (f : X.LA ⟶ Y.LA) {k m : ℤ}
    (h : f.Allows k m) (e : m ≤ k) : m ≤ rate f k :=
  le_csSup ⟨k,fun _ p => p.2⟩ ⟨h,e⟩

lemma rate_mono : Monotone (rate f) :=
  fun k _ e => le_rate f ((rate_spec f k).1.mono e le_rfl) ((rate_spec f k).2.trans e)

lemma rate_high (m : ℤ) : ∃ k, m ≤ rate f k :=
  let ⟨_,h⟩ := f.literal.bwd m
  ⟨_,le_rate f (h.mono (le_max_left ..) le_rfl) (le_max_right ..)⟩

def toll : Toll where
  cost x := -(rate f ⌊-x⌋ : ℝ)
  monotone' _ _ h :=
    neg_le_neg (Int.cast_le.mpr (rate_mono f (Int.floor_mono (neg_le_neg h))))
  unbdd_below' y :=
    let ⟨k,h⟩ := rate_high f ⌈-y⌉
    ⟨-(k:ℝ),by simpa using neg_le_neg (Int.ceil_le.mp h)⟩
  unbdd_above' y := ⟨y,le_neg.mpr (Int.le_floor.mp (rate_spec f _).2)⟩

def rect (a b x y : ℝ) : X.B a b ⟶ Y.B x y :=
  X.tr (Int.floor_le _) (Int.floor_le _) ≫
    box c d f ⌊a⌋ ⌊b⌋ ⌈x⌉ ⌈y⌉ ≫ Y.tr (Int.le_ceil _) (Int.le_ceil _)

def rep : Rep X Y where
  Allows k m := f.Allows ⌊k⌋ ⌈m⌉
  mono h a b := h.mono (Int.floor_mono a) (Int.ceil_mono b)
  exists_toll := ⟨toll f,fun x => by
    simpa [Toll.edge,toll] using (rate_spec f ⌊x⌋).1⟩
  app _ _ := rect c d f _ _ _ _
  tr_app u v g h := by
    rw [rect,rect,← tr_box c d f g h (Int.cast_le.mpr (Int.floor_mono u))
      (Int.cast_le.mpr (Int.floor_mono v))]
    simp
  app_tr g _ u v := by
    rw [rect,rect,← box_tr c d f g (Int.cast_le.mpr (Int.ceil_mono u))
      (Int.cast_le.mpr (Int.ceil_mono v))]
    simp

lemma int_allows (h : f.Allows k m) : (rep c d f).Allows k m := by
  show f.Allows ⌊(k:ℝ)⌋ ⌈(m:ℝ)⌉
  simpa

lemma int_box (g : f.Allows k m) (h : f.Allows l n) :
    rect c d f k l m n = box c d f k l m n := by
  have g' := int_allows c d f g
  have h' := int_allows c d f h
  rw [rect,tr_box_assoc c d f g' h',box_tr]
  simpa

lemma solve : (rep c d f).hom.laurent c d = f :=
  ιCore_ext fun k => by
    obtain ⟨m,g⟩ := f.literal.fwd k
    have e := (rep c d f).allows (int_allows c d f g)
    have hx := ιCore_allows (X:=X.LA) k
    refine d.proj_ext (hx.comp (e.laurent c d)) (hx.comp g) (fun n => ?_)
    obtain ⟨l,h⟩ := f.literal.bwd n
    have b := (rep c d f).allows (int_allows c d f h)
    rw [Category.assoc,Hom.col_laurent_proj _ c d e b hx, Category.assoc,
      ← proj_box c d f g h hx]
    congr 3
    rw [Rep.hom_app _ (int_allows c d f g) (int_allows c d f h)]
    exact int_box c d f g h
end Rectangle

namespace Coords

variable (c : X.Coords) (d : Y.Coords)

/-- Every literal matrix arises from a unique band map. -/
def laurentEquiv : (X ⟶ Y) ≃+ (X.LA ⟶ Y.LA) :=
  AddEquiv.ofBijective (Hom.laurentAddHom c d)
    ⟨Hom.laurent_injective c d, fun f => ⟨_, Rectangle.solve c d f⟩⟩

def fromLaurent (f : X.LA ⟶ Y.LA) : X ⟶ Y :=
  (c.laurentEquiv d).symm f

@[simp] lemma laurent_fromLaurent (f : X.LA ⟶ Y.LA) :
    (c.fromLaurent d f).laurent c d = f :=
  (c.laurentEquiv d).apply_symm_apply f

@[simp] lemma fromLaurent_laurent (f : X ⟶ Y) :
    c.fromLaurent d (f.laurent c d) = f :=
  (c.laurentEquiv d).symm_apply_apply f

lemma fromLaurent_allows (f : X.LA ⟶ Y.LA) (k l : ℤ) :
    (c.fromLaurent d f).Allows k l ↔ f.Allows k l := by
  rw [← Hom.laurent_allows _ c d,laurent_fromLaurent]

end Coords

lemma Hom.laurent_surjective (c : X.Coords) (d : Y.Coords) :
    Function.Surjective (fun f : X ⟶ Y => f.laurent c d) :=
  (c.laurentEquiv d).surjective

end BSD.P4.Wide.Band

end OAI.NumberTheory.BirchSwinnertonDyer
