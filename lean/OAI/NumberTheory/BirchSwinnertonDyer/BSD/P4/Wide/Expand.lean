module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.CoordsTame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Mixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Global

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4.Wide

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {V : Type}



structure Coords (X : Wide V C) where
  band (v : V) : (X.band v).Coords

abbrev areas (X : Wide V C) (s : Finset V) (v : s) : DSeq C := (X.band v).LA

abbrev LA (X : Wide V C) (s : Finset V) : DSeq C := DSeq.sigma (X.areas s)

section
variable {X Y Z : Wide V C}

abbrev Hom.LA (f : X ⟶ Y) (c : X.Coords) (d : Y.Coords) (s : Finset V) :
    X.LA s ⟶ Y.LA s :=
  sigmaMap fun v : s => (f.localMap v).laurent (c.band v) (d.band v)

namespace Coords

variable (c : X.Coords) (v : V) {a b : Pole V} {U : C}

def expand (ha : X.High a) : core (X.E a) ⟶ (X.band v).LA :=
  (c.band v).col (atBand ha (𝟙 _) v)

@[reassoc] lemma col_atBand (ha : X.High a) (f : U ⟶ X.E a) :
    (c.band v).col (atBand ha f v) = coreMap f ≫ c.expand v ha := by
  rw [expand, ← Band.Coords.col_pre, atBand_pre, Category.comp_id]

@[reassoc (attr := simp)] lemma inc_expand (ha : X.High a) (ab : a ≤ b) :
    coreMap (X.inc ha ab) ≫ c.expand v (ha.mono ab) = c.expand v ha := by
  rw [← col_atBand, expand]
  nth_rw 1 [← Category.id_comp (X.inc ..)]
  rw [atBand_inc]

instance mono_expand (ha : X.High a) : Mono (c.expand v ha) := by
  constructor
  intro D f g e
  apply row_ext
  intro i
  apply atBand_injective ha v
  apply (c.band v).col.injective
  simpa only [ιCore_comp_row_assoc,col_atBand] using D.ιCore i ≫= e

lemma expand_allows (ha : X.High a) {k : ℤ} (h : (k:ℝ) ≤ -a v) :
    (c.expand v ha).Allows 0 k :=
  (c.band v).col_allows.mpr ((atBand_depth ..).mono h)

lemma expand_drop (ha : X.High a) :
    (c.expand v ha).Drop (a v + 1) := by
  intro i u e
  have z := Int.cast_le (R:=ℝ) |>.mpr ((c.expand_allows v ha (Int.floor_le _)) e le_rfl)
  simp only [Int.cast_zero]
  linarith [Int.lt_floor_add_one (-a v)]

@[reassoc] lemma expand_proj (ha : X.High a) {k : ℤ} (h : (k:ℝ) ≤ -a v) (l : ℤ) :
    c.expand v ha ≫ (c.band v).proj k l = coreMap (X.read v l ha h) := by
  rw [expand, Band.Coords.col_proj _ ((atBand_depth ..).mono h), atBand_app' _ _ _ h,
      Category.id_comp]

lemma expand_entry (ha : X.High a) {k : ℤ} (h : (k:ℝ) ≤ -a v) {j : ℤ} (hj : k ≤ j)
    {l : ℤ} (hl : j < l) (u) :
    c.expand v ha j u = X.read v l ha h ≫ (c.band v).incl k l j () := by
  have e := ent_congr (c.expand_proj_assoc v ha h l ((c.band v).incl k l)) j u
  rwa [Band.Coords.proj_incl,comp_mask_apply _ _ _ _ ⟨hj,hl⟩,coreMap_comp_apply] at e

@[reassoc] lemma expand_laurent (d : Y.Coords) (f : X ⟶ Y) (ha : X.High a) (hb : Y.High b)
    (h : f.Allows a b) :
    c.expand v ha ≫ (f.localMap v).laurent (c.band v) (d.band v) =
    coreMap (f.onE ha hb h) ≫ d.expand v hb := by
  rw [expand, Band.Hom.col_laurent, atBand_map f ha hb h, Category.id_comp, col_atBand]

variable (s : Finset V)

def expandAll (ha : X.High a) : core (X.E a) ⟶ X.LA s :=
  σlift (fun v : s => c.expand v ha)

@[reassoc (attr := simp)] lemma expandAll_σπ (ha : X.High a) (w : s) :
    c.expandAll s ha ≫ σπ (X.areas s) w = c.expand w ha :=
  lift_σπ ..

lemma expandAll_allows (ha : X.High a) {k : ℤ} (h : ∀ v ∈ s, (k:ℝ) ≤ -a v) :
    (c.expandAll s ha).Allows 0 k :=
  .σlift fun w => c.expand_allows _ ha (h _ w.2)

@[reassoc (attr := simp)] lemma inc_expandAll (ha : X.High a) (ab : a ≤ b) :
    coreMap (X.inc ha ab) ≫ c.expandAll s (ha.mono ab) = c.expandAll s ha :=
  σπ_ext (by simp)

lemma mono_expandAll {s : Finset V} (hs : s.Nonempty) (ha : X.High a) :
    Mono (c.expandAll s ha) := by
  obtain ⟨w,hw⟩ := hs
  constructor
  intro _ _ _ e
  rw [← cancel_mono (c.expand w ha)]
  simpa using e =≫ σπ _ ⟨w,hw⟩

@[reassoc] lemma expandAll_LA (d : Y.Coords) (f : X ⟶ Y)
    (ha : X.High a) (hb : Y.High b) (h : f.Allows a b) :
    c.expandAll s ha ≫ f.LA c d s =
    coreMap (f.onE ha hb h) ≫ d.expandAll s hb :=
  σπ_ext (by
    intro; simp only [Hom.LA,Category.assoc,map_σπ,expandAll_σπ_assoc,expandAll_σπ]
    exact c.expand_laurent ..)

end Coords

namespace Hom

variable (f : X ⟶ Y) (c : X.Coords) (d : Y.Coords) (s : Finset V)

@[reassoc (attr := simp)] lemma LA_σπ (w : s) :
    f.LA c d s ≫ σπ _ w =
    σπ _ w ≫ (f.localMap w).laurent (c.band w) (d.band w) :=
  map_σπ ..

@[reassoc (attr := simp)] lemma σι_LA (w : s) :
    σι _ w ≫ f.LA c d s =
    (f.localMap w).laurent (c.band w) (d.band w) ≫ σι (Y.areas s) w :=
  σι_map ..

@[simp] lemma LA_id : LA (𝟙 X) c c s = 𝟙 _ :=
  σπ_ext (by simp)

@[reassoc (attr := simp)] lemma LA_comp (g : Y ⟶ Z) (e : Z.Coords) :
    f.LA c d s ≫ g.LA d e s = LA (f ≫ g) c e s :=
  σπ_ext (by simp)

variable [Nonempty V]

@[simp] lemma LA_zero : LA 0 c d s = 0 :=
  σπ_ext (by simp)

lemma LA_add (g : X ⟶ Y) : LA (f+g) c d s = f.LA c d s + g.LA c d s :=
  σπ_ext (by simp [Preadditive.add_comp, Band.Hom.laurent_add,Preadditive.comp_add])

end Hom
end

/-! ## Tameness -/

variable {I J : Type} {u u' : I → ℝ} {w : J → ℝ} {T : TameSys C} [T.Law]
  {X Y : I → Wide V C} {h : V → ℝ} {s : I → Finset V}

lemma Tame.LA (hx : Wide.Tame T h u X) (ms : SmallSet h u s) :
    RTame T u (fun i => (X i).LA (s i)) := by
  exact .sigma ms.natCard (((hx.reindex Sigma.fst).band ms.joint).LA)

namespace Coords

structure Tame (T : TameSys C) (h : V → ℝ) (u : I → ℝ)
    {X : I → Wide V C} (c : ∀ i, (X i).Coords) : Prop where
  obj : Wide.Tame T h u X
  bands : ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (r : J → I), Poly w (fun j => u (r j)) →
    ∀ ⦃v : J → V⦄, (Moderate w fun j => h (v j)) →
      Band.Coords.Tame T w (fun j => (c (r j)).band (v j))

namespace Tame

lemma test
    {T : TameSys C} [T.Law] {X : I → Wide V C} {h : V → ℝ}
    {c : ∀ i, (X i).Coords} (hc : Tame T h u c)
    (r : J → I) (e : Poly w fun j => u (r j)) :
    Tame T h w (fun j => c (r j)) :=
  ⟨(hc.obj.reindex r).mono e,
    fun _ _ s e' => hc.bands (fun _ => r (s _)) (e'.trans (e.comp s))⟩

lemma band
    {T : TameSys C} [T.Law] {X : I → Wide V C} {h : V → ℝ}
    {c : ∀ i, (X i).Coords} (hc : Tame T h u c) {v : I → V}
    (mv : Moderate u fun i => h (v i)) :
    Band.Coords.Tame T u (fun i => (c i).band (v i)) :=
  hc.bands id (.refl _) mv

variable {c : ∀ i, (X i).Coords} (hc : Tame T h u c) {v : I → V}

include hc

lemma reindex (r : J → I) : Tame T h (fun j => u (r j)) (fun j => c (r j)) :=
  hc.test r (.refl _)

lemma mono (e : Poly u' u) : Tame T h u' c :=
  hc.test id e

lemma LA (ms : SmallSet h u s) : RTame T u (fun i => (X i).LA (s i)) :=
  hc.obj.LA ms

variable {a : I → Pole V}

lemma expand_entry (mv : Moderate u fun i => h (v i)) (ma : SmallPole h u a)
    (ha : ∀ i, (X i).High (a i)) (y : I → ℤ) (my : Moderate u fun i => y i) :
    T.GoodMap u (fun i => (c i).expand (v i) (ha i) (y i) ()) := by
  have mk := my.int_min (ma.eval v).neg.floor
  have ml := my.int_add (.const _ (1:ℤ))
  have p := hc.obj.here.read mv ma mk ml ha (fun _ =>
    (Int.cast_le.mpr (min_le_right ..)).trans (Int.floor_le _))
  exact (p.comp (((hc.band mv).incl mk ml).get y (fun _ => ()) my (.const _ (0:ℤ)))).congr
    fun i => ((c i).expand_entry _ _ _ (min_le_left ..) (lt_add_one _) _).symm

lemma expand (mv : Moderate u fun i => h (v i)) (ma : SmallPole h u a)
    (ha : ∀ i, (X i).High (a i)) :
    DSeq.Tame T u (fun i => (c i).expand (v i) (ha i)) :=
  .of_test (.core (hc.obj.here.E ma ha)) (hc.band mv).LA
    (.of_drop ((ma.eval v).add (.const _ 1)) (fun i => (c i).expand_drop ..))
    fun _ _ r e y _ my _ =>
      (hc.test r e).expand_entry ((mv.comp r).mono e) ((ma.comp r).mono e) _ y my

lemma expandAll (ms : SmallSet h u s) (ma : SmallPole h u a)
    (ha : ∀ i, (X i).High (a i)) :
    DSeq.Tame T u (fun i => (c i).expandAll (s i) (ha i)) :=
  .σlift ms.natCard (.core (hc.obj.here.E ma ha))
    ((hc.reindex Sigma.fst).expand ms.joint (ma.comp Sigma.fst) _)

end Tame
end Coords

lemma MapTame.LA {f : ∀ i, X i ⟶ Y i} {c : ∀ i, (X i).Coords} {d : ∀ i, (Y i).Coords}
    (hf : MapTame T h u f) (hc : Coords.Tame T h u c) (hd : Coords.Tame T h u d)
    (ms : SmallSet h u s) {t : I → Fee V} (ht : Fee.Tame h u t) (fits : ∀ i, (f i).Fits (t i)) :
    DSeq.Tame T u (fun i => (f i).LA (c i) (d i) (s i)) :=
  .sigmaMap ms.natCard (((hf.reindex Sigma.fst).localMap ms.joint).laurent
    ((hc.reindex Sigma.fst).band ms.joint) ((hd.reindex Sigma.fst).band ms.joint)
    ((ht.reindex Sigma.fst).toll ms.joint) (fun _ => fits _ _))

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
