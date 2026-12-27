module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DelayBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RankGeom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RankSigma


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.Depth
open SharedCat

variable {C : Type*} [Category* C] [Preadditive C]

namespace Mat
variable {X Y Z : DSeq C} {F F' : Mat X Y} {G : Mat Y Z}
variable {a b : ℝ}

def Pushes (F : Mat X Y) (a : ℝ) : Prop :=
  ∃ r c : ℝ, ∀ ⦃y x⦄, F y x ≠ 0 → r ≤ X.d x → Real.exp a * X.d x - c ≤ Y.d y

lemma Drop.pushes {c} (h : F.Drop c) : F.Pushes 0 :=
  ⟨0, c, fun _ _ e _ => by rw [Real.exp_zero, one_mul]; linarith [h e]⟩

namespace Pushes

lemma mono (h : F.Pushes a) (le : b ≤ a) : F.Pushes b := by
  obtain ⟨r, c, h⟩ := h
  exact ⟨max 0 r, c, fun _ _ e t =>
    (sub_le_sub_right
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr le) (max_le_iff.mp t).1) c).trans
      (h e (max_le_iff.mp t).2)⟩

lemma zero : Pushes (0 : Mat X Y) a := ⟨0, 0, fun _ _ e => (e rfl).elim⟩

lemma id : Pushes (Mat.id X) 0 := (Mat.Nondec.id X).drop.pushes

lemma neg (h : F.Pushes a) : (-F).Pushes a := by
  obtain ⟨r, c, h⟩ := h
  exact ⟨r, c, fun _ _ e => h (by simpa using e)⟩

lemma add (h : F.Pushes a) (k : F'.Pushes a) : (F+F').Pushes a := by
  obtain ⟨r, c, h⟩ := h
  obtain ⟨s, d, k⟩ := k
  refine ⟨max r s, max c d, fun y x e t => ?_⟩
  by_cases z : F y x = 0
  · have := k (y := y) (x := x) (by simpa [z] using e) (max_le_iff.mp t).2
    linarith [le_max_right c d]
  · have := h z (max_le_iff.mp t).1
    linarith [le_max_left c d]

lemma comp [RankCat C] (h : F.Pushes a) (k : G.Pushes b) :
    (F.comp G).Pushes (a+b) := by
  obtain ⟨r, c, h⟩ := h
  obtain ⟨s, d, k⟩ := k
  refine ⟨max r ((s+c)/Real.exp a), Real.exp b * c + d, fun z x e t => ?_⟩
  obtain ⟨y, hf, hg⟩ := exists_of_comp_ne_zero e
  have hi := h hf (max_le_iff.mp t).1
  have hw : s ≤ Y.d y := by
    have := (div_le_iff₀ (Real.exp_pos a)).mp (max_le_iff.mp t).2
    linarith
  rw [Real.exp_add]
  linarith [k hg hw, mul_le_mul_of_nonneg_left hi (Real.exp_pos b).le]

lemma strict (h : F.Pushes a) (ha : 0 < a) :
    ∃ k : ℤ, ∀ y x, F y x ≠ 0 → k ≤ X.d x → X.d x < Y.d y := by
  obtain ⟨r, c, h⟩ := h
  obtain ⟨k, hk⟩ := exists_int_gt (max r (c/(Real.exp a-1)))
  have p : 0 < Real.exp a - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  refine ⟨k, fun y x e hx => ?_⟩
  obtain ⟨hr, hc⟩ := max_lt_iff.mp (hk.trans_le (Int.cast_le.mpr hx))
  exact Int.cast_lt (R := ℝ) |>.mp (by linarith [(div_lt_iff₀ p).mp hc, h e hr.le])

end Pushes
end Mat

variable [RankCat C]

structure Winds (T : TameSys C) {X Y : DSeq C} (F : Mat X Y) : Prop where
  literal : F.Literal
  pushes : ∃ a, F.Pushes a
  cost : IsRMap T .G F

abbrev rolls (T : TameSys C) : MatSystem C {X : DSeq C // RSeq T X} where
  seq X := X.1
  good F := Winds T F

abbrev Roll (T : TameSys C) := (rolls T).Cat

namespace Roll

variable {T : TameSys C} [T.Law] [T.RankComplete]

instance : (rolls T).Law where
  isTop := inferInstance
  id X := ⟨.id, ⟨_, .id⟩, ⟨_, .id X.property⟩⟩
  zero X Y := ⟨.zero, ⟨0, .zero⟩, ⟨.basic, .zero X.property Y.property⟩⟩
  add := by
    rintro X Y F G ⟨l, ⟨a, p⟩, ⟨_, c⟩⟩ ⟨m, ⟨b, q⟩, ⟨_, d⟩⟩
    exact ⟨l.add m, ⟨min a b, (p.mono (min_le_left _ _)).add (q.mono (min_le_right _ _))⟩, ⟨_, c.add_sup d⟩⟩
  neg := by
    rintro X Y F ⟨l, ⟨a, p⟩, ⟨_, c⟩⟩
    exact ⟨l.neg, ⟨a, p.neg⟩, ⟨_, c.neg⟩⟩
  comp := by
    rintro X Y Z F G ⟨l, ⟨a, p⟩, ⟨_, c⟩⟩ ⟨m, ⟨b, q⟩, ⟨_, d⟩⟩
    exact ⟨l.comp m, ⟨_, p.comp q⟩, ⟨_, c.comp d⟩⟩
  pair f g := f.literal.pair g.literal
  triple f g h := f.literal.triple g.literal h.literal

instance : FDel (Roll T) where
  del a f := f.mat.Pushes a
  mono := .mono
  zero := .zero
  neg := .neg
  add := .add
  id _ := .id
  comp := .comp
  exists_del f := f.good.pushes

abbrev of (X : DSeq C) (h : RSeq T X) : Roll T := ⟨⟨X, h⟩⟩

abbrev reel : Roll T ⥤ DSeq C where
  obj X := X.seq
  map f := ⟨f.mat, f.good.literal⟩

instance : (reel (T := T)).Additive := ⟨by intros; rfl⟩
instance : (reel (T := T)).Faithful := ⟨fun h => MatSystem.hom_ext (congrArg DSeq.Hom.mat h)⟩

abbrev gust : Roll T ⥤ RCat T .G where
  obj X := ⟨X.out⟩
  map f := ⟨f.mat, f.good.cost⟩

instance : (gust (T := T)).Additive := ⟨by intros; rfl⟩
instance : (gust (T := T)).Faithful :=
  ⟨fun h => let hh := congrArg MatSystem.Hom.mat h; MatSystem.hom_ext hh⟩

variable {X Y : Roll T}

lemma ext {f g : X ⟶ Y} (h : reel.map f = reel.map g) : f = g :=
  reel.map_injective h

omit [T.RankComplete] in
lemma level {F : Mat X.seq Y.seq} (h : F.LevelId) :
    (rolls T).good (X := X.out) (Y := Y.out) F :=
  ⟨h.literal, ⟨_, h.nondec.drop.pushes⟩, IsRMap.level X.out.property Y.out.property h⟩

abbrev mkLevel {F : Mat X.seq Y.seq} (h : F.LevelId) : X ⟶ Y :=
  ⟨F, level h⟩

instance : HasFastSums (Roll T) where
  exists_sum {J} _ X := by
    let A j := (X j).seq
    have ha : RSeq T (DSeq.sigma A) :=
      RTame.sigma (.const _ _) (RTame.finite (fun i => (X i.2).out.property))
    exact ⟨{
      obj := of _ ha
      ι j := mkLevel (Mat.levelId_inj A j)
      π j := mkLevel (Mat.levelId_proj A j)
      ι_π_self j := MatSystem.hom_ext (Mat.inj_proj_self A j)
      ι_π_ne h := MatSystem.hom_ext (Mat.inj_proj_ne A h)
      total := by
        intro
        apply MatSystem.hom_ext
        rw [MatSystem.mat_sum]
        exact Mat.proj_inj_sum A
      ι_del j := (Mat.levelId_inj A j).nondec.drop.pushes
      π_del j := (Mat.levelId_proj A j).nondec.drop.pushes }⟩

abbrev trim (X : Roll T) (k : ℤ) : X ⟶ X :=
  mkLevel (X.seq.mask_level (X.seq.ge k))

lemma restricts {k l : ℤ} {f : X ⟶ Y} (h : f.mat.Allows k l) :
    trim X k ≫ f ≫ trim Y l = trim X k ≫ f :=
  ext (DSeq.Hom.Allows.mask_tail (f := reel.map f) h)

@[reassoc] lemma trim_trim (X : Roll T) {k l : ℤ} (h : l ≤ k) :
    trim X k ≫ trim X l = trim X k := by
  have w := restricts (f := 𝟙 X) (DSeq.Hom.Allows.id (X := X.seq) (k := k) |>.mono le_rfl h)
  simpa using w

lemma triangular (f : X ⟶ X) (h : ∀ y x, f y x ≠ 0 → X.d x < X.d y) :
    IsIso (𝟙 X - f) :=
  have r := f.mat.raises_of_strict h
  MatSystem.isIso_sub_of_geom f r
    ⟨r.nondec_geom.drop.literal, ⟨_, r.nondec_geom.drop.pushes⟩,
      f.good.cost.geom_strict h⟩

lemma delayed {D : Type*} [Category* D] [Preadditive D]
    (K : Roll T ⥤ D) [K.Additive]
    (kills : ∀ X k, K.map (trim X k) = 𝟙 _)
    {a : ℝ} (ha : 0 < a) (f : X ⟶ X) (h : Del a f) :
    IsIso (K.map (𝟙 X - f)) := by
  obtain ⟨k, hk⟩ := Mat.Pushes.strict h ha
  have : IsIso (𝟙 X - trim X k ≫ f) := by
    apply triangular
    intro y x
    change (X.seq.mask (X.seq.ge k) ≫ reel.map f) y x ≠ 0 → _
    by_cases t : X.seq.ge k x
    · rw [X.seq.mask_comp_apply _ _ _ t]
      exact fun hx => hk y x hx t
    · rw [X.seq.mask_comp_apply_zero _ _ _ t]
      simp
  have := K.map_isIso (𝟙 X - trim X k ≫ f)
  simpa only [K.map_sub, K.map_comp, kills, Category.id_comp] using this

end Roll
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
