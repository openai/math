module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Angle
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.GradeDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum.BinSum
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Grade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mul
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Some identities with cuts and binary sums
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

universe u

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.H.Bundles

open SharedCat

namespace Election

section

variable {G : Type u} [SmallCategory G] [Abelian G]
  {A B : G} (s : BinSum A B)

theorem jointly {a : Subobject A} {b : Subobject B} {c : Subobject s.pt}
    (hl : Subobject.MapsTo s.inl a c) (hr : Subobject.MapsTo s.inr b c)
    (hf : Subobject.MapsTo s.fst c a) (hs : Subobject.MapsTo s.snd c b) :
    c = s.subobj a b := by
  refine le_antisymm ?_ (sup_le hl hr)
  rw [BinSum.subobj_eq_pull, le_inf_iff, ← Subobject.push_le_iff_le_pull,
    ← Subobject.push_le_iff_le_pull]
  exact ⟨hf, hs⟩

-- As in OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Ready
theorem pair_size [Length G] (a : Subobject A) (b : Subobject B) :
    size (s.subobj a b) = size a + size b :=
  (len_iso ((s.subSum a b).iso (.std ..))).trans (len_biprod _ _)

theorem pair_inf (a a' : Subobject A) (b b' : Subobject B) :
    s.subobj a b ⊓ s.subobj a' b' = s.subobj (a ⊓ a') (b ⊓ b') := by
  simp only [BinSum.subobj_eq_pull, Subobject.pull_inf]
  exact inf_inf_inf_comm ..

theorem pair_graph (f : A ⟶ B) (b : Subobject B) :
    s.subobj (b.pull f) ⊤ = s.subobj ⊥ ⊤ ⊔
      (imageSubobject (s.inl + f ≫ s.inr) ⊓ s.subobj ⊤ b) := by
  have e : s.inl + f ≫ s.inr = s.lift (𝟙 A) f := by
    simp only [BinSum.lift, Category.id_comp]
  simp only [e, BinSum.subobj_eq_pull, Subobject.pull_top, inf_top_eq, top_inf_eq,
    Subobject.pull_bot]
  rw [← Subobject.pull_push, ← Subobject.push_pull, ← Subobject.pull_comp _ s.snd,
    BinSum.lift_snd, ← Subobject.push_comp, BinSum.lift_fst, Subobject.push_id]

end

variable {R G : Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [SmallCategory G] [Abelian G] {F : R ⥤ G} [F.Additive]
    {X Y : R}

variable (F) in
abbrev fork (X Y : R) : BinSum (F.obj X) (F.obj Y) :=
  { (BinSum.std X Y).image F with
    pt := F.obj (X ⊞ Y)
    inl := F.map biprod.inl
    inr := F.map biprod.inr
    fst := F.map biprod.fst
    snd := F.map biprod.snd }

variable (F) in
theorem graph_pull (f : F.obj X ⟶ F.obj Y) (b : Subobject (F.obj Y)) :
    sumCut F (b.pull f) (⊤ : Subobject (F.obj Y)) =
      sumCut F ⊥ ⊤ ⊔ (graphCut F f ⊓ sumCut F ⊤ b) :=
  pair_graph (fork F X Y) f b

variable (F) in
theorem size_sum [Length G] (a : Subobject (F.obj X)) (b : Subobject (F.obj Y)) :
    size (sumCut F a b) = size a + size b :=
  pair_size (fork F X Y) a b

variable [MonoidalCategory R] [MonoidalPreadditive R]

variable (F) in
abbrev prodFork (Z X Y : R) :
    BinSum (F.obj (Z ⊗ X)) (F.obj (Z ⊗ Y)) :=
  { (BinSum.std X Y).image (tensorLeft Z ⋙ F) with
    pt := F.obj (Z ⊗ (X ⊞ Y))
    inl := F.map (Z ◁ biprod.inl)
    inr := F.map (Z ◁ biprod.inr)
    fst := F.map (Z ◁ biprod.fst)
    snd := F.map (Z ◁ biprod.snd) }

variable (c : Cyl F) {Z : R}

omit [Preadditive R] [HasBinaryBiproducts R] [F.Additive] [MonoidalPreadditive R] in
private theorem left_maps (a : Subobject (F.obj Z)) (f : X ⟶ Y) :
    Subobject.MapsTo (F.map (Z ◁ f)) (c.left X a) (c.left Y a) := by
  simpa only [id_tensorHom] using c.left_maps f (f := 𝟙 Z) (a := a) (b := a)
    (by rw [F.map_id]; exact .id a)

/-- The cylinder of any cut splits on extending by a sum. -/
theorem left_split (a : Subobject (F.obj Z)) (X Y : R) :
    c.left (X ⊞ Y) a = (prodFork F Z X Y).subobj (c.left X a) (c.left Y a) := by
  refine jointly (prodFork F Z X Y) ?_ ?_ ?_ ?_
  · exact left_maps c a (biprod.inl : X ⟶ X ⊞ Y)
  · exact left_maps c a (biprod.inr : Y ⟶ X ⊞ Y)
  · exact left_maps c a (biprod.fst : X ⊞ Y ⟶ X)
  · exact left_maps c a (biprod.snd : X ⊞ Y ⟶ Y)

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

variable (F) in
theorem push_distrib (Z X Y : R) (a b) :
    ((prodFork F Z X Y).subobj a b).push (F.map ((tensorLeft Z).mapBiprod X Y).hom) =
      sumCut F a b := by
  change (a.push (F.map ((tensorLeft Z).map biprod.inl)) ⊔
      b.push (F.map ((tensorLeft Z).map biprod.inr))).push _ = _
  rw [Subobject.push_sup, ← Subobject.push_comp, ← Subobject.push_comp,
    ← F.map_comp, ← F.map_comp]
  let T := tensorLeft Z
  have l : T.map biprod.inl ≫ (T.mapBiprod X Y).hom = biprod.inl := by
    rw [T.mapBiprod_hom]
    ext <;> simp [← T.map_comp]
  have r : T.map biprod.inr ≫ (T.mapBiprod X Y).hom = biprod.inr := by
    rw [T.mapBiprod_hom]
    ext <;> simp [← T.map_comp]
  rw [l, r, sumCut]
  rfl

variable [SymmetricCategory R]

theorem right_split (Z : R) (a : Subobject (F.obj X)) (b : Subobject (F.obj Y)) :
    c.right Z (sumCut F a b) = (prodFork F Z X Y).subobj (c.right Z a) (c.right Z b) := by
  rw [sumCut, Cyl.right_sup, Cyl.right_push, Cyl.right_push]
  rfl

theorem rect_split (z : Subobject (F.obj Z)) (a : Subobject (F.obj X))
    (b : Subobject (F.obj Y)) :
    c.rect z (sumCut F a b) = (prodFork F Z X Y).subobj (c.rect z a) (c.rect z b) := by
  rw [Cyl.rect, left_split, right_split, pair_inf]
  rfl

end Election
end BSD.H.Bundles

end

/-!
# Trials and lifts
-/

@[expose] public noncomputable section

universe u

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.H.Bundles

open SharedCat

namespace Election

/-- Trial: a narrow slope band in an adjusted expression. The trial
cut lattices come from extending with spectators and taking the
corresponding interval. The trial degrees will be measured in raw
units until explicit normalization. -/
structure Trial (P : Setup) where
  J : P.R
  g : Angle P J
  l : P.Cut J
  u : P.Cut J
  lt : l < u
  err : ℝ
  err_pos : 0 < err
  err_le : err ≤ 1
  band : g.d.Band l u err

namespace Trial

variable {P : Setup} (t : Trial P) {X Y Z : P.R}

open Functor.LaxMonoidal

theorem exists_trial (P : Setup) {e : ℝ} (he : 0 < e) (he' : e ≤ 1) :
    ∃ t : Trial P, t.err = e := by
  let X := 𝟙_ P.R
  let g : Angle P X := ⟨P.base X, [], 0⟩
  refine ⟨⟨X, g, ⊥, ⊤, ?_, e, he, he', ?_⟩, rfl⟩
  · refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have h' := congrArg size h
    rw [P.size_top, P.unit, size_bot] at h'
    exact zero_ne_one h'
  · rw [show g.d = P.d (P.base X) by simp [g, Angle.d]]
    exact Degree.band_full (P.ready.base_nonpos X) (P.ready.base_top X) he.le

/-- Selected interval object. -/
def S := Subobject.grade t.l t.u

/-- Its rank, used later to normalize trial degrees. -/
def m := size t.u - size t.l

theorem pos : 0 < t.m := sub_pos.mpr (size_strictMono t.lt)

theorem len_S : len t.S = t.m := by
  rw [S, len_grade, dirDist, inf_of_le_right t.lt.le]
  rfl

abbrev M := pref P.F t.S

abbrev Cut (X : P.R) := Subobject (t.M.obj X)

theorem len_M (X : P.R) : len (t.M.obj X) = t.m * P.m X := by
  rw [pref_obj, len_tensor, len_S, Setup.m]

theorem top_size (X : P.R) : size (⊤ : t.Cut X) = t.m * P.m X := by
  rw [size_top, len_M]

abbrev c := Cyl.byObject P.F t.S

theorem left (Y : P.R) (a : t.Cut X) :
    size (t.c.left Y a) = size a * P.m Y :=
  Cyl.size_byObject_left ..

theorem right (X : P.R) (b : t.Cut Y) :
    size (t.c.right X b) = P.m X * size b :=
  Cyl.size_byObject_right ..

def old (a : P.Cut X) : t.Cut X := (⊤ : Subobject t.S).tensor a

theorem old_top (X : P.R) : t.old (⊤ : P.Cut X) = ⊤ := Subobject.tensor_top_top ..

theorem old_bot (X : P.R) : t.old (⊥ : P.Cut X) = ⊥ := Subobject.tensor_bot ..

theorem size_old (a : P.Cut X) : size (t.old a) = t.m * size a := by
  rw [old, size_tensor, size_top, len_S]

theorem left_old (Y : P.R) (a : P.Cut X) :
    t.c.left Y (t.old a) = t.old (P.c.left Y a) := by
  rw [old, Cyl.byObject_left_tensor, Cyl.ofBraided_left, old]

theorem right_old (X : P.R) (b : P.Cut Y) :
    t.c.right X (t.old b) = t.old (P.c.right X b) := by
  rw [old, Cyl.byObject_right_tensor, Cyl.ofBraided_right, old]

theorem rect_old (a : t.Cut X) (b : P.Cut Y) :
    size (t.c.rect a (t.old b)) = size a * size b :=
  Cyl.size_byObject_rect_right ..

/-! ## Lifting to the ambient interval -/

def k : t.S ⟶ t.l.quot := Subobject.gradeι t.l t.u

instance : Mono t.k := inferInstanceAs (Mono (Subobject.gradeι t.l t.u))

def raw (a : t.Cut X) : Subobject (P.F.obj t.J ⊗ P.F.obj X) :=
  (a.push (t.k ▷ P.F.obj X)).pull (t.l.proj ▷ P.F.obj X)

/-- Lift a trial cut to the original lattice. -/
def lift (a : t.Cut X) : P.Cut (t.J ⊗ X) :=
  (t.raw a).push (μ P.F t.J X)

theorem lift_inf (a b : t.Cut X) : t.lift (a ⊓ b) = t.lift a ⊓ t.lift b := by
  simp only [lift, raw, Subobject.push_inf, Subobject.pull_inf]

theorem lift_sup (a b : t.Cut X) : t.lift (a ⊔ b) = t.lift a ⊔ t.lift b := by
  simp only [lift, raw, Subobject.push_sup, Subobject.pull_sup]

theorem lift_le_iff {a b : t.Cut X} : t.lift a ≤ t.lift b ↔ a ≤ b := by
  rw [lift, lift, raw, raw, Subobject.push_le_push_iff, Subobject.pull_le_pull_iff,
    Subobject.push_le_push_iff]

theorem lift_inj : Function.Injective (t.lift (X := X)) := fun _ _ h ↦
  le_antisymm (t.lift_le_iff.mp h.le) (t.lift_le_iff.mp h.ge)

theorem lift_old (a : P.Cut X) :
    t.lift (t.old a) = P.c.left X t.l ⊔ P.c.rect t.u a := by
  have h : imageSubobject t.k = t.u.push t.l.proj := Subobject.image_gradeι ..
  rw [lift, raw, old, Subobject.push_tensor_whiskerRight, Subobject.push_top, h,
    ← Subobject.push_tensor_whiskerRight, Subobject.pull_push, Subobject.kernel_whiskerRight,
    Subobject.kernel_proj, Subobject.push_sup, Cyl.ofBraided_rect, Cyl.ofBraided_left_eq]

theorem lift_bot (X : P.R) : t.lift (⊥ : t.Cut X) = P.c.left X t.l := by
  rw [← t.old_bot, lift_old, Cyl.rect_bot, sup_bot_eq]

theorem lift_top (X : P.R) : t.lift (⊤ : t.Cut X) = P.c.left X t.u := by
  rw [← t.old_top, lift_old, Cyl.rect_top, sup_of_le_right (P.c.left_mono _ t.lt.le)]

theorem lo (a : t.Cut X) : P.c.left X t.l ≤ t.lift a := by
  rw [← t.lift_bot, lift_le_iff]
  exact bot_le

theorem hi (a : t.Cut X) : t.lift a ≤ P.c.left X t.u := by
  rw [← t.lift_top, lift_le_iff]
  exact le_top

theorem lift_cont : Continuous (t.lift (X := X)) :=
  (continuous_push _).comp ((continuous_pull _).comp (continuous_push _))

theorem size_lift (a : t.Cut X) :
    size (t.lift a) = size a + size t.l * P.m X := by
  rw [lift, raw, size_push_of_mono, size_pull]
  have h : imageSubobject (t.l.proj ▷ P.F.obj X) = ⊤ :=
    Subobject.image_eq_top_iff.mpr inferInstance
  rw [h, top_inf_eq, Subobject.kernel_whiskerRight, Subobject.kernel_proj,
    size_tensor, size_top, size_push_of_mono, add_comm, Setup.m]

private theorem onto {A B C D : P.G} (i : A ⟶ B) (q : C ⟶ B) (f : C ⟶ D) [IsIso f]
    (z : Subobject D)
    (h : (((⊥ : Subobject A).push i).pull q).push f ≤ z)
    (k : z ≤ (((⊤ : Subobject A).push i).pull q).push f) :
    ∃ a : Subobject A, ((a.push i).pull q).push f = z := by
  rw [Subobject.push_bot, Subobject.pull_bot, Subobject.push_le_iff_le_pull] at h
  rw [← Subobject.pull_le_pull_iff f, Subobject.pull_push_of_mono, Subobject.push_top,
    ← Subobject.push_le_iff_le_pull] at k
  refine ⟨((z.pull f).push q).pull i, ?_⟩
  rw [Subobject.push_pull_of_le k, Subobject.pull_push, sup_of_le_right h,
    Subobject.push_pull_of_epi]

theorem lift_onto {z : P.Cut (t.J ⊗ X)}
    (h : P.c.left X t.l ≤ z) (k : z ≤ P.c.left X t.u) : ∃ a, t.lift a = z := by
  rw [← lift_bot] at h
  rw [← lift_top] at k
  exact onto _ _ _ _ h k

theorem lift_maps (a : t.Cut X) (b : t.Cut Y) (f : X ⟶ Y) :
    Subobject.MapsTo (P.F.map (t.J ◁ f)) (t.lift a) (t.lift b) ↔
      Subobject.MapsTo (t.M.map f) a b := by
  rw [lift, lift, raw, raw, Subobject.MapsTo, ← Subobject.push_comp,
    ← μ_natural_right, Subobject.push_comp, Subobject.push_le_push_iff,
    ← Subobject.push_le_iff_le_pull, ← Subobject.push_comp, whisker_exchange,
    Subobject.push_comp, Subobject.push_pull_of_epi, ← Subobject.push_comp,
    ← whisker_exchange, Subobject.push_comp, Subobject.push_le_push_iff]
  rfl

theorem lift_push (a : t.Cut X) (i : X ≅ Y) :
    (t.lift a).push (P.F.map (t.J ◁ i.hom)) = t.lift (a.push (t.M.map i.hom)) := by
  apply le_antisymm
  · exact (t.lift_maps ..).mpr (.push ..)
  · rw [← Subobject.push_le_push_iff (P.F.map (t.J ◁ i.inv)),
      ← Subobject.push_comp, ← Functor.map_comp, ← whiskerLeft_comp, Iso.hom_inv_id,
      whiskerLeft_id, CategoryTheory.Functor.map_id, Subobject.push_id]
    apply (t.lift_maps ..).mpr
    rw [Subobject.MapsTo, ← Subobject.push_comp, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Subobject.push_id]

private theorem extend_push {A B : P.G} (f : A ⟶ B) (Y : P.R)
    (u : Subobject (A ⊗ P.F.obj X)) :
    ((Cyl.byObject P.F A).left Y u).push (f ▷ P.F.obj (X ⊗ Y)) =
      (Cyl.byObject P.F B).left Y (u.push (f ▷ P.F.obj X)) := by
  rw [Cyl.byObject_left, Cyl.prefIso_hom, ← Subobject.push_comp,
    Category.assoc, whisker_exchange, ← associator_naturality_left_assoc,
    Subobject.push_comp, Subobject.push_tensor_whiskerRight,
    Cyl.byObject_left, Cyl.prefIso_hom]

private theorem raw_left_le (a : t.Cut X) (Y : P.R) :
    (Cyl.byObject P.F (P.F.obj t.J)).left Y (t.raw a) ≤ t.raw (t.c.left Y a) := by
  rw [raw, raw, ← Subobject.push_le_iff_le_pull, extend_push, extend_push,
    Subobject.push_pull_of_epi]

private theorem left_raw (a : t.Cut X) (Y : P.R) :
    (P.c.left Y (t.lift a)).push (P.F.map (α_ t.J X Y).hom) =
      ((Cyl.byObject P.F (P.F.obj t.J)).left Y (t.raw a)).push (μ P.F t.J (X ⊗ Y)) := by
  rw [lift, Cyl.ofBraided_left_eq, ← Subobject.push_tensor_whiskerRight,
    ← Subobject.push_comp (μ P.F (t.J ⊗ X) Y), ← Subobject.push_comp,
    associativity, Cyl.byObject_left, Cyl.prefIso_hom, ← Subobject.push_comp,
    Category.assoc]

/-- Lifting commutes with cylinder extension up to associativity. -/
theorem lift_left (a : t.Cut X) (Y : P.R) :
    (P.c.left Y (t.lift a)).push (P.F.map (α_ t.J X Y).hom) =
      t.lift (t.c.left Y a) := by
  have h : (P.c.left Y (t.lift a)).push (P.F.map (α_ t.J X Y).hom) ≤
      t.lift (t.c.left Y a) := by
    rw [left_raw, lift]
    exact Subobject.push_mono _ (raw_left_le ..)
  by_contra hn
  apply (size_strictMono (lt_of_le_of_ne h hn)).ne
  rw [size_push_of_mono, P.left, size_lift, size_lift, t.left]
  have hm : P.m (X ⊗ Y) = P.m X * P.m Y := by
    rw [← P.size_top, ← P.c.left_top, P.left, P.size_top]
  rw [hm, add_mul, mul_assoc]

end Trial
end Election
end BSD.H.Bundles

end

/-!
# Trial degrees and their properties
-/

@[expose] public noncomputable section

universe u

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.H.Bundles

open SharedCat

namespace Election

namespace Trial

variable {P : Setup} (t : Trial P) {X Y Z : P.R}

theorem rat_lo (x : P.Mark X) :
    (t.g.times x).d.Rat (t.lift (⊥ : t.Cut X)) := by
  rw [lift_bot]
  exact t.g.rat_left x t.band.low

theorem rat_hi (x : P.Mark X) :
    (t.g.times x).d.Rat (t.lift (⊤ : t.Cut X)) := by
  rw [lift_top]
  exact t.g.rat_left x t.band.high

/-- Trial degree in raw units. -/
def d (x : P.Mark X) : Degree (t.Cut X) :=
  (t.g.times x).d.pull t.lift t.lift_cont t.lift_inf t.lift_sup
    (t.rat_lo x) (t.rat_hi x)

theorem apply (x : P.Mark X) (a) :
    t.d x a = (t.g.times x).d (t.lift a) + ↑(-(t.g.times x).d.val (t.lift ⊥)) := by
  rw [d, Degree.pull_apply]

theorem rat (x : P.Mark X) (a) : (t.d x).Rat a ↔ (t.g.times x).d.Rat (t.lift a) := by
  rw [d, Degree.pull_rat]

theorem val (x : P.Mark X) {a} (ha : (t.d x).Rat a) :
    (t.d x).val a = (t.g.times x).d.val (t.lift a) - (t.g.times x).d.val (t.lift ⊥) := by
  rw [d, Degree.pull_val]
  exact (t.rat _ _).mp ha

/-! ## Scheme -/

theorem invariant {x : P.Mark X} {y : P.Mark Y} {i : X ≅ Y}
    (hi : P.D.Structural x y i) (a : t.Cut X) :
    t.d y (a.push (t.M.map i.hom)) = t.d x a := by
  have h (b) :
      (t.g.times y).d (t.lift (b.push (t.M.map i.hom))) = (t.g.times x).d (t.lift b) := by
    rw [← t.lift_push, t.g.times_invariant hi]
  rw [apply, apply, h]
  have h₀ := h ⊥
  rw [Subobject.push_bot] at h₀
  simp only [Degree.val, h₀]

private theorem lift_sum (a : t.Cut X) (b : t.Cut Y) :
    t.lift (sumCut t.M a b) = (prodFork P.F t.J X Y).subobj (t.lift a) (t.lift b) :=
  jointly (prodFork P.F t.J X Y)
    ((t.lift_maps _ _ biprod.inl).mpr ((fork t.M X Y).mapsTo_inl a b))
    ((t.lift_maps _ _ biprod.inr).mpr ((fork t.M X Y).mapsTo_inr a b))
    ((t.lift_maps _ _ biprod.fst).mpr ((fork t.M X Y).mapsTo_fst a b))
    ((t.lift_maps _ _ biprod.snd).mpr ((fork t.M X Y).mapsTo_snd a b))

private theorem score_sum (p : Tilt (P.Cut Z))
    (a : P.Cut (Z ⊗ X)) (b : P.Cut (Z ⊗ Y)) :
    (p.via (P.c.left _)).score ((prodFork P.F Z X Y).subobj a b) =
      (p.via (P.c.left X)).score a + (p.via (P.c.left Y)).score b := by
  induction p with
  | nil => simp
  | cons i p ih =>
    simp only [Tilt.via_cons, Tilt.score_cons]
    rw [ih, left_split, pair_inf, pair_size, mul_add]
    exact add_add_add_comm _ _ _ _

private theorem angle_sum (g : Angle P Z) (x : P.Mark X) (y : P.Mark Y)
    (a : P.Cut (Z ⊗ X)) (b : P.Cut (Z ⊗ Y)) :
    (g.times (P.D.add x y)).d ((prodFork P.F Z X Y).subobj a b) =
      (g.times x).d a + (g.times y).d b := by
  have h := P.scheme.invariant (P.ready.distrib_left g.mark x y) ((prodFork P.F Z X Y).subobj a b)
  erw [push_distrib P.F Z X Y a b, P.scheme.sum] at h
  rw [Angle.apply, Angle.apply, Angle.apply]
  simp only [Angle.times, Angle.cost]
  rw [← h, score_sum, pair_size, mul_add, ← sub_add_sub_comm, WithBot.coe_add]
  exact add_add_add_comm _ _ _ _

theorem sum (x : P.Mark X) (y : P.Mark Y) (a : t.Cut X) (b : t.Cut Y) :
    t.d (P.D.add x y) (sumCut t.M a b) = t.d x a + t.d y b := by
  have e (a b) :
      (t.g.times (P.D.add x y)).d (t.lift (sumCut t.M a b)) =
        (t.g.times x).d (t.lift a) + (t.g.times y).d (t.lift b) := by
    rw [lift_sum, angle_sum]
  have e₀ :
      (t.g.times (P.D.add x y)).d.val (t.lift ⊥) =
        (t.g.times x).d.val (t.lift ⊥) + (t.g.times y).d.val (t.lift ⊥) := by
    rw [← WithBot.coe_eq_coe, WithBot.coe_add, (t.rat_lo _).coe, (t.rat_lo _).coe,
      (t.rat_lo _).coe, ← e]
    simp [sumCut]
  rw [apply, e, e₀, neg_add, WithBot.coe_add, apply, apply]
  exact add_add_add_comm _ _ _ _

def scheme : Scheme P.D t.M where
  degree := t.d
  invariant := t.invariant
  sum := t.sum

/-! ## Old cuts and cylinders -/

/-- Old rational cut: trial degree is exactly scaled old degree. -/
theorem degree_old (x : P.Mark X) {a : P.Cut X} (ha : (P.d x).Rat a) :
    t.d x (t.old a) = ↑(t.m * (P.d x).val a) := by
  obtain ⟨h,k⟩ := t.g.tile x t.lt.le t.band.low t.band.high ha
  rw [t.band.center, sub_self, zero_mul, zero_add] at k
  rw [apply, lift_old, lift_bot, ← h.coe, ← WithBot.coe_add, ← sub_eq_add_neg, k, m]

theorem rat_old (x : P.Mark X) {a} (ha : (P.d x).Rat a) :
    (t.d x).Rat (t.old a) := Degree.rat_of_le (t.degree_old x ha).ge

theorem val_old (x : P.Mark X) {a} (ha : (P.d x).Rat a) :
    (t.d x).val (t.old a) = t.m * (P.d x).val a := by
  rw [← WithBot.coe_eq_coe, (t.rat_old x ha).coe, t.degree_old x ha]

theorem top (x : P.Mark X) : (t.d x).val ⊤ = t.m * (P.d x).val ⊤ := by
  rw [← t.old_top, t.val_old x (P.d x).rat_top]

private theorem lift_degree_left (x : P.Mark X) (y : P.Mark Y) {a} (ha : (t.d x).Rat a) :
    (t.g.times (P.mul x y)).d (t.lift (t.c.left Y a)) =
      ↑((t.g.times x).d.val (t.lift a) * P.m Y + size (t.lift a) * (P.d y).val ⊤) := by
  rw [← t.lift_left, Angle.times_assoc, Angle.left _ _ ((t.rat x _).mp ha)]

/-- Exact degree formula for cylinders (rational input), trial on
first axis and old degree of the second. -/
theorem degree_left (x : P.Mark X) (y : P.Mark Y) {a} (ha : (t.d x).Rat a) :
    t.d (P.mul x y) (t.c.left Y a) =
      ↑((t.d x).val a * P.m Y + size a * (P.d y).val ⊤) := by
  have h :
      (t.g.times (P.mul x y)).d.val (t.lift ⊥) =
        (t.g.times x).d.val (t.lift ⊥) * P.m Y + size (t.lift (⊥ : t.Cut X)) * (P.d y).val ⊤ := by
    rw [← WithBot.coe_eq_coe, (t.rat_lo _).coe, ← t.lift_degree_left x y (t.d x).rat_bot,
      Cyl.left_bot]
  rw [apply, t.lift_degree_left x y ha, h, val _ _ ha, ← WithBot.coe_add,
    WithBot.coe_eq_coe, size_lift, size_lift, size_bot]
  ring

theorem degree_right (x : P.Mark X) (y : P.Mark Y) {b} (hb : (t.d y).Rat b) :
    t.d (P.mul x y) (t.c.right X b) =
      ↑((t.d y).val b * P.m X + size b * (P.d x).val ⊤) := by
  rw [Cyl.right, t.invariant (P.D.braid y x), t.degree_left y x hb]

theorem rat_left (x : P.Mark X) (y : P.Mark Y) {a} (ha : (t.d x).Rat a) :
    (t.d (P.mul x y)).Rat (t.c.left Y a) :=
  Degree.rat_of_le (t.degree_left x y ha).ge

theorem rat_right (x : P.Mark X) (y : P.Mark Y) {b} (hb : (t.d y).Rat b) :
    (t.d (P.mul x y)).Rat (t.c.right X b) :=
  Degree.rat_of_le (t.degree_right x y hb).ge

theorem val_left (x : P.Mark X) (y : P.Mark Y) {a} (ha : (t.d x).Rat a) :
    (t.d (P.mul x y)).val (t.c.left Y a) =
      (t.d x).val a * P.m Y + size a * (P.d y).val ⊤ := by
  rw [← WithBot.coe_eq_coe, (t.rat_left x y ha).coe, t.degree_left x y ha]

theorem val_right (x : P.Mark X) (y : P.Mark Y) {b} (hb : (t.d y).Rat b) :
    (t.d (P.mul x y)).val (t.c.right X b) =
      (t.d y).val b * P.m X + size b * (P.d x).val ⊤ := by
  rw [← WithBot.coe_eq_coe, (t.rat_right x y hb).coe, t.degree_right x y hb]

/-! ## Uniform bounds -/

/-- Trial slopes of neutral marks are all within the error. -/
theorem base_support (X : P.R) : (t.d (P.base X)).Supported (-t.err) t.err := by
  rw [Degree.support_iff]
  intro a ha
  have h := (t.g.band X t.band).bound (t.lift a) (t.lo a) (t.hi a)
    ((t.rat _ _).mp ha)
  rw [← t.lift_top, ← t.lift_bot, size_lift, size_lift, size_lift, size_bot] at h
  rw [t.val _ ha, t.val _ (t.d (P.base X)).rat_top, sub_sub_sub_cancel_right]
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, sub_zero] at h
  exact h

theorem variation (x y : P.Mark X) :
    ∃ r, 0 ≤ r ∧ ∀ t : Trial P, (t.d x).CostLe (t.d y) r := by
  obtain ⟨r,hr,h⟩ := P.ready.variation x y
  refine ⟨r,hr, fun t ↦ ?_⟩
  have w := t.g.costLe x y (h _ t.g.mark)
  have e (a) : (t.d x).Rat a ↔ (t.d y).Rat a := by rw [rat, rat, w.rat]
  refine ⟨e, fun {a b} le ha hb ↦ ?_⟩
  have k := w.bound (t.lift_le_iff.mpr le) ((t.rat x a).mp ha) ((t.rat x b).mp hb)
  rw [size_lift, size_lift, add_sub_add_right_eq_sub] at k
  rw [t.val x hb, t.val x ha, t.val y ((e b).mp hb), t.val y ((e a).mp ha),
    sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  exact k

theorem bounds (x : P.Mark X) :
    ∃ r, 0 ≤ r ∧ ∀ t : Trial P, (t.d x).Supported (-r) r := by
  obtain ⟨r,hr,h⟩ := variation (P.base X) x
  refine ⟨1+r, add_nonneg (by norm_num) hr, fun t ↦ ?_⟩
  exact ((h t).support (t.base_support X)).mono (by linarith only [t.err_le])
    (by linarith only [t.err_le])

end Trial
end Election
end BSD.H.Bundles

end
end OAI.NumberTheory.BirchSwinnertonDyer
