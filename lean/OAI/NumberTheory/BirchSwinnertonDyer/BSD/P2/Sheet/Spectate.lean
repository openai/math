module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Portrait
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs

/-!
# Spectators

A sheet image under a length-scaling exact functor inherits sharpness
or portraits when relevant. Used in JoinWire (spectator identification)
and TileImpl (adjusting normalization via grading).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Sheet
open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C D : Type*} [Category* C] [Abelian C] [Length C]
  [Category* D] [Abelian D] [Length D] {I : Type*} [SemilatticeInf I]

structure Image (S : Sheet I C) (T : Sheet I D) (c : ℝ) where
  F : C ⥤ D
  [left : PreservesFiniteLimits F]
  [right : PreservesFiniteColimits F]
  scale (X) : len (F.obj X) = c * len X
  app (i) : F.obj (S.obj i) ≅ T.obj i
  naturality {i j} (h : i ≤ j) : F.map (S.incl h) ≫ (app j).hom = (app i).hom ≫ T.incl h

namespace Image

attribute [instance] left right

/-- Canonical image sheet. -/
def ofFunctor (S : Sheet I C) (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {c : ℝ} (h : ∀ X, len (F.obj X) = c * len X) : S.Image (S.mapLeftExact F) c where
  F := F
  scale := h
  app _ := Iso.refl _
  naturality _ := (Category.comp_id _).trans (Category.id_comp _).symm

variable {S : Sheet I C} {T : Sheet I D} {c} (E : S.Image T c) {i j k : I}

instance : E.F.Additive := E.F.additive_of_preserves_binary_products

include E

lemma length (i) : len (T.obj i) = c * len (S.obj i) :=
  (len_iso (E.app i).symm).trans (E.scale _)

def reindex {K : Type*} [SemilatticeInf K] (f : K → I)
    (hf : ∀ a b, f (a ⊓ b) = f a ⊓ f b) :
    (S.reindex f hf).Image (T.reindex f hf) c where
  F := E.F
  scale := E.scale
  app i := E.app (f i)
  naturality _ := E.naturality _

/-- Transport of a morphism between two sheet objects. -/
def map (f : S.obj i ⟶ S.obj j) : T.obj i ⟶ T.obj j :=
  (E.app i).inv ≫ E.F.map f ≫ (E.app j).hom

@[reassoc] lemma app_map (f : S.obj i ⟶ S.obj j) :
    (E.app i).hom ≫ E.map f = E.F.map f ≫ (E.app j).hom := by
  rw [map, Iso.hom_inv_id_assoc]

@[simp] lemma map_zero : E.map (0 : S.obj i ⟶ S.obj j) = 0 := by simp [map]

lemma map_add (f g : S.obj i ⟶ S.obj j) : E.map (f+g) = E.map f + E.map g := by
  simp [map, Preadditive.comp_add, Preadditive.add_comp]

lemma map_sub (f g : S.obj i ⟶ S.obj j) : E.map (f-g) = E.map f - E.map g := by
  simp [map, Preadditive.comp_sub, Preadditive.sub_comp]

lemma map_comp (f : S.obj i ⟶ S.obj j) (g : S.obj j ⟶ S.obj k) :
    E.map (f ≫ g) = E.map f ≫ E.map g := by simp [map]

lemma map_incl (h : i ≤ j) : E.map (S.incl h) = T.incl h := by
  rw [map, E.naturality, Iso.inv_hom_id_assoc]

@[simp] lemma map_id (i) : E.map (𝟙 (S.obj i)) = 𝟙 _ := by simp [map]

/-- Transport of a cut (arbitrary subobject). -/
def part (A : Subobject (S.obj i)) : Subobject (T.obj i) :=
  (A.fmap E.F).push (E.app i).hom

lemma reindex_part {K : Type*} [SemilatticeInf K] (f : K → I)
    (hf : ∀ a b, f (a ⊓ b) = f a ⊓ f b) {a : K}
    (A : Subobject ((S.reindex f hf).obj a)) :
    (E.reindex f hf).part A = E.part (i := f a) A := rfl

lemma size_part (A : Subobject (S.obj i)) :
    size (E.part A) = c * size A := by
  rw [part, size_push_of_mono, Subobject.fmap_eq_mk, size_mk, E.scale]
  rfl

lemma monotone_part : Monotone (E.part (i := i)) :=
  fun _ _ h => Subobject.push_mono _ (Subobject.fmap_mono E.F h)

@[simp] lemma part_top : E.part (⊤ : Subobject (S.obj i)) = ⊤ := by
  rw [part, Subobject.fmap_top, Subobject.push_top]
  exact Subobject.image_eq_top_iff.mpr inferInstance

@[simp] lemma part_bot : E.part (⊥ : Subobject (S.obj i)) = ⊥ := by
  rw [part, Subobject.fmap_bot, Subobject.push_bot]

lemma part_inf (A B : Subobject (S.obj i)) :
    E.part (A ⊓ B) = E.part A ⊓ E.part B := by
  simp only [part, Subobject.fmap_inf, Subobject.push_inf]

lemma part_sup (A B : Subobject (S.obj i)) :
    E.part (A ⊔ B) = E.part A ⊔ E.part B := by
  simp only [part, Subobject.fmap_sup, Subobject.push_sup]

lemma part_push (f : S.obj i ⟶ S.obj j) (A : Subobject (S.obj i)) :
    E.part (A.push f) = (E.part A).push (E.map f) := by
  rw [part, part, Subobject.fmap_push,
    ← Subobject.push_comp, ← Subobject.push_comp, E.app_map]

lemma part_pull (f : S.obj i ⟶ S.obj j) (B : Subobject (S.obj j)) :
    E.part (B.pull f) = (E.part B).pull (E.map f) := by
  apply Subobject.pull_injective (E.app i).hom
  rw [part, part, Subobject.pull_push_of_mono, Subobject.fmap_pull,
    ← Subobject.pull_comp, E.app_map, Subobject.pull_comp, Subobject.pull_push_of_mono]

lemma part_image (f : S.obj i ⟶ S.obj j) :
    E.part (imageSubobject f) = imageSubobject (E.map f) := by
  rw [← Subobject.push_top, E.part_push, E.part_top, Subobject.push_top]

lemma part_cut (h : i ≤ j) : E.part (S.cut h) = T.cut h := by
  rw [cut_eq_image, E.part_image, E.map_incl]
  rfl

lemma part_push_incl (h : i ≤ j) (A) :
    E.part (A.push (S.incl h)) = (E.part A).push (T.incl h) := by
  rw [E.part_push, E.map_incl]

lemma part_pull_incl (h : i ≤ j) (B) :
    E.part (B.pull (S.incl h)) = (E.part B).pull (T.incl h) := by
  rw [E.part_pull, E.map_incl]

lemma part_kernel (f : S.obj i ⟶ S.obj j) :
    E.part (kernelSubobject f) = kernelSubobject (E.map f) := by
  rw [← Subobject.pull_bot, E.part_pull, E.part_bot, Subobject.pull_bot]

def partHom (i) : BoundedLatticeHom (Subobject (S.obj i)) (Subobject (T.obj i)) where
  toFun := E.part
  map_sup' := E.part_sup
  map_inf' := E.part_inf
  map_top' := E.part_top
  map_bot' := E.part_bot

lemma part_finset_inf {ι : Type*} (s : Finset ι) (g : ι → Subobject (S.obj i)) :
    E.part (s.inf g) = s.inf (fun j => E.part (g j)) :=
  map_finset_inf (E.partHom i) s g

lemma part_finset_sup {ι : Type*} (s : Finset ι) (g : ι → Subobject (S.obj i)) :
    E.part (s.sup g) = s.sup (fun j => E.part (g j)) :=
  map_finset_sup (E.partHom i) s g

lemma dist_part (A B : Subobject (S.obj i)) :
    dist (E.part A) (E.part B) = c * dist A B := by
  rw [LengthLattice.dist_eq, LengthLattice.dist_eq, ← E.part_sup, ← E.part_inf,
    E.size_part, E.size_part, mul_sub]

lemma continuous_part : Continuous (E.part (i := i)) := by
  apply LipschitzWith.continuous (K := Real.toNNReal c)
  refine LipschitzWith.of_dist_le_mul fun A B => ?_
  rw [E.dist_part]
  exact mul_le_mul_of_nonneg_right (le_max_left c 0) dist_nonneg

variable [Length.Complete C] [Length.Complete D]

lemma part_iInf {ι : Sort*} (g : ι → Subobject (S.obj i)) :
    E.part (⨅ j, g j) = ⨅ j, E.part (g j) := by
  rw [← Equiv.plift.surjective.iInf_comp g,
    ← Equiv.plift.surjective.iInf_comp (fun j => E.part (g j))]
  refine tendsto_nhds_unique ?_ (tendsto_finset_inf _)
  simpa only [Function.comp_def, E.part_finset_inf] using
    (E.continuous_part.tendsto _).comp (tendsto_finset_inf (g ∘ Equiv.plift))

lemma part_iSup {ι : Sort*} (g : ι → Subobject (S.obj i)) :
    E.part (⨆ j, g j) = ⨆ j, E.part (g j) := by
  rw [← Equiv.plift.surjective.iSup_comp g,
    ← Equiv.plift.surjective.iSup_comp (fun j => E.part (g j))]
  refine tendsto_nhds_unique ?_ (tendsto_finset_sup _)
  simpa only [Function.comp_def, E.part_finset_sup] using
    (E.continuous_part.tendsto _).comp (tendsto_finset_sup (g ∘ Equiv.plift))

end Image
end BSD.P2.Sheet

namespace BSD.P2

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C D : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  [Category* D] [Abelian D] [Length D] [Length.Complete D]
  {c r : ℝ}

attribute [local instance 2000] Preorder.smallCategory

namespace Sheet.Image

section Pair
variable {S : PairSheet C} {T : PairSheet D} (E : S.Image T c)

omit [Length.Complete C] [Length.Complete D] in
lemma part_lower (X a) : E.part (S.lower X a) = T.lower X a :=
  E.part_cut _

omit [Length.Complete C] [Length.Complete D] in
lemma part_test (X x y) : E.part (S.test X x y) = T.test X x y := by
  rw [S.test_eq, T.test_eq, E.part_sup, E.part_cut, E.part_cut]

lemma part_vanish (X p) : E.part (S.vanish X p) = T.vanish X p := by
  rw [S.vanish_eq, T.vanish_eq]
  simp only [E.part_iInf, E.part_test]

lemma part_rx (X p) : E.part (S.kernel X p) = T.kernel X p := by
  rw [S.kernel_eq, T.kernel_eq, E.part_inf, E.part_vanish, E.part_lower]

include E

lemma guardRule (h : S.HasGuard) : T.HasGuard := by
  intro P Q V hs
  filter_upwards [h hs] with X hX
  rw [← E.part_lower, ← E.part_rx, ← E.part_rx, ← E.part_sup]
  exact E.monotone_part hX

lemma sharp (h : S.IsSharp r) : T.IsSharp (c*r) where
  lengths X := by rw [E.length, h.lengths, mul_assoc]
  nullLength hp hs hn X := by
    rw [← E.part_vanish, E.size_part, h.nullLength hp hs hn, mul_assoc]
  pullback hp hs _ _ h' := by
    rw [← E.part_vanish, ← E.part_pull_incl h', h.pullback hp hs, E.part_vanish]
  eventualLength hp hs hc := by
    filter_upwards [h.eventualLength hp hs hc] with X hX
    rw [← E.part_vanish, E.size_part, hX, mul_assoc]
  guardRule := E.guardRule h.guardRule
  guardSwap := guardRule (E.reindex Prod.swap (fun _ _ => rfl)) h.guardSwap

end Pair

section Flags

variable {I : Type*} [SemilatticeInf I] {S : Sheet I C} {T : Sheet I D}
  (E : S.Image T c) {i : I}

lemma isMap : Score.IsMap (E.part (i := i)) :=
  .of_continuous E.monotone_part E.continuous_part E.part_bot E.part_top

def score (f : Score (Subobject (S.obj i))) : Score (Subobject (T.obj i)) :=
  f.map _ E.isMap

lemma level_score (f : Score (Subobject (S.obj i))) (t) :
    (E.score f).level t = E.part (f.level t) := rfl

@[simp] lemma score_zero : E.score (i := i) 0 = 0 := by simp [score]

lemma score_eval {α : Type*} (v : α → Score (Subobject (S.obj i))) (e : Term α) :
    E.score (e.eval v) = e.eval (E.score ∘ v) :=
  e.map_eval v _ _ E.part_inf E.part_sup

end Flags

section Wire

variable {W : Wire C} {V : Wire D} (E : W.Image V c)

omit [Length.Complete C] [Length.Complete D] in
include E in
lemma lengths (h : W.HasLengths r) : V.HasLengths (c*r) := by
  intro p
  rw [E.length, h, mul_assoc]

lemma score_depth (h : W.HasLengths r) (p d) :
    E.score (W.depth p d) = V.depth p d := by
  by_cases hd : 0 < d
  · ext1 t
    rw [level_score, (h.below p).depth_level hd, ((E.lengths h).below p).depth_level hd,
      E.part_cut]
  · rw [W.depth_of_not_pos p hd, V.depth_of_not_pos p hd, E.score_zero]

variable {ι : Type} {P : ι → Pencil} {u : Factorial} {a : ι → ℚ}

def jets (J : W.Jets P) : V.Jets P := fun p i x => E.score (J p i x)

lemma score_mark (h : W.HasLengths r) (J : W.Jets P) (p) :
    E.score ∘ W.mark P p (J p) = V.mark P p (E.jets J p) := by
  funext m
  cases m with
  | jet => rfl
  | pin =>
    rw [Function.comp_apply, Wire.mark, Wire.mark]
    split
    · exact E.score_depth h ..
    · exact E.score_zero

lemma portrait {J : W.Jets P} (h : Wire.Portrait u a r J) :
    Wire.Portrait u a (c*r) (E.jets J) where
  len := E.lengths h.len
  compat e i x t := by
    simp only [jets, level_score]
    rw [← E.part_pull_incl e, h.compat e]
  displays p e t := by
    rw [← E.score_mark h.len, ← E.score_eval, E.level_score, E.size_part, h.displays, mul_assoc]

end Wire
end Sheet.Image

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
