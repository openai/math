module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Arith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Binary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Split

/-!
# Blocks of bundles

Passing to the generic category, `b.gen`. Offset score there, `b.off`,
which is rational. If we add it to a splitting rational score, saturation
commutes with this sum. In RAM this will permit specialization identities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits P2 H SharedCat

attribute [-simp] End.one_def End.mul_def

variable {ι : Type*} [Fintype ι] {A : Arith}
section
variable {X : A.C} (b : Blocks ι (End X))

def gen : Blocks ι (End (A.η.obj X)) := b.image A.η

abbrev off (w : ι → ℝ) : SimpleScore (Cut X) := b.gen.score w

@[simp] theorem gen_p (i) : b.gen.p i = A.η.mapEndRingHom X (b.p i) := rfl

@[simp] theorem gen_sel (s) : b.gen.sel s = A.η.mapEndRingHom X (b.sel s) :=
  b.image_sel _ s

theorem liftCut_sub (s) : liftCut (b.sub s) = b.gen.sub s :=
  b.fmap_sub _ _

theorem rational_gen_sub (s) : Rational (b.gen.sub s) :=
  b.liftCut_sub s ▸ rational_liftCut _


theorem saturated_sub [Bundle X] (s) : Saturated (b.sub s) := by
  rw [sub, ← Subobject.kernel_id_sub_of_idem (b.sel_comp s)]
  exact saturated_kernel _

theorem sat_gen_sub [Bundle X] (s) : sat (b.gen.sub s) = b.sub s :=
  (b.saturated_sub s).sat_eq (b.liftCut_sub s)

theorem clear_gen_sub [Neutral X] (s) : Clear (b.gen.sub s) := by
  rw [sub_eq_push, gen_sel, Functor.mapEndRingHom_coeHom]
  exact (clear_top _).push _

theorem neutral_sub [Neutral X] (s) : Neutral (b.sub s : A.C) := by
  rw [← sat_gen_sub]
  exact (b.clear_gen_sub _).neutral

theorem generic_score (w) : (b.score w).generic = b.off w := by
  apply SimpleScore.ext
  intro t
  rw [SimpleScore.level_generic, level_score,liftCut_sub]
  exact (b.gen.level_score w t).symm

theorem rational_off (w) : (b.off w).Rational := by
  rw [← generic_score]; exact SimpleScore.rational_generic _

theorem saturated_score [Bundle X] (w) : (b.score w).Saturated := by
  intro t
  rw [level_score]
  exact b.saturated_sub _

theorem sat_off [Bundle X] (w) : (b.off w).sat (b.rational_off _) = b.score w := by
  apply SimpleScore.ext
  intro t
  rw [SimpleScore.level_sat,off, level_score, level_score,sat_gen_sub]

theorem clear_off [Neutral X] (w) : (b.off w).Clear := by
  intro t
  rw [off, level_score]
  exact b.clear_gen_sub _

variable {b}

theorem Split.liftCut {U} (h : b.Split U) : b.gen.Split (liftCut U) :=
  h.fmap _

theorem Split.sat {U : Cut X} (h : b.gen.Split U) (hu : Rational U) : b.Split (sat U) := by
  intro i
  rw [Subobject.MapsTo,hu.le_sat_iff,liftCut_push,hu.liftCut_sat]
  exact h i

theorem Split.sat_push_sel [Bundle X] {U : Cut X} (h : b.gen.Split U) (hu : Rational U) (s) :
    H.sat (U.push (b.gen.sel s).coeHom) = (H.sat U).push (b.sel s).coeHom := by
  rw [h.push_sel, hu.sat_inf (b.rational_gen_sub _),sat_gen_sub,(h.sat hu).push_sel]

theorem Splits.generic {a} (h : b.Splits a) : b.gen.Splits a.generic :=
  fun t ↦ (h t).liftCut

variable [Bundle X] {f : SimpleScore (Cut X)}

theorem Splits.sat (h : b.gen.Splits f) (hf : f.Rational) : b.Splits (f.sat hf) :=
  fun t ↦ (h t).sat (hf t)

theorem Split.sat_push_p {U : Cut X} (h : b.gen.Split U) (hu : Rational U) (i) :
    H.sat (U.push (b.gen.p i).coeHom) = (H.sat U).push (b.p i).coeHom := by
  simpa only [sel_singleton] using h.sat_push_sel hu {i}

theorem Splits.sat_add_off (h : b.gen.Splits f) (hf : f.Rational) (w) :
    (f + b.off w).sat (hf.add (b.rational_off _)) = f.sat hf + b.score w := by
  have k := h.add (b.gen.splits_score w)
  apply SimpleScore.ext
  intro t
  apply (k.sat (hf.add (b.rational_off _)) t).ext (((h.sat hf).add (b.splits_score w)) t)
  intro i
  rw [(h.sat hf).push_p_add_score, SimpleScore.level_sat, SimpleScore.level_sat,
    ← (k t).sat_push_p (hf.add (b.rational_off _) t), h.push_p_add_score]
  exact (h _).sat_push_p (hf _) _

theorem Splits.cost_add_off (h : b.gen.Splits f) (hf : f.Rational) (w) :
    (f + b.off w).cost = f.cost + (b.off w).cost := by
  apply SimpleScore.cost_add_of hf (b.rational_off _)
  rw [h.sat_add_off hf,b.sat_off]

end
open MonoidalCategory

variable {X Y : A.C} (b : Blocks ι (End X))

/-- Blocks tensored on the left with an arbitrary object. -/
def whisker (Y) : Blocks ι (End (Y ⊗ X)) := b.image (tensorLeft Y)

@[simp] theorem whisker_p (Y) (i) :
    (b.whisker Y).p i = End.coeEnd (Y ◁ (b.p i).coeHom) := rfl

@[simp] theorem whisker_sel (Y) (s) :
    (b.whisker Y).sel s = End.coeEnd (Y ◁ (b.sel s).coeHom) :=
  b.image_sel _ _

theorem whisker_sub (Y) (s) :
    (b.whisker Y).sub s = Subobject.tensor ⊤ (b.sub s) := by
  rw [sub_eq_push,whisker_sel,End.coeHom_coeEnd, ← Subobject.tensor_top_top Y X,
    Subobject.push_tensor_whiskerLeft, ← sub_eq_push]

theorem level_whisker_score (Y) (w) (t) :
    ((b.whisker Y).score w).level t = Subobject.tensor ⊤ ((b.score w).level t) := by
  rw [level_score,whisker_sub,level_score]

theorem whisker_gen_sub (Y) (s) :
    (b.whisker Y).gen.sub s = ⊤ ⊗ₖ (b.gen.sub s) := by
  rw [← liftCut_sub,whisker_sub,liftCut_tensor,liftCut_top,liftCut_sub]

theorem level_whisker_off (Y) (w) (t) :
    ((b.whisker Y).off w).level t = ⊤ ⊗ₖ ((b.off w).level t) := by
  simp only [off,level_score,whisker_gen_sub]

variable {b}

theorem Split.tensor (U : Subobject Y) {V} (h : b.Split V) :
    (b.whisker Y).Split (U.tensor V) := by
  intro i
  rw [Subobject.MapsTo,whisker_p,End.coeHom_coeEnd,Subobject.push_tensor_whiskerLeft]
  exact Subobject.tensor_mono le_rfl (h i)

theorem Split.tensorCut (U : Cut Y) {V} (h : b.gen.Split V) :
    (b.whisker Y).gen.Split (U ⊗ₖ V) := by
  intro i
  rw [Subobject.MapsTo,gen_p,whisker_p,Functor.mapEndRingHom_coeHom,End.coeHom_coeEnd]
  exact (pushCut_whiskerLeft _ U V).le.trans (tensorCut_mono le_rfl (h i))

variable (b) {Z W : A.C}

def panel (g : ι → (Y ⟶ Z)) : Y ⊗ X ⟶ Z ⊗ X :=
  ∑ i, g i ⊗ₘ (b.p i).coeHom


@[reassoc]
theorem p_panel (g : ι → (Y ⟶ Z)) (i) :
    Y ◁ (b.p i).coeHom ≫ b.panel g = g i ⊗ₘ (b.p i).coeHom := by
  rw [panel, Preadditive.comp_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [whiskerLeft_comp_tensorHom,p_comp]
  · intro j _ h
    rw [whiskerLeft_comp_tensorHom, b.p_comp_ne h.symm]; simp

@[reassoc]
theorem panel_p (g : ι → (Y ⟶ Z)) (i) :
    b.panel g ≫ Z ◁ (b.p i).coeHom = g i ⊗ₘ (b.p i).coeHom := by
  rw [panel, Preadditive.sum_comp, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [tensorHom_comp_whiskerLeft,p_comp]
  · intro j _ h
    rw [tensorHom_comp_whiskerLeft, b.p_comp_ne h]; simp

@[simp]
theorem panel_const (f : Y ⟶ Z) : b.panel (fun _ ↦ f) = f ▷ X := by
  apply (b.whisker Y).p_comp_ext; intro i
  rw [whisker_p,End.coeHom_coeEnd,p_panel,tensorHom_def']

@[reassoc]
theorem panel_comp_panel (g : ι → (Y ⟶ Z)) (h : ι → (Z ⟶ W)) :
    b.panel g ≫ b.panel h = b.panel (fun i ↦ g i ≫ h i) := by
  apply (b.whisker Y).p_comp_ext; intro i
  rw [whisker_p, End.coeHom_coeEnd, p_panel_assoc, tensorHom_def, Category.assoc,
    p_panel,p_panel,whiskerRight_comp_tensorHom]

@[reassoc]
theorem panel_sel (g : ι → (Y ⟶ Z)) (s : Set ι) [Fintype s] :
    b.panel g ≫ Z ◁ (b.sel s).coeHom = ∑ i ∈ s.toFinset, g i ⊗ₘ (b.p i).coeHom := by
  simp_rw [sel_def,End.coeHom_sum,whiskerLeft_sum,Preadditive.comp_sum,panel_p]

@[reassoc]
theorem sel_panel (g : ι → (Y ⟶ Z)) (s : Set ι) [Fintype s] :
    Y ◁ (b.sel s).coeHom ≫ b.panel g = ∑ i ∈ s.toFinset, g i ⊗ₘ (b.p i).coeHom := by
  simp_rw [sel_def,End.coeHom_sum,whiskerLeft_sum,Preadditive.sum_comp,p_panel]

/-- Spectator-controlled isomorphism. -/
def console (g : ι → (Y ≅ Z)) : Y ⊗ X ≅ Z ⊗ X where
  hom := b.panel (fun i ↦ (g i).hom)
  inv := b.panel (fun i ↦ (g i).inv)
  hom_inv_id := by rw [panel_comp_panel]; simp
  inv_hom_id := by rw [panel_comp_panel]; simp

theorem console_hom (g : ι → (Y ≅ Z)) : (b.console g).hom = b.panel (fun i ↦ (g i).hom) := rfl

theorem console_symm (g : ι → (Y ≅ Z)) :
    (b.console g).symm = b.console (fun i ↦ (g i).symm) := rfl

theorem console_inv (g : ι → (Y ≅ Z)) : (b.console g).inv = b.panel (fun i ↦ (g i).inv) := rfl

theorem console_trans (g : ι → (Y ≅ Z)) (h : ι → (Z ≅ W)) :
    b.console g ≪≫ b.console h = b.console (fun i ↦ g i ≪≫ h i) :=
  Iso.ext (b.panel_comp_panel _ _)

@[simp] theorem console_const (g : Y ≅ Z) :
    b.console (fun _ ↦ g) = g ▷ᵢ X :=
  Iso.ext (b.panel_const _)

variable {X' : A.C} (b' : Blocks ι (End X'))

@[reassoc]
theorem panel_nat (g : ι → (Y ⟶ Z)) {r : X ⟶ X'}
    (h : ∀ i, (b.p i).coeHom ≫ r = r ≫ (b'.p i).coeHom) :
    b.panel g ≫ Z ◁ r = Y ◁ r ≫ b'.panel g := by
  simp_rw [panel,Preadditive.sum_comp,Preadditive.comp_sum,tensorHom_comp_whiskerLeft,
    whiskerLeft_comp_tensorHom,h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks
