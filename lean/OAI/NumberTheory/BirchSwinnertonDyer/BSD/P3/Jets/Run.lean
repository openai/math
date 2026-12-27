module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ProCompletion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Limits.IsLimit.LimitEpi


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C]

/-- Slots with movement in the direction of increasing both endpoints. -/
structure Run (_P : ProCompletion C) where
  slot : ℝ → ℝ → C
  weight : ℝ
  weight_nonneg : 0 ≤ weight
  len_slot (h d) : len (slot h d) = max d 0 * weight
  move {h d h' d' : ℝ} (hh : h ≤ h') (hl : h - d ≤ h' - d') : slot h d ⟶ slot h' d'
  move_id (h d) : move le_rfl le_rfl = 𝟙 (slot h d)
  move_move {h d h' d' h'' d'' : ℝ}
      (hh : h ≤ h') (hl : h - d ≤ h' - d') (hh' : h' ≤ h'') (hl' : h' - d' ≤ h'' - d'') :
    move hh hl ≫ move hh' hl' = move (hh.trans hh') (hl.trans hl')
  epi_move {h d d' : ℝ} (hl : h - d ≤ h - d') :
    Epi (move le_rfl hl)
  mono_move {h d h' d' : ℝ} (hh : h ≤ h') (hl : h - d = h' - d') :
    Mono (move hh hl.le)

namespace Run

variable {P : ProCompletion C} (R : Run P)

attribute [simp] move_id
attribute [reassoc] move_move
attribute [instance] epi_move

/-- Shortening duration, holding the high pole fixed. -/
abbrev short (h : ℝ) {d d' : ℝ} (hle : d' ≤ d) : R.slot h d ⟶ R.slot h d' :=
  R.move le_rfl (sub_le_sub_left hle h)

private def tower (h : ℝ) : ℝᵒᵈ ⥤ P.D where
  obj d := P.i.obj (R.slot h d)
  map f := P.i.map (R.short h (leOfHom f))
  map_id d := by simp [short]
  map_comp f g := by rw [← Functor.map_comp, short, short, short, move_move]

/-- The Laurent object at pole h. -/
def L (h : ℝ) : P.D := limit (R.tower h)

/-- Projection onto duration d. -/
def π (h d : ℝ) : R.L h ⟶ P.i.obj (R.slot h d) :=
  limit.π (R.tower h) d

instance (h d) : Epi (R.π h d) := by
  let : AB5StarOfSize.{0,0} P.D := AB5StarOfSize_shrink.{0,0,max u v,max u v} P.D
  refine (limit.isLimit (R.tower h)).epi_π_of_epi_map d ?_
  intro k f
  change Epi (P.i.map (R.short h (leOfHom f)))
  infer_instance

variable {h d : ℝ}

@[reassoc]
theorem π_move {d' : ℝ} (hl : h - d ≤ h - d') :
    R.π h d ≫ P.i.map (R.move le_rfl hl) = R.π h d' :=
  limit.w (R.tower h) (homOfLE (show d' ≤ d by linarith))

theorem hom_ext {X : P.D} {f g : X ⟶ R.L h}
    (e : ∀ d, f ≫ R.π h d = g ≫ R.π h d) :
    f = g :=
  limit.hom_ext e

/-- Construct a map into a Laurent object. -/
def lift {X : P.D} (f : ∀ d, X ⟶ P.i.obj (R.slot h d))
    (e : ∀ {d d'} (hle : d' ≤ d), f d ≫ P.i.map (R.short h hle) = f d') :
    X ⟶ R.L h :=
  limit.lift (R.tower h)
    ⟨X, { app := fun d => f d
          naturality := fun _ _ j => (Category.id_comp _).trans (e (leOfHom j)).symm }⟩

@[reassoc]
theorem lift_π {X : P.D} (f : ∀ d, X ⟶ P.i.obj (R.slot h d)) (e) (d) :
    R.lift f e ≫ R.π h d = f d := limit.lift_π ..

variable {h' d' h'' : ℝ}

/-- Inclusion for a pole rise. -/
def incl (hh : h ≤ h') : R.L h ⟶ R.L h' :=
  R.lift (fun d => R.π h d ≫ P.i.map (R.move hh (sub_le_sub_right hh d))) (by
    intro d d' hd
    rw [← R.π_move (sub_le_sub_left hd h)]
    simp only [Category.assoc, ← Functor.map_comp, short, move_move])

@[reassoc]
theorem incl_π (hh : h ≤ h') (hl : h - d ≤ h' - d') :
    R.incl hh ≫ R.π h' d' = R.π h d ≫ P.i.map (R.move hh hl) := by
  rw [incl, lift_π]
  nth_rw 1 [← R.π_move (sub_le_sub_left (le_max_right d d') h)]
  rw [← R.π_move (sub_le_sub_left (le_max_left d d') h)]
  simp only [Category.assoc, ← Functor.map_comp, move_move]

@[simp] theorem incl_refl (h) : R.incl (le_refl h) = 𝟙 _ := by
  apply R.hom_ext; intro d
  rw [R.incl_π le_rfl (le_refl (h-d)), move_id, P.i.map_id, Category.comp_id, Category.id_comp]

@[reassoc]
theorem incl_incl (hh : h ≤ h') (hh' : h' ≤ h'') :
    R.incl hh ≫ R.incl hh' = R.incl (hh.trans hh') := by
  apply R.hom_ext; intro d
  rw [Category.assoc, R.incl_π hh' (sub_le_sub_right hh' d),
    R.incl_π_assoc hh (sub_le_sub_right hh d), ← Functor.map_comp, move_move, ← R.incl_π]

instance (hh : h ≤ h') : Mono (R.incl hh) where
  right_cancellation f g e := by
    apply R.hom_ext; intro d
    let d' := h' - h + d
    have hl : h - d = h' - d' := by dsimp [d']; ring
    have := R.mono_move hh hl
    rw [← cancel_mono (P.i.map (R.move hh hl.le)), Category.assoc,
      Category.assoc, ← R.incl_π hh hl.le, ← Category.assoc, e,
      Category.assoc]

/-- Image on a slot. -/
@[expose] def image (d : ℝ) (X : Subobject (R.L h)) : Subobject (R.slot h d) :=
  (P.subIso _).symm (X.push (R.π h d))

/-- Inverse image from a slot (cylinder). -/
@[expose] def cyl (S : Subobject (R.slot h d)) : Subobject (R.L h) :=
  (S.fmap P.i).pull (R.π h d)

/-- Depth flag, through quotient `π`. -/
@[expose] def tail (h d : ℝ) : Subobject (R.L h) := kernelSubobject (R.π h d)

/-- A local jet ramp of given width. The slots see vanishing subobjects
of exactly the expected size. -/
structure Jet where
  width : ℝ
  width_pos : 0 < width
  van : ∀ (h : ℝ), ℝ → Subobject (R.L h)
  van_anti (h : ℝ) : Antitone (van h)
  pull_van {h h' : ℝ} (hh : h ≤ h') (s) :
    (van h' s).pull (R.incl hh) = van h s
  size_van (h s d : ℝ) :
    size (R.image d (van h s)) = max 0 (1 - max s 0 / width) * len (R.slot h d)

end Run
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets
