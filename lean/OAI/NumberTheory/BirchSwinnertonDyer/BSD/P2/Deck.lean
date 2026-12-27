module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs.BitSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory

noncomputable section

namespace BSD.P2.Score
open SharedCat H

variable {A : Arith} {X Y Z : A.C}

/-- Cost-zero levels in the neutral setting. -/
def Hyaline (f : Score (Cut X)) : Prop := ∀ a, Clear (f.level a)

theorem isMap_pushCut_iso (e : X ≅ Y) : IsMap (pushCut e.hom) :=
  IsMap.of_continuous (pushCut_mono _) (continuous_pushCut _)
    (pushCut_bot _) (pushCut_top_of_epi _)

theorem isMap_leftCy (X Y : A.C) : IsMap (fun U : Cut X => U ⊗ₖ (⊤ : Cut Y)) :=
  IsMap.of_continuous (fun _ _ h => tensorCut_mono h le_rfl)
    (lipschitz_tensorCut_right _ _).continuous (bot_tensorCut ..) (tensorCut_top_top ..)

theorem isMap_rightCy (X Y : A.C) : IsMap (fun V : Cut Y => (⊤ : Cut X) ⊗ₖ V) :=
  IsMap.of_continuous (fun _ _ h => tensorCut_mono le_rfl h)
    (lipschitz_tensorCut_left _ _).continuous (tensorCut_bot ..) (tensorCut_top_top ..)

/-- Action by an isomorphism. -/
def slideIso (e : X ≅ Y) (f : Score (Cut X)) : Score (Cut Y) :=
  f.map _ (isMap_pushCut_iso e)

scoped infixr:74 " ▶ₛ " => Score.slideIso

def leftCy (f : Score (Cut X)) (Y : A.C) : Score (Cut (X ⊗ Y)) :=
  f.map _ (isMap_leftCy ..)

def rightCy (X : A.C) (g : Score (Cut Y)) : Score (Cut (X ⊗ Y)) :=
  g.map _ (isMap_rightCy ..)

/-- External product. -/
def boxtimes (f : Score (Cut X)) (g : Score (Cut Y)) : Score (Cut (X ⊗ Y)) :=
  f.leftCy Y + g.rightCy X

scoped infixr:70 " ⊠ₛ " => Score.boxtimes

section
variable (Y : A.C) (f g : Score (Cut X))

@[simp] theorem level_leftCy (a : ℝ) : (leftCy f Y).level a = (f.level a) ⊗ₖ ⊤ := rfl

@[simp] theorem strict_leftCy (a : ℝ) : (leftCy f Y).strict a = (f.strict a) ⊗ₖ ⊤ :=
  strict_map ..

@[simp] theorem leftCy_const (c : ℝ) :
    leftCy (const c : Score (Cut X)) Y = const c :=
  map_const ..

@[simp] theorem leftCy_zero :
    leftCy (0 : Score (Cut X)) Y = 0 :=
  map_zero ..

@[simp] theorem leftCy_scale (c : ℝ) :
    leftCy (f.scale c) Y = (leftCy f Y).scale c :=
  map_scale ..

@[simp] theorem leftCy_add :
    leftCy (f + g) Y = (leftCy f Y) + (leftCy g Y) :=
  map_add_of _ _ _ _ (fun _ _ => inf_tensorCut ..) (fun _ _ => sup_tensorCut ..)

@[simp] theorem leftCy_inf :
    leftCy (f ⊓ g) Y = (leftCy f Y) ⊓ (leftCy g Y) :=
  map_inf_of _ _ _ _ (fun _ _ => inf_tensorCut ..)

@[simp] theorem leftCy_sup :
    leftCy (f ⊔ g) Y = (leftCy f Y) ⊔ (leftCy g Y) :=
  map_sup_of _ _ _ _ (fun _ _ => sup_tensorCut ..)

end

section
variable (Y : A.C) (f g : Score (Cut X))

@[simp] theorem level_rightCy (a : ℝ) : (rightCy Y f).level a = ⊤ ⊗ₖ (f.level a) := rfl

@[simp] theorem strict_rightCy (a : ℝ) : (rightCy Y f).strict a = ⊤ ⊗ₖ (f.strict a) :=
  strict_map ..

@[simp] theorem rightCy_const (c : ℝ) :
    rightCy Y (const c : Score (Cut X)) = const c :=
  map_const ..

@[simp] theorem rightCy_zero :
    rightCy Y (0 : Score (Cut X)) = 0 :=
  map_zero ..

@[simp] theorem rightCy_scale (c : ℝ) :
    rightCy Y (f.scale c) = (rightCy Y f).scale c :=
  map_scale ..

@[simp] theorem rightCy_add :
    rightCy Y (f + g) = (rightCy Y f) + (rightCy Y g) :=
  map_add_of _ _ _ _ (tensorCut_inf _) (tensorCut_sup _)

@[simp] theorem rightCy_inf :
    rightCy Y (f ⊓ g) = (rightCy Y f) ⊓ (rightCy Y g) :=
  map_inf_of _ _ _ _ (tensorCut_inf _)

@[simp] theorem rightCy_sup :
    rightCy Y (f ⊔ g) = (rightCy Y f) ⊔ (rightCy Y g) :=
  map_sup_of _ _ _ _ (tensorCut_sup _)

end

section
variable (e : X ≅ Y) (f g : Score (Cut X))

@[simp] theorem level_slideIso (a : ℝ) : (e ▶ₛ f).level a = pushCut e.hom (f.level a) := rfl

@[simp] theorem strict_slideIso (a : ℝ) : (e ▶ₛ f).strict a = pushCut e.hom (f.strict a) :=
  strict_map ..

@[simp] theorem slideIso_const (c : ℝ) :
    e ▶ₛ (const c : Score (Cut X)) = const c :=
  map_const ..

@[simp] theorem slideIso_zero :
    e ▶ₛ (0 : Score (Cut X)) = 0 :=
  map_zero ..

@[simp] theorem slideIso_scale (c : ℝ) :
    e ▶ₛ (f.scale c) = (e ▶ₛ f).scale c :=
  map_scale ..

@[simp] theorem slideIso_add :
    e ▶ₛ (f + g) = (e ▶ₛ f) + (e ▶ₛ g) :=
  map_add_of _ _ _ _ (pushCut_inf _) (pushCut_sup _)

@[simp] theorem slideIso_inf :
    e ▶ₛ (f ⊓ g) = (e ▶ₛ f) ⊓ (e ▶ₛ g) :=
  map_inf_of _ _ _ _ (pushCut_inf _)

@[simp] theorem slideIso_sup :
    e ▶ₛ (f ⊔ g) = (e ▶ₛ f) ⊔ (e ▶ₛ g) :=
  map_sup_of _ _ _ _ (pushCut_sup _)

end

@[simp] theorem slideIso_refl (f : Score (Cut X)) : Iso.refl X ▶ₛ f = f :=
  ext fun _ => pushCut_id _

theorem slideIso_trans (e : X ≅ Y) (d : Y ≅ Z) (f : Score (Cut X)) :
    (e ≪≫ d) ▶ₛ f = d ▶ₛ e ▶ₛ f :=
  ext fun _ => pushCut_comp ..

@[simp] theorem slideIso_symm_slideIso (e : X ≅ Y) (f : Score (Cut X)) :
    e.symm ▶ₛ e ▶ₛ f = f := by rw [← slideIso_trans]; simp

@[simp] theorem slideIso_slideIso_symm (e : X ≅ Y) (g : Score (Cut Y)) :
    e ▶ₛ e.symm ▶ₛ g = g :=
  slideIso_symm_slideIso e.symm _

theorem slideIso_eq (e : X ≅ Y) (f : Score (Cut X)) (g : Score (Cut Y)) :
    e ▶ₛ f = g ↔ f = e.symm ▶ₛ g := by
  constructor <;> rintro rfl <;> simp

@[simp] theorem slideIso_inj (e : X ≅ Y) (f g : Score (Cut X)) :
    e ▶ₛ f = e ▶ₛ g ↔ f = g := by rw [slideIso_eq, slideIso_symm_slideIso]

theorem slideIso_congr {e d : X ≅ Y} (h : e.hom = d.hom) (f : Score (Cut X)) :
    e ▶ₛ f = d ▶ₛ f :=
  congrArg (· ▶ₛ f) (Iso.ext h)

@[simp] theorem boxtimes_zero (f : Score (Cut X)) (Y : A.C) :
    f ⊠ₛ (0 : Score (Cut Y)) = f.leftCy Y := by simp [boxtimes]

@[simp] theorem zero_boxtimes (X : A.C) (g : Score (Cut Y)) :
    (0 : Score (Cut X)) ⊠ₛ g = g.rightCy X := by simp [boxtimes]

end BSD.P2.Score

namespace BSD.P2.H
open SharedCat Obs ProbabilityTheory
open scoped Score

/-- A strong symmetric monoidal assignment from nonempty finite alphabets. -/
structure BitRack (A : Arith) where
  obj (α : Type) [FinAlphabet α] : A.C
  move {α β : Type} [FinAlphabet α] [FinAlphabet β] (e : α ≃ β) : obj α ≅ obj β
  unit : 𝟙_ A.C ≅ obj Unit
  pair (α β : Type) [FinAlphabet α] [FinAlphabet β] : obj α ⊗ obj β ≅ obj (α × β)
  move_refl (α : Type) [FinAlphabet α] : move (Equiv.refl α) = Iso.refl _
  move_trans {α β γ : Type} [FinAlphabet α] [FinAlphabet β] [FinAlphabet γ] (e : α ≃ β)
      (d : β ≃ γ) :
    move (e.trans d) = move e ≪≫ move d
  pair_nat {α α' β β' : Type} [FinAlphabet α] [FinAlphabet β] [FinAlphabet α'] [FinAlphabet β']
      (e : α ≃ α') (d : β ≃ β') :
    pair α β ≪≫ move (e.prodCongr d) = (move e ⊗ᵢ move d) ≪≫ pair α' β'
  pair_assoc (α β γ : Type) [FinAlphabet α] [FinAlphabet β] [FinAlphabet γ] :
    pair α β ▷ᵢ obj γ ≪≫ pair _ _ ≪≫ move (Equiv.prodAssoc α β γ) =
      α_ _ _ _ ≪≫ obj α ◁ᵢ pair β γ ≪≫ pair _ _
  pair_comm (α β : Type) [FinAlphabet α] [FinAlphabet β] :
    pair α β ≪≫ move (Equiv.prodComm α β) = β_ _ _ ≪≫ pair β α
  pair_left (α : Type) [FinAlphabet α] :
    unit ▷ᵢ obj α ≪≫ pair Unit α ≪≫ move (Equiv.punitProd α) = λ_ (obj α)
  pair_right (α : Type) [FinAlphabet α] :
    obj α ◁ᵢ unit ≪≫ pair α Unit ≪≫ move (Equiv.prodPUnit α) = ρ_ (obj α)
  mass_obj (α : Type) [FinAlphabet α] : mass (obj α) = 1
  neutral (α : Type) [FinAlphabet α] : Neutral (obj α)

namespace BitRack

variable {A : Arith} (D : BitRack A)
variable {α β : Type} [FinAlphabet α] [FinAlphabet β]

attribute [instance] neutral
attribute [simp] mass_obj move_refl

@[simp] theorem move_symm (e : α ≃ β) : D.move e.symm = (D.move e).symm := by
  calc
    _ = (D.move e).symm ≪≫ D.move e ≪≫ D.move e.symm := by simp
    _ = _ := by rw [← D.move_trans]; simp

@[simp] theorem len_obj (α : Type) [FinAlphabet α] :
    len (A.η.obj (D.obj α)) = 1 := D.mass_obj _

end BitRack

/-- Gaussian readings with exterior product compatibility and cost-zero
levels, plus compatible antipodes for the full readings. -/
structure BitDeck (A : Arith) extends BitRack A where
  read {α : Type} [FinAlphabet α] (o : Obs α) : Score (Cut (obj α))
  read_law {α : Type} [FinAlphabet α] (o : Obs α) :
    (read o).law = gaussianReal 0 o.entropy.toNNReal
  read_hyaline {α : Type} [FinAlphabet α] (o : Obs α) : (read o).Hyaline
  move_read {α β : Type} [FinAlphabet α] [FinAlphabet β] (e : α ≃ β) (o : Obs α) :
    move e ▶ₛ read o = read (o.comap e.symm)
  pair_read {α β : Type} [FinAlphabet α] [FinAlphabet β] (o : Obs α) (p : Obs β) :
    pair α β ▶ₛ (read o ⊠ₛ read p) = read (o.prod p)

  minus (α : Type) [FinAlphabet α] : Score (Cut (obj α))
  minus_law (α : Type) [FinAlphabet α] :
    (minus α).law = gaussianReal 0 (Real.log (Nat.card α)).toNNReal
  minus_hyaline (α : Type) [FinAlphabet α] : (minus α).Hyaline
  move_minus {α β : Type} [FinAlphabet α] [FinAlphabet β] (e : α ≃ β) :
    move e ▶ₛ minus α = minus β
  pair_minus (α β : Type) [FinAlphabet α] [FinAlphabet β] :
    pair α β ▶ₛ (minus α ⊠ₛ minus β) = minus (α × β)
  full_add_minus (α : Type) [FinAlphabet α] : read full + minus α = 0

end BSD.P2.H

end
end OAI.NumberTheory.BirchSwinnertonDyer
