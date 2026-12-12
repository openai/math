module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Pairing
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.External

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Band
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard OAI.NumberTheory.Transcendence.Groups

abbrev IMat [M : World] (i j : Ix) (R : Type) := ★(Matrix i.α j.α R)

/- The wrappers help automatic transfer unwrap the Fintype arguments in calls. -/
abbrev rawP (K : Region) (i j : FI) (f : Matrix j.α i.α ℤ_[2]) := DigitWindows.copP K f
abbrev rawZ (K : Region) (i j : FI) (f : Matrix j.α i.α ℤ) := DigitWindows.copZ K f

section
variable [M : World] {i j : Ix}

@[implicit_reducible] def mapP (K : Band) (f : IMat j i ℤ_[2]) :
    Hom (K.wire i) (K.wire j) := ☆(rawP K i j f)
@[implicit_reducible] def mapZ (K : Band) (f : IMat j i ℤ) :
    Hom (K.wire i) (K.wire j) := ☆(rawZ K i j f)

end

open DigitWindows Matrix
section
variable (K : Region) {I J L : Type} [Fintype I]

lemma copP_one [DecidableEq I] :
    copP K (1 : Matrix I I ℤ_[2]) = .id _ := by
  rw [copP,dbl_one,opP_eq,dropP, Matrix.map_one]
  exact AddMonoidHom.ext fun x => by rw [op_apply,one_mulVec]; rfl
  all_goals simp

lemma copP_mul [Fintype J] (g : Matrix L J ℤ_[2]) (f : Matrix J I ℤ_[2]) :
    copP K (g * f) = (copP K g).comp (copP K f) := by
  simp only [copP, dbl_mul, opP_eq, dropP,Matrix.map_mul]
  exact AddMonoidHom.ext fun x => by simp [op_apply,mulVec_mulVec]

lemma copP_add (f g : Matrix J I ℤ_[2]) :
    copP K (f+g) = copP K f + copP K g := by
  have : dropP K (dbl (f+g)) = dropP K (dbl f) + dropP K (dbl g) := by
    ext ⟨j,b⟩ ⟨i,c⟩
    by_cases h : b = c <;> simp [dropP,dbl_apply,h]
  simp only [copP,opP_eq,this]
  exact AddMonoidHom.ext fun x => by simp [op_apply,add_mulVec]

lemma copZ_one [DecidableEq I] : copZ K (1 : Matrix I I ℤ) = .id _ := by
  rw [← copP_int,Matrix.map_one,copP_one]
  all_goals simp

lemma copZ_mul [Fintype J] (g : Matrix L J ℤ) (f : Matrix J I ℤ) :
    copZ K (g * f) = (copZ K g).comp (copZ K f) := by
  simp only [← copP_int,Matrix.map_mul]
  exact copP_mul ..

lemma copZ_add (f g : Matrix J I ℤ) : copZ K (f+g) = copZ K f + copZ K g := by
  simp only [← copP_int,← copP_add]
  congr 1
  ext; simp

end

class MatrixKit (M : World) [Arith M] : Prop extends DropKit M where
  mapP_int {i j : Ix} (K : Band) (f : IMat j i ℤ) :
    K.mapP ✧(f.map (Int.castRingHom _)) = K.mapZ f
  mapP_one (K : Band) (i : Ix) : K.mapP ✧1 = .id (K.wire i)
  mapP_add {i j : Ix} (K : Band) (f g : IMat j i ℤ_[2]) :
    K.mapP ✧(f+g) = K.mapP f + K.mapP g
  mapP_mul {i j l : Ix} (K : Band) (g : IMat l j ℤ_[2]) (f : IMat j i ℤ_[2]) :
    K.mapP ✧(g * f) = (K.mapP g).comp (K.mapP f)
  twines_mapP {i j : Ix} (f : IMat j i ℤ_[2]) : BandPairing (fun K => K.mapP f)
  mapZ_one (K : Band) (i : Ix) : K.mapZ ✧1 = .id (K.wire i)
  mapZ_add {i j : Ix} (K : Band) (f g : IMat j i ℤ) :
    K.mapZ ✧(f+g) = K.mapZ f + K.mapZ g
  mapZ_mul {i j l : Ix} (K : Band) (g : IMat l j ℤ) (f : IMat j i ℤ) :
    K.mapZ ✧(g * f) = (K.mapZ g).comp (K.mapZ f)
  twines_mapZ {i j : Ix} (f : IMat j i ℤ) : BandPairing (fun K => K.mapZ f)

theorem MatrixKit.event : ∀ᵂ M, MatrixKit M := by
  eventually M =>
  refine' { toDropKit := ‡DropKit.event, .. }
  all_goals transfer
  · intros; exact copP_int ..
  · intros; exact copP_one _
  · intros; exact copP_add ..
  · intros; exact copP_mul ..
  · intro i j f
    exact ⟨fun J K => AddMonoidHom.ext fun x => rise_opP J K _ x,
      fun J K => AddMonoidHom.ext fun x => fall_opP J K _ x⟩
  · intros; exact copZ_one _
  · intros; exact copZ_add ..
  · intros; exact copZ_mul ..
  · intro i j f
    exact ⟨fun J K => AddMonoidHom.ext fun x => rise_opZ J K _ x,
      fun J K => AddMonoidHom.ext fun x => fall_opZ J K _ x⟩

export MatrixKit (
  mapP_int mapP_one mapP_add mapP_mul twines_mapP mapZ_one mapZ_add mapZ_mul twines_mapZ)

end OAI.AlgebraicGeometry.ZilberPink.Grid.Band
