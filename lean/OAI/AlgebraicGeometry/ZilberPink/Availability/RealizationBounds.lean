module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Generation
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScaleHierarchy
import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.FlagOperations
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Transversality
import OAI.AlgebraicGeometry.ZilberPink.Period.LieAction
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.CoordsProof
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TensorFlagLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.InheritingTransversality

/-! Propagating the coat of realizations: bounds, horizontality and reels. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
open OAI.NumberTheory.Transcendence Groups Matrix
open Nonstandard Availability PeriodBounds MarkedSystems FormalFlags FlagInterpolation

open Function
open scoped LaurentSeries

variable [M : World] [Arith M] [AutWorld M] [TwoAdic M]
variable {i j : Type} [DecidableEq i] [Fintype i] [DecidableEq j] [Fintype j]
variable {S : Scale}
variable {X : ComparisonFamily S.diagram i} {Y : ComparisonFamily S.diagram j}
variable {D : S.Pick → GL i (★ℝ)} {E : S.Pick → GL j (★ℝ)}
variable {F : ModuleFlag S.K⸨X⸩ i} {G : ModuleFlag S.K⸨X⸩ j}

namespace HorizontalData

lemma dual (a : S.HorizontalData X F D) :
    S.HorizontalData X.dual (OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.dualF F) (fun p => glDual (D p)) where
  admissible := a.admissible.imp fun _ b p => (b p).dual
  sound := a.sound.dual
  good := OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.dualF_good a.good
  horizontal := by simpa using OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.griff_cov_dual a.good.anti a.horizontal
  reel p l := (a.reel p l).dual

variable [Giant S.k] [Giant S.breeze]

lemma unit : S.HorizontalData (ComparisonFamily.unit S.diagram) (ModuleFlag.jump 0) 1 where
  admissible := ⟨0, fun _ => Both.one⟩
  sound := .unit
  good := ModuleFlag.jump_good _
  horizontal := by
    intro i v h
    by_cases m : i - 1 ≤ 0
    · simp [ModuleFlag.jump,m]
    · have t : ¬ i ≤ 0 := by omega
      simp [ModuleFlag.jump,t] at h
      simp [h,cov]
  reel _ _ := Loop.reel_jump ..

lemma tensor (a : S.HorizontalData X F D) (b : S.HorizontalData Y G E) :
    S.HorizontalData (X.tensor Y) (F.tensor G) (fun p => glTens (D p, E p)) where
  admissible := by
    obtain ⟨m,a⟩ := a.admissible
    obtain ⟨n,b⟩ := b.admissible
    exact ⟨m+n,fun p => by rw [Nat.cast_add]; exact (a p).tens (b p)⟩
  sound := a.sound.tensor b.sound
  good := a.good.tensor b.good
  horizontal := by simpa only [Period.cross_zero] using OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.griff_cov_tensor a.horizontal b.horizontal
  reel p l := (a.reel p l).tensor (b.reel p l)

end HorizontalData

section
variable [Giant S.k] [Giant S.breeze]

lemma Solid.sum (a : S.Solid X D) (b : S.Solid Y E) :
    S.Solid (X.sum Y) (fun p => glSum (D p, E p)) where
  admissible := by
    obtain ⟨m,a⟩ := a.admissible
    obtain ⟨n,b⟩ := b.admissible
    exact ⟨max m n,fun p =>
      ((a p).relax (.cost (Nat.cast_le.mpr (le_max_left _ _)))).sum
        ((b p).relax (.cost (Nat.cast_le.mpr (le_max_right _ _))))⟩
  sound := a.sound.sum b.sound

lemma HorizontalData.sum (a : S.HorizontalData X F D) (b : S.HorizontalData Y G E) :
    S.HorizontalData (X.sum Y) (F.plus G) (fun p => glSum (D p, E p)) where
  toSolid := a.toSolid.sum b.toSolid
  good := a.good.plus b.good
  horizontal := by simpa using OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.griff_cov_plus a.horizontal b.horizontal
  reel p l := (a.reel p l).plus (b.reel p l)

end

-- Adapted FormalFlags.Passing (cov_zero_map; Horizontal.covL_mulVec).
open scoped PowerSeries in
omit M [DecidableEq i] [DecidableEq j] in
lemma cov_ds {K : Type} [Field K] [CharZero K] (f : Matrix j i K) (v) :
    cov dsLaurent 0 (castL f *ᵥ v) = castL f *ᵥ cov dsLaurent 0 v := by
  apply cov_mulVec
  rw [Matrix.zero_mul, Matrix.mul_zero, zero_add]
  refine Matrix.ext fun r s => ?_
  change dsLaurent (algebraMap K K⸨X⸩ (f r s)) = 0
  rw [IsScalarTower.algebraMap_apply K K⟦X⟧ K⸨X⸩]
  change dsLaurent (↑(PowerSeries.C (f r s)) : K⸨X⸩) = _
  rw [dsLaurent_coe', dsA_C]
  exact map_zero (algebraMap _ _)

variable (k : S.Good)
include k
variable {f : Matrix j i S.K}

lemma Solid.map (a : S.Solid X D)
    (hf : X.GoodMap Y f) (hs : Surjective f.mulVec)
    (cost : ∀ t, Descend S.dust (D t) (E t) ((X.rat Y f t).map (Rat.castHom _))) :
    S.Solid Y E := by
  have := k.giant
  have := k.breeze_giant
  exact ⟨a.admissible.imp fun _ b p => (cost p).bound_rat (b p),
    a.sound.of_surj k.salt hf hs⟩

lemma Solid.comap (a : S.Solid Y E)
    (hf : X.GoodMap Y f) (hi : Injective f.mulVec)
    (cost : ∀ t, Inherit S.dust (D t) (E t) ((X.rat Y f t).map (Rat.castHom _))) :
    S.Solid X D := by
  have := k.giant
  have := k.breeze_giant
  exact ⟨a.admissible.imp fun _ b p => (cost p).bound_rat (b p),
    a.sound.of_inj k.salt hf hi⟩

lemma HorizontalData.map (a : S.HorizontalData X F D)
    (hf : X.GoodMap Y f) (hs : Surjective f.mulVec)
    (cost : ∀ t, Descend S.dust (D t) (E t) ((X.rat Y f t).map (Rat.castHom _))) :
    S.HorizontalData Y (F.map (castL f)) E where
  toSolid := a.toSolid.map k hf hs cost
  good := a.good.map ((surjective_mulVec_map_iff ..).mpr hs)
  horizontal := a.horizontal.map (cov_ds _)
  reel p l := (a.reel p l).map _

lemma HorizontalData.comap (a : S.HorizontalData Y G E)
    (hf : X.GoodMap Y f) (hi : Injective f.mulVec)
    (cost : ∀ t, Inherit S.dust (D t) (E t) ((X.rat Y f t).map (Rat.castHom _))) :
    S.HorizontalData X (G.comap (castL f)) D where
  toSolid := a.toSolid.comap k hf hi cost
  good := a.good.comap ((injective_mulVec_map_iff ..).mpr hi)
  horizontal := a.horizontal.comap (cov_ds _)
  reel p l := (a.reel p l).comap _

lemma Good.coat [Tangent.Current] (h : (mill S).LReal X F D) : S.HorizontalData X F D := by
  have := k.giant
  have := k.breeze_giant
  induction h with
  | fuel h => obtain ⟨_,_,s,_⟩ := h; exact s.toHorizontalData
  | plus _ _ a b => exact a.sum b
  | map _ hf hs cost a => exact a.map k hf hs cost
  | comap _ hf hi cost a => exact a.comap k hf hi cost

end OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
