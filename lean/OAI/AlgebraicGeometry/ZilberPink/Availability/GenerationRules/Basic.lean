module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.GenerationRules.Core
public import OAI.AlgebraicGeometry.ZilberPink.Availability.InducedGauge
public import OAI.AlgebraicGeometry.ZilberPink.Availability.DiagramMaps
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic

/-!
# InductionSystem operations

Parallel versions for Laurent (`LReal`) and center (`CReal`).
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

open Function PeriodBounds.MarkedSystems.FormalFlags
open scoped LaurentSeries

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {p : V → Prop} {R : Diagram}

namespace InductionSystem

variable {i j k l : Type}
variable [Fintype i] [DecidableEq i]
variable [Fintype j] [DecidableEq j]
variable [Fintype k] [DecidableEq k]
variable [Fintype l] [DecidableEq l]
variable {C : InductionSystem R p}
variable {X : ComparisonFamily R i} {Y : ComparisonFamily R j}

variable {D : R.Pick → GL i V} {E : R.Pick → GL j V}
variable {f : Matrix j i R.K} {b : R.Pick → Matrix j i ℚ} {d : Matrix j i R.D}

namespace LReal
variable {F : ModuleFlag R.K⸨X⸩ i} {G : ModuleFlag R.K⸨X⸩ j}

lemma forget (h : C.LReal X F D) : C.LR X F := ⟨_,h⟩

lemma mapVia (h : C.LReal X F D) (hf : X.Realizes Y f b d) (hs : Surjective f.mulVec)
    (cost : ∀ t, Descend p (D t) (E t) ((b t).map (Rat.castHom V))) :
    C.LReal Y (F.map (castL f)) E := by
  rw [hf.rat] at cost
  exact h.map hf.goodMap hs cost

lemma comapVia (h : C.LReal Y G E) (hf : X.Realizes Y f b d) (hi : Injective f.mulVec)
    (cost : ∀ t, Inherit p (D t) (E t) ((b t).map (Rat.castHom V))) :
    C.LReal X (G.comap (castL f)) D := by
  rw [hf.rat] at cost
  exact h.comap hf.goodMap hi cost

lemma like (h : C.LReal X F D) {D' : R.Pick → GL i V} (c : ∀ t, GaugeClose p (D t) (D' t)) :
    C.LReal X F D' := by
  have l := h.mapVia (E := D') (ComparisonFamily.realizes_id X) msurj_one (fun t => by
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact (c t).descend)
  rwa [castL, Matrix.map_one _ (map_zero _) (map_one _), ModuleFlag.map_one_mat] at l

end LReal

namespace CReal
variable {F : ModuleFlag R.K i} {G : ModuleFlag R.K j}

lemma forget (h : C.CReal X F D) : C.CR X F := ⟨_,h⟩

lemma mapVia (h : C.CReal X F D) (hf : X.Realizes Y f b d) (hs : Surjective f.mulVec)
    (cost : ∀ t, Descend p (D t) (E t) ((b t).map (Rat.castHom V))) :
    C.CReal Y (F.map f) E := by
  rw [hf.rat] at cost
  exact h.map hf.goodMap hs cost

lemma comapVia (h : C.CReal Y G E) (hf : X.Realizes Y f b d) (hi : Injective f.mulVec)
    (cost : ∀ t, Inherit p (D t) (E t) ((b t).map (Rat.castHom V))) :
    C.CReal X (G.comap f) D := by
  rw [hf.rat] at cost
  exact h.comap hf.goodMap hi cost

lemma like (h : C.CReal X F D) {D' : R.Pick → GL i V} (c : ∀ t, GaugeClose p (D t) (D' t)) :
    C.CReal X F D' := by
  have l := h.mapVia (E := D') (ComparisonFamily.realizes_id X) msurj_one (fun t => by
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact (c t).descend)
  rwa [ModuleFlag.map_one_mat] at l

end CReal

section

variable {F : ModuleFlag R.K⸨X⸩ i} {G : ModuleFlag R.K⸨X⸩ j}

lemma LReal.good (h : C.LReal X F D) (r : C.Rules) : F.Good := by
  induction h with
  | fuel h => exact r.good h
  | plus _ _ u v => exact u.plus v
  | map _ _ hs _ u => exact u.map ((surjective_mulVec_map_iff ..).mpr hs)
  | comap _ _ hi _ u => exact u.comap ((injective_mulVec_map_iff ..).mpr hi)

lemma LR.good (h : C.LR X F) (r : C.Rules) : F.Good :=
  h.elim fun _ a => a.good r

lemma LR.plus (h : C.LR X F) (k : C.LR Y G) :
    C.LR (X.sum Y) (F.plus G) :=
  h.elim fun _ a => k.elim fun _ b => (a.plus b).forget

end

section

variable {F : ModuleFlag R.K i} {G : ModuleFlag R.K j}

lemma CReal.good (h : C.CReal X F D) (r : C.Rules) : F.Good := by
  induction h with
  | sp h _ => exact (h.good r).sp
  | plus _ _ u v => exact u.plus v
  | map _ _ hs _ u => exact u.map hs
  | comap _ _ hi _ u => exact u.comap hi

lemma CR.good (h : C.CR X F) (r : C.Rules) : F.Good :=
  h.elim fun _ a => a.good r

lemma CR.plus (h : C.CR X F) (k : C.CR Y G) :
    C.CR (X.sum Y) (F.plus G) :=
  h.elim fun _ a => k.elim fun _ b => (a.plus b).forget

end

lemma LReal.sp {F} (h : C.LReal X F D) (hs : X.Still) : C.CReal X F.sp D :=
  .sp h hs

lemma LR.sp {F} (h : C.LR X F) (hs : X.Still) : C.CR X F.sp :=
  h.elim fun _ a => (a.sp hs).forget

lemma Rules.unitReal (r : C.Rules) : C.LReal (ComparisonFamily.unit R) (ModuleFlag.jump 0) 1 :=
  .fuel r.unit

variable [AddCut p] [OneCut p]

lemma LR.map {F} (h : C.LR X F) (hf : X.GoodMap Y f) (hs : Surjective f.mulVec) :
    C.LR Y (F.map (castL f)) := by
  obtain ⟨D,h⟩ := h
  choose E hE using fun t => exists_descend p (D t)
    ((surjective_mulVec_map_iff _ (Rat.castHom V)).mpr ((hf.msurj t).mpr hs))
  exact (h.map hf hs hE).forget

lemma LR.comap {G} (h : C.LR Y G) (hf : X.GoodMap Y f) (hi : Injective f.mulVec) :
    C.LR X (G.comap (castL f)) := by
  obtain ⟨E,h⟩ := h
  choose D hD using fun t => exists_inherit p (E t)
    ((injective_mulVec_map_iff _ (Rat.castHom V)).mpr ((hf.minj t).mpr hi))
  exact (h.comap hf hi hD).forget

lemma CR.map {F} (h : C.CR X F) (hf : X.GoodMap Y f) (hs : Surjective f.mulVec) :
    C.CR Y (F.map f) := by
  obtain ⟨D,h⟩ := h
  choose E hE using fun t => exists_descend p (D t)
    ((surjective_mulVec_map_iff _ (Rat.castHom V)).mpr ((hf.msurj t).mpr hs))
  exact (h.map hf hs hE).forget

lemma CR.comap {G} (h : C.CR Y G) (hf : X.GoodMap Y f) (hi : Injective f.mulVec) :
    C.CR X (G.comap f) := by
  obtain ⟨E,h⟩ := h
  choose D hD using fun t => exists_inherit p (E t)
    ((injective_mulVec_map_iff _ (Rat.castHom V)).mpr ((hf.minj t).mpr hi))
  exact (h.comap hf hi hD).forget

end InductionSystem
end OAI.AlgebraicGeometry.ZilberPink.Availability
