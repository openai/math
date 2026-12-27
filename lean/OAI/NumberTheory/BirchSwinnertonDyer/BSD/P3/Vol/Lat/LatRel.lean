module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Abelian
public import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The domain and graph of a rational map

Definitions in the ambient sheaf category. Also the real rank
of a morphism.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

namespace Lat

variable {P : Probe.{u}} {X Y : Lat P}

namespace Hom

/-- Real rank. -/
def rank (f : X ⟶ Y) : ℝ := Vol.dim (image f.arch.hom)

variable (f : X ⟶ Y)

/-- Domain lattice, as an abelian sheaf. -/
def Dom : P.RAb := pullback (X.incl ≫ f.arch.hom) Y.incl

def left : f.Dom ⟶ X.disc := pullback.fst (X.incl ≫ f.arch.hom) Y.incl

def right : f.Dom ⟶ Y.disc := pullback.snd (X.incl ≫ f.arch.hom) Y.incl

theorem isPullback : IsPullback f.left f.right (X.incl ≫ f.arch.hom) Y.incl :=
  IsPullback.of_hasPullback _ _

@[reassoc (attr := simp)]
theorem right_incl : f.right ≫ Y.incl = f.left ≫ X.incl ≫ f.arch.hom :=
  f.isPullback.w.symm

instance : Mono f.left :=
  inferInstanceAs (Mono (pullback.fst (X.incl ≫ f.arch.hom) Y.incl))

def graphMap : f.Dom ⟶ X.disc ⨯ Y.disc := prod.lift f.left f.right

@[reassoc (attr := simp)] theorem graphMap_fst : f.graphMap ≫ prod.fst = f.left :=
  prod.lift_fst ..

@[reassoc (attr := simp)] theorem graphMap_snd : f.graphMap ≫ prod.snd = f.right :=
  prod.lift_snd ..

instance : Mono f.graphMap := mono_of_mono_fac f.graphMap_fst

/-- Graph as a subgroup of the product. -/
def graph : Subobject (X.disc ⨯ Y.disc) := .mk f.graphMap

theorem integral_iff_isIso_left : f.Integral ↔ IsIso f.left := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨f.isPullback.lift (𝟙 _) g ?_, ?_, f.isPullback.lift_fst ..⟩
    · rw [hg, Category.id_comp]
    · rw [← cancel_mono f.left, Category.assoc, IsPullback.lift_fst,
        Category.comp_id, Category.id_comp]
  · intro _
    refine ⟨inv f.left ≫ f.right, ?_⟩
    unfold HasDisc
    simp

@[reassoc]
theorem left_disc (hf : f.Integral) : f.left ≫ f.disc hf = f.right := by
  rw [← cancel_mono Y.incl]
  simp

theorem rank_nonneg : 0 ≤ f.rank := by
  unfold rank Vol.dim
  split
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

end Hom

variable {U : P.C}

theorem mem_L_iff (x : X.arch.obj U) : X.L x ↔ ∃ y, X.incl y = x := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := X.disc.sheaf.glue
      (fun a z ↦ X.incl z = X.arch.obj.res a x)
      (by
        intro V a z hz W b
        rw [← PreAb.Hom.natural, hz, Pre.res_comp])
      (fun _ _ _ h k ↦ injective X.incl (h.trans k.symm))
      (L_iff.mp hx)
    refine ⟨y, X.arch.obj.sheaf.sep ((L_iff.mp hx).mono ?_)⟩
    rintro V a ⟨z, hz⟩
    rw [PreAb.Hom.natural, hy a z hz, hz]
  · rintro ⟨y, rfl⟩
    exact incl_mem _

namespace Hom

variable (f : X ⟶ Y)

theorem exists_dom (x : X.disc U) (y : Y.disc U) (h : f.arch.hom (X.incl x) = Y.incl y) :
    ∃ z, f.left z = x ∧ f.right z = y :=
  Types.exists_of_isPullback (f.isPullback.map (eval U ⋙ forget _)) x y h

theorem exists_left_iff (x : X.disc U) :
    (∃ z, f.left z = x) ↔ Y.L (f.arch.hom (X.incl x)) := by
  rw [mem_L_iff]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨f.right z, congr_apply f.right_incl z⟩
  · rintro ⟨y, h⟩
    obtain ⟨z, hz, -⟩ := f.exists_dom x y h.symm
    exact ⟨z, hz⟩

theorem integral_iff_le : f.Integral ↔ X.L ≤ Y.L.preimage f.arch.hom := by
  refine ⟨Integral.maps, fun h ↦ ?_⟩
  rw [integral_iff_isIso_left, RAb.isIso_iff]
  exact fun _ ↦ ⟨injective _, fun x ↦ (f.exists_left_iff x).mpr (h (incl_mem x))⟩

theorem integral_iff_denom : f.Integral ↔ f.denom = 0 := by
  refine ⟨Integral.denom_eq_zero, fun h ↦ f.integral_iff_le.mpr ?_⟩
  let S := Y.L.preimage f.arch.hom
  intro U x hx
  refine S.of_loc ⟨?_, ?_⟩
  · intro V a ha
    rw [X.arch.obj.res_silent a ha]
    exact S.zero
  · intro V a
    apply nonpos_iff_eq_zero.mp
    refine le_trans ?_ h.le
    refine le_trans (cost_mono ?_) (cost_le_D f.arch (X.L.res a hx))
    intro W b hb T c
    rw [Pre.res_comp, Pre.res_comp]
    exact S.res c hb

end Hom

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
