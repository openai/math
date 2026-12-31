module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Timbre
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Harp
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Schur lemma for a simple ladder
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function
open scoped RealInnerProductSpace
open Complex (I)
open LinearAlgebra.Langlands.Complexif

variable {G : Type} [Group G] [TopologicalSpace G]
  {T : SubTor G} {C : T.Chamber}

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

def restrictReal (D : Action (Alg G) V) : Gesture G V where
  toFun x := LinearMap.toContinuousLinearMap (D (incl x))
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' r x := by
    rw [map_smul,← Complex.coe_smul,map_smul,map_smul,Complex.coe_smul]
    rfl
  map_lie' {x y} := by rw [incl_lie,D.map_lie]; rfl

theorem schur_restrict {D : Action (Alg G) V} {p : Harp C} {m x v}
    (simple : (p.toPin.ladder D).Simple)
    (hv : (p.toPin.ladder D).High m v) (nz : v ≠ 0)
    (hx : Ladder.Strict (strings C) x) : Schur (restrictReal D) := by
  let L := p.toPin.ladder D
  intro f h
  have hd (a : Alg G) (w) : f (D a w) = D a (f w) := by
    change ∀ x w, f (D (incl x) w) = D (incl x) (f w) at h
    rw [← re_add_im a,map_add,map_smul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply,map_add,map_smul,h]
  have w : L.Weight m (f v) := by
    intro y
    calc
      _ = f (L.ht y v) := (hd _ _).symm
      _ = _ := by rw [show L.ht y v = _ from hv.wt y,map_smul]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (hv.wt.top hx w (by rw [hv.cyclic simple nz]; trivial))
  let S := LinearMap.ker (f - c • (1 : Module.End ℂ V))
  have mem {w} : w ∈ S ↔ f w = c • w := sub_eq_zero
  have inv : Invariant D S := by
    intro a u hu
    rw [mem,hd,mem.mp hu,map_smul]
  have top := (simple S ⟨fun _ => inv _,fun _ => inv _,fun _ => inv _⟩).resolve_left
    (fun e => nz (by have := mem.mpr hc.symm; rwa [e] at this))
  exact ⟨c, LinearMap.ext fun _ => mem.mp (by rw [top]; trivial)⟩

theorem restrict_tone {D : Action (Alg G) V} {p : Harp C} {m v}
    (hv : (p.toPin.ladder D).Weight m v) (x : T.h) :
    restrictReal D x.val v = (⟪m,x⟫ * I : ℂ) • v := by
  have h : incl x.val = I • p.h x := by simp [p.h_eq,tone,smul_smul]
  change D (incl x.val) v = _
  rw [h,map_smul, LinearMap.smul_apply,show D (p.h x) v = _ from hv x,
    smul_smul,mul_comm I]

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
