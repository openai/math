module

public import OAI.NumberTheory.BSD.Central.Arith.Down
public import OAI.NumberTheory.BSD.Central.Arith.CRT
import Mathlib.Algebra.BigOperators.Ring.Finset
import OAI.NumberTheory.BSD.C03.Place.Coprime

/-!
# Splitting over sectors

A splitting of bare places gives a product decomposition on reductions
and their cut lattices.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} {v : A.BarePlace} {X : A.C.Obj}
    {ι : Type} [Fintype ι] {w : ι → A.BarePlace}

namespace Splits
variable (h : v.Splits w)
include h

theorem surjective (t : ℝ) (X : A.C.Obj) :
    Surjective (Hom.pi fun i => v.down (w i) t X) :=
  surjective_pi_of_local w h.pairwise (fun i => (w i).isLocal_red t X) _
    (fun i => (h.each i).down_surjective t X)

private theorem injective_tf (t : ℝ) (hX : TF X) :
    Injective (Hom.pi fun i => v.down (w i) t X) := by
  apply A.injective_of_degree (h.surjective t X)
  · simp [vol_pi]
  · simp only [A.degree_pi, degree_red _ t hX, ← Finset.sum_mul, h.wt]
    exact le_rfl

theorem injective (t : ℝ) (X : A.C.Obj) :
    Injective (Hom.pi fun i => v.down (w i) t X) := by
  obtain ⟨Y, hY, f, hf⟩ := A.exists_cover X
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨a, rfl⟩ := v.proj_surjective t X a
  obtain ⟨b, rfl⟩ := hf a
  have hi (i) : (w i).proj t Y b ∈ ((w i).proj t Y).map f.ker := by
    have e : f b ∈ f.map ((w i).ideal t Y) := by
      rw [map_ideal _ t hf, ← proj_eq_zero, ← (h.each i).down_proj]
      exact congrFun ha i
    obtain ⟨c, hc, he⟩ := Hom.mem_map.mp e
    refine Hom.mem_map.mpr ⟨b - c, ?_, ?_⟩
    · rw [Hom.mem_ker, map_sub, he, sub_self]
    · rw [map_sub, ((w i).proj_eq_zero _).mpr hc, sub_zero]
  obtain ⟨d, hd, he⟩ := lift_pi_mem_map w h.pairwise
    (fun i => (w i).isLocal_red t Y) _ f.ker _ hi
  have eq : v.proj t Y d = v.proj t Y b := by
    apply h.injective_tf t hY
    funext i
    rw [Hom.pi_apply, Hom.pi_apply, (h.each i).down_proj, (h.each i).down_proj]
    exact he i
  rw [← red_map_proj, ← eq, red_map_proj, Hom.mem_ker.mp hd, map_zero]

def iso (t : ℝ) (X : A.C.Obj) :
    (v.red t).obj X ≅ₒ A.C.pi (fun i => ((w i).red t).obj X) :=
  ⟨_, h.injective t X, h.surjective t X⟩

@[simp] theorem iso_apply (t : ℝ) (X : A.C.Obj) (a : (v.red t).obj X) (i : ι) :
    h.iso t X a i = v.down (w i) t X a := rfl

variable {t : ℝ}

theorem dlen (U : ((v.red t).obj X).Cut) :
    A.dlen U = ∑ i, A.dlen ((v.down (w i) t X).map U) := by
  let f := Hom.pi fun i => (v.down (w i) t X).subMap U ((v.down (w i) t X).map U) le_rfl
  have surj : Surjective f :=
    surjective_pi_subMap w h.pairwise (fun i => (w i).isLocal_red t X) _ U
  have inj : Injective f := by
    intro a b e
    apply U.incl_injective
    apply h.injective t X
    funext i
    exact congrArg Subtype.val (congrFun e i)
  exact (A.degree_iso ⟨f, inj, surj⟩).trans (A.degree_pi _)

theorem mem_iff (U : ((v.red t).obj X).Cut) (a : (v.red t).obj X) :
    a ∈ U ↔ ∀ i, v.down (w i) t X a ∈ (v.down (w i) t X).map U := by
  refine ⟨fun ha i => Hom.map_mem _ ha, fun ha => ?_⟩
  obtain ⟨b, hb, e⟩ := lift_pi_mem_map w h.pairwise
    (fun i => (w i).isLocal_red t X) _ U _ ha
  exact (h.injective t X (funext e) : b = a) ▸ hb

theorem le_iff (U V : ((v.red t).obj X).Cut) :
    U ≤ V ↔ ∀ i, (v.down (w i) t X).map U ≤ (v.down (w i) t X).map V :=
  ⟨fun h' i => (v.down (w i) t X).gc.monotone_l h',
   fun h' a ha => (h.mem_iff V a).mpr fun i => h' i (Hom.map_mem _ ha)⟩

def cutIso (t : ℝ) (X : A.C.Obj) :
    ((v.red t).obj X).Cut ≃o (∀ i, (((w i).red t).obj X).Cut) where
  toFun U i := (v.down (w i) t X).map U
  invFun U := (h.iso t X).hom.comap (Cut.pi U)
  left_inv U := Cut.ext fun a => Cut.mem_pi.trans (h.mem_iff U a).symm
  right_inv U := by
    funext i
    change ((eval _ i) ∘ₒ (h.iso t X).hom).map ((h.iso t X).hom.comap (Cut.pi U)) = U i
    rw [Hom.comp_map, Hom.map_comap_of_surjective (h.iso t X).bijective.2, Cut.eval_map_pi]
  map_rel_iff' := (h.le_iff _ _).symm

@[simp] theorem cutIso_apply (U : ((v.red t).obj X).Cut) (i : ι) :
    h.cutIso t X U i = (v.down (w i) t X).map U := rfl

end Splits

theorem Branch.down_inf {x : A.BarePlace} (h : v.Branch x) {t : ℝ}
    (U V : ((v.red t).obj X).Cut) :
    (v.down x t X).map (U ⊓ V) = (v.down x t X).map U ⊓ (v.down x t X).map V := by
  obtain ⟨_, _, w, i, s, rfl⟩ := h
  exact congrFun ((s.cutIso t X).map_inf U V) i

end OAI.NumberTheory.BSD.AC.BarePlace
