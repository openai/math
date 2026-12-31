module

public import OAI.NumberTheory.Langlands.DG.CurryNat
public import OAI.NumberTheory.Langlands.DG.Morita
import OAI.NumberTheory.Langlands.DG.ShiftH
import OAI.NumberTheory.Langlands.DG.StableDiag
import Mathlib.LinearAlgebra.Basis.VectorSpace
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-!
Cancellation and tensor stability of Morita equivalences.
-/

open CategoryTheory

namespace Strict

variable {C : DGCat} {D : DGCat} {E : DGCat} {F : Strict C D} {G : Strict D E}

theorem QEquiv.comp (hg : G.QEquiv) (hf : F.QEquiv) : (G.comp F).QEquiv := by
  have := hg.isEquivalence
  have := hf.isEquivalence
  refine ⟨hg.1.comp hf.1,?_⟩
  rw [comp_h]
  infer_instance

theorem qEquiv_iff [Stable C] : F.QEquiv ↔ F.h.IsEquivalence :=
  ⟨QEquiv.isEquivalence,fun _ => ⟨F.qff_of_full_faithful,inferInstance⟩⟩

theorem QEquiv.inner [Stable C] (h : (G.comp F).QEquiv) (hg : G.QEquiv) : F.QEquiv := by
  have := hg.isEquivalence
  have e := h.isEquivalence
  rw [comp_h] at e
  exact qEquiv_iff.mpr (Functor.isEquivalence_of_comp_right F.h G.h)

theorem QEquiv.outer [Stable D] (h : (G.comp F).QEquiv) (hf : F.QEquiv) : G.QEquiv := by
  have := hf.isEquivalence
  have e := h.isEquivalence
  rw [comp_h] at e
  exact qEquiv_iff.mpr (Functor.isEquivalence_of_comp_left F.h G.h)

theorem qEquiv_of_cancel [Stable C] (H : Strict D C)
    (l : H.comp F = .id _) (r : F.comp H = .id _) : F.QEquiv :=
  qEquiv_iff.mpr (CategoryTheory.Equivalence.mk F.h H.h
    (eqToIso (by rw [← comp_h,l,id_h])) (eqToIso (by rw [← comp_h,r,id_h]))).isEquivalence_functor

end Strict

theorem curry_qEquiv (K L : Shape) (D : DGCat) [Stable D] : (curry K L D).QEquiv :=
  Strict.qEquiv_of_cancel (uncurry K L D) (uncurry_curry ..) (curry_uncurry ..)

namespace Shape.Hom

variable {K L M K' L' K'' L'' : Shape}

theorem comp_tensor (r' : K'.Hom K'') (s' : L'.Hom L'') (r : K.Hom K') (s : L.Hom L') :
    (r'.tensor s').comp (r.tensor s) = (r'.comp r).tensor (s'.comp s) := by
  refine ext (fun _ => rfl) ?_
  intro i j z
  apply heq_of_eq
  induction z using Gr.tensor_induction with
  | add _ _ x y => rw [map_add,map_add,x,y]
  | pair => rfl

theorem id_tensor (K L : Shape) : (id K).tensor (id L) = id _ := by
  refine ext (fun _ => rfl) ?_
  intro i j z
  apply heq_of_eq
  induction z using Gr.tensor_induction with
  | add _ _ x y => rw [map_add,map_add,x,y]
  | pair => rfl

open Function

private theorem pair_inj {A B C D : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D]
    [Module ℚ A] [Module ℚ B] [Module ℚ C] [Module ℚ D]
    (f : A →ₗ[ℚ] C) (g : B →ₗ[ℚ] D) (hf : Injective f) (hg : Injective g) :
    Injective (TensorProduct.map f g) := by
  obtain ⟨f',ef⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨g',eg⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  suffices (TensorProduct.map f' g').comp (TensorProduct.map f g) = LinearMap.id from
    LeftInverse.injective (g := TensorProduct.map f' g') (LinearMap.congr_fun this)
  rw [← TensorProduct.map_comp,ef,eg,TensorProduct.map_id]

theorem tensor_mono {r : K.Hom K'} {s : L.Hom L'} (h : r.Mono) (g : s.Mono) :
    (r.tensor s).Mono :=
  ⟨fun _ _ e => Prod.ext (h.1 (congrArg Prod.fst e)) (g.1 (congrArg Prod.snd e)),
    fun _ _ => pair_inj _ _ (h.2 ..) (g.2 ..)⟩

variable {a : K.Hom L} {b : L.Hom M}

theorem Morita.comp (hb : b.Morita) (ha : a.Morita) : (b.comp a).Morita := by
  intro D _
  rw [comp_pull]
  exact (ha D).comp (hb D)

theorem Morita.outer (h : (b.comp a).Morita) (ha : a.Morita) : b.Morita := by
  intro D _
  have t := h D
  rw [comp_pull] at t
  exact t.inner (ha D)

theorem Morita.inner (h : (b.comp a).Morita) (hb : b.Morita) : a.Morita := by
  intro D _
  have t := h D
  rw [comp_pull] at t
  exact t.outer (hb D)

theorem Morita.tensor_left {r : K.Hom K'} (h : r.Morita) (L) : (r.tensor (.id L)).Morita := by
  intro D _
  refine Strict.QEquiv.inner ?_ (curry_qEquiv K L D)
  rw [curry_pull_left]
  exact (h _).comp (curry_qEquiv ..)

theorem Morita.tensor_right {s : L.Hom L'} (h : s.Morita) (K) : ((id K).tensor s).Morita := by
  intro D _
  refine Strict.QEquiv.inner ?_ (curry_qEquiv K L D)
  rw [curry_pull_right]
  exact ((h _).post K).comp (curry_qEquiv ..)

theorem Morita.tensor {r : K.Hom K'} {s : L.Hom L'} (h : r.Morita) (g : s.Morita) :
    (r.tensor s).Morita := by
  have t := (h.tensor_left L').comp (g.tensor_right K)
  rwa [comp_tensor,id_comp,comp_id] at t

end Shape.Hom
end OAI.NumberTheory.Langlands.DG
