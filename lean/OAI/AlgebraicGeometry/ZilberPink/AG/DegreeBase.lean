module

import all OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.ImageDegree
public import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsDim
public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Hilbert

/-!
# Affine Hilbert polynomial and degree
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

namespace Degree

open OAI.NumberTheory.Transcendence.PeriodRelations.Groebner Groups Filter MvPolynomial

variable {I : Type} {s t : Set (I → ℂ)}

def tuple (s : Set (I → ℂ)) (i : I) : coords s :=
  (regular_subtype_val.apply i).coord

lemma tuple_eval (x : s) (p : MvPolynomial I ℂ) :
    (aeval (tuple s) p).val x = aeval x.val p :=
  DFunLike.congr_fun (show (point x).comp (aeval (tuple s)) = aeval x.val by
    ext; simp; rfl) p

def res (h : s ⊆ t) : coords t →ₐ[ℂ] coords s :=
  (regular_inclusion h).pull

lemma res_tuple (h : s ⊆ t) : res h ∘ tuple t = tuple s := rfl

lemma res_products (h : s ⊆ t) (n) :
    (productsLe ℂ (tuple t) n).map (res h).toLinearMap = productsLe ℂ (tuple s) n :=
  ImageDegree.map_products (res h) n

variable [Finite I]

def HP (s : Set (I → ℂ)) : Polynomial ℚ := (hilbert_exists ℂ (tuple s)).choose

lemma hp (s : Set (I → ℂ)) : IsHilbertPoly ℂ (tuple s) (HP s) :=
  (hilbert_exists ℂ (tuple s)).choose_spec

def deg (s : Set (I → ℂ)) : ℕ := ⌊projectiveDegree (HP s)⌋₊

lemma hp_dim (s : Set (I → ℂ)) : (HP s).natDegree = dimZ s := by
  have h := (hp s).trdeg_eq
  rw [show Algebra.adjoin ℂ (range (tuple s)) = _ from zInducing_subtype_val.adjoin_eq_top,
    Subalgebra.topEquiv.trdeg_eq] at h
  rw [dimZ_eq_zdim,zdim,h]
  simp

lemma hp_transport {A : Type} [CommRing A] [Algebra ℂ A]
    (f : coords s →ₐ[ℂ] A) (hf : Function.Injective f) :
    IsHilbertPoly ℂ (f ∘ tuple s) (HP s) :=
  (hp s).mono fun n h => by rwa [ImageDegree.hilbert_map_of_injective f hf]

lemma hp_zcl (s : Set (I → ℂ)) : HP (zcl s) = HP s :=
  IsHilbertPoly.unique ℂ (hp_transport (res subset_zcl)
    ((regular_inclusion _).injective_pull_iff.mpr (zClosure_range_inclusion_eq_univ _
      zcl_eq_zClosure.le))) (hp s)

lemma deg_zcl (s : Set (I → ℂ)) : deg (zcl s) = deg s := by
  rw [deg,hp_zcl]; rfl

lemma hp_empty : HP (∅ : Set (I → ℂ)) = 0 := by
  refine IsHilbertPoly.unique ℂ (hp _) (.of_forall (fun n => ?_))
  simp [hilbert,Module.finrank_zero_of_subsingleton]

lemma deg_cast (s : Set (I → ℂ)) : (deg s : ℚ) = projectiveDegree (HP s) := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp [deg,hp_empty,projectiveDegree]
  have := h.to_subtype
  obtain ⟨e,_,he⟩ := (hp s).degree_pos
  rw [deg,he,Nat.floor_natCast]

lemma deg_pos (h : s.Nonempty) : 0 < deg s := by
  have := h.to_subtype
  obtain ⟨e,h,he⟩ := (hp s).degree_pos
  rwa [deg,he,Nat.floor_natCast]

lemma domain (h : ZI s) : IsDomain (coords s) :=
  (zi_iff_zIrreducible.mp h).isDomain

end Degree

end OAI.AlgebraicGeometry.ZilberPink.AG
