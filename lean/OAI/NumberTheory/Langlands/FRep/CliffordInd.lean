module

public import OAI.NumberTheory.Langlands.FRep.CliffordBasic
public import OAI.NumberTheory.Langlands.FRep.FRepInductionDefs
public import OAI.GroupTheory.Langlands.InductionIndex
import OAI.NumberTheory.Langlands.FRep.Frobenius

/-!
# Clifford correspondence

If `i` occurs in the restriction of a simple `X` to a normal subgroup, `X` is
induced from a simple representation of the inertia group involving `i`. Conversely,
inducing such a representation gives a simple, and its `i` block recovers the input.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep
open scoped _root_.OAI.GroupTheory.Langlands
open Langlands

variable {k : Type} [Field k] {G : Type*} [Group G]
  {X : FRep k G}

variable {N : Subgroup G} [N.Normal] {i : Irr k N}

private theorem simple_clifford_aux [i.inertia.FiniteIndex] (hx : X.Simple)
    (hi : i ∈ (X.comp N.subtype).factors) :
    (X.clifford i).Simple ∧ ((X.clifford i).ind i.inertia.subtype).Iso X := by
  obtain ⟨U, hS⟩ := (X.clifford i).exists_simple_sub (hx.dim_clifford_pos hi)
  let S := (X.clifford i).sub U
  have he : S.Embeds (X.clifford i) := embeds_sub ..
  have h : X.IsSubquotient (S.ind i.inertia.subtype) := by
    have : 0 < (S.ind i.inertia.subtype).homDim X := by
      rw [homDim_ind_left _ _ i.inertia.subtype_injective]
      exact hS.embeds_iff.mp (he.trans (X.clifford_embeds i))
    obtain ⟨f, hf⟩ := (homDim_pos ..).mp this
    exact f.isSubquotient (hx.surjective hf)
  have hd := h.dim_le
  rw [dim_ind _ i.inertia.subtype_injective, Subgroup.range_subtype,
    hx.dim_eq_index_mul_clifford hi] at hd
  have hp : 0 < i.inertia.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have e := he.iso_of_dim (le_antisymm he.dim_le (Nat.le_of_mul_le_mul_left hd hp))
  refine ⟨e.simple.mp hS, (e.symm.ind _).trans (h.iso_of_dim ?_).symm⟩
  rw [hx.dim_eq_index_mul_clifford hi, dim_ind _ i.inertia.subtype_injective,
    Subgroup.range_subtype, e.dim]

theorem Simple.clifford (hx : X.Simple) (hi : i ∈ (X.comp N.subtype).factors) :
    (X.clifford i).Simple :=
  letI := finiteIndex_inertia hi
  (simple_clifford_aux hx hi).1

theorem Simple.ind_clifford [i.inertia.FiniteIndex]
    (hx : X.Simple) (hi : i ∈ (X.comp N.subtype).factors) :
    ((X.clifford i).ind i.inertia.subtype).Iso X :=
  (simple_clifford_aux hx hi).2

variable {S : FRep k i.inertia}

theorem Simple.iso_clifford (hx : X.Simple) (hs : S.Simple)
    (hi : i ∈ (S.comp (Subgroup.inclusion i.le_inertia)).factors)
    (he : S.Embeds (X.comp i.inertia.subtype)) :
    i ∈ (X.comp N.subtype).factors ∧ S.Iso (X.clifford i) := by
  let f := Subgroup.inclusion i.le_inertia
  have he' : (S.comp f).Embeds (X.comp N.subtype) := he.comp f
  have hix : i ∈ (X.comp N.subtype).factors :=
    Multiset.mem_of_le he'.isSubquotient.factors_le hi
  obtain ⟨b, hb⟩ := ((he'.semisimple (hx.semisimple_normal N)).mem_factors_iff i).mp hi
  obtain ⟨u, hu⟩ := he
  have hh : (X.cliffordSub i).comap u = ⊤ := by
    refine (hs.eq_bot_or_top _).resolve_left fun h => ?_
    have := i.simple_out.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : i.out)
    have hm : (b x : S) ∈ (X.cliffordSub i).comap u :=
      mem_component (X := X.comp N.subtype) ((u.restrict f).comp b) x
    rw [h] at hm
    exact hx (hb (by rw [map_zero]; exact hm))
  have he : S.Embeds (X.clifford i) :=
    ⟨u.codRestrict _ (fun s => show s ∈ (X.cliffordSub i).comap u by rw [hh]; trivial),
      fun _ _ h => hu (congrArg Subtype.val h)⟩
  exact ⟨hix, (hs.homDim_pos_iff (hx.clifford hix)).mp (hs.embeds_iff.mp he)⟩

variable [i.inertia.FiniteIndex]

theorem Simple.ind_inertia (hs : S.Simple)
    (hi : i ∈ (S.comp (Subgroup.inclusion i.le_inertia)).factors) :
    (S.ind i.inertia.subtype).Simple := by
  have hp : 0 < (S.ind i.inertia.subtype).dim := by
    rw [dim_ind _ i.inertia.subtype_injective]
    exact Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) hs.dim_pos
  obtain ⟨X, hx, h⟩ := exists_simple_quotient hp
  rw [homDim_ind_left _ _ i.inertia.subtype_injective] at h
  obtain ⟨hix, e⟩ := hx.iso_clifford hs hi (hs.embeds_iff.mpr h)
  exact ((e.ind _).trans (hx.ind_clifford hix)).simple.mpr hx

theorem Simple.clifford_ind (hs : S.Simple)
    (hi : i ∈ (S.comp (Subgroup.inclusion i.le_inertia)).factors) :
    ((S.ind i.inertia.subtype).clifford i).Iso S := by
  have hx := hs.ind_inertia hi
  have hd := hx.homDim_self_pos
  rw [homDim_ind_left _ _ i.inertia.subtype_injective] at hd
  exact (hx.iso_clifford hs hi (hs.embeds_iff.mpr hd)).2.symm

end OAI.NumberTheory.Langlands.FRep
