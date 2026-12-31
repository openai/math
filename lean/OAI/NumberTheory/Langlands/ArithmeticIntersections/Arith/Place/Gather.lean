module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorImage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SourcePlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Patch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PartGap

/-!
# Assembling sector lattices

A tuple of lattices, all in given scalar bounds, can be
assembled in the same bounds via patching.
In particular, assemble the tuple arising from sector projections
of a window subobject. The result is the original lattice,
since it has the correct window images and projection is jointly
injective.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {u : R.Place} {A : R.Bundle}

namespace Groups

variable {ι : Type} {v : ι → R.Place}

private theorem assemble [Grouping R] [Fintype ι] (h : u.Groups v)
    {a b : ℝ} (y : ∀ i, (v i).Lat A)
    (lo : ∀ i, (v i).scalarLat A a ≤ y i)
    (hi : ∀ i, y i ≤ (v i).scalarLat A b) :
    ∃ x : u.Lat A, u.scalarLat A a ≤ x ∧ x ≤ u.scalarLat A b ∧
      ∀ i, (v i).CoNear x.form (y i).form := by
  classical
  let Y := A.patch v y
  have hp : PatchEdges v Y := A.patch_edges v y
  have hp0 : Y ∅ = A.form := A.patch_empty ..
  have hp1 (i) : Y {i} = (y i).form := A.patch_singleton ..
  let z (t : ℝ) (S : Finset ι) := (∑ i ∈ S, (v i).path t) +ᵥ A.form
  have hz t : PatchEdges v (z t) := by
    intro S i
    by_cases hi : i ∈ S
    · rw [Finset.insert_eq_of_mem hi]
      exact .refl ..
    · simp only [z, Finset.sum_insert hi, add_vadd]
      exact .shiftRight ..
  have hc : ((Finset.univ : Finset ι) : Set ι).Pairwise (fun i j => (v i).Coprime (v j)) :=
    fun _ _ _ _ hne => h.coprime hne
  have hl : A.form.shift u a ≤ Y Finset.univ := by
    rw [Form.shift, h.paths]
    refine (hz a).le hp hc ?_ ?_
    · simp [z, hp0]
    · simpa only [Form.shift, hp1, z, Finset.sum_singleton] using
        (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
          show A.form.shift (v i) a ≤ (y i).form from lo i)
  have hr : Y Finset.univ ≤ A.form.shift u b := by
    rw [Form.shift, h.paths]
    refine hp.le (hz b) hc ?_ ?_
    · simp [z, hp0]
    · simpa only [Form.shift, hp1, z, Finset.sum_singleton] using
        (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
          show (y i).form ≤ A.form.shift (v i) b from hi i)
  refine ⟨⟨_, a, b, hl, hr⟩, hl, hr, ?_⟩
  intro i
  suffices hs : ∀ S, (v i).CoNear (Y (insert i S)) (y i).form by
    simpa using hs Finset.univ
  intro S
  induction S using Finset.induction with
  | empty =>
    simp [hp1]
    exact .refl
  | @insert j S _ ih =>
    by_cases hji : j = i
    · simpa [hji] using ih
    · rw [Finset.insert_comm]
      exact (CoNear.step (h.coprime (Ne.symm hji)) (hp.edge _ j)).symm.trans ih

private theorem push_inj [Grouping R] [Fintype ι] (h : u.Groups v)
    {a b} {S T : Sb (u.reduce a b A.obj)}
    (he : ∀ i, (u.partOut (v i) a b _).push S = (u.partOut (v i) a b _).push T) :
    S = T := by
  apply le_antisymm <;> rw [← gap_eq_zero, h.gap_eq_sum] <;>
    simp only [he, gap_self, Finset.sum_const_zero]

private theorem all_images [Grouping R] [Fintype ι] (h : u.Groups v)
    {a b} (S : Sb (u.reduce a b A.obj)) :
    ∀ i, (v i).CoNear (u.grow a b A S).form
      ((v i).grow a b A ((u.partOut (v i) a b _).push S)).form := by
  obtain ⟨x,xl,xr,hx⟩ := assemble h
    (fun i => (v i).grow a b A ((u.partOut (v i) a b _).push S))
    (fun i => (v i).grow_lower _ _ _ _)
    (fun i => (v i).grow_upper _ _ _ _)
  have hm : (u.proj a b _).push (x.part b) = S := by
    refine push_inj (A := A) h ?_
    intro i
    rw [(h.sector i).image (hx i) xr ((v i).grow_upper _ _ _ _),
      part_grow, ((v i).proj_epic _ _ _).push_pull]
  have hx' : u.grow a b A S = x := by
    rw [← hm, u.grow_push_part _ _ _ _ xr, sup_eq_left.mpr xl]
  exact hx' ▸ hx

public theorem gather [Grouping R] (h : u.Groups v) (y : ∀ i, (v i).Lat A) :
    ∃ x : u.Lat A, ∀ i, (v i).CoNear x.form (y i).form := by
  have := h.finite
  let := Fintype.ofFinite ι
  choose a b hb using fun i => (y i).exists_bounds (y i)
  obtain ⟨_,ha⟩ := (Set.finite_range a).bddBelow
  obtain ⟨_,hb'⟩ := (Set.finite_range b).bddAbove
  obtain ⟨x, _, _, hx⟩ := assemble h y
    (fun i => (Lat.scalar_mono (ha (Set.mem_range_self i))).trans (hb i).1.1)
    (fun i => (hb i).2.1.trans (Lat.scalar_mono (hb' (Set.mem_range_self i))))
  exact ⟨x,hx⟩

end Groups

public theorem SectorOf.coNear_grow [Grouping R]
    {v : R.Place} (h : v.SectorOf u) {a b} (S : Sb (u.reduce a b A.obj)) :
    v.CoNear (u.grow a b A S).form
      (v.grow a b A ((u.partOut v a b _).push S)).form := by
  obtain ⟨ι, _, hv, i, rfl⟩ := h
  have := hv.finite
  let := Fintype.ofFinite ι
  exact hv.all_images S i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
