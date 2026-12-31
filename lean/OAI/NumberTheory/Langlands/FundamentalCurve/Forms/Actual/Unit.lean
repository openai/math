module

public import OAI.NumberTheory.Langlands.HasRank.Primitive
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Coordinate
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
public import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Pair

/-!
# Flat frame and unit-coordinate tricks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open CategoryTheory AG Space

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}
  {X : Space k} {L : QC.Line X} {x : X R}

lemma nonempty_frame (h : IsFlatRing R) : Nonempty (L.Frame x) := by
  obtain ⟨b⟩ := (L.isLine x).basis_of_primitive h
  exact ⟨⟨b.equiv (Module.Basis.singleton _ _) (Equiv.refl _)⟩⟩

abbrev Idx := Option (Fin 1)

def two {α : Type*} (u v : α) : Idx → α :=
  fun i => i.elim u (fun _ => v)

@[simp] lemma two_none {α : Type*} (u v : α) : two u v none = u := rfl
@[simp] lemma two_some {α : Type*} (u v : α) (i) : two u v (some i) = v := rfl

lemma idx_all {P : Idx → Prop} (h : P none) (h' : P (some 0)) : ∀ i, P i
  | none => h
  | some i => Subsingleton.elim (0 : Fin 1) i ▸ h'

lemma rotate_basis {V : Type*} [AddCommGroup V] [Module k V] (b : Module.Basis Idx k V)
    {c d : k} (h : c ≠ d) :
    ∃ b' : Module.Basis Idx k V,
      ⇑b' = two (b none + c • b (some 0)) (b none + d • b (some 0)) := by
  let N := Submodule.span k
    (Set.range (two (b none + c • b (some 0)) (b none + d • b (some 0))))
  have hc : b none + c • b (some 0) ∈ N := Submodule.subset_span ⟨none, rfl⟩
  have hd : b none + d • b (some 0) ∈ N := Submodule.subset_span ⟨some 0, rfl⟩
  have h₁ : b (some 0) ∈ N := by
    have hx := N.smul_mem ((c-d)⁻¹) (N.sub_mem hc hd)
    rwa [add_sub_add_left_eq_sub, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr h)] at hx
  have h₀ : b none ∈ N := by simpa using N.sub_mem hc (N.smul_mem c h₁)
  exact exists_rebasis b _ (idx_all h₀ h₁)

/-- Passing from `Idx` to length-two vector indexing. -/
lemma range_idx {α : Type*} (v : Idx → α) : Set.range ![v none, v (some 0)] = Set.range v := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨none, rfl⟩
    · exact ⟨some 0, rfl⟩
  · suffices ∀ j, v j ∈ Set.range ![v none, v (some 0)] from by rintro _ ⟨j, rfl⟩; exact this j
    exact idx_all ⟨0, rfl⟩ ⟨1, rfl⟩

lemma unit_coords (b : Module.Basis Idx k L.sheaf.Sec) (hg : L.sheaf.Generated)
    (h : Trop.ManyUnits k R) (x : X R) :
    ∃ (b' : Module.Basis Idx k L.sheaf.Sec) (e : L.Frame x),
      vec e b' none = 1 ∧ ∀ i, IsUnit (vec e b' i) := by
  obtain ⟨e⟩ := nonempty_frame (L := L) (x := x) h.isFlatRing
  let v := vec e b
  have hv := span_vec e (generates_basis b hg)
  have hu := h 2 ![v none, v (some 0)] (by rwa [range_idx])
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hu
  obtain ⟨c, hc, d, hd, hcd⟩ := hu.nontrivial
  obtain ⟨b', hb⟩ := rotate_basis b hcd
  have hi : ∀ i, IsUnit (vec e b' i) := by
    rw [hb]
    apply idx_all
    · simpa [vec, v, Algebra.smul_def] using hc
    · simpa [vec, v, Algebra.smul_def] using hd
  refine ⟨b', e.scale (hi none).unit, ?_, fun i => ?_⟩
  · rw [vec, e.coeff_scale]
    exact (hi none).unit.inv_mul
  · rw [vec, e.coeff_scale]
    exact (Units.isUnit _).mul (hi i)

lemma isFrame_of_fresh {s : Idx → L.sheaf.Sec} (hs : QC.Generates s) {f : R ⟶ S} {c : S}
    (hf : FreshUnit f c) (x : X R) :
    L.IsFrame ((s none).eval (X.map f x) + c • (s (some 0)).eval (X.map f x)) := by
  let v i := (s i).eval x
  have hv : Submodule.span R (Set.range ![v none, v (some 0)]) = ⊤ := by
    rw [range_idx]; exact hs x
  obtain ⟨n, u, hu, h⟩ := (L.isLine x).exists_primitive_test (by decide) hv
  obtain ⟨d, hd⟩ := h f.hom.toRingHom (L.sheaf.mapL f rfl) (L.sheaf.isBC f rfl)
    c (hf n u hu)
  apply QC.Line.IsFrame.of_pair d
  have eq (i) : L.sheaf.mapL f rfl (v i) = (s i).eval (X.map f x) :=
    (s i).naturality f rfl
  rw [← eq, ← eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul] at hd
  exact hd

lemma fresh_coords {s : Idx → L.sheaf.Sec} (hs : QC.Generates s) {f : R ⟶ S} {c : S}
    (hf : FreshUnit f c) (hg : FreshUnit f (c+1)) (x : X R) :
    ∃ e : L.Frame (X.map f x), vec e s none + c * vec e s (some 0) = 1 ∧
      IsUnit (vec e s none + (c+1) * vec e s (some 0)) := by
  have h := isFrame_of_fresh hs hf x
  let e := h.frame
  refine ⟨e, ?_, ?_⟩
  · simpa [vec, e] using e.coeff_vec
  · simpa [vec] using (QC.Line.isFrame_iff_coeff e).mp (isFrame_of_fresh hs hg x)

open Trop

lemma shear_estimate {v : Idx → R} {c : R} (h : Ideal.span (Set.range v) = ⊤)
    (he : v none + c * v (some 0) = 1) :
    |of_tuple k v h - pair k (v none + (c+1) * v (some 0))| ≤ pair k c := by
  rw [add_mul, one_mul, ← add_assoc, he, add_comm 1, ← map_one (algebraMap k R),
    pair_add_algebraMap]
  refine sup_le (sub_le_iff_le_add.mpr ?_) ?_
  · apply of_tuple_le
    have hc := pair_nonneg (k := k) c
    refine idx_all ?_ (le_add_of_nonneg_left hc)
    rw [show v none = -(c * v (some 0)) + algebraMap k R 1 by
      rw [map_one, ← he]; abel, pair_add_algebraMap, pair_neg]
    exact pair_mul_le k _ _
  rw [neg_sub, sub_le_iff_le_add]
  apply le_of_exp
  intro t
  rw [exp_eval_pair, map_add, WithZero.exp_add, exp_eval_pair, exp_eval_of_tuple]
  let M := Finset.univ.sup (fun i => t.val (v i))
  have hm (i) : t.val (v i) ≤ M := Finset.le_sup (f := fun i => t.val (v i)) (Finset.mem_univ i)
  have hx : M ≤ max 1 (t.val c) * M := le_mul_of_one_le_left' (le_max_left ..)
  refine max_le ?_ ((hm _).trans hx)
  calc
    1 = t.val (v none + c * v (some 0)) := by rw [he, map_one]
    _ ≤ _ := (t.val.map_add ..).trans (max_le ((hm _).trans hx)
        (by rw [map_mul]; exact mul_le_mul' (le_max_right ..) (hm _)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
