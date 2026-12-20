module

public import OAI.NumberTheory.BSD.C07.Horiz.BookAPI
public import OAI.NumberTheory.BSD.C03.Coord.Defs
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
import OAI.NumberTheory.BSD.C03.Coord.Global
import OAI.NumberTheory.BSD.C03.Lit.Rank
import OAI.NumberTheory.BSD.C03.Lit.Cost
import OAI.NumberTheory.BSD.Cat.Arrow.Rank

/-!
# Reading ranges by literal columns

Book-coordinate calculus for images and sums of images at generic
fiber.

In given book B, a sequence s of ordinary subspaces can *track* a
generic cut U: it has a family of spanning columns that are admissible
and whose categorical image is U (`Book.Tracks`). Then:

* The length of U is the ultralimit of normalized dimensions of s.
* Such pairs (s, U) are closed under sums.
* Thus ordinary containment implies generic containment.

The third point follows by applying the first to the larger subspace
and to the sum. No factoring through a moderately bounded sequence
of transition matrices is needed.

We will use this for
* base point free pencil trick (kernel bounds);
* walls (generic triangle).
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz.Book

open Lit Filter Function
open ShaFiniteness Stage Obj HeckeWeil.AR
open scoped Topology

-- Local: no need here for restriction of scalars along intermediate
-- fields as a fallback (can make failed typeclass searches expensive).
attribute [-instance]
  IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem

variable {A : AC} [A.Tensor] {Ω : Amb}
variable {B B' : Book} {C : A.Coord Ω} {X Y : Space}

/-- Span of a family of columns. -/
def span {ι : Type} (v : ι → MarkVal) : Submodule Kalg MarkVal :=
  Submodule.span Kalg (Set.range v)

/-- A sequence of ordinary subspaces tracks a generic cut of a book if there are
spanning columns giving that categorical range. -/
def Tracks (B : Book) (C : A.Coord Ω) (s : ℕ+ → Submodule Kalg MarkVal)
    (U : (C.obj B.space).Cut) : Prop :=
  (∀ᶠ D in dlarge, ∀ x ∈ s D, B.write D (B.read D x) = x) ∧
  ∃ (P : Space) (v : ∀ D, P.idx D → MarkVal), (B.mat v).Good Ω ∧
    (∀ᶠ D in dlarge, span (v D) = s D) ∧
    (C.map (B.mat v)).range = U

/-! ## Column spans -/

section
variable {ι κ : Type} {D : ℕ+} {S : Submodule Kalg MarkVal}

theorem span_le {v : ι → MarkVal} : span v ≤ S ↔ ∀ i, v i ∈ S := by
  rw [span, Submodule.span_le, Set.range_subset_iff]
  rfl

theorem mem_span (v : ι → MarkVal) (i) : v i ∈ span v :=
  span_le.mp le_rfl i

theorem IsBasis.span_vec (h : B.IsBasis D S) : span (B.vec D) = S := by
  refine le_antisymm (span_le.mpr h.mem) ?_
  intro x hx
  rw [← h.write_read hx, write_apply]
  apply Submodule.sum_mem
  exact fun i _ => Submodule.smul_mem _ _ (mem_span _ _)

theorem span_map (f : MarkVal →ₗ[Kalg] MarkVal) (v : ι → MarkVal) :
    span (fun i => f (v i)) = (span v).map f := by
  rw [span, span, Submodule.map_span, ← Set.range_comp]; rfl

theorem span_sup (v : ι → MarkVal) (w : κ → MarkVal) :
    span (Sum.elim v w) = span v ⊔ span w := by
  apply eq_of_forall_ge_iff
  intro U
  simp [sup_le_iff, span_le, Sum.forall]

open scoped Pointwise in
theorem span_mul (v : ι → MarkVal) (w : κ → MarkVal) :
    span (fun i : ι × κ => v i.1 * w i.2) = span v * span w := by
  rw [span, span, span, Submodule.span_mul_span]
  apply congrArg
  apply le_antisymm
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    exact Set.mul_mem_mul (Set.mem_range_self _) (Set.mem_range_self _)
  · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨⟨i, j⟩, rfl⟩

theorem span_one [Nonempty ι] : span (fun _ : ι => 1) = 1 := by
  rw [span, Set.range_const, Submodule.one_eq_span]

theorem rank_mat (v : ∀ D, X.idx D → MarkVal)
    (h : ∀ x ∈ span (v D), B.write D (B.read D x) = x) :
    (B.mat v D).rank = Module.finrank Kalg (span (v D)) := by
  rw [mat_apply, matrix_rank_map, Matrix.rank_eq_finrank_span_cols]
  have hm : Submodule.span Kalg (Set.range (B.kmat v D).col) =
      (span (v D)).map (B.read D) := by
    rw [span, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hm, ← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro x y e
  have e' : B.read D x = B.read D y := e
  exact Subtype.ext <| by rw [← h _ x.prop, ← h _ y.prop, e']

end

private theorem mat_fromCols (B : Book) (v : ∀ D, X.idx D → MarkVal) (w : ∀ D, Y.idx D → MarkVal) :
    B.mat (fun D => Sum.elim (v D) (w D)) = (B.mat v).fromCols (B.mat w) := by
  ext D i j
  cases j <;> rfl

theorem range_desc {S : Stage} {P Q R : S.Obj} (f : P ⟶ₒ R) (g : Q ⟶ₒ R) :
    (f.desc g).range = f.range ⊔ g.range := by
  ext
  simp only [Cut.mem_sup, Hom.mem_range]
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact ⟨⟨x, y⟩, rfl⟩

/-! ## Tracking -/

variable {s t : ℕ+ → Submodule Kalg MarkVal} {U V : (C.obj B.space).Cut}

theorem Tracks.tendsto (h : B.Tracks C s U) :
    Tendsto (fun D => Module.finrank Kalg (s D) / (K D : ℝ) ^ B.space.grade)
      (C.U : Filter ℕ+) (𝓝 (len U)) := by
  rcases h with ⟨hw, P, v, hv, hs, rfl⟩
  rw [C.len_range hv]
  refine ((B.mat v).tendsto_rank C.large).congr' (Eventually.filter_mono C.large ?_)
  filter_upwards [hw, hs] with D h hs
  rw [← hs] at h ⊢
  rw [rank_mat v h, hv.grade]

theorem Tracks.sup (h : B.Tracks C s U) (g : B.Tracks C t V) :
    B.Tracks C (s ⊔ t) (U ⊔ V) := by
  rcases h with ⟨hw, P, v, hv, hs, rfl⟩
  rcases g with ⟨hw', Q, v', hv', ht, rfl⟩
  refine ⟨?_, P.sum Q, fun D => Sum.elim (v D) (v' D), ?_, ?_, ?_⟩
  · filter_upwards [hw, hw'] with D h h'
    rw [Pi.sup_apply]
    intro z hz
    rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
    rw [map_add, map_add, h x hx, h' y hy]
  · rw [mat_fromCols]
    exact hv.fromCols hv'
  · filter_upwards [hs, ht] with D h h'
    rw [span_sup, h, h', Pi.sup_apply]
  · have hg := hv.grade.trans hv'.grade.symm
    rw [mat_fromCols, C.map_fromCols hv hv' hg, Hom.range_comp,
      Hom.range_eq_top.mpr (C.sumIso hg).fiber.surjective, Hom.map_top, range_desc]

theorem Tracks.len_eq (h : B.Tracks C s U) (g : B.Tracks C t V) (he : s =ᶠ[dlarge] t) :
    len U = len V := by
  refine tendsto_nhds_unique h.tendsto (g.tendsto.congr' ?_)
  filter_upwards [he.filter_mono C.large] with D e
  rw [e]

theorem Tracks.le (h : B.Tracks C s U) (g : B.Tracks C t V)
    (he : ∀ᶠ D in dlarge, s D ≤ t D) :
    U ≤ V := by
  have eq : V = U ⊔ V :=
    eq_of_len_eq le_sup_right (g.len_eq (h.sup g) (he.mono fun _ e => (sup_eq_right.mpr e).symm))
  exact eq.ge.trans' le_sup_left

theorem Tracks.eq (h : B.Tracks C s U) (g : B.Tracks C t V) (he : s =ᶠ[dlarge] t) :
    U = V :=
  le_antisymm (h.le g (he.mono fun _ e => e.le)) (g.le h (he.mono fun _ e => e.ge))

/-! ## Column arrows -/

variable (C)

theorem map_mat_congr {v w : ∀ D, X.idx D → MarkVal}
    (hv : (B.mat v).Good Ω) (he : ∀ᶠ D in dlarge, ∀ i, v D i = w D i) :
    C.map (B.mat v) = C.map (B.mat w) :=
  C.map_congr_dlarge hv (he.mono fun _ => B.mat_congr)

theorem map_mat_vec (h : ∀ᶠ D in dlarge, B.IsBasis D (s D)) :
    C.map (B.mat B.vec) = (C.obj B.space).fiber.id := by
  rw [← C.map_one]
  exact (C.map_congr_dlarge .one (h.mono fun _ hb => hb.mat_vec.symm)).symm

theorem map_mat_reindex {v : ∀ D, X.idx D → MarkVal} (hv : (B.mat v).Good Ω)
    (hg : Y.grade = X.grade) (e : ∀ D, Y.idx D ≃ X.idx D) :
    C.map (B.mat v) ∘ₒ C.map (.reindex e) =
      C.map (B.mat (fun D i => v D (e D i))) := by
  rw [← C.map_mul hv (.reindex e hg), mat_reindex]

theorem map_opMat_comp (h : ∀ᶠ D in dlarge, B.IsBasis D (s D))
    (f : ℕ+ → MarkVal →ₗ[Kalg] MarkVal)
    (hf : (B.opMat B' (fun n => f n)).Good Ω)
    {v : ∀ D, X.idx D → MarkVal} (hv : (B.mat v).Good Ω)
    (hv' : ∀ᶠ D in dlarge, ∀ i, v D i ∈ s D) :
    C.map (B.opMat B' (fun n => f n)) ∘ₒ C.map (B.mat v) =
      C.map (B'.mat (fun D i => f D (v D i))) := by
  rw [← C.map_mul hf hv]
  apply C.map_congr_dlarge (hf.mul hv)
  filter_upwards [h, hv'] with D hb hm
  exact hb.opMat_mul_mat B' f v hm

theorem map_joinMat_comp (h : ∀ᶠ D in dlarge, B.IsBasis D (s D))
    (h' : ∀ᶠ D in dlarge, B'.IsBasis D (t D)) {T : Book}
    (hg : (B.joinMat B' T).Good Ω)
    {v : ∀ D, X.idx D → MarkVal} (hv : (B.mat v).Good Ω)
    (hv' : ∀ᶠ D in dlarge, ∀ i, v D i ∈ s D)
    {w : ∀ D, Y.idx D → MarkVal} (hw : (B'.mat w).Good Ω)
    (hw' : ∀ᶠ D in dlarge, ∀ i, w D i ∈ t D) :
    C.map (B.joinMat B' T) ∘ₒ (C.tensIso _ _).fiber.symm.hom ∘ₒ
      C.map (B.mat v) ⊗ₕ C.map (B'.mat w) ∘ₒ (C.tensIso X Y).fiber.hom =
    C.map (T.mat (X := X.tens Y) (fun D i => v D i.1 * w D i.2)) := by
  rw [← C.tens_nat hv hw, ← Hom.assoc (C.tensIso _ _).fiber.symm.hom,
    Iso.symm_hom_comp, Hom.id_comp, ← C.map_mul hg (hv.tens hw)]
  apply C.map_congr_dlarge (hg.mul (hv.tens hw))
  filter_upwards [h, h', hv', hw'] with D hb hb' hm hm'
  exact hb.joinMat_mul_mat hb' T v w hm hm'

/-! ## Ranks -/

theorem tracks_map_mat (h : ∀ᶠ D in dlarge, B.IsBasis D (s D))
    {v : ∀ D, X.idx D → MarkVal} (hv : (B.mat v).Good Ω)
    (hv' : ∀ᶠ D in dlarge, ∀ i, v D i ∈ s D)
    (ht : ∀ᶠ D in dlarge, span (v D) = t D) :
    B.Tracks C t (C.map (B.mat v)).range := by
  refine ⟨?_, X, v, hv, ht, rfl⟩
  filter_upwards [h, hv', ht] with D hb hm he
  rw [← he]
  exact fun x hx => hb.write_read (span_le.mpr hm hx)

theorem surjective_map_mat (h : ∀ᶠ D in dlarge, B.IsBasis D (s D))
    {v : ∀ D, X.idx D → MarkVal} (hv : (B.mat v).Good Ω)
    (ht : ∀ᶠ D in dlarge, span (v D) = s D) :
    Surjective (C.map (B.mat v)) := by
  apply C.surjective_map_of_eventually hv
  apply Eventually.filter_mono C.large
  filter_upwards [h, ht] with D hb he
  rw [rank_mat, he, hb.card]
  rw [he]
  exact fun _ hx => hb.write_read hx

theorem injective_map_opMat (h : ∀ᶠ D in dlarge, B.IsBasis D (s D))
    (h' : ∀ᶠ D in dlarge, B'.IsBasis D (t D))
    (f : ℕ+ → MarkVal →ₗ[Kalg] MarkVal)
    (hf : (B.opMat B' (fun n => f n)).Good Ω)
    (hm : ∀ᶠ D in dlarge, ∀ i, f D (B.vec D i) ∈ t D)
    (hi : ∀ᶠ D in dlarge, Injective ((f D).domRestrict (s D))) :
    Injective (C.map (B.opMat B' (fun n => f n))) := by
  apply C.injective_map_of_eventually hf
  apply Eventually.filter_mono C.large
  filter_upwards [h, h', hm, hi] with D hb hb' hm hi
  rw [opMat, rank_mat, span_map, hb.span_vec, ← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj hi, hb.card]
  exact fun _ hx => hb'.write_read (span_le.mpr hm hx)

end OAI.NumberTheory.BSD.Horiz.Book
