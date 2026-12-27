module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.MirrorBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MoreOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Skinny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Slim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sheet


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open BSD.Bound P2

namespace P2.Box

variable {I J : Type} {P : Type*} {r : P}
variable [AddCommGroup P] [Lattice P] [Mass P ℝ] [Positive r]

@[simp]
lemma capacity_onAxes (D : Box I r) (e : I ↪ J) :
    (D.onAxes e).capacity = D.capacity := by
  rw [capacity,←onAxes_base e,←onAxes_sup,volume_onAxes,capacity]

variable {α : Type} {u : α → ℝ}

lemma Slim.onAxes {D : α → Box I r} (h : Slim u D) (e : α → I ↪ J) :
    Slim u (fun i => (D i).onAxes (e i)) where
  size := h.size.congr fun i => by simp [Set.ncard_image_of_injective _ (e i).injective]
  capacity := h.capacity.congr fun i => by simp

lemma Slim.physical {D : α → Box ℝ r} (h : Slim u D) :
    Slim u (fun i => (D i).physical) := h.onAxes _

lemma Slim.specs {C : P4.Context} {D : α → C.R.Rect} (h : Slim u D) :
    ExpLin u (fun i => Fintype.card (C.specs.obj (D i)).shape) :=
  h.physical.card

end P2.Box
namespace P4.Ribbon.Skinny

variable {I : Type} {C : Context} {u : I → ℝ} {X Y : I → Ribbon}
variable (hx : Skinny C u X)
include hx

lemma axes : Lin u (fun i => ((X i).axes C).ncard) :=
  hx.card.congr fun i => by rw [(hx.valid i).axes_ncard]

lemma slim_base : Box.Slim u (fun i => (X i).baseRect C) := by
  refine .of_abs (hx.axes.of_le' fun i => ?_) (by simpa only [(hx.valid _).baseRect] using! hx.base_bound)
  rw [Nat.abs_cast,Nat.cast_le]
  exact Set.ncard_le_ncard (fun _ h => .inr (by rw [←(hx.valid i).baseRect];exact h))
    (hx.valid i).finite


variable {v : I → Place ℚ} (hv : ExpLin u (fun i => (v i).sizeR)) {a b : I → ℝ}
include hv in
lemma slim_frame (ha : ExpLin u a) (hb : ExpLin u b) :
    Box.Slim u (fun i => (X i).frameRect C (v i) (a i) (b i)) :=
  hx.slim_base.update _ (((hx.ctrl.frameRoot hv ha hb).pole_sup (.const _ _)).pole_mass)

include hv in
lemma size (ha : ExpLin u a) (hb : ExpLin u b) :
    ExpLin u (fun i => Fintype.card ((((X i).wide C).band (v i)).B (a i) (b i)).shape) :=
  ((hx.mirror v).slim_frame hv ha hb).specs.congr fun i => by
    rw [(hx.valid i).mirror_scalar (hx.scalar i)]

lemma crop (s : I → Set ℝ) : Skinny C u (fun i => (X i).crop C (s i)) where
  toGeo := hx.toGeo.crop C s
  valid i := (hx.valid i).crop _
  card := hx.card_le (fun i => (hx.valid i).crop _) (fun _ => axes_crop_sub ..)
  scalar := hx.scalar
  nonneg i j := by
    rw [width]
    by_cases h : j ∈ s i
    · rw [base_crop_mem _ _ h]; exact hx.nonneg i j
    · rw [base_crop_notMem _ _ h]; exact (Box.ref_pos C.R.ref).le
  base_bound := by
    obtain ⟨M,hM⟩ := hx.base_bound
    refine ⟨max M (Pole.width |C.R.ref|),fun i j => ?_⟩
    by_cases h : j ∈ s i
    · rw [base_crop_mem _ _ h]; exact le_max_of_le_left (hM ..)
    · rw [base_crop_notMem _ _ h]; exact le_max_right ..
  mass_bound := hx.mass_bound

lemma slim_fringe (s : I → Set ℝ) :
    Box.Slim u (fun i => (X i).fringe C (s i)) :=
  (hx.crop (fun i => (s i)ᶜ)).slim_base.congr fun i => Box.ext fun j => by
    rw [((hx.valid i).crop _).baseRect]
    by_cases h : j ∈ s i
    · rw [base_crop_notMem _ _ (not_not.mpr h), fringe_mem _ _ h]
    · rw [base_crop_mem _ _ h,(hx.valid i).fringe_notMem h]

lemma more_src {D : I → C.R.Rect} (h : ∀ i, More C (Y i) (D i) (X i)) :
    Skinny C u Y :=
  (hx.crop _).congr fun i => (h i).crop Set.Subset.rfl (h i).disjoint

lemma slim_more {D : I → C.R.Rect} (h : ∀ i, More C (Y i) (D i) (X i)) :
    Box.Slim u D :=
  (hx.slim_fringe _).congr fun i => (h i).fringe Set.Subset.rfl (h i).disjoint

end P4.Ribbon.Skinny

namespace P4.Ribbon

open Log
variable {I J : Type} (C : Context)

abbrev trunk (X : I → Ribbon) (s : I → Set ℝ) : I → Ribbon :=
  fun i => (X i).crop C (s i)

/--
Peel a skinny family back to the compact part on `s`, dropping
rectangle D. For multiple families, use the same `s` and `D`.
-/
structure Carve (u : I → ℝ) (s : I → Set ℝ) (D : I → C.R.Rect)
    (X : I → Ribbon) : Prop extends Skinny C u X where
  bounds : BoundedCard s
  face i : ((X i).star.face : Set ℝ) ⊆ s i
  fringe i : (X i).fringe C (s i) = D i

variable {C} {u : I → ℝ} {s : I → Set ℝ} {X Y : I → Ribbon} {D : I → C.R.Rect}
namespace Carve

variable (a : Carve C u s D X)
include a

lemma slim : Box.Slim u D :=
  (a.toSkinny.slim_fringe s).congr a.fringe

lemma trunk_skinny : Skinny C u (trunk C X s) := a.toSkinny.crop _

lemma more (i) : More C (trunk C X s i) (D i) (X i) :=
  a.fringe i ▸ (a.valid i).more (a.face i)

lemma axes_trunk (i) : (trunk C X s i).axes C ⊆ s i :=
  ((X i).axes_crop _ (a.face i)).le.trans Set.inter_subset_right

lemma compact : Compact C (trunk C X s) :=
  a.bounds.mono a.axes_trunk

lemma comp (f : J → I) :
    Carve C (u ∘ f) (s ∘ f) (D ∘ f) (X ∘ f) :=
  ⟨a.toSkinny.comp f,a.bounds.pull f,fun _ => a.face _,fun _ => a.fringe _⟩

lemma sparse : Sparse X := by
  simpa only [Sparse,trunk,leaves_crop] using a.compact.sparse

lemma of (h : Skinny C u Y) (e : ∀ i, ((Y i).star.face : Set ℝ) ⊆ s i)
    (b : ∀ i j, j ∉ s i → (X i).base j = (Y i).base j) :
    Carve C u s D Y :=
  ⟨h,a.bounds,e,fun i => (fringe_eq (a.valid i) (h.valid i) (b i)).symm.trans (a.fringe i)⟩

lemma disjoint (i) : Disjoint (s i) (D i).live :=
  a.fringe i ▸ disjoint_compl_right.mono_right (live_fringe ..)

end Carve

lemma Skinny.carve (h : Skinny C u X) (b : BoundedCard s)
    (e : ∀ i, ((X i).star.face : Set ℝ) ⊆ s i) :
    ∃ D, Carve C u s D X := ⟨_, h,b,e,fun _ => rfl⟩

lemma Skinny.exists_carve (h : Skinny C u X) (s : Sparse X) :
    ∃ s D, Carve C u s D X :=
  ⟨_,h.carve s.face (fun _ => Set.Subset.rfl)⟩

lemma Skinny.carve_pair (hx : Skinny C u X) (sx : Sparse X)
    (hy : Skinny C u Y) (sy : Sparse Y)
    (b : BoundedCard (fun i => {j | (X i).base j ≠ (Y i).base j})) :
    ∃ s D, Carve C u s D X ∧ Carve C u s D Y := by
  obtain ⟨D,a⟩ := hx.carve ((sx.face.union sy.face).union b) fun _ =>
    Set.subset_union_left.trans Set.subset_union_left
  refine ⟨_,D,a,a.of hy (fun _ => Set.subset_union_right.trans Set.subset_union_left)
    (fun i j h => not_ne_iff.mp ?_)⟩
  exact fun e => h (.inr e)

lemma sparse_mirror_skinny (X : I → Ribbon) (v : I → Place ℚ) :
    Sparse (fun i => (X i).mirror (v i)) := by
  exact sparse_iff.mpr ⟨0,by simp⟩

end P4.Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
