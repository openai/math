module

public import OAI.AlgebraicGeometry.Resolution.Arcs.FrameAction
public import OAI.LinearAlgebra.Unitriangular.Character
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Coarse reduction of sequences of valued fields

The coarse reduction of a sequence of valued fields is the ring of sequences
with limsup norm at most one, modulo sequences with limsup norm strictly
below one. Membership in the image of the unit balls detects eventual
integrality (`mem_unitBall_reduction_iff`). For a constant sequence of
fields the left shift induces an endomorphism of the quotient, used in
`WoundReduction` to compare successive changes of frame.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.CoarseReduction

open OAI.LinearAlgebra.Unitriangular (framesOver mem_framesOver)
open OAI.LinearAlgebra
open Filter Topology OAI.Analysis.Nonarchimedean OAI.Analysis.Nonarchimedean.Reduction

universe u

variable (L : ℕ → Type u) [∀ m, NormedField (L m)] [∀ m, IsUltrametricDist (L m)]

theorem norm_sub_bound {E : Type*} [NormedField E] [IsUltrametricDist E] (x y : E) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

/-- Sequences with limsup norm at most one. -/
def asymptoticBall : Subring (∀ m, L m) where
  carrier := {x | ∀ r : ℝ, 1 < r → ∀ᶠ m in atTop, ‖x m‖ ≤ r}
  zero_mem' := fun _ hr => Eventually.of_forall fun _ =>
    (norm_zero.trans_le (zero_le_one.trans hr.le))
  one_mem' := fun _ hr => Eventually.of_forall fun _ => norm_one.trans_le hr.le
  add_mem' := fun hx hy _ hr => ((hx _ hr).and (hy _ hr)).mono fun _ h =>
    (IsUltrametricDist.norm_add_le_max ..).trans (max_le h.1 h.2)
  neg_mem' := fun hx _ hr => (hx _ hr).mono fun _ h => (norm_neg _).trans_le h
  mul_mem' := by
    intro x y hx hy r hr
    obtain ⟨s, hs, hs'⟩ := exists_between hr
    have hs0 := lt_trans zero_lt_one hs
    have h : 1 < r / s := (one_lt_div hs0).mpr hs'
    filter_upwards [hx _ h, hy _ hs] with m hm hm'
    rw [Pi.mul_apply, norm_mul]
    exact (mul_le_mul hm hm' (norm_nonneg _) (zero_le_one.trans h.le)).trans_eq
      (div_mul_cancel₀ _ hs0.ne')

variable {L}

/-- Evaluation at the specified index. -/
def evalAt (m : ℕ) : asymptoticBall L →+* L m :=
  (Pi.evalRingHom L m).comp (asymptoticBall L).subtype

theorem evalAt_bound (x : asymptoticBall L) (r : ℝ) (hr : 1 < r) :
    ∀ᶠ m in atTop, ‖evalAt m x‖ ≤ r :=
  x.property r hr

variable (L)

/-- Sequences with limsup norm strictly below one. -/
def smallIdeal : Ideal (asymptoticBall L) where
  carrier := {x | ∃ r : ℝ, r < 1 ∧ ∀ᶠ m in atTop, ‖evalAt m x‖ ≤ r}
  zero_mem' := ⟨0, zero_lt_one, by simp⟩
  add_mem' := by
    rintro x y ⟨r, hr, hx⟩ ⟨s, hs, hy⟩
    refine ⟨max r s, max_lt hr hs, ?_⟩
    filter_upwards [hx, hy] with m hm hm'
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max hm hm')
  smul_mem' := by
    rintro x y ⟨r, hr, hy⟩
    obtain ⟨s, hs, hs'⟩ := exists_between (max_lt (show (0 : ℝ) < 1 by simp) hr)
    rw [max_lt_iff] at hs
    have h : 1 < s⁻¹ := (one_lt_inv₀ hs.1).mpr hs'
    refine ⟨s⁻¹*r, by rw [inv_mul_lt_iff₀ hs.1, mul_one]; exact hs.2, ?_⟩
    filter_upwards [evalAt_bound x _ h, hy] with m hm hm'
    rw [smul_eq_mul, map_mul, norm_mul]
    exact mul_le_mul hm hm' (norm_nonneg _) (zero_le_one.trans h.le)

/-- The coarse reduction ring. -/
@[no_expose] def SequenceResidue : Type u := (asymptoticBall L) ⧸ smallIdeal L

@[no_expose] instance : CommRing (SequenceResidue L) :=
    inferInstanceAs (CommRing ((asymptoticBall L) ⧸ smallIdeal L))

variable {L}

/-- Quotient map. -/
@[no_expose] def quotientMap : asymptoticBall L →+* SequenceResidue L := Ideal.Quotient.mk _

theorem quotientMap_surjective : Function.Surjective (quotientMap (L := L)) :=
  Ideal.Quotient.mk_surjective

theorem quotientMap_eq_zero_iff (x : asymptoticBall L) :
    quotientMap x = 0 ↔ ∃ r : ℝ, r < 1 ∧ ∀ᶠ m in atTop, ‖evalAt m x‖ ≤ r :=
  Ideal.Quotient.eq_zero_iff_mem

theorem quotientMap_eq_iff (x y : asymptoticBall L) :
    quotientMap x = quotientMap y ↔ ∃ r : ℝ, r < 1 ∧ ∀ᶠ m in atTop, ‖evalAt m x - evalAt m y‖ ≤ r := by
  rw [← sub_eq_zero, ← map_sub, quotientMap_eq_zero_iff]
  simp only [map_sub]

variable (B : ∀ m, Subring (L m))

/-- Sequences living over prescribed subrings. -/
def sequenceSubring : Subring (asymptoticBall L) where
  carrier := {x | ∀ m, evalAt m x ∈ B m}
  zero_mem' := fun _ => by simp
  one_mem' := fun _ => by simp
  add_mem' := fun hx hy m => by rw [map_add]; exact (B m).add_mem (hx m) (hy m)
  neg_mem' := fun hx m => by rw [map_neg]; exact (B m).neg_mem (hx m)
  mul_mem' := fun hx hy m => by rw [map_mul]; exact (B m).mul_mem (hx m) (hy m)

/-- The image of the componentwise subrings in the coarse reduction ring. -/
def reducedSubring : Subring (SequenceResidue L) := (sequenceSubring B).map quotientMap

theorem quotientMap_mem (x : asymptoticBall L) (hx : ∀ m, evalAt m x ∈ B m) :
    quotientMap x ∈ reducedSubring B := ⟨x, hx, rfl⟩

theorem mem_reducedSubring_iff (x : asymptoticBall L) :
    quotientMap x ∈ reducedSubring B ↔ ∃ r : ℝ, r < 1 ∧
      ∀ᶠ m in atTop, ∃ y ∈ B m, ‖evalAt m x - y‖ ≤ r := by
  classical
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨r, hr, hd⟩ := (quotientMap_eq_iff ..).mp h.symm
    exact ⟨r, hr, hd.mono fun m hm => ⟨evalAt m y, hy m, hm⟩⟩

  · rintro ⟨r, hr, hd⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hd
    have h (m) : ∃ y ∈ B m, N ≤ m → ‖evalAt m x - y‖ ≤ r := by
      by_cases hm : N ≤ m
      · simpa [hm] using hN m hm
      · exact ⟨0, (B m).zero_mem, fun hh => (hm hh).elim⟩
    choose y hy hy' using h
    have hb : y ∈ asymptoticBall L := by
      intro s hs
      filter_upwards [evalAt_bound x s hs, eventually_ge_atTop N] with m hm hm'
      rw [← sub_sub_cancel (evalAt m x) (y m)]
      exact (norm_sub_bound ..).trans
        (max_le hm ((hy' m hm').trans (hr.trans hs).le))
    exact ⟨⟨y, hb⟩, hy, ((quotientMap_eq_iff ..).mpr ⟨r, hr, eventually_atTop.2 ⟨N, hy'⟩⟩).symm⟩

theorem mem_unitBall_reduction_iff (x : asymptoticBall L) :
    quotientMap x ∈ reducedSubring (fun m => UnitBall.subring (L m)) ↔
      ∀ᶠ m in atTop, ‖evalAt m x‖ ≤ 1 := by
  rw [mem_reducedSubring_iff]
  constructor
  · rintro ⟨r, hr, hd⟩
    refine hd.mono ?_
    rintro m ⟨y, hy, hy'⟩
    rw [← sub_add_cancel (evalAt m x) y]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hy'.trans hr.le) hy)
  · intro h
    exact ⟨0, zero_lt_one, h.mono fun m hm => ⟨evalAt m x, hm, by simp⟩⟩

variable {K : Type u} [NormedField K] [IsUltrametricDist K]
variable (f : ∀ m, K →+*₁ L m)

/-- Diagonal on the unit ball. -/
def const : UnitBall K →+* asymptoticBall L where
  toFun x := ⟨fun m => f m x, fun _ hr =>
    Eventually.of_forall fun m => ((f m).norm_le _).trans (x.norm_le.trans hr.le)⟩
  map_zero' := Subtype.ext (funext fun m => (f m).map_zero)
  map_one' := Subtype.ext (funext fun m => (f m).map_one)
  map_add' _ _ := Subtype.ext (funext fun m => (f m).map_add _ _)
  map_mul' _ _ := Subtype.ext (funext fun m => (f m).map_mul _ _)

theorem evalAt_const (m) (x : UnitBall K) : evalAt m (const f x) = f m x := rfl

/-- Diagonal on the reduction. -/
def diagonalMap : ResidueRing K →+* SequenceResidue L :=
  Reduction.lift 1 (quotientMap.comp (const f)) fun x hx =>
    (quotientMap_eq_zero_iff _).mpr ⟨‖x‖, hx, Eventually.of_forall fun m => (f m).norm_le x⟩

theorem diagonalMap_mk (x : UnitBall K) : diagonalMap f (ResidueRing.mk x) = quotientMap (const f x) :=
  Reduction.lift_mk ..

theorem diagonalMap_mem (h : ∀ m (x : UnitBall K), f m x ∈ B m) (a) :
    diagonalMap f a ∈ reducedSubring B := by
  obtain ⟨x, rfl⟩ := ResidueRing.mk_surjective a
  rw [diagonalMap_mk]
  exact quotientMap_mem _ _ (fun m => h m x)

section Unitriangular

variable {n : ℕ} {ι : Type} [Fintype ι] {U : FrameAction.{u} n ι}

/-- Assemble a matrix from components with height bound tending to one. -/
theorem exists_frame_of_tendsto_one (g : ∀ m, Unitriangular n (L m)) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 1)) (hg : ∀ m, ‖g m‖ ≤ r m) :
    ∃ h : Unitriangular n (asymptoticBall L), ∀ m, Unitriangular.map (evalAt m) h = g m := by
  have ht : Tendsto (fun m => r m ^ n) atTop (𝓝 1) := by simpa using hr.pow n
  have h (i j) : (fun m => g m i j) ∈ asymptoticBall L :=
    fun _ hs => (ht.eventually (ge_mem_nhds hs)).mono
      fun m hm => (Unitriangular.entry_le_pow (hg m) i j).trans hm
  refine ⟨Unitriangular.ofUpper (fun ij => ⟨_, h ij.val.1 ij.val.2⟩), fun m => Unitriangular.ext_lt ?_⟩
  intro i j hij; rw [Unitriangular.map_apply, Unitriangular.ofUpper_apply _ hij]; rfl

/-- Acting over the quotient with a point over the diagonal. -/
theorem act_mem (g : Unitriangular n (asymptoticBall L)) {w : ι → K} (hw : ‖w‖ ≤ 1)
    (hm : ∀ m i, U.act (Unitriangular.map (evalAt m) g) (f m ∘ w) i ∈ B m) (i) :
    U.act (Unitriangular.map quotientMap g) (diagonalMap f ∘ residue ∘ w) i ∈ reducedSubring B := by
  obtain ⟨w, rfl⟩ := exists_ball_comp hw
  rw [residue_comp_ball, show diagonalMap f ∘ ResidueRing.mk ∘ w = quotientMap ∘ const f ∘ w from
    funext (fun i => diagonalMap_mk ..), ← U.map_act_apply]
  apply quotientMap_mem
  intro m
  rw [U.map_act_apply]
  exact hm m i

/-- If all entries reduce into the subring of integral sequences, the frames are eventually integral. -/
theorem eventually_integral (g : Unitriangular n (asymptoticBall L))
    (hg : ∀ i j, quotientMap (g i j) ∈ reducedSubring (fun m => UnitBall.subring (L m))) :
    ∀ᶠ m in atTop, ‖Unitriangular.map (evalAt m) g‖ ≤ 1 := by
  simp only [Unitriangular.norm_le_one_iff, eventually_all, Unitriangular.map_apply]
  exact fun i j => (mem_unitBall_reduction_iff _).mp (hg i j)

theorem exists_lift_over_subrings (g : Unitriangular n (SequenceResidue L))
    (hg : g ∈ framesOver n (reducedSubring B)) :
    ∃ g' : Unitriangular n (asymptoticBall L), Unitriangular.map quotientMap g' = g ∧
      ∀ m i j, evalAt m (g' i j) ∈ B m := by
  obtain ⟨g', h⟩ := Unitriangular.exists_map (quotientMap.comp (sequenceSubring B).subtype)
    (g := g) fun i j => by
      obtain ⟨x, hx, h⟩ := (mem_framesOver ..).mp hg i j
      exact ⟨⟨_, hx⟩, h⟩
  exact ⟨Unitriangular.map (sequenceSubring B).subtype g', h, fun m i j => (g' i j).property m⟩

end Unitriangular

section Translations

local notation "Ls" => (fun _ : ℕ => K)

/-- Left shift. -/
def leftShift : asymptoticBall Ls →+* asymptoticBall Ls where
  toFun x := ⟨fun m => evalAt (m+1) x, fun _ hr =>
    (tendsto_add_atTop_nat 1).eventually (evalAt_bound x _ hr)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem evalAt_leftShift (m) (x : asymptoticBall Ls) : evalAt m (leftShift x) = evalAt (m+1) x := rfl

/-- The left shift on the coarse reduction ring. -/
@[no_expose] def shift : SequenceResidue Ls →+* SequenceResidue Ls :=
  Ideal.Quotient.lift (smallIdeal Ls) (quotientMap.comp leftShift) (by
    rintro x ⟨r, hr, hx⟩
    exact (quotientMap_eq_zero_iff _).mpr ⟨r, hr, (tendsto_add_atTop_nat 1).eventually hx⟩)

theorem shift_quotientMap (x : asymptoticBall Ls) : shift (quotientMap x) = quotientMap (leftShift x) :=
  Ideal.Quotient.lift_mk ..

theorem shift_diagonalMap (x : ResidueRing K) :
    shift (diagonalMap (fun _ => ContractiveHom.id K) x) =
      diagonalMap (fun _ => ContractiveHom.id K) x := by
  obtain ⟨x, rfl⟩ := ResidueRing.mk_surjective x
  rw [diagonalMap_mk, shift_quotientMap]
  rfl

theorem shift_mem (B : Subring K) (x : SequenceResidue Ls) (hx : x ∈ reducedSubring (fun _ => B)) :
    shift x ∈ reducedSubring (fun _ => B) := by
  obtain ⟨x, hx, rfl⟩ := hx
  rw [shift_quotientMap]
  exact quotientMap_mem _ _ fun m => hx (m+1)

end Translations

end OAI.AlgebraicGeometry.Resolution.Arcs.CoarseReduction
