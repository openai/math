module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.FilteredSplitting
public import OAI.AlgebraicGeometry.ZilberPink.Availability.BlockShear

/-!
# Splitting cost in coordinate blocks

Restriction to the left block vs quotient right block: cheap splitting
on either side gives cheap splitting on the other. Both compatible with
the same upper shear.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

open Function PeriodBounds
open FlagInterpolation

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {K : Type} [Field K] [Readout V K]
variable {i j k : Type} [Fintype i] [Fintype j] [Fintype k]
  [DecidableEq i] [DecidableEq j] [DecidableEq k]

variable {p : V → Prop}

variable {F : Tape K i} {G : Tape K j}

section
omit [DecidableEq i] [DecidableEq j] [DecidableEq k]
variable {H : Tape K k}

omit [Fintype k] in
lemma maps_cols {f : Matrix k i K} {g : Matrix k j K}
    (h : Maps F H f) (s : Maps G H g) :
    Maps (pairTape F G) H (fromCols f g) := by
  intro t x hx
  rw [fromCols_mulVec]
  obtain ⟨a,b⟩ := mem_pairTape.mp hx
  exact Submodule.add_mem _ (h a) (s b)

omit [Fintype i] [Fintype j] in
lemma maps_rows {f : Matrix i k K} {g : Matrix j k K}
    (h : Maps H F f) (s : Maps H G g) :
    Maps H (pairTape F G) (fromRows f g) := by
  intro t x hx
  rw [mem_pairTape,fromRows_mulVec]
  exact ⟨h hx,s hx⟩

end

variable {H : Tape K (i ⊕ j)} {A : Matrix i j K}

lemma Split.otherR (h : Split F H (matInl i j K) (nook A)) :
    Split (push (matSnd i j K) H) H (wing A) (matSnd i j K) := by
  refine ⟨snd_wing _,?_,Maps.to_push⟩
  rw [← push_le, ← push_mul, push_le,
    eq_sub_of_add_eq (wing_snd A)]
  simpa [sub_eq_add_neg] using
    Maps.one.add ((h.maps.mul h.retract).smul (-1))

lemma Split.otherL (h : Split G H (wing A) (matSnd i j K)) :
    Split (pull (matInl i j K) H) H (matInl i j K) (nook A) := by
  refine ⟨nook_inl _,Maps.of_pull,?_⟩
  rw [← le_pull, ← pull_mul, le_pull,
    eq_sub_of_add_eq' (wing_snd A)]
  simpa [sub_eq_add_neg] using
    Maps.one.add ((h.maps.mul h.retract).smul (-1))

lemma slant_pair
    (h : Split F H (matInl i j K) (nook A))
    (g : Split G H (wing A) (matSnd i j K)) :
    push (slant A).val (pairTape F G) = H := by
  refine (show Split H (pairTape F G) (slant A)⁻¹.val (slant A).val from ?_).push_eq
  refine ⟨(slant A).mul_inv,?_,?_⟩
  · rw [slant_rows]
    exact maps_rows h.retract g.retract
  · rw [slant_cols]
    exact maps_cols h.maps g.maps

omit [DecidableEq j] in
lemma SplitMono.block (h : SplitMono p F H (matInl i j K)) :
    ∃ A, Split F H (matInl i j K) (nook A) ∧ MaxEntry p A := by
  obtain ⟨r,h,c⟩ := h
  rw [eq_nook h.left] at h
  exact ⟨_,h,(c.submatrix id Sum.inr).neg⟩

omit [DecidableEq i] in
lemma SplitEpi.block (h : SplitEpi p H G (matSnd i j K)) :
    ∃ A, Split G H (wing A) (matSnd i j K) ∧ MaxEntry p A := by
  obtain ⟨r,h,c⟩ := h
  rw [eq_wing h.left] at h
  exact ⟨_,h,c.submatrix Sum.inl id⟩

variable [Alcove p]

lemma SplitMono.snd (h : SplitMono p F H (matInl i j K)) :
    SplitEpi p H (push (matSnd i j K) H) (matSnd i j K) := by
  obtain ⟨_,h,c⟩ := h.block
  exact ⟨_,h.otherR,c.wing⟩

lemma SplitEpi.inl (h : SplitEpi p H G (matSnd i j K)) :
    SplitMono p (pull (matInl i j K) H) H (matInl i j K) := by
  obtain ⟨_,h,c⟩ := h.block
  exact ⟨_,h.otherL,c.nook⟩

omit [Alcove p] in
lemma SplitMono.ht {m : ℕ} (h : SplitMono p F H (matInl i j K)) (c : Fits m H) :
    FlagInterpolation.ht H = FlagInterpolation.ht F + FlagInterpolation.ht (push (matSnd i j K) H) := by
  have x : Fits m F := h.pull_eq ▸ c.preimage minj_matInl
  have y := c.image (msurj_matSnd (n:=i) (m:=j))
  obtain ⟨A,a,_⟩ := h.block
  exact (congrArg FlagInterpolation.ht (slant_pair a a.otherR)).symm.trans
    ((ht_push (slant A).isUnit (x.pair y).finite).trans (ht_pair x.finite y.finite))

end OAI.AlgebraicGeometry.ZilberPink.Availability
