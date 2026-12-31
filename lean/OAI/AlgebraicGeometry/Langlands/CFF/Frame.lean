module

public import OAI.AlgebraicGeometry.Langlands.BerkMap
public import OAI.AlgebraicGeometry.Langlands.CFF.Branch
public import OAI.AlgebraicGeometry.Langlands.CFF.Affine
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Affine frames and legs on constant curves -/

@[expose] public section

noncomputable section
open Topology Filter Set
open scoped OAI.AlgebraicGeometry.Langlands.Berk

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {K : Type*} [NontriviallyNormedField K] [Algebra k K]
  {S : Finset (Place k F)}
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A]

variable (K S A) in
/-- A constant curve test on an affinoid, with pole set `S`. -/
structure Frame where
  eval : affine (S : Set (Place k F)) →+* A
  commutes (a : k) : eval (algebraMap k _ a) = algebraMap K A (algebraMap k K a)
  branch : (A →ₐ[K] K) → Branch K k F
  valid (z) : (branch z).Valid S
  eval_branch (z : A →ₐ[K] K) (f : affine (S : Set (Place k F))) :
    z (eval f) = (branch z).eval f

open Classical

namespace Place

variable (w : Place k F)

/-- A function having its only pole at `w`. -/
def pole : F := (single_pole w).choose

theorem ord_pole_lt (v) : v.ord w.pole < 0 ↔ v = w :=
  (single_pole w).choose_spec v

theorem pole_mem {S : Set (Place k F)} (hw : w ∈ S) : w.pole ∈ affine S := by
  refine mem_affine.mpr fun v hv => ?_
  rw [v.mem]
  exact not_lt.mp fun h => hv ((w.ord_pole_lt v).mp h ▸ hw)

def poleDegree : ℤ := - w.ord w.pole

theorem poleDegree_pos : 0 < w.poleDegree :=
  neg_pos.mpr ((w.ord_pole_lt w).mpr rfl)

end Place

def Branch.length (b : Branch K k F) : ℝ := -Real.log b.paramNorm

def Branch.InStar (b : Branch K k F) (S : Finset (Place k F)) (R : Place k F → ℝ) : Prop :=
  b.Valid S ∧ (b.w ∈ S → b.length ≤ R b.w)

namespace Frame

variable (Γ : Frame K S A) (w : Place k F)

def pole : A := if h : w ∈ S then Γ.eval ⟨w.pole, w.pole_mem h⟩ else 0

/-- Length on the leg at `w` (zero if not in `S`). -/
def leg (x : Berk A) : ℝ :=
  Real.log (max 1 (x (Γ.pole w))) / w.poleDegree

def slope (s : Place k F → ℝ) (x : Berk A) : ℝ :=
  ∑ w ∈ S, s w * Γ.leg w x

def star (R : Place k F → ℝ) : Set (Berk A) :=
  {x | ∀ w ∈ S, Γ.leg w x ≤ R w}

def inside (R : Place k F → ℝ) : Set (Berk A) :=
  {x | ∀ w ∈ S, Γ.leg w x < R w}

def edge (R : Place k F → ℝ) : Set (Berk A) :=
  Γ.star R \ Γ.inside R

end Frame

/-- The lengths on `S` are positive, and strict (in the log value group). -/
def Strict (K) [NormedField K] (S : Finset (Place k F)) (R : Place k F → ℝ) : Prop :=
  ∀ w ∈ S, 0 < R w ∧ ∃ a : K, ‖a‖ = Real.exp (-R w)

namespace Frame

variable (Γ : Frame K S A) {w : Place k F} (R : Place k F → ℝ)

theorem continuous_leg (w) : Continuous (Γ.leg w) :=
  ((continuous_const.max (Berk.continuous_eval _)).log
    (fun _ => (zero_lt_one.trans_le (le_max_left ..)).ne')).div_const _

theorem continuous_slope (s) : Continuous (Γ.slope s) :=
  continuous_finsetSum _ fun w _ => continuous_const.mul (Γ.continuous_leg w)

theorem leg_nonneg (w) (x) : 0 ≤ Γ.leg w x :=
  div_nonneg (Real.log_nonneg (le_max_left ..)) (by exact_mod_cast w.poleDegree_pos.le)

theorem isCompact_star : IsCompact (Γ.star R) := by
  unfold star
  simp only [ofPred_forall]
  exact (isClosed_iInter fun w => isClosed_iInter fun _ =>
    isClosed_le (Γ.continuous_leg w) continuous_const).isCompact

theorem isOpen_inside : IsOpen (Γ.inside R) := by
  unfold inside
  simp only [ofPred_forall]
  exact isOpen_biInter_finset fun w _ => isOpen_lt (Γ.continuous_leg w) continuous_const

theorem inside_subset : Γ.inside R ⊆ Γ.star R := fun _ hx w hw => (hx w hw).le

theorem frontier_star : frontier (Γ.star R) ⊆ Γ.edge R :=
  sdiff_subset_sdiff (Γ.isCompact_star R).isClosed.closure_subset
    (interior_maximal (Γ.inside_subset R) (Γ.isOpen_inside R))


variable [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]

theorem leg_pt (hw : w ∈ S) (z) :
    Γ.leg w (Berk.pt z) = if w = (Γ.branch z).w then (Γ.branch z).length else 0 := by
  have e : z (Γ.pole w) = (Γ.branch z).eval w.pole := by rw [pole, dite_eq_left hw, Γ.eval_branch]
  rw [leg, Berk.pt_apply, e]
  set b := Γ.branch z
  split
  · next h =>
      subst w
      have hn := b.w.poleDegree_pos
      have hne : b.w.pole ≠ 0 := by
        intro he
        simp [Place.poleDegree, he] at hn
      have hp : 0 < b.paramNorm := Γ.valid z hw
      have hmax : 1 ≤ b.paramNorm ^ b.w.ord b.w.pole :=
        one_le_zpow_of_nonpos₀ hp b.paramNorm_lt_one.le (neg_pos.mp hn).le
      have hn' : (b.w.poleDegree : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [b.norm_eval hne, max_eq_right hmax, Real.log_zpow, Branch.length, div_eq_iff hn',
        Place.poleDegree, Int.cast_neg]
      ring
  · next h =>
      have hm : w.pole ∈ b.w.ring :=
        b.w.mem.mpr (not_lt.mp (fun hh => h ((w.ord_pole_lt _).mp hh).symm))
      rw [b.eval_of_mem hm, max_eq_left (b.le_one _), Real.log_one, zero_div]

theorem slope_pt (s z) :
    Γ.slope s (Berk.pt z) = if (Γ.branch z).w ∈ S then
      s (Γ.branch z).w * (Γ.branch z).length else 0 := by
  unfold slope
  simp +contextual [Γ.leg_pt]

variable {R}

theorem pt_mem_star (hr : Strict K S R) (z) :
    Berk.pt z ∈ Γ.star R ↔ (Γ.branch z).InStar S R := by
  constructor
  · exact fun h => ⟨Γ.valid z, fun hw => by simpa [Γ.leg_pt hw] using h _ hw⟩
  · intro h w hw
    rw [Γ.leg_pt hw]
    split
    · subst w; exact h.2 hw
    · exact (hr _ hw).1.le

theorem pt_mem_inside (hr : Strict K S R) (z) :
    Berk.pt z ∈ Γ.inside R ↔ ((Γ.branch z).w ∈ S →
      (Γ.branch z).length < R (Γ.branch z).w) := by
  constructor
  · exact fun h hw => by simpa [Γ.leg_pt hw] using h _ hw
  · intro h w hw
    rw [Γ.leg_pt hw]
    split
    · subst w; exact h hw
    · exact (hr _ hw).1

theorem pt_mem_edge (hr : Strict K S R) (z) :
    Berk.pt z ∈ Γ.edge R ↔
      (Γ.branch z).w ∈ S ∧ (Γ.branch z).length = R (Γ.branch z).w := by
  rw [edge, Set.mem_sdiff, Γ.pt_mem_star hr, Γ.pt_mem_inside hr, Branch.InStar]
  have := Γ.valid z
  grind

variable {B : Type*} [NormedCommRing B] [NormedAlgebra K B] (f : A →ₐ[K] B)

def pull : Frame K S B where
  eval := f.toRingHom.comp Γ.eval
  commutes a := by
    rw [RingHom.comp_apply, Γ.commutes]
    exact f.commutes _
  branch z := Γ.branch (z.comp f)
  valid _ := Γ.valid _
  eval_branch z a := Γ.eval_branch (z.comp f) a

variable [IsUltrametricDist B] [CompleteSpace B] [Affinoid K B]

theorem leg_pull (w x) : (Γ.pull f).leg w x = Γ.leg w (Berk.map f x) := by
  unfold leg pole
  split
  · rfl
  · simp

theorem star_pull : (Γ.pull f).star R = Berk.map f ⁻¹' Γ.star R := by
  ext; simp [star, Γ.leg_pull]

theorem inside_pull : (Γ.pull f).inside R = Berk.map f ⁻¹' Γ.inside R := by
  ext; simp [inside, Γ.leg_pull]

end Frame

end OAI.AlgebraicGeometry.Langlands.CFF
