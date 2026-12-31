module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BandBasic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Order.Group.Lattice

/-!
# Cutting a column at a gap in its spectrum

TP Y7. An abstract pole-cost test, applied later in the truncated budget.
Through all frequencies use fixed-fee boxes (after shifting by the baseline).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Matrix

variable {R U d : Type} [CommRing R] [AddCommGroup U] [Lattice U]
  [IsOrderedAddMonoid U] [Fintype d]
variable (B : Budget R U)

/-- A unimodular column of an exact cost `f`. Pairing costs with disjoint
errors ensure a proportional column cannot undercut the fee. -/
structure Tall (s : d → R) (f : U) : Prop where
  paid (i) : s i ∈ B.box f
  pair : ∃ u v : U, u ⊓ v = 0 ∧
    (∃ r, s ⬝ᵥ r = 1 ∧ ∀ i, r i ∈ B.box (u - f)) ∧
    (∃ r, s ⬝ᵥ r = 1 ∧ ∀ i, r i ∈ B.box (v - f))

/-- A column lying in the cap image, with spectral gap just above one half. -/
structure Clear (p : Matrix d d R) (c : d → R) (a : U) (δ : ℝ) : Prop where
  paid (i) : c i ∈ B.box a
  fixed : p *ᵥ c = c
  gap (i) : B.cut (1 / 2 + δ) (c i) = B.cut (1 / 2) (c i)

/-- On cell e, the image of the cap is in the given line. -/
def Sees (p : Matrix d d R) (e : R) (s : d → R) : Prop :=
  ∀ i j k, s i * e * p j k = s j * e * p i k

def low (c : d → R) (i : d) := B.cut (1 / 2) (c i)

variable {B} {a f g : U} {s x : d → R}

theorem Tall.lower (hs : Tall B s f) (hx : ∀ i, x i ∈ B.box a)
    (cross : ∀ i j, s i * x j = s j * x i) :
    ∃ r ∈ B.box (a - f), x = r • s := by
  obtain ⟨u,v,disj,⟨r,hr,rp⟩,⟨q,hq,qp⟩⟩ := hs.pair
  have eq : x = (x ⬝ᵥ r) • s := by
    funext i
    change x i = (x ⬝ᵥ r) * s i
    calc
      _ = x i * (s ⬝ᵥ r) := by rw [hr, mul_one]
      _ = s i * (x ⬝ᵥ r) := by
        rw [dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by
          rw [← mul_assoc, ← mul_assoc, mul_comm (x i), cross j i]
      _ = _ := mul_comm ..
  have uq : x ⬝ᵥ r = x ⬝ᵥ q := by
    conv_rhs => rw [eq, smul_dotProduct, hq, smul_eq_mul, mul_one]
  refine ⟨_, ?_, eq⟩
  rw [← add_zero a, add_sub_assoc, ← disj, inf_sub, add_inf, B.box_inf]
  refine ⟨sum_mem (fun i _ => B.mul_mem (hx i) (rp i)), ?_⟩
  rw [uq]
  exact sum_mem (fun i _ => B.mul_mem (hx i) (qp i))

variable {c : d → R} {p : Matrix d d R} {δ : ℝ}

omit [IsOrderedAddMonoid U] in
/-- The residual of the low cut pays the fee on the *high* part of p. -/
theorem Clear.residual (h : Clear B p c a δ)
    (high : ∀ i j, p i j - B.cut δ (p i j) ∈ B.box g)
    (i : d) :
    low B c i - (p *ᵥ low B c) i ∈ B.box (g + a) := by
  let t := 1 / 2 + δ
  let y := low B c
  have eq (j) : y j = B.cut t (c j) := (h.gap j).symm
  have key : B.cut t ((p *ᵥ y) i) = y i := by
    rw [eq]
    convert congrArg (B.cut t) (congrFun h.fixed i) using 1
    simp only [mulVec, dotProduct, map_sum, eq, B.cut_mul_cut]
  change y i - (p *ᵥ y) i ∈ _
  rw [← key, mulVec, dotProduct, map_sum, ← Finset.sum_sub_distrib]
  apply sum_mem
  intro j _
  have hit (z : R) (hz : z - B.cut δ z ∈ B.box g) :
      B.cut t (z * y j) - z * y j ∈ B.box (g + a) := by
    have lower : B.cut t (B.cut δ z * y j) = B.cut δ z * y j := by
      unfold t
      rw [add_comm]
      exact (B.below_cut _ _).mul (B.below_cut _ _)
    have prod := B.mul_mem hz (show y j ∈ B.box a from B.cut_mem _ (h.paid _))
    have := sub_mem (B.cut_mem t prod) prod
    rwa [sub_mul, map_sub, lower, sub_sub_sub_cancel_right] at this
  exact hit _ (high i j)

/-- Height separation plus a gap after half-frequency force the low column
to vanish on the cell. -/
theorem Clear.zero (h : Clear B p c a δ)
    (high : ∀ i j, p i j - B.cut δ (p i j) ∈ B.box g)
    (hs : Tall B s f)
    {e : R} (he : e ∈ B.box 0) (sees : Sees p e s)
    (neg : B.box (a - f) = ⊥)
    (conflict : B.box (f + (g ⊓ 0 + a)) = ⊥) (i : d) :
    e * low B c i = 0 := by
  let y := low B c
  let x := fun j => e * y j
  have pay {z : R} {b : U} (hz : z ∈ B.box b) : e * z ∈ B.box b := by
    simpa only [zero_add] using B.mul_mem he hz
  have hx (j) : x j ∈ B.box a := pay (B.cut_mem _ (h.paid _))
  have cross (j k) : s j * x k = s k * x j := by
    apply sub_eq_zero.mp
    change s j * x k - s k * x j ∈ (⊥ : AddSubgroup R)
    rw [← conflict, inf_add, zero_add, add_inf, B.box_inf]
    refine ⟨?_, (B.box (f + a)).sub_mem (B.mul_mem (hs.paid _) (hx _)) (B.mul_mem (hs.paid _) (hx _))⟩
    have eq : s j * (e * (p *ᵥ y) k) = s k * (e * (p *ᵥ y) j) := by
      simp only [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
      exact Finset.sum_congr rfl fun z _ => by rw [sees j k z]
    unfold y at eq
    have dz (j k) := B.mul_mem (hs.paid j) (pay (h.residual high k))
    have := sub_mem (dz j k) (dz k j)
    simp only [mul_sub, eq, sub_sub_sub_cancel_right] at this
    exact this
  obtain ⟨r, hr, eq⟩ := hs.lower hx cross
  rw [neg] at hr
  change x i = 0
  rw [eq, show r = 0 from hr, zero_smul, Pi.zero_apply]

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
