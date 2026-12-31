module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Watch
public import OAI.NumberTheory.Langlands.FinLaw.Map

/-!
# Cyclic box of lattice points

From covering radius bounded by M, construct a well-conditioned
parallelepiped of side comparable to R (at will above `dim*M`)
with edges in the lattice. Cyclic addition permutes its finite set
of lattice points, with wrap error of small entropy: the expected
absolute value of each carry is exactly the absolute value of
the normalized coordinate of the increment.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Compression

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Bin (Λ : Period ι) (R : ℝ) where
  coord : Λ.rat →+ V ι
  back : (ι → ℤ) →+ Λ.rat
  exact' (n) : coord (back n) = fun i => ↑(n i)
  pos : 0 < R
  lower (x) : R * ‖coord x‖ ≤ ‖Λ.phys x‖
  upper (x : Λ.rat) : ‖Λ.phys x‖ ≤ 3 * R * ‖coord x‖

namespace Bin

variable {Λ : Period ι} {R : ℝ}

lemma exists_bin {M : ℝ} (net : Λ.Net M)
    (h : Fintype.card ι * M ≤ R) (pos : 0 < R) : Nonempty (Bin Λ R) := by
  let e (i : ι) : V ι := Pi.single i (2 * R)
  choose p hp near using fun i => net (e i)
  let L : V ι →ₗ[ℝ] V ι := ∑ i, (LinearMap.proj i).smulRight (Λ.phys (p i))
  have Lx (x : V ι) : L x = ∑ i, (x i) • Λ.phys (p i) := by simp [L]
  have Ln (x : V ι) : R * ‖x‖ ≤ ‖L x‖ ∧ ‖L x‖ ≤ 3 * R * ‖x‖ := by
    have he : ∑ i, (x i) • e i = (2 * R) • x := by
      ext
      simp [e, Pi.single_apply, mul_comm]
    have hd : ‖(2 * R) • x - L x‖ ≤ R * ‖x‖ := by
      rw [← he, Lx, ← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ i, ‖(x i) • e i - (x i) • Λ.phys (p i)‖ := norm_sum_le ..
        _ ≤ ∑ _ : ι, M * ‖x‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← smul_sub, norm_smul, ← dist_eq_norm, mul_comm M]
          exact mul_le_mul (norm_le_pi_norm x _) (near i) dist_nonneg (norm_nonneg _)
        _ ≤ R * ‖x‖ := by
          simpa [← mul_assoc] using (mul_le_mul_of_nonneg_right h (norm_nonneg x))
    have hd' := (abs_norm_sub_norm_le _ _).trans hd
    rw [norm_smul, Real.norm_of_nonneg (by positivity), abs_le] at hd'
    constructor <;> linarith
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hn
    simpa [hx] using (mul_pos pos (norm_pos_iff.mpr hn)).trans_le (Ln x).1
  let f := LinearEquiv.ofInjectiveEndo L inj
  let g := Λ.phys.comp Λ.rat.subtype
  let coord := f.symm.toLinearMap.toAddMonoidHom.comp g
  let back : (ι → ℤ) →+ Λ.rat := AddMonoidHom.mk'
    (fun n => ∑ i, n i • (⟨p i,hp i⟩ : Λ.rat))
    (by simp [add_smul, Finset.sum_add_distrib])
  have lc x : L (coord x) = g x := f.apply_symm_apply _
  refine ⟨coord,back,?_,pos,?_,?_⟩
  · intro n
    apply inj
    rw [lc, Lx]
    change g (∑ i, _ • _) = _
    simp only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
    rfl
  · intro x
    exact lc x ▸ (Ln (coord x)).1
  · intro x
    exact lc x ▸ (Ln (coord x)).2

variable (B : Bin Λ R)

def points : Set Λ.rat := {x | ∀ i, B.coord x i ∈ Set.Ico (0 : ℝ) 1}

instance : Nonempty B.points := ⟨⟨0, fun _ => by simp⟩⟩

lemma norm_le (x : B.points) : ‖Λ.phys x.1‖ ≤ 3 * R := by
  refine (B.upper x.val).trans (mul_le_of_le_one_right (by have := B.pos; positivity)
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_))
  rw [Real.norm_of_nonneg (x.property i).1]
  exact (x.property i).2.le

instance [IsML Λ.ml] : Finite B.points := by
  let P := (ML.proj Λ.ml).toAddSubgroup
  have : DiscreteTopology P := (inferInstance : DiscreteTopology (ML.proj Λ.ml))
  have h : (Metric.closedBall 0 (3 * R) ∩ P : Set (V ι)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  let g := Λ.phys.comp Λ.rat.subtype
  have hp : B.points.Finite := by
    apply (h.preimage ((Λ.phys_injective.comp Subtype.val_injective :
      Function.Injective g).injOn)).subset
    exact fun x hx => ⟨mem_closedBall_zero_iff.mpr (B.norm_le ⟨x,hx⟩),
      Λ.coords.symm x, (Λ.coords.symm x).property, rfl⟩
  exact hp

def carry (x : Λ.rat) (y : B.points) (i : ι) : ℤ := ⌊B.coord (x + y) i⌋

def add (x : Λ.rat) (y : B.points) : B.points :=
  ⟨x + y - B.back (B.carry x y), fun i => by
    rw [map_sub, B.exact']
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩

lemma coord_add (x : Λ.rat) (y : B.points) (i : ι) :
    B.coord (B.add x y) i = B.coord x i + B.coord y i - B.carry x y i := by
  simp [add, B.exact']

lemma neg_add (x : Λ.rat) (y : B.points) : B.add (-x) (B.add x y) = y := by
  have e : B.carry (-x) (B.add x y) = -B.carry x y := by
    funext i
    apply Int.floor_eq_iff.mpr
    rw [map_add, map_neg, Pi.add_apply, Pi.neg_apply, Pi.neg_apply, coord_add, Int.cast_neg]
    constructor
    · linarith [(y.property i).1]
    · linarith [(y.property i).2]
  apply Subtype.ext
  change -x + _ - B.back _ = _
  rw [e, map_neg]
  simp [add, ← add_sub_assoc]

def shift (x : Λ.rat) : Equiv.Perm B.points where
  toFun := B.add x
  invFun := B.add (-x)
  left_inv := B.neg_add x
  right_inv := fun y => by simpa using B.neg_add (-x) y

lemma carry_abs (x : Λ.rat) (y : B.points) (i : ι) :
    |(B.carry x y i : ℝ)| =
      if 0 ≤ B.coord x i then (B.carry x y i : ℝ) else -(B.carry x y i : ℝ) := by
  rw [carry, map_add, Pi.add_apply]
  split_ifs with h
  · apply abs_of_nonneg
    exact_mod_cast Int.floor_nonneg.mpr (add_nonneg h (y.property i).1)
  · apply abs_of_nonpos
    norm_cast
    rw [← Int.lt_add_one_iff, Int.floor_lt]
    push_cast
    linarith [(y.property i).2]

variable [IsML Λ.ml]

open FinLaw

lemma expect_carry (x : Λ.rat) (i : ι) :
    (unif B.points).expect (fun y => |(B.carry x y i : ℝ)|) = |B.coord x i| := by
  have h : (unif B.points).expect (fun y => B.coord (B.add x y) i) =
      (unif B.points).expect (fun y => B.coord y i) := by
    conv => rhs; rw [← map_unif_equiv (B.shift x), expect_map]
    rfl
  simp only [coord_add, expect_sub, expect_add, expect_const] at h
  have e : (unif B.points).expect (fun y => (B.carry x y i : ℝ)) = B.coord x i := by linarith
  simp only [carry_abs]
  split_ifs with h
  · rw [e, abs_of_nonneg h]
  · rw [expect_neg, e, abs_of_neg (not_le.mp h)]

abbrev label := Lab.ofFinite B.points

def watch : Watch Λ B.label := ⟨Subtype.val⟩

lemma bound : B.watch.Bound (3 * R) := B.norm_le

end Bin
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
