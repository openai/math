module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt.Roll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Sound.Sound

/-!
# Contact comparison for the adapted rows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt

open Matrix Real Filter _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count Pencil Grid
open scoped Classical

variable {P : Pencil} {v : AbsPlace} {x y : P.Point} {d : ℕ} {J K : Square P d}

/-- Row i against inverse column j; integral, with the full contact
saving when i is sufficiently early. -/
lemma compare (h : P.Sound v)
    (hx : Flag x J) (hy : Flag y K)
    (wx : Whole v J) (wy : Whole v K) (hd : v.abs K.det = 1)
    (i j : P.HMon d) (hi : rung x i + P.interpCost ≤ d * P.deg) :
    v.abs ((J * K⁻¹) i j) ≤ exp (-P.contact v x y * ((rung y j : ℝ) - rung x i)) := by
  let c : Row P d := K⁻¹ᵀ j
  have wi := wy.inv h.metric.nonarch hd
  have hv : van y (rung y j) c := (hy.ker _ _).mpr (fun z hz ↦ by
    change (K*K⁻¹) z j = 0
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy.ne),one_apply,
      _root_.ite_eq_right (ne_of_apply_ne _ hz.ne)])

  have hw : P.WholeAt v (assemble P d c) := by
    intro m
    rw [uni_assemble]
    by_cases hm : P.weight m = d
    · rw [P.inflate_hMon d c ⟨m,hm⟩]
      exact wi _ _
    · rw [P.inflate_of_ne d c hm,map_zero]; norm_num
  let f : P.USec →ₗ[Qbar] Qbar := LinearMap.proj i ∘ₗ J.mulVecLin ∘ₗ row P d
  rw [show (J*K⁻¹) i j = f (assemble P d c) by
    change _ = (J *ᵥ Grid.row _ _ (assemble P d c)) i
    rw [row_assemble]; rfl]
  refine h.comparison x y _ _ (pure_assemble _) hw hv hi f ?_ ?_
  · intro m
    change v.abs (J i ⬝ᵥ Grid.row _ _ (P.uMon m.1)) ≤ _
    convert wx i m using 2
    simp [dotProduct, Grid.row, Finsupp.single_apply, ← Subtype.ext_iff]
    rw [Finset.sum_eq_single m]
    · exact _root_.ite_eq_left rfl
    · exact fun j _ ne ↦ _root_.ite_eq_right (Ne.symm ne)
    · simp
  · intro t ht hvan
    exact (hx.ker _ (Grid.row P d t)).mp (by rwa [van,assemble_row ht]) i (Nat.lt_succ_self _)

/-- In particular, exact coefficient of the gap of *indices*,
whenever this gap exceeds a bounded margin. -/
lemma compare_gap (full : P.IsFull) (h : P.Sound v)
    (hx : Flag x J) (hy : Flag y K)
    (wx : Whole v J) (wy : Whole v K) (hd : v.abs K.det = 1)
    (i j : P.HMon d) (gap : index i + (P.jetCost + P.interpCost) < index j) :
    v.abs ((J * K⁻¹) i j) ≤ exp (-P.contact v x y * ((index j : ℝ) - index i)) := by
  have b := (index_le_rung y j).trans (hit_rung y j).le
  have e := rung_eq full x i (by unfold throughRows; omega)
  refine (compare h hx hy wx wy hd i j (by omega)).trans ?_
  rw [exp_le_exp,e]
  exact mul_le_mul_of_nonpos_left
    (sub_le_sub (Nat.cast_le.mpr (index_le_rung ..)) le_rfl)
    (neg_nonpos.mpr (P.contact_nonneg ..))

namespace Drum
variable {a : ℚ} {σ : Scale} {C : ℝ} {F : Level} {S : Finset Nat.Primes}
    (d : Drum P a C F σ S)

lemma contact {E : Level} (v : FPlace E) (hp : v.p ∈ S) (j : ℕ) (x y : Label P F)
    (h : ∀ w : AbsPlace, w.res E = .finite v →
      P.Sound w ∧ P.contact w x.val y.val = j * logPeriod v.p) :
    d.reel.Contact σ v j x y := by
  intro ε hε
  filter_upwards [σ.le_rad hε (exp ((j:ℝ) * logPeriod v.p * (P.jetCost + P.interpCost)))]
    with n rad w hw i l
  obtain ⟨hs,eq⟩ := h w hw
  have unit := d.unit y n hp w (by rw [← w.below E,hw,Place.below_finite,v.below_rat])
  have wx := (d.data x n).whole w hs.metric.nonarch
  have wy := (d.data y n).whole w hs.metric.nonarch
  change w.abs ((d.J x n * (d.J y n)⁻¹) i l) ≤
    σ.rad n ε * exp (-(j:ℝ) * logPeriod v.p * ((index l : ℝ) - index i))
  rw [neg_mul,← eq]
  rw [← eq] at rad
  rcases lt_or_ge (index i + (P.jetCost + P.interpCost)) (index l) with gap | le
  · exact (compare_gap d.full hs (d.data x n).toFlag (d.data y n).toFlag wx wy unit i l gap).trans
      (le_mul_of_one_le_left (exp_nonneg _) (by simpa using σ.rad_mono n hε.le))

  refine (wx.mul (wy.inv hs.metric.nonarch unit) hs.metric.nonarch i l).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right rad (exp_nonneg _))
  rw [← exp_add, one_le_exp_iff, neg_mul, ← sub_eq_add_neg, sub_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ (P.contact_nonneg ..)
  rw [sub_le_iff_le_add']
  exact_mod_cast le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt.Drum
