module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Capacity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg

/-!
# Basic capacities on objects
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable (R : Arith) {X Y Z : R.C} {u v : ℝ}

theorem capacity_le {w b : ℝ} (h : ∀ S : Sb X, R.chi w S.obj ≤ b) :
    R.capacity w X ≤ b := ciSup_le h

variable [Coherent R]

omit [Coherent R] in
private theorem rk_sb (S : Sb X) : R.rk S.obj ≤ R.rk X := by
  rw [R.rk_exact S.short]; exact le_add_of_nonneg_right (R.rk_nonneg _)

theorem bddAbove_chi (w : ℝ) (X : R.C) :
    BddAbove (Set.range fun S : Sb X => R.chi w S.obj) := by
  obtain ⟨A,p,h,hp⟩ := R.cover' X
  have : IsBundle A := ⟨h⟩
  obtain ⟨c,hc⟩ := Coherent.bounded (Bundle.of A)
  refine ⟨(c - R.deg p.ker.obj) + max 0 w * R.rk X, ?_⟩
  rintro _ ⟨S, rfl⟩
  refine add_le_add ?_ (mul_le_mul (le_max_right _ _) (rk_sb R S) (R.rk_nonneg _) (le_max_left _ _))
  rw [le_sub_iff_add_le', ← R.deg_pull_of_epic hp]
  exact EReal.coe_le_coe_iff.mp (((Bundle.of A).deg_le_d_fiber _).trans (hc _))

theorem sb_le_capacity (w : ℝ) (S : Sb X) : R.chi w S.obj ≤ R.capacity w X :=
  le_ciSup (R.bddAbove_chi w X) S

theorem monic_le_capacity (w : ℝ) {f : Mor X Y} (hf : f.Monic) : R.chi w X ≤ R.capacity w Y := by
  let e := f.range.incl_monic.iso hf f.range.range_incl
  rw [chi, ← R.deg_iso e, ← R.rk_iso e]
  exact R.sb_le_capacity w f.range

theorem chi_le_capacity (w : ℝ) (X : R.C) : R.chi w X ≤ R.capacity w X :=
  R.monic_le_capacity w (Mor.IsIso.aid X).monic

theorem capacity_nonneg (w : ℝ) (X : R.C) : 0 ≤ R.capacity w X := by
  have hm : (0 : Mor 0 X).Monic := fun _ _ _ => Subsingleton.elim _ _
  simpa [chi] using R.monic_le_capacity w hm

theorem capacity_monic (w : ℝ) {f : Mor X Y} (hf : f.Monic) :
    R.capacity w X ≤ R.capacity w Y :=
  R.capacity_le fun S => R.monic_le_capacity w (S.incl_monic.seq hf)

theorem capacity_mono (w : ℝ) {S T : Sb X} (h : S ≤ T) :
    R.capacity w S.obj ≤ R.capacity w T.obj :=
  R.capacity_monic w (Sb.ofLE_monic h)

theorem capacity_iso (w : ℝ) (e : IsoA X Y) : R.capacity w X = R.capacity w Y :=
  le_antisymm (R.capacity_monic w e.hom_monic) (R.capacity_monic w e.inv_monic)

theorem capacity_torsion (w : ℝ) (X : R.C) [IsTorsion X] : R.capacity w X = R.deg X := by
  refine le_antisymm (R.capacity_le fun S => ?_) ?_
  · simpa [chi] using R.deg_strictMono.monotone (show S ≤ ⊤ from le_top)
  · simpa [chi] using R.chi_le_capacity w X

@[simp] theorem capacity_zero (w : ℝ) : R.capacity w 0 = 0 := by simp [capacity_torsion]

theorem capacity_exact (w : ℝ) {f : Mor X Y} {g : Mor Y Z} (hf : f.Monic) (he : ExactA f g) :
    R.capacity w Y ≤ R.capacity w X + R.capacity w Z := by
  refine R.capacity_le fun S => ?_
  let m := S.incl ≫ₐ g
  have hz : (m.ker.incl ≫ₐ S.incl) ≫ₐ g = 0 := by
    rw [Mor.seq_assoc]; exact m.exact_ker.seq_eq_zero
  have hi : (he.lift hf _ hz).Monic :=
    Mor.Monic.of_seq (g := f) (by rw [he.lift_seq]; exact m.ker.incl_monic.seq S.incl_monic)
  rw [chi, R.deg_exact m.short_factor, R.rk_exact m.short_factor, mul_add, add_add_add_comm]
  exact add_le_add (R.monic_le_capacity w hi) (R.sb_le_capacity w m.range)

theorem capacity_short (w : ℝ) {f : Mor X Y} {g : Mor Y Z} (he : ShortExactA f g) :
    R.capacity w Y ≤ R.capacity w X + R.capacity w Z :=
  R.capacity_exact w he.monic he.exact

theorem chi_add_capacity (w : ℝ) {f : Mor X Y} {g : Mor Y Z} (he : ShortExactA f g) :
    R.chi w X + R.capacity w Z ≤ R.capacity w Y := by
  rw [← le_sub_iff_add_le']
  refine R.capacity_le fun S => le_sub_iff_add_le'.mpr ?_
  have := R.sb_le_capacity w (g.pull S)
  let l : Length R.C ℝ := ⟨R.rk, by simp, R.rk_exact, R.rk_nonneg⟩
  have h := l.sb_pull g S
  rw [he.epic.range, inf_top_eq, ← he.exact.range, ← Length.rk, l.rk_monic he.monic, add_comm] at h
  change R.rk (g.pull S).obj = R.rk X + R.rk S.obj at h
  rw [chi, R.deg_pull_of_epic he.epic, ← he.exact.range, R.deg_range_of_monic he.monic, h,
    mul_add, add_add_add_comm] at this
  exact this

theorem capacity_torsion_short (w : ℝ) {f : Mor X Y} {g : Mor Y Z} [IsTorsion X]
    (he : ShortExactA f g) :
    R.capacity w Y = R.deg X + R.capacity w Z := by
  have h := R.capacity_short w he
  rw [R.capacity_torsion w X] at h
  exact le_antisymm h (by simpa [chi] using R.chi_add_capacity w he)

@[simp] theorem capacity_bip (w : ℝ) (X Y : R.C) :
    R.capacity w (bip X Y) = R.capacity w X + R.capacity w Y := by
  refine le_antisymm (R.capacity_short w (bip.short_inl X Y)) ?_
  rw [← le_sub_iff_add_le]
  refine R.capacity_le fun S => ?_
  rw [le_sub_comm]
  refine R.capacity_le fun T => ?_
  have := R.monic_le_capacity w (bip.monic_map S.incl_monic T.incl_monic)
  rw [chi, R.deg_bip, R.rk_bip, mul_add, add_add_add_comm] at this
  exact le_sub_iff_add_le'.mpr this

theorem capacity_monotone (X : R.C) : Monotone fun w => R.capacity w X :=
  fun _ v h => R.capacity_le fun S =>
    le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (R.rk_nonneg _)))
      (R.sb_le_capacity v S)

theorem capacity_sub_le (X : R.C) (h : u ≤ v) :
    R.capacity v X - R.capacity u X ≤ (v-u) * R.rk X := by
  rw [sub_le_iff_le_add']
  refine R.capacity_le fun S => ?_
  apply le_trans _ (add_le_add (R.sb_le_capacity u S)
    (mul_le_mul_of_nonneg_left (rk_sb R S) (sub_nonneg.mpr h)))
  rw [chi, chi, sub_mul, add_assoc, add_sub_cancel]

theorem abs_capacity_sub_le (X : R.C) (u v : ℝ) :
    |R.capacity u X - R.capacity v X| ≤ |u-v| * R.rk X := by
  wlog h : v ≤ u generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u]; exact this v u (le_of_not_ge h)
  have hm : R.capacity v X ≤ R.capacity u X := R.capacity_monotone X h
  rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr h)]
  exact R.capacity_sub_le X h

theorem continuous_capacity (X : R.C) : Continuous fun w => R.capacity w X := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨R.rk X, R.rk_nonneg _⟩) fun u v => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, mul_comm]
  exact R.abs_capacity_sub_le X u v

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
