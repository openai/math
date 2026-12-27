module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Bounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Braid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Orbit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Action

/-!
# Guard and separation in a coset window
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
open P2 SharedCat Guard Real Topology Filter MeasureTheory TopologicalSpace
open scoped SharedCat.Cut
variable {F : Level} {w : FPlace F}

def stake (w : FPlace F) (b : Cut ℝ) : Cut Pole :=
  ⟨b.val • (Cell.place F (.finite w)).pole, smul_nonneg b.2 (Cell.pole_nonneg _)⟩

variable {a b : Cut ℝ}

lemma stake_level : (stake w b).val.AtLevel F :=
  ((Cell.place F (.finite w)).atLevel).smul _

lemma stake_pin : (stake w b).val.IsPin := (Cell.isPin_place _ _).smul _

open Classical in
lemma stake_down (v : Place F) :
    (stake w b).val.down F v = if v = .finite w then b.val else 0 := by
  simp [stake, Pole.down_place]

lemma stake_mass : mass (stake w b).val = b.val * F.mass (.finite w) := by
  simp [stake]

/-- Length of window at w in one Frobenius coset. -/
def span (w : FPlace F) : ℝ := w.inertiaDeg ℚ * period w

lemma span_pos (w : FPlace F) : 0 < span w :=
  mul_pos (by exact_mod_cast w.inertiaDeg_pos ℚ) (period_pos w)

variable {t : ℝ} {d d' : ℤ} {x y : F.Time}

/-- At a label with color in degree d, time *before* translation. -/
def phase (w : FPlace F) (d : ℤ) (s : ℝ) := s - d * period w

structure Active (w : FPlace F) (t : ℝ) (d : ℤ) (x : F.Time) : Prop where
  color : x.g ∈ w.frobCoset ℚ d
  time : phase w d x.t ∈ Set.Ioo t (t + span w)

lemma Active.place (hx : Active w t d x) : x.g • w = w :=
  FPlace.mem_decompOver.mp (w.frobCoset_subset ℚ hx.color)

lemma Active.sync (hx : Active w t d x) (hy : Active w t d' y) (s : SameOrbit w x y) :
    phase w d x.t = phase w d' y.t := by
  obtain ⟨n, heq, hc⟩ := (sameOrbit_iff w).mp s
  let k := d + n + -d'
  have hd : (w.inertiaDeg ℚ : ℤ) ∣ k := by
    apply (w.one_mem_frobCoset ℚ _).mp
    simpa using w.mul_mem_frobCoset ℚ
      (w.mul_mem_frobCoset ℚ hx.color hc) (w.inv_mem_frobCoset ℚ hy.color)
  have hdiff : phase w d' y.t - phase w d x.t = k * period w := by
    simp only [phase, k]; push_cast; linarith
  have hsmall : |(k : ℝ)| < w.inertiaDeg ℚ := by
    rw [← mul_lt_mul_iff_left₀ (period_pos w),
      ← abs_of_pos (period_pos w), ← abs_mul]
    rw [abs_of_pos (period_pos w), ← hdiff]
    change |_ - _| < span w
    rw [abs_lt]
    constructor <;> linarith [hx.time.1, hx.time.2, hy.time.1, hy.time.2]
  rw [Int.eq_zero_of_abs_lt_dvd hd (by exact_mod_cast hsmall)] at hdiff
  symm
  simpa [sub_eq_zero] using hdiff

variable {R S : Cut Seam}

lemma dry
    (hr : R.val.AtLevel F) (hs : S.val.AtLevel F)
    (cr : R.val.Compact) (cs : S.val.Compact)
    (hd : ∀ x y, 0 < R.val.down F x → 0 < S.val.down F y → ¬ SameOrbit w x y) :
    Dry (stake w b) R S := by
  classical
  have ha : apart R.val S.val := by
    rw [Seam.apart_def]
    intro z
    by_contra! hz
    exact hd (F.resTime z) (F.resTime z)
      (by rw [hr.down_resTime]; exact (R.2 z).lt_of_ne hz.1.symm)
      (by rw [hs.down_resTime]; exact (S.2 z).lt_of_ne hz.2.symm) (SameOrbit.refl ..)
  have hg := (finiteCosts_apart (F := F) R.2 S.2 ha cr cs).guards
    (by simpa using hr) (by simpa using hs)
  refine ⟨ha, ⟨_, hg.nonneg⟩, ?_, hg⟩
  rw [Pole.apart_def]
  rintro (v | z)
  · rw [← stake_level.down_res, stake_down]
    split
    · rename_i h
      left
      rw [← (leastGuard_level F ..).down_res, h]
      exact leastGuard_zero (cost_fin_zero hd)
    · right; rfl
  · exact .inr (stake_pin z)

variable {c : ℝ} {f : F.G → ℝ}

lemma orbit_le (hc : 0 ≤ c) (hf : Weight w d f)
    (h : ∀ y, 0 < R.val.down F y → Active w t d y ∧ R.val.down F y ≤ c * f y.g) :
    ∑' y : orbit w x, R.val.down F y ≤ c := by
  classical
  apply Real.tsum_le_of_sum_le
  · exact fun _ => R.2 _
  intro u
  let v := u.filter (fun y : orbit w x => 0 < R.val.down F y)
  let g (y : orbit w x) := y.val.g
  calc
    _ ≤ ∑ y ∈ v, R.val.down F y := by
      unfold v; rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro y _
      split
      · exact le_rfl
      · exact le_of_not_gt ‹_›
    _ ≤ ∑ y ∈ v, c * f (g y) :=
      Finset.sum_le_sum fun y hy => (h y (Finset.mem_filter.mp hy).2).2
    _ = ∑ σ ∈ v.image g, c * f σ := by
      rw [Finset.sum_image]
      intro y hy z hz e
      refine Subtype.ext (TimeType.ext ?_ e)
      simpa [phase] using
        (h y (Finset.mem_filter.mp hy).2).1.sync (h z (Finset.mem_filter.mp hz).2).1
          (SameOrbit.trans (SameOrbit.symm y.2) z.2)
    _ ≤ ∑ σ, c * f σ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun σ _ _ => mul_nonneg hc (hf.nonneg σ))
    _ = c := by rw [← Finset.mul_sum, hf.total, mul_one]

def Late (w : FPlace F) (a b c : ℝ) (t : ℝ) (d : ℤ) : Prop :=
  ∀ x : ℝ, t < phase w d x →
    (exp x)⁻¹ * b + period w / index w * c ≤ a

lemma guards (hc : 0 ≤ c) (hf : Weight w d f) (late : Late w a b c t d)
    (hr : R.val.AtLevel F) (cr : R.val.Compact)
    (h : ∀ y, 0 < R.val.down F y → Active w t d y ∧ R.val.down F y ≤ c * f y.g) :
    Guards (.ofSeam (rev R.val : Seam)) (.ofX (stake w b).val) (stake w a).val := by
  classical
  refine ⟨F, (stake w a).2, stake_pin, ?_, ?_, stake_level, ?_⟩
  · exact (Rx.atLevel_ofSeam ..).mpr hr.transpose
  · exact (Rx.atLevel_ofX ..).mpr stake_level
  rintro (v | v)
  · refine cost_fin_transpose_pin R.2 cr hr ?_
    intro u hu x hx ex
    obtain rfl : u = w := by
      by_contra hn
      simp [stake_down, hn] at hu
    obtain rfl : u = v := (h x ex).1.place.symm.trans hx
    simp only [stake_down, _root_.ite_true]
    apply le_trans _ (late x.t (h x ex).1.time.1)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (orbit_le hc hf h)
      (div_nonneg (period_pos u).le (Nat.cast_nonneg _)))
  · suffices cost F (.infinite v) _ _ = 0 from this.le.trans bot_le
    apply cost_zero_pin
    intro x _
    simp [stake_down]

def quota (w : FPlace F) (a : ℝ) : ℝ := index w * a / period w

lemma quota_pos {a : ℝ} (ha : 0 < a) : 0 < quota w a :=
  div_pos (mul_pos (Nat.cast_pos.mpr (index_pos _)) ha) (period_pos w)

lemma late_eventually {a : ℝ} (hc : c < quota w a) (b : ℝ) (d : ℤ) :
    ∀ᶠ t in atTop, Late w a b c t d := by
  have hk : period w / index w * c < a := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (Nat.cast_pos.mpr (index_pos w))]
    simpa only [mul_comm] using (lt_div_iff₀ (period_pos w)).mp hc
  obtain ⟨x₀, h⟩ := eventually_atTop.1
    (((Real.tendsto_exp_atTop.inv_tendsto_atTop).mul_const b).eventually
      (gt_mem_nhds (show 0*b < a - period w / index w * c by linarith)))
  filter_upwards [eventually_ge_atTop (phase w d x₀)] with t ht x hx
  exact (lt_sub_iff_add_lt.mp (h x
    (le_of_lt (by simpa [phase] using ht.trans_lt hx)))).le

lemma capacity :
    mass (stake w a).val = quota w a * span w / F.degree := by
  have e : (Place.finite w).localDegree = index w * w.inertiaDeg ℚ := by
    rw [Guard.index, FPlace.card_inertiaOver]
    exact w.localDegree_eq
  rw [stake_mass, Level.mass, e, Nat.cast_mul, quota, span]
  have := period_ne_zero w
  field_simp

lemma exists_large (w : FPlace F) (u : ℝ) :
    ∃ b : Cut ℝ, u ≤ mass (stake w b).val := by
  refine ⟨⟨max (u / F.mass (.finite w)) 0, le_max_right _ _⟩, ?_⟩
  rw [stake_mass, ← div_le_iff₀ (F.mass_pos _)]
  exact le_max_left _ _

def jamb (w : FPlace F) : Clopens (PlaceOver (.finite w.p)) where
  carrier := {v | v.1.res F = .finite w}
  isClopen' := (isClopen_discrete {Place.finite w}).preimage
    ((AbsPlace.continuous_res F).comp continuous_subtype_val)

lemma stake_sector : (stake w a).val = a.val • Pole.sector (.finite w.p) (jamb w) := by
  unfold stake
  suffices (Cell.place F (.finite w)).pole = Pole.sector (.finite w.p) (jamb w) by
    simp [this]
  ext x
  induction x using PlaceOver.lab_cases (.finite w.p) with
  | onLab v =>
    rw [Pole.sector_lab]
    simp [PlaceOver.lab, Cell.place_pole_inl]
    rfl
  | off x h =>
    rw [Pole.sector_off _ _ h]
    cases x with
    | inl v =>
      have hn : v.res F ≠ .finite w := by
        intro e
        apply h
        simpa [Place.below_finite, FPlace.below_rat] using congrArg (fun x => Place.below ℚ x) e
      simp [hn]
    | inr => simp

lemma stake_le : (stake w a).val ≤ a.val • Pole.atBase (.finite w.p) := by
  rw [stake_sector]
  exact smul_le_smul_of_nonneg_left (Pole.sector_le _ _) a.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
