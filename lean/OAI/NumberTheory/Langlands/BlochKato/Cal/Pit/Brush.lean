module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Factorial
import Mathlib.MeasureTheory.Function.Floor

/-!
# Bright Gaussian rounding

Dye for payable entries, on coarse camera snaps and elsewhere.
The dye always picks local units (even at zero).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open _root_.Filter


def chip (z : ℂ) : ℤ × ℤ := (⌊z.re⌋,⌊z.im⌋)

lemma chip_measurable : Measurable chip :=
  Complex.measurable_re.floor.prodMk Complex.measurable_im.floor

lemma chip_off (x : ℝ) : |(⌊x⌋ : ℝ) - x| ≤ 1 :=
  abs_le.mpr (by constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x])

lemma chip_norm (x : ℝ) : ‖(⌊x⌋ : ℂ) - x‖ ≤ 1 := by
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real]
  exact chip_off x

lemma chip_bound (x : ℝ) : |(⌊x⌋ : ℝ)| ≤ |x| + 1 := by
  linarith [abs_sub_abs_le_abs_sub (⌊x⌋ : ℝ) x, chip_off x]

variable (D : Hub)

lemma ink_ok : D.i ∈ D.R := by
  have h : ‖D.ι D.i‖ ^ 2 ≤ 1 := by rw [← norm_pow, ← map_pow, D.i_sq]; simp
  exact (le_abs_self _).trans ((sq_le_one_iff_abs_le_one _).mp h)

def zinc : D.R := ⟨_,ink_ok D⟩

def dab (c : ℤ × ℤ) : D.R := c.1 + c.2 * zinc D

def tweak (x : D.R) : ℤ := if ‖D.ι x‖ < 1 then 1 else 0

def pale (c : ℤ × ℤ) : D.R := dab D c + tweak D (dab D c)

lemma tweak_bound (x) : |(tweak D x : ℝ)| ≤ 1 := by
  unfold tweak; split <;> norm_num

lemma pale_unit (c) : IsUnit (pale D c) := by
  unfold pale tweak
  split
  · rw [Int.cast_one]
    exact add_sturdy _ ‹_›
  · rw [Int.cast_zero,add_zero]
    exact loc_unit _ (not_lt.mp ‹_›)

lemma dab_off (z) : ‖D.active (dab D (chip z)) - z‖ ≤ 2 := by
  simp only [dab,map_add,map_intCast,map_mul,chip]
  conv_lhs => arg 1; rhs; rw [← Complex.re_add_im z]
  have e : D.active (zinc D) = Complex.I := D.sigma_i
  rw [e,add_sub_add_comm,← sub_mul]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  exact (add_le_add (chip_norm _) (chip_norm _)).trans (by norm_num)

lemma pale_off (z) : ‖D.active (pale D (chip z)) - z‖ ≤ 3 := by
  rw [pale,map_add,map_intCast,add_sub_right_comm]
  refine (norm_add_le ..).trans ?_
  rw [← Complex.ofReal_intCast,Complex.norm_real]
  exact (add_le_add (dab_off ..) (tweak_bound ..)).trans (by norm_num)

lemma pale_entry {z} (h : High z) :
    Entry (fun k => pale D (chip (z k))) := by
  have b : StackHeight (fun k => ‖z k‖ + 1) := Run.M.add h (.const _)
  unfold pale dab chip
  exact ((Entry.integers D (b.bound (.of_forall fun _ =>
    (chip_bound _).trans (by gcongr; exact Complex.abs_re_le_norm _)))).add
    ((Entry.integers D (b.bound (.of_forall fun _ =>
      (chip_bound _).trans (by gcongr; exact Complex.abs_im_le_norm _)))).mul
      (Entry.const _))).add (Entry.integers D ((Run.M.const 1).bound
        (.of_forall fun _ => tweak_bound ..)))

abbrev sheet (k) := mast D 0.84 k
abbrev canvas (k) (z : ℂ) := D.active (sheet D k) * z

def paint : Dye D := fun k z =>
  (sheet D k)⁻¹.val * pale D (chip (canvas D k z))

lemma paint_off (k z) :
    ‖D.active (paint D k z) - z‖ ≤ (stretch D 0.84 k)⁻¹ * 3 := by
  have e : D.active (sheet D k)⁻¹.val * canvas D k z = z := by
    rw [canvas,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]
  rw [paint,map_mul]
  conv_lhs => arg 1; rhs; rw [← e]
  rw [← mul_sub,norm_mul,unit_map_rev,norm_inv,sheet,mast_norm]
  exact mul_le_mul_of_nonneg_left (pale_off ..) (inv_nonneg.mpr (stretch_pos ..).le)

lemma bright : Bright (paint D) where
  unit _ _ := IsUnit.map _ ((Units.isUnit _).mul (pale_unit ..))
  measurable k t := by
    let f (c) := D.red k ((sheet D k)⁻¹.val * pale D c)
    change MeasurableSet ((canvas D k) ⁻¹' (chip ⁻¹' (f ⁻¹' t)))
    exact (measurable_const.mul measurable_id') (chip_measurable .of_discrete)
  close p _ :=
    ((p.n_pull.mpr (stretch_n D (by norm_num) (b := 0.84) (by norm_num))).nm
      (.const 3)).lower (.of_forall fun _ => ⟨norm_nonneg _,paint_off ..⟩)

lemma paint_entry {z} (h : High z) :
    Entry (fun k => paint D k (z k)) :=
  (rev_entry D (by norm_num : (0.84:ℝ) ≤ 0.85)).mul (pale_entry D
    (((mast_entry D (by norm_num : (0.84:ℝ) ≤ 0.85)).high D.σ).mul h))

lemma paint_error (p) (z : ℕ → ℂ) : Error (folio D) p (fun k => D.active (paint D k (z k)) - z k) :=
  .of_N _ ((bright D).close home z)

lemma paint_good {z} (h : Room z) : Good D (fun k => paint D k (z k)) :=
  ⟨paint_entry _ h.high, ((paint_error D 1 z).room.add h).congr
    (.of_forall fun _ => sub_add_cancel ..)⟩

variable {D}

/-- Invoice at a single snap. -/
abbrev invoice {k} (s : Sig D k) : Bar D k := (s.1, paint D k s.2)

abbrev draft {k m n} (X : Clip m n (Sig D k)) := X.map invoice

lemma invoice_alias {p} {s : ∀ k, Sig D k}
    (h : Room (fun k => (s k).2)) :
    Alias (folio D) p (fun k => invoice (s k)) s :=
  ⟨paint_good _ h,.of_forall fun _ => rfl,paint_error D p (fun k => (s k).2)⟩

def Writes {m n} (X : Path D m n) :=
  ∀ i j, Room (fun k => (X k i j).2)

lemma Writes.draft {p m n} {X : Path D m n} (h : Writes X) :
    Tracks (folio D) p (fun k => Pit.draft (X k)) X :=
  fun i j => invoice_alias (h i j)


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
