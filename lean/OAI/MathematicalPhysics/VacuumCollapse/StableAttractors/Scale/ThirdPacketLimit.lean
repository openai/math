module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Internal limit with prescribed rate

A limit device (like Borel realization) in powers for pointwise formulas.
If the input converges at a prescribed rate (exponents tending
to −∞, at standard indices),
`K.iterLim` gives a limit with the same rate. This is a universal
internal operation: can jointly use on external domains / families.
Do *not* expect continuity for representatives; it can be discontinuous
and chooses a nonstandard stopping index pointwise. Use e.g.
before local reconstruction of smooth representatives in powers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false
noncomputable section

private def pick (K : Scale) [Cur] {E : Type*} [SeminormedAddCommGroup E]
    (a : ℕ → ℝ) (f : ℕ → E) (n : ℕ) : Prop :=
  ∀ i ≤ n, ‖f n - f i‖ ≤ K.val ^ (a i + 1)

open Classical in
private def index (K : Scale) [Cur] {E : Type*} [SeminormedAddCommGroup E]
    (a : ℕ → ℝ) (f : ℕ → E) : ℕ :=
  Nat.findGreatest (pick K a f) Cur.n

/-- Pointwise limit device. `a n` prescribes the growth exponent bound
on differences from `f n` to later terms. See `Scale.iterLim_rate`. -/
public def iterLim (K : Scale) [Cur] {E : Type*} [SeminormedAddCommGroup E]
    (a : ℕ → ℝ) (f : ℕ → E) : E :=
  f (index K a f)

variable {K : Scale} {E : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E]
variable {f : ℋ (ℕ → E)}

/-- The prescribed rate may be crude (provided it tends to −∞);
the actual rate of convergence is retained by this proof trick. -/
public theorem iterLim_two (a b : ℕ → ℝ)
    (fast : ∀ i, ∃ j ≥ i, a j + 1 ≤ b i)
    (coarse : ∀ i j, i ≤ j → K.Bd (a i) (f j - f i))
    (fine : ∀ i j, i ≤ j → K.Bd (b i) (f j - f i)) (n : ℕ) :
    K.Bd (b n) (K.iterLim a f - f n) := by
  obtain ⟨j, hnj, ha⟩ := fast n
  have valid : Ev (pick K a f j) := by
    unfold Ev pick
    exact (Filter.eventually_all_finite (Set.finite_Iic j)).mpr fun i hi =>
      coarse i j hi _ (lt_add_one _)
  have h : K.Bd (a j + 1) (K.iterLim a f - f j) := by
    apply Bd.of_le
    evt [valid, Ev.le_n j] with good hj
    unfold iterLim index
    classical
    exact Nat.findGreatest_spec hj good j (Nat.le_findGreatest hj good)
  exact ((h.mono ha).add (fine n j hnj)).congr (Ev.all (sub_add_sub_cancel _ _ _))

public theorem iterLim_rate (a : ℕ → ℝ) (ha : ∀ i, ∃ j ≥ i, a j + 1 ≤ a i)
    (hf : ∀ i j, i ≤ j → K.Bd (a i) (f j - f i)) (n : ℕ) :
    K.Bd (a n) (K.iterLim a f - f n) :=
  K.iterLim_two a a ha hf hf n

public theorem iterLim_linear (c : ℝ) {d : ℝ} (hd : 0 < d)
    (hf : ∀ i : ℕ, K.Bd (c - d * i) (f (i + 1) - f i)) (n : ℕ) :
    K.Bd (c - d * n) (K.iterLim (fun i => c - d * i) f - f n) := by
  refine K.iterLim_rate (fun i => c - d * i) ?_ ?_ n
  · intro i
    obtain ⟨l, hl⟩ := exists_nat_gt (1 / d)
    refine ⟨i + l, Nat.le_add_right _ _, ?_⟩
    simp only [Nat.cast_add, mul_add]
    linarith only [(div_lt_iff₀' hd).mp hl]
  · intro i j hij
    induction hij with
    | refl => exact Bd.zero.congr (Ev.all (sub_self _).symm)
    | @step j hij ih =>
      have le : c - d * j ≤ c - d * i :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hd.le) _
      exact (((hf j).mono le).add ih).congr (Ev.all (sub_add_sub_cancel _ _ _))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
