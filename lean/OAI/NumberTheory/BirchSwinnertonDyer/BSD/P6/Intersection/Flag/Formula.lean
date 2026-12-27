module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection.Flag

/-!
# Principal intersection-length formula

Kernel correction included. Sums are expressed via arbitrary sufficiently
large finite sets of branches, so that ordinary nonnegative lengths work
throughout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection

open Function Length

variable {R : Type} [CommRing R]

open Filter
namespace Flag

variable (F : Flag R)

@[ext]
structure Twig where
  ideal : Ideal R
  [prime : ideal.IsPrime]
  lt : ideal < F.base
  one : ideal.height = 1
  outside : ¬ ideal ≤ F.cut

attribute [instance] Twig.prime

/-- Intersection length of the cut with a branch. -/
def weight (t : F.Twig) : ℕ∞ :=
  mass F.base (Upper F.x (R ⧸ t.ideal))

variable (M : Type) [AddCommGroup M] [Module R M]

def subtotal (s : Finset F.Twig) : ℕ∞ :=
  ∑ t ∈ s, F.weight t * mass t.ideal M

def Formula : Prop :=
  ∀ᶠ s in atTop, mass F.base (Upper F.x M) = mass F.base (Lower F.x M) + F.subtotal M s

lemma outside (zero : mass F.base (Upper F.x M) = mass F.base (Lower F.x M))
    (vanish : ∀ t : F.Twig, mass t.ideal M = 0) : F.Formula M := by
  exact Eventually.of_forall fun _ => by simp [subtotal,vanish,zero]

lemma trivial (h : mass F.base M = 0) (v : ∀ t : F.Twig, mass t.ideal M = 0) :
    F.Formula M := by
  apply F.outside _ _ v
  rw [nonpos_iff_eq_zero.mp ((upper_le ..).trans_eq h),
      nonpos_iff_eq_zero.mp ((lower_le ..).trans_eq h)]

lemma base_formula : F.Formula (R ⧸ F.base) := by
  refine F.outside _ (identity_killed _ _ _ fun y => ?_) (fun t => off t.lt.not_ge)
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr F.mem,
      zero_mul]

variable [IsNoetherianRing R]

lemma twig_formula (t : F.Twig) : F.Formula (R ⧸ t.ideal) := by
  have hx : algebraMap R (R ⧸ t.ideal) F.x ≠ 0 := by
    rw [Ideal.Quotient.algebraMap_eq, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact F.avoids t.outside t.one
  have : Subsingleton (Lower F.x (R ⧸ t.ideal)) := by
    constructor
    intro y z
    apply Subtype.ext
    apply mul_left_cancel₀ hx
    rw [← Algebra.smul_def, ← Algebra.smul_def]
    exact y.2.trans z.2.symm
  unfold Formula
  filter_upwards [eventually_ge_atTop ({t} : Finset F.Twig)] with s hs
  rw [subsingleton _ (Lower _ _), zero_add, subtotal, Finset.sum_eq_single_of_mem t (hs (by simp))]
  · rw [diagonal, mul_one]; rfl
  · intro a _ ne
    rw [off, mul_zero]
    intro le
    exact ne (Twig.ext (t.ideal.eq_of_le_of_height_le le (a.one.trans t.one.symm).le).symm)

variable [IsDomain R]

theorem formula [Module.Finite R M] (zero : mass F.cut M = 0) :
    F.Formula M := by
  refine F.devissage F.Formula ?_ ?_ ?_ M zero
  · intro M _ _ _
    exact F.trivial M (subsingleton ..) fun _ => subsingleton ..
  · intro q _ n
    by_cases l : q ≤ F.base
    · rcases l.eq_or_lt with rfl | l
      · exact F.base_formula
      exact F.twig_formula ⟨q, l, F.interior n l, n⟩
    · exact F.trivial _ (off l) fun t => off fun le => l (le.trans t.lt.le)
  · intro A _ _ _ B _ _ _ C _ _ _ i j a b c u v ih₁ ih₂
    unfold Formula at ih₁ ih₂ ⊢
    filter_upwards [ih₁, ih₂] with s e₁ e₂
    have w : F.subtotal B s = F.subtotal A s + F.subtotal C s := by
      simp only [subtotal, mass, gauge_exact _ b a c, mul_add, Finset.sum_add_distrib]
    apply ENat.add_right_injective_of_ne_top (finite_sum (F.finite_lower _ u) (F.finite_lower _ v))
    dsimp only
    rw [balance _ _ a b c, e₁, e₂, w]
    ac_rfl

variable (N : Type) [AddCommGroup N] [Module R N]

/-- Comparison of cut Euler characteristics. -/
theorem compare [Module.Finite R M] [Module.Finite R N]
    (hM : mass F.cut M = 0) (hN : mass F.cut N = 0)
    (h : ∀ t : F.Twig, mass t.ideal N ≤ mass t.ideal M) :
    mass F.base (Upper F.x N) + mass F.base (Lower F.x M) ≤
      mass F.base (Upper F.x M) + mass F.base (Lower F.x N) := by
  obtain ⟨s, m, n⟩ := ((F.formula M hM).and (F.formula N hN)).exists
  have a : F.subtotal N s ≤ F.subtotal M s :=
    Finset.sum_le_sum fun t _ => mul_le_mul_right (h t) _
  rw [m,n, add_right_comm, add_comm (mass F.base (Lower F.x N)), add_right_comm]
  exact add_le_add_left (add_le_add_right a _) _

end Flag

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection
