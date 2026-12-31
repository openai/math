module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Machine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Case
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Coeff
public import OAI.NumberTheory.Langlands.AR.Room.Prism
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.Generators

/-!
# Distant pitch estimate and period-index comparison

The gap uses the fee for the *earlier* leg to bound the mismatch either
way, independent of the number of pitches.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine

variable {o : OrdFrame} {T : PlaceTower}

/-- Estimate comparing matched ramps (at a level field). -/
def DistantGap (M : Machine o T) : Prop :=
  ∀ (n : ℕ) (m : o.Axes) (W : o.Width) (v : FinPlace (T.K n))
    (Q : (M.ar n).Room (M.shift n) v (tape (T.K n) m W))
    (b c : Bin (T.K n)) (j : ℤ) (α : ℝ),
    0 < m.ρ → b.μ ≤ W.w → 0 < j →
    c.x = b.x + j * logPrime v.p → c.ℓ = b.ℓ → c.h = b.h →
    0 < α → α ≤ b.h * Real.exp b.x * Price.coeff v j b.g c.g →
    let D := M.reed (T.K n) m W
    let x := Q.prism.send ((D.ramp b.profile).scale α)
    let y := Q.prism.send ((D.ramp c.profile).scale α)
    gap x y = gap y x ∧
      v.toPlace.weight * gap x y ≤ m.ρ * b.ω * b.fee (M.C (T.K n)) W.w

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
namespace First

/-- Full slab through a period `logPrime p`. Mass w. -/
noncomputable def period (F : GField) (w : ℝ) (p : Nat.Primes) (x : ℝ) : Profile F.G :=
  Profile.slab x (x + logPrime p) (w / logPrime p)

lemma step_period (F : GField) (w : ℝ) (p : Nat.Primes) (x : ℝ) :
    (period F w p x).Step :=
  Profile.step_bar _ _ MeasurableSet.univ _

lemma mass_period (F : GField) {w : ℝ} (hw : 0 ≤ w) (p : Nat.Primes) (x : ℝ) :
    (period F w p x).mass = w := by
  have h := logPrime_pos p
  rw [period, Profile.mass_slab, add_sub_cancel_left, max_eq_left h.le,
    max_eq_left (div_nonneg hw h.le), mul_div_cancel₀ _ h.ne']

lemma Bin.le_period {F : GField} {w : ℝ} {p : Nat.Primes} (b : Bin F) {x : ℝ}
    (hx : x ≤ b.x) (hy : b.y ≤ x + logPrime p) (hh : b.h ≤ w / logPrime p) :
    b.profile ≤ period F w p x := by
  intro z
  by_cases h : z ∈ TimeGroup.rect b.x b.y {b.g}
  · have hc : z ∈ TimeGroup.rect x (x + logPrime p) Set.univ :=
      ⟨⟨hx.trans_lt h.1.1,h.1.2.trans hy⟩, trivial⟩
    rw [profile, Profile.colored, Profile.bar_mem _ _ h, period, Profile.slab,
      Profile.bar_mem _ _ hc]
    exact max_le_max hh le_rfl
  rw [profile, Profile.colored, Profile.bar_notMem _ _ h]
  exact Profile.nonneg ..

/-- Comparison with the index at the same prime: scaled ramps on unit lengths.
Both sides are flags through duration α. -/
def Machine.Period {o : OrdFrame} {T : PlaceTower} (M : Machine o T) : Prop :=
  ∀ (n : ℕ) (m : o.Axes) (W : o.Width) (v : FinPlace (T.K n))
    (Q : (M.ar n).Room (M.shift n) v (tape (T.K n) m W)) (x α : ℝ),
    0 < m.ρ → 0 < W.w → 0 < α → α ≤ W.w * Real.exp x →
    let D := M.reed (T.K n) m W
    Q.prism.send ((D.ramp (period (T.K n) W.w v.p x)).scale α) =
      Q.prism.send ((D.weight v.p W.w).scale (α / W.w))

end First

lemma Reed.Valid.ramp_mono {F : GField} {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {D : Reed F L} {r w : ℝ} (h : D.Valid r w) {f g : Profile F.G}
    (hf : f.Step) (hg : g.Step) (hle : f ≤ g) :
    D.ramp f ≤ D.ramp g := by
  rw [← sup_eq_right, ← h.ramp_sup hf hg, sup_eq_right.mpr hle]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
