module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave.FourthPathShortDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave.PowerProof

-- internal

/-!
# Solvability and estimates on a short box

We use smooth wave evolution and the energy inequality. The existence lemma below
is ordinary (internal); for the estimates only the frequency-cap formulation
in powers is needed. We commute spacetime derivatives and estimate a
finite-order stack at once, with commutator cost from the stack itself.
The time length ensures the resulting energy growth is harmless.
For details see `Commute`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave

set_option autoImplicit false

open Wave
open scoped ContDiff

variable {ι : Type} [Fintype ι]

/-- Choose a smooth solution, compact in space. -/
def solve (b : Box) (a : LinearEq ι) (t : ℝ) (g : Data ι) (f : Field ι) : Field ι :=
  Classical.epsilon fun u =>
    Solves b a t g f u ∧ ContDiff ℝ ∞ u ∧ HasCompactSupport u

variable {b : Box} {M : ℝ} {a : LinearEq ι}
    {t : ℝ} {g : Data ι} {f u : Field ι}

-- Retain hq for API stability

set_option linter.unusedVariables false in
/-- Solve the Cauchy problem. In view of uniqueness the choice of
`solve` matters only off the slab. -/
theorem solve_spec (h : Good b M a) (ht : t ∈ b.I)
    (hg : ContDiff ℝ ∞ g)
    (hf : ∃ s, IsOpen s ∧ b.zone ⊆ s ∧ COn ⊤ f s)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 4 * b.r / 5)
    (hgs : TightAt b q g) (hfs : Tight b q f) :
    let u := solve b a t g f
    Solves b a t g f u ∧ ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
    Tight b (q + b.r / 100) u ∧ Set.EqOn (P a u) f b.slab := /-impl-/ by
  intro u
  have hu : Solves b a t g f u ∧ ContDiff ℝ ∞ u ∧ HasCompactSupport u :=
    Classical.epsilon_spec (existence h ht hg hf hq' hgs hfs)
  exact ⟨hu.1, hu.2.1, hu.2.2, hu.1.full h ht hq' hgs hfs⟩

theorem Solves.unique {v : Field ι} (hu : Solves b a t g f u)
    (hv : Solves b a t g f v) (h : Good b M a) (ht : t ∈ b.I) :
    Set.EqOn u v b.slab := /-impl-/
  ShortWave.unique hu hv h ht

theorem Solves.retarded (hu : Solves b a b.lo 0 f u)
    (h : Good b M a) (t' : ℝ)
    (hf : ∀ y ∈ b.zone, y 0 < t' → f y = 0) :
    ∀ y ∈ b.slab, y 0 < t' → u y = 0 := /-impl-/
  ShortWave.retarded hu h t' hf

section

variable {K : Scale} {σ : ℝ} {b : ℋ Box} {a : ℋ (LinearEq ι)}
    {t : ℋ ℝ} {g : ℋ (Data ι)} {f u : ℋ (Field ι)}

/-- A priori estimate, requiring only smoothness through every fixed order. -/
theorem PowerBox.raw_estimate {order : ℕ∞} (h : PowerBox K σ b a order)
    {n : ℕ} {x c : ℝ} (hx : σ ≤ x)
    (ht : Ev (t ∈ b.I))
    (hs : ∀ p : ℋ (X 4), Ev (p ∈ b.slab) → UCAt ⊤ u p)
    (tight : Ev (Tight b (9 * b.r / 10) u))
    (hd : Ev (traces u t = g))
    (he : Ev (Set.EqOn (P a u) f b.zone))
    (hg : (View.all K (X 3)).Band n x c g)
    (hf : (View.of K b.zone).Band n x c f) :
    (View.of K b.slab).Band n x (c + n * σ + 10 * x) u := /-impl-/
  PowerProof.raw h hx ht hs tight hd he hg hf

/-- A priori estimate for any solution supported strictly inside. -/
theorem PowerBox.estimate (h : PowerBox K σ b a)
    {n : ℕ} {x c : ℝ} (hx : σ ≤ x)
    (ht : Ev (t ∈ b.I)) (hu : Ev (Solves b a t g f u))
    (hg : (View.all K (X 3)).Band n x c g)
    (hf : (View.of K b.zone).Band n x c f) :
    (View.of K b.slab).Band n x (c + n * σ + 10 * x) u := /-impl-/
  h.raw_estimate hx ht
    (fun _ hp _ _ => (hu.and hp).mono fun ⟨s, p⟩ =>
      (s.smooth _ p).of_le (WithTop.coe_le_coe.mpr le_top))
    (hu.mono fun s => s.tight)
    (hu.mono fun s => s.data)
    (hu.mono fun s => s.pde)
    hg hf

/-- Uniqueness modulo negligible errors. -/
theorem PowerBox.null (h : PowerBox K σ b a)
    (ht : Ev (t ∈ b.I)) (hu : Ev (Solves b a t g f u))
    (hg : (View.all K (X 3)).Null g)
    (hf : (View.of K b.zone).Null f) :
    (View.of K b.slab).Null u := by
  intro n c
  let z := c - 10 * σ - n * σ
  have bd := h.estimate (n := n) (x := σ) (c := z) le_rfl
    ht hu (fun _ => hg _ _) (fun _ => hf _ _)
  simpa only [z, sub_add_cancel, tsub_self, Nat.cast_zero, zero_mul, add_zero] using bd n

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave
