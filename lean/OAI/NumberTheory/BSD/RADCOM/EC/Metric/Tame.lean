module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Kappa
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Line
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Around

/-!
# Metrics on lines at geometric points

A gauge assigns a positive real weight to each point at each place.
It is raw data, like a raw function; predicates specify compatibility
with a given line structure. Here we define the auxiliary tameness
predicate used for establishing uniform boundedness; canonical gauges
will also ask for a rigidified isometry along doubling.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {X Y : Space KB}

/-- Logarithmic weights for fiber frames. -/
def Gauge (X : Space KB) := (r : RP) → Abs r → X (LR.self KB) → ℝ

namespace Gauge

instance : AddCommGroup (Gauge X) :=
  inferInstanceAs (AddCommGroup ((r : RP) → Abs r → X (LR.self KB) → ℝ))

variable (g h : Gauge X) {r : RP} (v : Abs r) (x : X (LR.self KB))

/-- Multiplicative weight. -/
def weight : ℝ := Real.exp (g _ v x)

theorem pos : 0 < g.weight v x := Real.exp_pos _

@[ext]
theorem ext {g h : Gauge X}
    (hw : ∀ ⦃r⦄ (v : Abs r) x, g.weight v x = h.weight v x) : g = h :=
  funext fun _ => funext fun _ => funext fun _ => Real.exp_injective (hw _ _)

@[simp] theorem weight_zero : (0 : Gauge X).weight v x = 1 := Real.exp_zero

@[simp] theorem weight_add : (g+h).weight v x = g.weight v x * h.weight v x :=
  Real.exp_add ..

@[simp] theorem weight_neg : (-g).weight v x = (g.weight v x)⁻¹ := Real.exp_neg _

@[simp] theorem weight_sub : (g-h).weight v x = g.weight v x / h.weight v x :=
  Real.exp_sub ..

@[simp] theorem weight_nsmul (n : ℕ) : (n • g).weight v x = g.weight v x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, weight_add, ih, pow_succ]

def pull (f : Y ⟶ X) : Gauge Y := fun _ w y => g _ w (f y)

@[simp] theorem weight_pull (f : Y ⟶ X) (y : Y (LR.self KB)) :
    (g.pull f).weight v y = g.weight v (f y) := rfl

/-- Comparison with a generating pencil. -/
structure Pencil (L : Line X) (g : Gauge X) (s t : X.Fn) : Prop where
  left : s ∈ (2 • L).sects
  right : t ∈ (2 • L).sects
  gen : ∀ ⦃R⦄ (x : X R), IsUnit (s x) ∨ IsUnit (t x)
  bound : ∃ N, 0 < N ∧ ∀ ⦃r⦄ (v : Abs r) (x : X (LR.self KB)),
    max (v.abs (s x)) (v.abs (t x)) * g.weight v x ^ 2 ∈
      Set.Icc (kCost r N)⁻¹ (kCost r N)

/-- Gauges generated additively by those comparable to pencil gauges. -/
inductive Tame : Line X → Gauge X → Prop
  | pencil {L : Line X} {g : Gauge X} {s t : X.Fn} :
      Pencil L g s t → Tame L g
  | add {L M : Line X} {g h : Gauge X} :
      Tame L g → Tame M h → Tame (L+M) (g+h)
  | neg {L : Line X} {g : Gauge X} :
      Tame L g → Tame (-L) (-g)

variable {L : Line X} {g} {s t : X.Fn}

theorem Pencil.pull (hp : Pencil L g s t) (f : Y ⟶ X) :
    Pencil (L.pull f) (g.pull f) (f.comap s) (f.comap t) where
  left := by rw [← Line.pull_nsmul]; exact Line.comap_mem _ f hp.left
  right := by rw [← Line.pull_nsmul]; exact Line.comap_mem _ f hp.right
  gen _ y := hp.gen (f y)
  bound := by
    obtain ⟨N,hN,h⟩ := hp.bound
    exact ⟨N,hN,fun _ _ y => h _ (f y)⟩

theorem Tame.pull (ht : Tame L g) (f : Y ⟶ X) : Tame (L.pull f) (g.pull f) := by
  induction ht with
  | pencil hp => exact .pencil (hp.pull f)
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | neg _ ih => exact ih.neg

theorem Tame.zero : Tame (0 : Line X) 0 := by
  apply pencil (s := 1) (t := 1)
  constructor
  · rw [smul_zero]; exact Line.one_mem
  · rw [smul_zero]; exact Line.one_mem
  · simp
  · exact ⟨1, by simp⟩

end Gauge
end OAI.NumberTheory.BSD.RADCOM.AG
