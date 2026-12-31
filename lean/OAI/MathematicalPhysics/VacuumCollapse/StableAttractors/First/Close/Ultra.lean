module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Logic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.StaffAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstSolveSharpBasics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Session
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Fast symbol regime

For D10–11 symbols containing vacuum waves as coefficients.
Sets up `rapid` as a regime in the DSS calculus (also for
positive commutator arguments as formalized in Solve).
`MatOrder`: symbol estimates and reality/echo conditions for relying on
this calculus (here giving some convenient consequences).

Also here: core symbol data for the coercivity comparison.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

@[expose] public section
noncomputable section

open scoped StableAttractors.Price

attribute [local instance] Run.curr

open Solve

-- Some frequent readiness levels.

theorem ok0_30 : DSS.Ready 4 0 30 := by unfold DSS.Ready; price
theorem ok2_30 : DSS.Ready 4 2 30 := by unfold DSS.Ready; price
theorem ok2_20 : DSS.Ready 4 2 20 := by unfold DSS.Ready; price

variable [Cut]

/-- Regime gap `ρ−δ` is comparable to `β`; use slightly bigger total order in form estimates. -/
@[price_unfold] def slack := β/100

abbrev rapid [Run] : DSS.Regime where
  g := N.g
  ρ := 1 - β/16
  δ := 1 - β/4
  δ_nonneg := by price only [beta_info]
  lt := by price only [beta_info]
  ρ_le := by price only [beta_info]
  sum := by price only [beta_info]

section
variable [Trial]

abbrev stiff (s : Book) (u : X 4) (z : State) :=
  Para.stiff (bg u) (wave s u z) z.2

abbrev soft (s : Book) (u : X 4) (z : State) :=
  Para.soft (bg u) (wave s u z) z.2

abbrev kickSymbol (s : Book) (u : X 4) (z : State) :=
  stiff s u z + soft s u z

/-- Stiff term contributes as principal; soft as subprincipal. -/
def kickSheet (s : Book) (u : X 4) (z : State) (w : Loc) : Sheet :=
  left (stiff s u z) w + Sheet.sub (soft s u z w)

/-! ## Coercivity comparison

Only three form terms require subprincipal analysis:

* left `B t`, right `kick * ia`;
* left `B t`, right `principal * patch`;
* left correction, right `(principal+kick) * ia`.

Here `principal` denotes just the principal-symbol operator for `L`.
-/

abbrev leftSymbol (t : ℝ) (u : X 4) : Loc → ℂ :=
  fun w => (music u).S t w

/-- Principal symbol of macro local metric operator (uncorrected). -/
abbrev unc (u : X 4) : Loc → Staff :=
  fun w => principal (bg u w.1) w.2

/-- Symbol data (principal and subprincipal) for these form terms together. -/
def scoreSheet (η : ℝ) (s : Book) (u : X 4) (z : State) (t : ℝ)
    (fix : Loc → ℂ) (w : Loc) : Sheet :=
  let A := scalar (music u).ia w
  let K := kickSheet s u z w
  let P := left (unc u) w
  let B := scalar (leftSymbol t u) w
  let C := scalar fix w
  let D := Sheet.sub (patchSymbol η u w)
  Sheet.test w.1 B (Sheet.hash K A + Sheet.hash P D) +
    Sheet.test w.1 C (Sheet.hash (P+K) A)

open Torus (br)

/-- Desired pointwise inequality on symbol data for the comparison.
Note order `2*t`, no slack, on the RHS of the desired Gårding estimate
(i.e., the allowed negative term here). -/
def Upright (t r : ℝ) (ps : Loc → Sheet) : Prop :=
  ∀ w : Loc, w.1 ≠ 0 →
    star (ps w).a = -(ps w).a ∧
    ∀ v, -|r| * br w.2 ^ (2*t) * StaffForm.size v ≤
      StaffForm.qeval v (ps w).q

end

open scoped Matrix.Norms.Elementwise

variable [Run]

structure MatOrder (t : ℝ) (c : ℋ ℝ) (a : ℋ (Loc → Staff)) : Prop where
  sym : rapid.S t c a
  reality : Ev (Reality per a)

namespace MatOrder
open scoped Dominance

variable {t t' s : ℝ} {c d r : ℋ ℝ} {a b : ℋ (Loc → Staff)} {f g : ℋ Met}

theorem of_standard (ha : (DSS.standard N.g).S t c a)
    (hr : Ev (Reality per a)) :
    MatOrder t c a :=
  ⟨ha.of_standard, hr⟩

theorem weaken (ha : MatOrder t c a) (ht : t ≤ t') (hc : N.g.Dom c d) :
    MatOrder t' d a :=
  ⟨ha.sym.mono ht hc, ha.reality⟩

theorem grid_cost (ha : MatOrder t c a) :
    ∃ C : ℋ ℝ, N.g.Dom C c ∧ Ev (GridBd t C a) :=
  symbol_growth ha.sym

theorem grid (ha : MatOrder t c a) :
    Ev (∃ C, GridBd t C a) := by
  obtain ⟨_, -, h⟩ := ha.grid_cost
  exact h.mono fun h => ⟨_, h⟩

theorem op_add (ha : MatOrder t c a)
    (hs : DSS.Ready 4 t s)
    (hf : Ev (Gear.Has per s f)) (hg : Ev (Gear.Has per s g)) :
    Ev (op a (f+g) = op a f + op a g) := by
  evt [ha.grid, hf, hg] with h hf hg
  exact h.choose_spec.op_add hs hf hg

theorem op_sub (ha : MatOrder t c a)
    (hs : DSS.Ready 4 t s)
    (hf : Ev (Gear.Has per s f)) (hg : Ev (Gear.Has per s g)) :
    Ev (op a (f-g) = op a f - op a g) := by
  evt [ha.grid, hf, hg] with h hf hg
  exact h.choose_spec.op_sub hs hf hg

theorem add_op (ha : MatOrder t c a) (hb : MatOrder t d b)
    (hs : DSS.Ready 4 t s)
    (hf : Ev (Gear.Has per s f)) :
    Ev (op (a+b) f = op a f + op b f) := by
  evt [ha.grid, hb.grid, hf] with h i hf
  exact h.choose_spec.add_op i.choose_spec hs hf

theorem sub_op (ha : MatOrder t c a) (hb : MatOrder t d b)
    (hs : DSS.Ready 4 t s)
    (hf : Ev (Gear.Has per s f)) :
    Ev (op (a-b) f = op a f - op b f) := by
  evt [ha.grid, hb.grid, hf] with h i hf
  exact h.choose_spec.sub_op i.choose_spec hs hf

/-- Secant identity for two operator applications.
Here `fd d x y` stands for `(x-y)/d`. -/
theorem diff_op (ha : MatOrder t c a) (hb : MatOrder t d b)
    (hs : DSS.Ready 4 t s) (e : ℋ ℝ)
    (hf : Ev (Gear.Has per s f)) (hg : Ev (Gear.Has per s g)) :
    Ev (fd e (op a f) (op b g) =
        op a (fd e f g) + op (fd e a b) g) := by
  evt [ha.op_sub hs hf hg, ha.sub_op hb hs hg] with h i
  unfold fd
  rw [op_smul, smul_op, h, i, ← smul_add, sub_add_sub_cancel]

theorem bound (ha : MatOrder t c a) {u : ℝ}
    (hu : DSS.Ready 4 t u)
    (hreg : Ev (Gear.Has per u f))
    (hf : H (s+t) f r) :
    H s (op a f) (r*c) := by
  obtain ⟨h, b⟩ := op_bound ha.sym ha.reality hu hreg hf.has
  rw [add_sub_cancel_right] at h b
  exact ⟨h, b.trans ((hf.norm.mul_left c).trans (by dominance only))⟩

/-- Common case of unit amplitude. -/
theorem bound_one (ha : MatOrder t 1 a) {u : ℝ}
    (hu : DSS.Ready 4 t u)
    (hreg : Ev (Gear.Has per u f))
    (hf : H (s+t) f r) :
    H s (op a f) r :=
  (ha.bound hu hreg hf).mono (by dominance only)

end MatOrder

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
