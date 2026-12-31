module
public import OAI.MathematicalPhysics.NavierStokes.Restart.IV.Age.Clock.ExistenceInterval
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Params
public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Interval

/-!
# The common clock (Paper IV)

* `dn` takes child time to parent time; `up` its inverse.
* `dnN a` iterates `a` times; in particular it takes unit times in epoch `a`
  to corresponding times in the original chamber (the window for age `a`).
* `start a` chamber time at start of epoch `a`; `last` ideal infinite endpoint.
* `window a` half-open window of age `a`; `life` full half-open timeline.

Clocks by level:
* `Age.Clock` arbitrary ordered field and scale n ≥ 2 (`Restart.IV.Age.Clock.ExistenceInterval`).
* `Age` at the Paper IV slot base n, on hyperreals.
* `Age.R` (at index i) reals, `Age.C` Col.
* Formulas for `C.dn`, `C.up`, `C.last` match `HarmonicTransfer.Slot.phi`, `psi`, `last`.
* Use e.g. `Age.good.up_dn`, `(Age.R.good i).up_dn`.
  Prefer `simp only [Age.good.up_dn]` (sees through the aliases)
  to `rw` (requires matching head constants).
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Age
open Set Analysis.AsymptoticField

variable [Scale]

abbrev R.n := scalePower HarmonicTransfer.Ex.N
abbrev n := Hyper.mk R.n
abbrev C.n := HarmonicTransfer.Nscl

abbrev R.dn (i : ℕ) := IV.Age.Clock.dn (R.n i)
abbrev R.up (i : ℕ) := IV.Age.Clock.up (R.n i)
abbrev R.dnN (i : ℕ) := IV.Age.Clock.dnN (R.n i)
abbrev R.upN (i : ℕ) := IV.Age.Clock.upN (R.n i)
abbrev R.start (i : ℕ) := IV.Age.Clock.start (R.n i)
abbrev R.last (i : ℕ) := IV.Age.Clock.last (R.n i)
abbrev R.factor (i : ℕ) := IV.Age.Clock.factor (R.n i)
abbrev R.life (i : ℕ) := IV.Age.Clock.life (R.n i)
abbrev R.window (i : ℕ) := IV.Age.Clock.window (R.n i)

abbrev dn := IV.Age.Clock.dn n
abbrev up := IV.Age.Clock.up n
abbrev dnN := IV.Age.Clock.dnN n
abbrev upN := IV.Age.Clock.upN n
abbrev start := IV.Age.Clock.start n
abbrev last := IV.Age.Clock.last n
abbrev factor := IV.Age.Clock.factor n
abbrev life := IV.Age.Clock.life n
abbrev window := IV.Age.Clock.window n

abbrev C.dn := IV.Age.Clock.dn C.n
abbrev C.up := IV.Age.Clock.up C.n
abbrev C.dnN := IV.Age.Clock.dnN C.n
abbrev C.upN := IV.Age.Clock.upN C.n
abbrev C.start := IV.Age.Clock.start C.n
abbrev C.last := IV.Age.Clock.last C.n
abbrev C.factor := IV.Age.Clock.factor C.n
abbrev C.life := IV.Age.Clock.life C.n
abbrev C.window := IV.Age.Clock.window C.n

lemma R.good (i : ℕ) : IV.Age.Clock.Good (R.n i) := by
  have h : (2 : ℝ) ≤ Scale.n i := Scale.two i
  exact h.trans (Real.self_le_rpow_of_one_le (one_le_two.trans h)
    (by norm_num [HarmonicTransfer.Ex.N]))

lemma good : IV.Age.Clock.Good n := by
  change 2 ≤ n
  transfer i
  exact R.good i

/-! ## Hyper/Col compatibility -/

variable {t : Hyper ℝ} {s : 𝓡}

lemma projectsTo_n : n.ProjectsTo C.n :=
  Hyper.projectsTo_mk.mpr (represents_cpowN _)

lemma projectsTo_one : (1 : Hyper ℝ).ProjectsTo 1 := by
  simpa using (Hyper.slow_one (K := ℝ)).moderate.represents

lemma C.good : IV.Age.Clock.Good C.n := by
  have h := projectsTo_one.add projectsTo_one
  rw [one_add_one_eq_two, one_add_one_eq_two] at h
  exact h.le projectsTo_n Age.good.two_le

lemma projectsTo_factor (a : ℕ) : (factor a).ProjectsTo (C.factor a) :=
  (projectsTo_n.pow 2).pow a

lemma projectsTo_dn (ht : t.ProjectsTo s) : (dn t).ProjectsTo (C.dn s) := by
  simp only [dn, C.dn, IV.Age.Clock.dn, div_eq_mul_inv]
  exact projectsTo_one.add (ht.mul ((projectsTo_n.pow 2).inv C.good.sq_pos.ne'))

lemma projectsTo_up (ht : t.ProjectsTo s) : (up t).ProjectsTo (C.up s) :=
  (ht.sub projectsTo_one).mul (projectsTo_n.pow 2)

lemma projectsTo_dnN (a : ℕ) (ht : t.ProjectsTo s) : (dnN a t).ProjectsTo (C.dnN a s) := by
  induction a generalizing t s with
  | zero => exact ht
  | succ _ ih => exact ih (projectsTo_dn ht)

lemma projectsTo_upN (a : ℕ) (ht : t.ProjectsTo s) : (upN a t).ProjectsTo (C.upN a s) := by
  induction a generalizing t s with
  | zero => exact ht
  | succ _ ih => exact ih (projectsTo_up ht)

lemma projectsTo_start (a : ℕ) : (start a).ProjectsTo (C.start a) :=
  projectsTo_dnN a (by simpa using (Hyper.slow_zero (E := ℝ)).moderate.represents)

lemma projectsTo_last : last.ProjectsTo C.last := by
  simp only [last, C.last, IV.Age.Clock.last, div_eq_mul_inv]
  have h := projectsTo_n.pow 2
  exact h.mul ((h.sub projectsTo_one).inv C.good.denom_pos.ne')

lemma slow_last : last.Slow :=
  have h : (2 : Hyper ℝ).Slow := by
    rw [← one_add_one_eq_two]
    exact Hyper.slow_one.add Hyper.slow_one
  h.of_le good.last_pos.le good.last_lt_two.le

lemma slow_of_life (ht : t ∈ life) : t.Slow :=
  slow_last.of_le ht.1 ht.2.le

lemma slow_start (a : ℕ) : (start a).Slow :=
  slow_last.of_le (good.start_nonneg a) (good.start_lt_last a).le

/-! ## Real/hyper compatibility -/

lemma dn_mk (x : RepresentativeSequence ℝ) : dn (Hyper.mk x) = Hyper.mk fun i => R.dn i (x i) := rfl

lemma up_mk (x : RepresentativeSequence ℝ) : up (Hyper.mk x) = Hyper.mk fun i => R.up i (x i) := rfl

lemma last_eq : last = Hyper.mk R.last := rfl

lemma factor_eq (a : ℕ) : factor a = Hyper.mk fun i => R.factor i a := rfl

lemma dnN_mk (a : ℕ) (x : RepresentativeSequence ℝ) :
    dnN a (Hyper.mk x) = Hyper.mk fun i => R.dnN i a (x i) := by
  induction a generalizing x with
  | zero => rfl
  | succ _ ih => exact ih (fun i => R.dn i (x i))

lemma upN_mk (a : ℕ) (x : RepresentativeSequence ℝ) :
    upN a (Hyper.mk x) = Hyper.mk fun i => R.upN i a (x i) := by
  induction a generalizing x with
  | zero => rfl
  | succ _ ih => exact ih (fun i => R.up i (x i))

lemma start_eq (a : ℕ) : start a = Hyper.mk fun i => R.start i a :=
  dnN_mk a (fun _ => 0)

lemma mem_window (a : ℕ) (x : RepresentativeSequence ℝ) :
    Hyper.mk x ∈ window a ↔ Ev i, x i ∈ R.window i a := by
  change start a ≤ _ ∧ _ < start (a + 1) ↔ _
  rw [start_eq, start_eq]
  transfer i
  rfl

lemma mem_life (x : RepresentativeSequence ℝ) : Hyper.mk x ∈ life ↔ Ev i, x i ∈ R.life i := by
  change 0 ≤ Hyper.mk x ∧ _ < last ↔ _
  rw [last_eq]
  transfer i
  rfl

end StableCascade.Age

end

end OAI.MathematicalPhysics.NavierStokes
