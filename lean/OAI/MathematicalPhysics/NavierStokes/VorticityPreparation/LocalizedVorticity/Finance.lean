module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Caps
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Basic
import OAI.Analysis.Calculus.JetBounds.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds


open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace VorticityPreparation.LocalizedVorticity

open Analysis.AsymptoticField Filter
open scoped FastNormed FastVector

section

variable (c : Caps) [h : c.Funds]
include h

namespace Finance

open Trop

@[scoped trop_rule] theorem m : Trigger c.M
    (1 ≤ c.M ∧ 2 ≤ c.M ^ (1e-100 : ℝ)) := ⟨h.M.1, h.large⟩

@[scoped trop_rule] theorem n : Trigger c.N
    (1 ≤ c.N ∧ c.M ≤ c.N ^ (1e-40 : ℝ)) := ⟨h.N.1, h.M.2⟩

@[scoped trop_rule] theorem e : Trigger c.E0
    (1 ≤ c.E0 ∧ c.N ≤ c.E0 ^ (1e-40 : ℝ)) := ⟨h.E0.1, h.N.2⟩

@[scoped trop_rule] theorem v : Trigger c.V
    (1 ≤ c.V ∧ c.E0 ≤ c.V ^ (1e-40 : ℝ)) := ⟨h.V, h.E0.2⟩

@[scoped trop_rule] theorem space : Trigger c.L
    (1000 ≤ c.L ∧ c.L ≤ c.E0 ^ (1e-40 : ℝ)) := h.space

@[scoped trop_rule] theorem cost : Trigger c.pay.P
    (10 ^ 100 ≤ c.pay.P ∧ c.pay.P ≤ c.E0 ^ (1e-40 : ℝ)) := h.pay

@[scoped trop_rule] theorem proxy : Trigger c.proxyRad
    (c.E0 ^ (-1e-40 : ℝ) ≤ c.proxyRad ∧ c.proxyRad ≤ c.pay.P ^ (-100 : ℝ)) := h.proxy

@[scoped trop_rule] theorem outer : Trigger c.outer
    (1 ≤ c.outer ∧ c.outer ≤ c.L / 8) := h.outer

attribute [scoped trop_rule] Caps.Funds.depth

@[scoped trop_rule] theorem log : Trigger (Real.log c.V)
    (1 ≤ Real.log c.V ∧ Real.log c.V ≤ c.M ^ (1e-40 : ℝ)) :=
  ⟨(Real.le_log_iff_exp_le (by pay [])).mpr (by pay [Real.exp_one_lt_three]), h.log⟩

@[scoped trop_rule] theorem tax (k : ℕ) : Trigger (c.tax k)
    (c.V ^ (1e30 : ℝ) ≤ c.tax k ∧ c.tax k ≤ c.high ^ (1e-80 : ℝ)) := by
  unfold Caps.tax Caps.high Caps.u
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le h.V (by pay [])
  · rw [Real.rpow_def_of_pos (show 0 < c.V by pay []), ← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    pay [show (min k c.depth : ℕ) ≤ (c.depth : ℝ) by exact_mod_cast min_le_right _ _]

-- positivity trigger for all
omit h in
@[scoped trop_rule] theorem pos_u (i : ℕ) :
    Trigger (c.u i) (0 < c.u i) := Real.exp_pos _

omit h in
@[scoped trop_rule] theorem pos_j (i : ℕ) :
    Trigger (c.j i) (0 < c.j i) := Real.exp_pos _

@[scoped trop_rule] theorem high : Trigger c.high (c.V ^ (1e80 : ℝ) ≤ c.high) := by
  rw [Real.rpow_def_of_pos (by pay [] : 0 < c.V)]
  exact Real.exp_le_exp.mpr (by pay [])

@[scoped trop_rule] theorem low :
    Trigger (c.j 1) (c.u 1000000 ^ (1e80 : ℝ) ≤ c.j 1) := by
  rw [Caps.u, ← Real.exp_mul]
  exact Real.exp_le_exp.mpr (by pay [])

end Finance

open scoped Finance

namespace Caps

variable {i k : ℕ}

omit h in
private theorem bump (i d : ℕ) {x y b : ℝ} (hy : 0 < y) (hi : x ≤ y ^ ((d : ℝ) / b)) :
    Real.exp (y ^ ((i : ℝ) / b)) ^ x ≤ Real.exp (y ^ (((i + d : ℕ) : ℝ) / b)) := by
  rw [← Real.exp_mul, Nat.cast_add, add_div, Real.rpow_add hy]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hy.le _))

theorem pow_u_bump (i d : ℕ) {x : ℝ} (hi : x ≤ c.M ^ ((d : ℝ) / 10000)) :
    c.u i ^ x ≤ c.u (i + d) :=
  bump i d (by pay []) hi

theorem pow_j_bump (i d : ℕ) {x : ℝ} (hi : x ≤ c.N ^ ((d : ℝ) / 1000000)) :
    c.j i ^ x ≤ c.j (i + d) :=
  bump i d (by pay []) hi

theorem u_mono : Monotone c.u :=
  fun _ _ hl => Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le h.M.1
    (div_le_div_of_nonneg_right (by exact_mod_cast hl) (by norm_num)))

theorem j_mono : Monotone c.j :=
  fun _ _ hl => Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le h.N.1
    (div_le_div_of_nonneg_right (by exact_mod_cast hl) (by norm_num)))

theorem u_compare (hik : i < k) : c.u i ^ (1e80 : ℝ) ≤ c.u k :=
  (c.pow_u_bump i 1 (by pay [])).trans (c.u_mono hik)

theorem j_compare (hik : i < k) : c.j i ^ (1e80 : ℝ) ≤ c.j k :=
  (c.pow_j_bump i 1 (by pay [])).trans (c.j_mono hik)

/-- Cover the cost of reading a priced Gevrey-2 jet at unit spatial
radius (as a Gevrey-1 jet through this particular order). -/
theorem quote {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : R3 → X} {r D}
    (hk : k ≤ c.depth) (hr : c.V ^ (-0.99 : ℝ) ≤ r) (hj : JetBoundOn k 2 r f Set.univ D) :
    JetBoundOn k 1 1 f Set.univ (c.tax k ^ (1e-9 : ℝ) * D) := by
  intro x hx
  refine ((((hj x hx).lower 1).scale h.V).shrink ?_).weaken ?_
  · pay [hr, show (k : ℝ) ≤ c.depth by exact_mod_cast hk]
  · refine mul_le_mul_of_nonneg_right ?_ (hj x hx).nonneg
    rw [c.tax_eq hk, ← Real.rpow_mul (by pay []), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h.V (by pay [])

end Caps

end

/-! ## Facts at scale -/

namespace CapsScale

variable [Scale] {c : RepresentativeSequence Caps} (h : CapsScale c)
include h

theorem huge_M (C : ℝ) {x : ℝ} (hx : 0 < x) :
    Ev i, C ≤ (c i).M ^ x :=
  h.grows_M.huge C hx

theorem logV {x : ℝ} (hx : 0 < x) :
    Ev i, Real.log (c i).V ≤ (c i).M ^ x :=
  h.grows_M.log h.poly (h.core.mono fun _ hc => hc.V) hx

theorem funds : Ev i, (c i).Funds := by
  obtain ⟨k, hk⟩ := h.depth
  have hx : (0 : ℝ) < 1e-40 := by norm_num
  have hy : (0 : ℝ) < 1e-100 := by norm_num
  have huge := h.grows_M.tendsto
  filter_upwards [h.core, h.huge_M 2 hy, h.logV hx, h.huge_M k hx, hk,
    huge.eventually (eventually_ge_atTop readCost),
    huge.eventually (eventually_ge_atTop (shellC 3 * newtonC))]
    with i hc hl hu hk hd read ker
  exact ⟨hc, hl, hu, hd.symm ▸ hk, read, ker⟩

open scoped Finance

theorem grows_N : Grows fun i => (c i).N :=
  h.grows_M.mono (h.funds.mono fun _ _ => by pay [])

theorem grows_E0 : Grows fun i => (c i).E0 :=
  h.grows_M.mono (h.funds.mono fun _ _ => by pay [])

theorem grows_V : Grows fun i => (c i).V :=
  h.grows_M.mono (h.funds.mono fun _ _ => by pay [])

end CapsScale

theorem forCaps_funds : ForCaps Caps.Funds := fun h => h.funds

/-! ## Finance tactic -/

namespace Finance

open Lean Meta Trop

meta section

/-- When a currency at literal index i>1 is encountered, contribute
comparisons with its neighbors among indices already seen (including
index 1 as a sentinel). The scoped rules connect the two systems
and other Caps fields at index 1. -/
private def extra (seen : IO.Ref (List (Name × Expr × ℕ))) (x : Expr) :
    MetaM (Array Expr) := do
  let lemmaName ←
    if x.isAppOfArity ``Caps.u 2 then pure ``Caps.u_compare
    else if x.isAppOfArity ``Caps.j 2 then pure ``Caps.j_compare
    else return ← Trop.Pay.extra x
  let some i := x.appArg!.nat? | return #[]
  if i ≤ 1 then return #[]
  let c := x.appFn!.appArg!
  let mut lower := 1
  let mut upper := none
  for (name, d, k) in ← seen.get do
    if lemmaName == name && (← withReducible (isDefEq c d)) then
      if i == k then return #[]
      else if i < k then upper := some (min (upper.getD k) k)
      else lower := max lower k
  let .some funds ← trySynthInstance (mkApp (mkConst ``Caps.Funds) c)
    | return #[]
  seen.modify ((lemmaName, c, i) :: ·)
  let cmp (n m : ℕ) : MetaM Expr := do
    let a := mkNatLit n
    let b := mkNatLit m
    return mkApp5 (mkConst lemmaName) c funds a b (← mkDecideProof (← mkLt a b))
  let pair ← cmp lower i
  if let some k := upper then return #[pair, ← cmp i k]
  return #[pair]

open Lean.Elab.Tactic in
/-- Like `pay`, also ordering currency with literal indices. Use with
`open scoped VorticityPreparation.LocalizedVorticity.Finance` for the Caps rules. -/
elab &"finance" args:(tropArgs)? : tactic =>
  closeMainGoalUsing `finance fun goal _ => do
    proveWith goal (← elabFacts args) (extra (← IO.mkRef [])) `pay

end

end Finance

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
