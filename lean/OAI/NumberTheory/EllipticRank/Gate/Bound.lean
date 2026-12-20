module
public import OAI.NumberTheory.EllipticRank.Gate.Dial
public import OAI.NumberTheory.EllipticRank.Housing.Bounds

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Housing

namespace Dial

variable (d : Dial)

/-- Translator share. -/
def v := d.eps ^ 2

theorem M_H : (d.I.M : ℝ)^100000 ≤ d.I.H := by
  apply pow_le_pow_right₀
  · lcash [d.I.large,d.I.J_le,d.I.l_le,d.I.L_le,d.I.G_le]
  · lcash [d.I.large]

theorem geo :
    1000000 ≤ (d.d:ℝ) ∧
    0 < d.s ∧
    (d.d:ℝ)^100000 ≤ d.s⁻¹ ∧
    d.s⁻¹ ^ 1000 ≤ d.zmin ∧
    d.zmin ≤ d.M ∧
    d.M ^ 10000 ≤ d.eps⁻¹ ∧
    0 < d.eps :=
  ⟨d.d_large,d.s_pos,by lcash [d.d_large,d.d_N,d.N_n,d.n_H,d.H_s],
    d.s_z,d.z_M,d.M_eps',d.eps_pos⟩

theorem pay :
    1000000 ≤ d.I.L ∧
    d.I.L^32 ≤ d.I.G ∧ (d.I.G:ℝ)^64 ≤ d.I.M ∧
    (d.I.G:ℝ)^10000 ≤ d.N ∧
    (d.N:ℝ)^10000 ≤ d.n ∧
    (d.n:ℝ) ≤ d.I.H ∧
    (d.I.M:ℝ)^100000 ≤ d.I.H ∧
    d.I.H^10000 ≤ d.s⁻¹ ∧ d.s > 0 :=
  ⟨by lcash [d.I.large,d.I.J_le,d.I.l_le],d.I.L_le,d.I.G_le,d.G_N,d.N_n,
    d.n_H,d.M_H,d.H_s,d.s_pos⟩

open Lean.Parser.Tactic

/-- Gate magnitude inequality for dials. Select the default (pay)
parameter list, `geometry`, or `both`, with optional additional hints; calls
`mcash` with `only`. -/
syntax &"gpay" Lean.Parser.Tactic.optConfig (&" geometry")? (&" both")?
    term:max (" [" term,* "]")? (colGt " unfold" " [" ident,* "]")? : tactic

macro_rules
| `(tactic| gpay $c:optConfig $[geometry%$g]? $[both%$b]? $d $[[$ts,*]]? $[unfold [$ds,*]]?) => do
  let mut ts := ts.map (·.getElems) |>.getD #[]
  let ds := ds.map (·.getElems) |>.getD #[]
  if g.isSome || b.isSome then ts := ts.push (← `(($d).geo))
  if g.isNone then ts := ts.push (← `(($d).pay))
  `(tactic| as_aux_lemma => mcash $c:optConfig only [$ts,*] unfold
      [Env.delta, Env.guard, Env.margin, Env.dust, half, v,
       Inv.Scale.dust, Inv.Scale.fee, $ds,*])

example : d.v ≤ d.s * d.half := by gpay geometry d
