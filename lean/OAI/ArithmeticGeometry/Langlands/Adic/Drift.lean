module

public import OAI.NumberTheory.Langlands.Tower.Jensen
public import OAI.ArithmeticGeometry.Langlands.Adic.SharpClose

/-!
# Dynamic experiments

This small interface is used at both sides of our Jensen comparisons.
`Drift` records a tower and an analytic family of embeddings of Cp-tilt.
`Match` means agreement (to precision) between the tilt embedding and
an actual Galois element, with a Frobenius correction.
`Trial` is one experiment, comprising a positive weight on the
terminal samples in a Jensen comparison to the center, with both
ends matched.

Used for weighted traces, rational effectivity and periods in P7.
For the first two the degrees are zero.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Adic

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime]

local notation "C♭" => Tilt p (Cp p)

set_option backward.isDefEq.respectTransparency.types false in
variable (p) in
structure Drift where
  S : Set (Cp p)
  T : Tower (Cp p) S
  y : T.X → C♭ →+* C♭
  int (x : T.X) (b : C♭) (hb : ‖b‖ ≤ 1) : ‖y x b‖ ≤ 1
  fixed (x : T.X) (b : C♭) (n : ℕ) (hn : 0 < n)
    (hb : b ^ (p ^ n) = b) : y x b = b
  analytic (b : C♭) (hb : ‖b‖ ≤ 1) :
    (fun x => (y x b).sharp) ∈ T.R

namespace Drift

variable (d : Drift p)

/-- The tilt embedding corrected by Frobenius. -/
def twist (x : d.T.X) (j : ℕ) : C♭ →+* C♭ :=
  (iterateFrobenius C♭ p j).comp (d.y x)

theorem twist_apply (x : d.T.X) (j : ℕ) (b : C♭) :
    d.twist x j b = d.y x b ^ (p ^ j) :=
  rfl

@[simp] theorem twist_zero (x : d.T.X) : d.twist x 0 = d.y x := by
  apply RingHom.ext
  intro b
  simp [twist_apply]

/-- Agreement of tilt-motion with Galois up to specified precision. -/
structure Match (x : d.T.X) (j : ℕ) (g : Gp p) (contact : ℝ) : Prop where
  norm (b : C♭) : ‖d.twist x j b‖ = ‖b‖
  close : SharpClose (d.twist x j) g contact

structure Trial where
  c : d.T.X
  U : Set d.T.X
  denom : ℕ
  denom_ge : 2 ≤ denom
  compact : IsCompact U
  jensen : d.T.HasJensen c U (denom : ℝ)⁻¹
  contact : ℝ
  contact_pos : 0 < contact
  dc : ℕ
  dt : ℕ
  gc : Gp p
  gt : U → Gp p
  match_c : d.Match c dc gc contact
  match_t (x : U) : d.Match x.val dt (gt x) contact

end Drift

end OAI.ArithmeticGeometry.Langlands.Adic
