module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Orchard

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard

open Energy Filter
open scoped Topology Matrix

variable {B : Blocks} {v : Dims B} (O : Orchard v)

/-- Data after shifting in a fixed neighborhood. See `Shift.Fits`. -/
structure Shift where
  radius : ℝ
  r : Form v → O.Stage → O.Term → ℝ
  w : Form v → O.Lane → ℝ
  g : Form v → O.Lane → Form v

namespace Shift

variable {O} (S : O.Shift)

/-- We use a trace ball to be downward closed for positive tests. -/
def dom : Set (Form v) := {X | 0 ≤ X ∧ X.dot 1 ≤ S.radius}

/-- The first variation and stability of terms. We only need the
expansion given at zero shift. -/
structure Terms : Prop where
  radius_pos : 0 < S.radius
  r_zero : S.r 0 = O.r
  ranks {X} : X ∈ S.dom → O.Ranks (S.r X) (S.w X)
  cont_r {i U} : O.Fresh i U → ContinuousOn (fun X => S.r X i U) S.dom
  expansion {i U} : O.Fresh i U → ∀ {D : Form v}, 0 ≤ D →
    Tendsto (fun p : ℝ × Form v => (S.r (p.1 • p.2) i U - O.r i U) / p.1)
      (𝓝[>] 0 ×ˢ 𝓝[Set.Ici 0] D)
      (𝓝 (D.dot (O.d i U)))
  fraction [LinearOrder O.Lane] {X Y} : X ∈ S.dom → Y ∈ S.dom → X ≤ Y →
    ∀ {i U}, O.Fresh i U →
      S.r Y i U ≤ ∑ a, O.grade (S.r X i) U a * (S.w Y a / S.w X a)

/-- The slopes and their variation. -/
structure Lanes : Prop where
  w_zero : S.w 0 = O.w
  g_zero : S.g 0 = O.g
  cont_g (a) : ContinuousOn (fun X => S.g X a) S.dom
  update {X} (p : Probe v) : X ∈ S.dom → X + p.sq ∈ S.dom →
    ∀ a, S.w (X + p.sq) a = S.w X a * (1 + p.sq.dot (S.g X a))
  resolvent {X Y} : X ∈ S.dom → Y ∈ S.dom → ∀ a b,
    (S.g Y a b).mat - (S.g X a b).mat =
      (S.g Y a b).mat * (X b - Y b).mat * (S.g X a b).mat

end Shift

/-- One comparison: target at X, source at `X + [u]/L`. -/
structure Shot (v : Dims B) (b : B) where
  X : Form v
  u : v b → ℝ
  L : ℝ

variable {O} {b : B}

def Shot.src (c : Shot v b) : Form v :=
  c.X + c.L⁻¹ • Form.sq v b c.u

namespace Shift

variable (S : O.Shift)

structure Valid (c : Shot v b) : Prop where
  pos : 0 < c.L
  lt : c.L < 1
  tgt : c.X ∈ S.dom
  src : c.src ∈ S.dom
  test : ∀ a, c.L * S.w c.src a ≤ S.w c.X a

/-- Rank-one transport back. For fixed u, L we can use one extension
simultaneously for all permitted shifts. -/
def Transport : Prop :=
  ∀ (b : B) (u : v b → ℝ) (L : ℝ), 0 < L → L < 1 →
    ∀ {i U}, O.Fresh i U →
    ∃ (j : O.Stage) (V : O.Term), i ≤ j ∧ O.Fresh j V ∧
      ∀ (c : Shot v b), S.Valid c → c.u = u → c.L = L →
      S.r c.X j V = L * S.r c.src i U ∧
      S.r c.X j (U ⊓ V) = S.r c.X j V

/-- Valid comparisons in a given parameter range. -/
structure Range (R : ℝ) (c : Shot v b) : Prop extends S.Valid c where
  le : ‖c.u‖ ≤ R

/-- The statistics m. Each stabilization j below may depend on
*both* comparison endpoints. -/
structure Sync (R : ℝ) (i : O.Stage) (m : Shot v b → O.Term → ℝ) : Prop where
  top {c} : S.Range R c → m c ⊤ = c.L * S.r c.src i ⊤
  lower {c} : S.Range R c → ∀ {U}, O.Fresh i U → c.L * S.r c.src i U ≤ m c U
  target {c₀ c} (a) : S.Range R c₀ → S.Range R c →
    c₀.X = 0 → c.u - c₀.u = (c.X b).mat *ᵥ a →
    c₀.L - c.L = c.X.ev b a a →
    ∃ (j : O.Stage) (P : O.Term), i ≤ j ∧ O.Fresh j P ∧
      ∀ {U}, O.Fresh i U →
        m c₀ U = O.r j (P ⊓ U) ∧ m c U = S.r c.X j (P ⊓ U)
  source {c} (a) (L₀ : ℝ) : S.Range R c →
    0 < L₀ → L₀ < 1 → c.L⁻¹ • c.u = (c.src b).mat *ᵥ a →
    c.L⁻¹ - L₀⁻¹ = c.src.ev b a a →
    ∀ {U}, O.Fresh i U →
      ∃ (j : O.Stage) (V : O.Term), i ≤ j ∧ O.Fresh j V ∧
        O.r j V = O.r i U ∧ O.r j (U ⊓ V) = O.r i U ∧
        m c U ≤ c.L * S.r c.src j V

structure Fits : Prop extends O.Setup, S.Terms, S.Lanes where
  transport : S.Transport
  sync (R : ℝ) (i : O.Stage) (b : B) :
    ∃ m : Shot v b → O.Term → ℝ, S.Sync R i m

end Shift

/-- Full hypothesis for the swing argument. -/
def Good (O : Orchard v) : Prop := ∃ S : O.Shift, S.Fits

end OAI.NumberTheory.BSD.RADCOM.Orchard
