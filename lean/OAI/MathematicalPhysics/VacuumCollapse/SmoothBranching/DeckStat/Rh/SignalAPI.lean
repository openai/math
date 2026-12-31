module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Physical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Gamble
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Cells
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairBase

/-!
# Statistical preparation calculus

The slice algebra used at the weld. The inputs are **tapes** of prepared
statistical fields as in Rh. A signal is a (real scalar) field having some
order-zero principal symbol row, relative to an input tape. The API
asserts:

* basic bounds;
* closure under some order-zero pseudodifferential operators, with
  principal-symbol rule;
* quadratic conversions: paying one smoothing on an input, or smoothing
  output after subtracting a principal-symbol mean;
* signals themselves are jointly prepared, with covariance symbol given
  by the signal symbol rows applied to the tape covariance.

This is for analytic identities and estimates, not a programming model:
the operation symbols needn't be the literal symbols of the operators,
and there is no claim of uniqueness even restricting to the range of the
covariance. A single scalar-output signal is already adaptive: think
"may change the response by an incoherent Z term, a small open A term,
or a remainder."

Symbols use actual frequency; in applications we test on plane profiles.
All the rules apply within one session. The refined event may of course
depend on the operations, but the rules close under finite use, even if
we access more than one tape (NB separate principal symbols/covariances).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open scoped FastInstances Matrix ComplexConjugate
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix
open Ultra Micro Stat Stat.Rf Filter

section
variable [Freq]
local notation "N" => Freq.N

/-- Noise bundled to avoid ambiguity in internal evaluations. -/
structure Toss where
  dice : Family Dice

structure Session where
  s : ℝ
  lower : 0.505 < s
  upper : s ≤ 0.52
  Z : Set (Family Dice)
  freq : ∃ᶠ ω in odds, ω ∈ Z

/-- Success filter on the noise. The event Z on which we work can be
external; it will include some choices of parameters. -/
def Session.hp (S : Session) := (odds ⊓ principal S.Z).map Toss.mk

namespace Session

variable (S : Session)

instance : CountableInterFilter S.hp := by unfold hp; infer_instance

instance : S.hp.NeBot :=
  (frequently_mem_iff_neBot.mp S.freq).map _

theorem dice : Tendsto Toss.dice S.hp odds :=
  fun _ ht => (inf_le_left (b := principal S.Z)) ht

theorem frequently {p : Toss → Prop} (h : ∀ᶠ ω in S.hp, p ω) :
    ∃ᶠ δ in odds, δ ∈ S.Z ∧ p ⟨δ⟩ :=
  (S.freq.and_eventually (eventually_inf_principal.mp h)).mono fun _ h => ⟨h.1,h.2 h.1⟩

end Session

/-! ## Tapes and preparation -/

abbrev Clips (I : Type) := Family (Blocks I NoiseSlot)
abbrev Spect (I : Type) := Hy (MSym 3 I I)

variable {I : Type} [Fintype I]

/-- Open batch of seeds (uniform in parameter). -/
structure Batch (I : Type) where
  Param : Hy Type
  test : Testable Param
  clips : Family (Param → Blocks I NoiseSlot)
  seed : Seed clips

/-- Legitimacy of a clip for a particular throw of the noise. -/
structure Admits (b : Batch I) (q : Spect I) (ω : Toss) (f : Clips I) : Prop where
  performed : ∃ p : Family b.Param, Ev (b.clips p = f)
  match_ : Match q (f .a)
  cross : InsertOK (f .a) (hSingle ω.dice f)
  small : OBall sharp 1 (Function.uncurry (f .v1)) N⁻¹

structure Tape (I : Type) where
  run : Toss → Clips I
  q : Spect I

def Tape.read (T : Tape I) (i : I) (ω : Toss) : Stage ℝ :=
  fun x => (vsynth (value ω.dice (T.run ω)) x i).re

structure Sound (S : Session) (T : Tape I) : Prop where
  rapid : RapidSym 0 T.q
  hard : Ev (∀ x ξ, eucl ξ ≤ 4 → T.q (x,ξ) = 0)
  herm : Ev (∀ z, (T.q z)ᴴ = T.q z)
  reality : Ev (∀ x ξ i j, T.q (x,-ξ) i j = conj (T.q (x,ξ) i j))
  cert : ∃ b, ∀ᶠ ω in S.hp, Admits b T.q ω (T.run ω)

/-- A family (indexed by noise) is itself prepared from some open seed
batch with the given spectrum, up to a paid remainder (here we assert
only the error size; activeness is seen separately). -/
def Ready (S : Session) (q : Spect I) (ξ : Toss → Hy (FSeq 3 I)) : Prop :=
  ∃ b, ∀ᶠ ω in S.hp, ∃ f : Clips I, Admits b q ω f ∧
    OBall sharp (vsob S.s) (ξ ω - value ω.dice f) N⁻¹

/-! ## Calculus -/

abbrev Shot (E : Type) := Toss → Stage E
abbrev Out := PS 3 → ℂ
abbrev Row (I : Type) := PS 3 → I → ℂ

structure Valid (a : Hy Out) : Prop where
  order : Symb sharp 1 0 0 a
  reality : Ev (∀ x ξ, a (x,-ξ) = conj (a (x,ξ)))

def ValidRow (m : Hy (Row I)) : Prop :=
  ∀ i, Valid (fun z => m z i)

def coord (i : I) : Row I :=
  open Classical in fun _ j => if i = j then 1 else 0

def scale (a : Out) (m : Row I) : Row I :=
  fun z => a z • m z

def intensity (q : MSym 3 I I) (m n : Row I) : Out :=
  fun z => ∑ i, ∑ j, m z i * q z i j * conj (n z j)

/-- Principal mean of a product, using volume-normalized covariance. -/
def tone (r : ℝ) (q : MSym 3 I I) (m n : Row I) (x : V 3) : ℝ :=
  ((2 * Real.pi * r)^3)⁻¹ * (∫ ξ, intensity q m n (x,ξ)).re

def drift (a : ℝ) : Op (Λ 3) (Λ 3) :=
  diagOp fun k => (brk (freq k) ^ a : ℝ)

/-- Gain a derivative (Bessel potential). -/
def lighter {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : (V 3 → E) →ₗ[ℝ] V 3 → E :=
  Physical.lift (drift (-1))

def rSymbol (i : Fin 3) : Out :=
  fun z => Complex.I * (Real.smoothTransition (eucl z.2 - 1) * z.2 i / eucl z.2 : ℝ)

/-- Rules for a given sound tape. -/
structure Rules (S : Session) (T : Tape I)
    (emit : Hy Out → Shot ℝ → Shot ℝ)
    (Blur : Shot ℝ → Prop)
    (Reads : Shot ℝ → Hy (Row I) → Prop) : Prop where
  valid {y : Shot ℝ} {m : Hy (Row I)} : Reads y m → ValidRow m
  congr {y : Shot ℝ} {y' : Shot ℝ} {m : Hy (Row I)} {m' : Hy (Row I)} :
    Reads y m → (∀ᶠ ω in S.hp, Ev (y ω = y' ω)) → Ev (m = m') → Reads y' m'
  add {y z : Shot ℝ} {m n : Hy (Row I)} : Reads y m → Reads z n →
    Reads (fun ω => y ω + z ω) (m + n)
  mul {y : Shot ℝ} {m : Hy (Row I)} {c : Stage ℝ} : Reads y m → Macro c 1 →
    Reads (fun ω => c * y ω) (scale (fun z => c z.1) m)
  blur {y : Shot ℝ} : Reads y 0 ↔ Blur y
  paid {y : Shot ℝ} : (∀ᶠ ω in S.hp, Paid S.s (y ω)) → Blur y

  begin (i) : Reads (T.read i) (coord i)
  end_chart {J : Type} [Fintype J] {ys : Shot (J → ℝ)} {a : Hy (MSym 3 I J)} :
    (∀ j, Reads (fun ω => fun x => ys ω x j) (fun z => a z j)) →
    Ready S (fun z => a z * T.q z * (a z)ᴴ)
      (fun ω => vanalyze (fun x j => ys ω x j))

  play {y : Shot ℝ} {m : Hy (Row I)} {a : Hy Out} : Reads y m → Valid a →
    Reads (emit a y) (scale a m)
  light {y : Shot ℝ} {m : Hy (Row I)} : Reads y m → Blur (fun ω => lighter (y ω))
  grad {y : Shot ℝ} {m : Hy (Row I)} : Reads y m → ∀ i,
    Reads (fun ω => pd i (lighter (y ω))) (scale (rSymbol i) m)

  in_light {y z : Shot ℝ} {m n : Hy (Row I)} : Reads y m → Reads z n →
    Blur (fun ω => y ω * lighter (z ω))
  out_light {y z : Shot ℝ} {m n : Hy (Row I)} : Reads y m → Reads z n →
    Blur (fun ω => lighter (y ω * z ω - tone N T.q m n))

  integrable {m n : Hy (Row I)} : ValidRow m → ValidRow n →
    Ev (∀ x, MeasureTheory.Integrable (fun ξ => intensity T.q m n (x,ξ)))
  macro_tone {m n : Hy (Row I)} : ValidRow m → ValidRow n → Macro (tone N T.q m n) 1
  wide {y : Shot ℝ} {m : Hy (Row I)} : Reads y m →
    ∀ᶠ ω in S.hp, Wide (y ω) 1 ∧ Wide (lighter (y ω)) N⁻¹
  thin {y : Shot ℝ} : Blur y → ∀ᶠ ω in S.hp, Paid (S.s - 1) (y ω)
  product {y z : Shot ℝ} {m : Hy (Row I)} : Reads y m → Blur z →
    ∀ᶠ ω in S.hp, Paid (S.s - 1) (y ω * z ω)

structure Codec (S : Session) where
  emit : Hy Out → Shot ℝ → Shot ℝ
  Blur : Shot ℝ → Prop
  Reads {I : Type} [Fintype I] : Tape I → Shot ℝ → Hy (Row I) → Prop
  rules {I : Type} [Fintype I] {T : Tape I} :
    Sound S T → Rules S T emit Blur (Reads T)

end

class SignalAPI : Prop where
  get_codec [Freq] [Later] (S : Session) : Nonempty (Codec S)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh
