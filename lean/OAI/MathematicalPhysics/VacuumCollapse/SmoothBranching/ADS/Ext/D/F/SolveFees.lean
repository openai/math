module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutGateway
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BJetBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year

/-!
# Low emission control: tags and weights

Cf. ADS `demit`: price choice, source packets, weight for solving the return
equations.

Each call to the low station uses an auxiliary formal series. Its
**variables** include
* tokens for the stationary change, the launch ports, and ingress,
* stamps from wave restoration (an abstract `σ`, to specialize to the silent
  studio stamps).
This grading is distinct from **labels** of packets (cf. `Wave.Ingress`).

A token can pay for many different waves; it is shared among the
catalogue and makes no distinction between signs. Crucially:
* A glider-primary token cannot be spent to launch E (meridional carrier)
  payments. Conversely, a short ray (D) launching such a payment cannot pay
  for any primary power via the half-belt `load` constraint.
* D tokens do distinguish leg positions. This allows us to extract the
  leading coefficients: full transactions, with the right glider-primary
  count.

We put an additive cash value (`Fees.bill`) on the multiindex; this and the
occupancy rules will imply harmonic price bounds. Near marginal corners,
one also needs a clean calculation which incurs **no** fee per additional
primary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

namespace Chance

variable (c : Chance)

abbrev legs (_c : Chance) := 2 * ADS.c 26

def mark : Fin c.legs :=
  ⟨0, by
    have h := c.m.pos (q := 26) (by decide)
    rw [c.m.agree (by decide)] at h
    exact Nat.mul_pos (by decide) h⟩

abbrev vest := c.m.v 241.35 + 1

/-- Idle leg of detuner. -/
abbrev pd : ℝ := c.f * c.m.v 232.1

/-- Mark of detuner (uses bias precision). -/
abbrev detCash : ℝ := c.f * c.m.v 232.2

/-- Primary. -/
abbrev p0 : ℝ := c.f * c.m.v 232.3

/-- Connector. -/
abbrev linkCash : ℝ := c.f * c.m.v 232.7

/-- Minimum charge per letter, i.e. per unit of E multiplicity in
the payment `code` (before glider tolls). -/
abbrev noteCash : ℝ := c.linkCash / 2

/-- Stationary change (below ingress hypothesis). -/
abbrev fixedCash : ℝ := c.f * c.m.v 224

/-- Per unit of ingress (one plus harmonic index). -/
abbrev incomeCash : ℝ := (c.f * c.m.v 233) / 10

/-- Price loss allowed per token. -/
abbrev tokenTax : ℝ := c.f * ADS.c 200

/-- Small extra charge in the primary reference (for bounded total twist). -/
abbrev twistFee : ℝ := c.f / c.m.v 243

/-- Primary launch reference **before** paying the token. -/
def primer : K :=
  mon c.twistFee * mon (-c.ω) / (c.brass * c.dSlope ^ 3)

end Chance

/-- The mark position uses `dt` (detuner) or `dart` (emitter, also prescribing
a positive harmonic). `idle mark` is not used. -/
inductive Token (c : Chance) where
  | stat
  | dt (j : Fin c.legs)
  | idle (j : Fin c.legs)
  | dart (n : Fin c.banner)
  | pin
  | trace
  | income (n : Fin c.vest)
deriving DecidableEq, Fintype

variable {c : Chance}

namespace Token

/-- The probed background (stationary, detuning idle only). -/
def det : Token c → Prop
  | .stat => True
  | .dt j => j ≠ c.mark
  | _ => False

/-- Leg position, for D tokens. -/
def leg : Token c → Option (Fin c.legs)
  | .dt j => some j
  | .idle j => some j
  | .dart _ => some c.mark
  | _ => none

/-- Token price without tax. -/
def gross : Token c → ℝ
  | .stat => c.fixedCash
  | .dt j => if j = c.mark then c.detCash else c.pd
  | .idle _ => 10 * c.p0
  | .dart n => c.linkCash / 10 + (n.val + 1 : ℕ) * c.noteCash
  | .pin => c.p0
  | .trace => c.linkCash
  | .income n => (n.val + 1 : ℕ) * c.incomeCash

/-- Allowance for E multiplicity in the code. -/
def letters : Token c → ℕ
  | .dart n => n.val + 1
  | .trace => 1
  | .income n => n.val
  | _ => 0

/-- Allowance for half-belt load. -/
def load : Token c → ℕ
  | .pin => 1
  | .trace => 2 * c.singers
  | .income n => 2 * c.singers * n.val
  | _ => 0

end Token

/-- Assign a token for each leaf (both signs). -/
def Press.token (p : Press) (l : p.Leaf) : Token p.c :=
  match l.1 with
  | .inl _ => .dt l.2
  | .inr (a, _) =>
    if l.2 = p.register.mark then .dart (p.aim a).2 else .idle l.2

theorem Press.token_leg (p : Press) (l : p.Leaf) : (p.token l).leg = some l.2 := by
  rcases l with ⟨τ, j⟩
  rcases τ with d | ⟨a, b⟩
  · rfl
  unfold Press.token
  dsimp only
  split_ifs with h
  · subst j; rfl
  · rfl

namespace Fees

abbrev Index (c : Chance) (σ : Type) := MI (Token c ⊕ σ)

variable {σ : Type}

def token (t : Token c) : Index c σ := MI.basis (.inl t)

abbrev pins (d : Index c σ) : ℕ := d (.inl .pin)

abbrev traces (d : Index c σ) : ℕ := d (.inl .trace)

/-- Through these degrees only bare (no restoration wave) calculation is used. -/
def Clean (d : Index c σ) : Prop := ∀ i, d (.inr i) = 0

def Uses (p : Token c → Prop) (d : Index c σ) : Prop :=
  Clean d ∧ ∀ i, d (.inl i) ≠ 0 → p i

/-- Background (probed). -/
def Det : Index c σ → Prop := Uses Token.det

/-- Probe insertion. -/
def Probe (d : Index c σ) : Prop :=
  ∃ e, Det e ∧ d = token .pin + e

/-- Full detuner transaction with one primary. -/
def dDt : Index c σ
  | .inl (.dt _) | .inl .pin => 1
  | _ => 0

/-- Full emitter transaction at harmonic `n.val+1`, with `k` primaries. -/
def dEm (n : Fin c.banner) (k : ℕ) : Index c σ
  | .inl (.idle j) => if j = c.mark then 0 else 1
  | .inl (.dart r) => if r = n then 1 else 0
  | .inl .pin => k
  | _ => 0

section Supports
variable {d d' : Index c σ}

theorem Clean.add (h : Clean d) (h' : Clean d') : Clean (d + d') :=
  fun i => by rw [Pi.add_apply, h, h', add_zero]

theorem Clean.mono (h : Clean d) (hle : d' ≤ d) : Clean d' :=
  fun i => Nat.eq_zero_of_le_zero ((hle _).trans_eq (h i))

variable {p : Token c → Prop}

theorem Uses.clean (h : Uses p d) : Clean d := h.1

theorem Uses.mono (h : Uses p d) (hle : d' ≤ d) : Uses p d' :=
  ⟨h.1.mono hle, fun _ hi =>
    h.2 _ (Nat.ne_of_gt ((Nat.pos_of_ne_zero hi).trans_le (hle _)))⟩

theorem Uses.add (h : Uses p d) (h' : Uses p d') : Uses p (d + d') := by
  refine ⟨h.1.add h'.1, fun i hi => ?_⟩
  by_cases hz : d (.inl i) = 0
  · exact h'.2 _ (by simpa only [Pi.add_apply, hz, zero_add] using hi)
  · exact h.2 _ hz

theorem clean_token (t : Token c) : Clean (σ := σ) (token t) :=
  fun _ => MI.basis_ne (by simp)

end Supports

open Classical in
/-- Price for stamp tags. `z` is the **next** year. -/
def stampFee (z : Year) (txn : Set σ) (i : σ) : ℝ :=
  if i ∈ txn then 0.993 * z.p 0 else 0.9 * z.cheap 0

variable [Finite σ]

/-- Budget charged, after tax. -/
def bill (z : Year) (txn : Set σ) : Index c σ → ℝ :=
  MI.weight (Sum.elim (fun t => t.gross - c.tokenTax) (stampFee z txn))

/-- Clean gross token price, or token part of a loaded degree. -/
def gross : Index c σ → ℝ :=
  MI.weight (Sum.elim Token.gross 0)

/-- Clean sharp charge (used for pure E seals): no loss for primaries. -/
def sharp : Index c σ → ℝ :=
  MI.weight (Sum.elim (fun t => t.gross - if t = .pin then 0 else c.tokenTax) 0)

def payload (d : Index c σ) : ℕ := d.size * c.m.v 241.35

def letters : Index c σ → ℕ := MI.weight (Sum.elim Token.letters 0)
def load : Index c σ → ℕ := MI.weight (Sum.elim Token.load 0)

theorem payload_zero : payload (0 : Index c σ) = 0 := by simp [payload]

theorem payload_add (d d' : Index c σ) :
    payload (d + d') = payload d + payload d' := by
  rw [payload, MI.size_add, add_mul]
  rfl

theorem payload_token (t : Token c) :
    payload (σ := σ) (token t) = c.m.v 241.35 := by simp [payload, token]

theorem gross_zero : gross (0 : Index c σ) = 0 := MI.weight_zero _

theorem gross_add (d d' : Index c σ) :
    gross (d + d') = gross d + gross d' := MI.weight_add ..

theorem gross_token (t : Token c) :
    gross (σ := σ) (token t) = t.gross := by
  rw [gross, token, MI.weight_basis]
  rfl

theorem sharp_zero : sharp (0 : Index c σ) = 0 := MI.weight_zero _

theorem sharp_add (d d' : Index c σ) :
    sharp (d + d') = sharp d + sharp d' := MI.weight_add ..

theorem sharp_token (t : Token c) :
    sharp (σ := σ) (token t) = t.gross - (if t = .pin then 0 else c.tokenTax) := by
  rw [sharp, token, MI.weight_basis]
  rfl

theorem letters_zero : letters (0 : Index c σ) = 0 := MI.weight_zero _

theorem letters_add (d d' : Index c σ) :
    letters (d + d') = letters d + letters d' := MI.weight_add ..

theorem letters_token (t : Token c) :
    letters (σ := σ) (token t) = t.letters := by
  rw [letters, token, MI.weight_basis]
  rfl

theorem load_zero : load (0 : Index c σ) = 0 := MI.weight_zero _

theorem load_add (d d' : Index c σ) :
    load (d + d') = load d + load d' := MI.weight_add ..

theorem load_token (t : Token c) :
    load (σ := σ) (token t) = t.load := by
  rw [load, token, MI.weight_basis]
  rfl

variable (z : Year) (txn : Set σ)

theorem bill_zero : bill z txn (0 : Index c σ) = 0 := MI.weight_zero _

theorem bill_add (d d' : Index c σ) :
    bill z txn (d + d') = bill z txn d + bill z txn d' := MI.weight_add ..

theorem bill_token (t : Token c) :
    bill z txn (token t) = t.gross - c.tokenTax := by
  rw [bill, token, MI.weight_basis]
  rfl

end Fees

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
