module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.SysImprint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysSeats
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysPanel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Handbook

/-!
# The economics of a junction

Central estimates for use in both the neutral and modulated
systems (ADS janchor, jbelt).

* The balanced part of the readings: a precise onset formula
  and Lipschitz bounds. Think of charging prices according to
  powers rather than amplitudes. Allows quite different actual
  powers, including even zero.
* Adjustments at the Reserve locks.
* A discrepancy solver on the Tanner probes. This will give
  actual digit steps toward paying a jump.

All claims are at a fixed stage and pilot. Based on seats
satisfying the broker's contract and on the prescribed-amplitude
solve. We use the issued measurements (including corrections for
the Tanner measurement); the connection to recognition is handled
in proving the claims, rather than required here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Soft Pod
open Det (Temper Sized ear)
open scoped ZoomCalc.Tablet ComplexConjugate

/-! ## Balanced readings -/

section
variable [Zoom]

abbrev Pod.Row.power {b : Book} (r : Row b) (i : b.Wave) : KC :=
  r.strike (1,i) 0 * r.strike (-1,i) 0

open Classical in
/-- Mask giving the nonempty balanced terms on one side
(shift grade zero). -/
def Book.foil (b : Book) (e : ℤˣ) (d : Degree Empty) (m : Ink b.Wave) : KC :=
  if d.grade .shift = 0 ∧ m ≠ 0 ∧ m.word = 0 ∧ ∀ a ∈ m, b.side a.2 = e then 1 else 0
end

variable [Request] [Design] [Forecast]

section
variable [Zoom]

namespace Book
variable (b : Book) (s : Stage) (G : Rest)

/-- Use our seats and shifts at this station. -/
def scene : Prism s b := ⟨G, b.carrier s G, b.micro s⟩

/-- Balanced readings (at DC for the estimates below). -/
def portion (e : ℤˣ) (cap : ℕ) (r : Row b) : Bill b :=
  ((b.scene s G).brew r).tally cap (b.foil e)

/-- Relative variation of swap. -/
abbrev reaction (v : Ribbon) : b.Wave → KC :=
  b.kappa s G (b.heard s G) (test s G 0 v)

end Book

/-! ### Domain of inputs

We can enlarge from actual powers to powers priced at
`reward` minus a small allowance.
-/

namespace Mint

variable (s : Stage) {b : Book} (e : ℤˣ)

abbrev purse := s.reward e - s.ny (s.v 230.46)
abbrev speed := s.reward e - s.pole .tanPort - s.ny (s.v 230.475)
abbrev reset := s.reward (-1) - s.ny (s.v 230.475)

/-- Allowed inputs for balanced estimates. No wages required on
the opposite side. Uses one common row. -/
structure Range (r : Row b) : Prop where
  valid : ∃ w, r.Valid s w
  dc : r.DC
  thru : r.thru = 0
  power (i) : b.side i = e → Price (purse s e) (r.power i)
  pace (i) : b.side i = e → Price (speed s e) (r.pace i 0)
  core (X) : e = -1 → X ∈ Soft.core s → Price (reset s) (r.reset X)
  global : e = -1 → Price (s.reward (-1) - s.fy (s.v 208)) r.reset
  needle : Price (s.vault - s.fy (s.v 208)) (r.needle 0)

/-- Differences for Lipschitz prices. -/
structure Move (r r' : Row b) (z : ℝ) : Prop where
  power (i) : b.side i = e → Price (purse s e + z) (r.power i - r'.power i)
  pace (i) : b.side i = e → Price (speed s e + z) (r.pace i 0 - r'.pace i 0)
  core (X) : e = -1 → X ∈ Soft.core s →
    Price (reset s + z) (r.reset X - r'.reset X)
  global : e = -1 →
    Price (s.reward (-1) - s.fy (s.v 208) + z) (r.reset - r'.reset)
  needle : Price (s.vault - s.fy (s.v 208) + z) (r.needle 0 - r'.needle 0)

end Mint

/-! ### Onset and error terms -/

namespace Seats

variable (S : Seats) (s : Stage) (G : Rest)
variable (e : ℤˣ) (cap : ℕ) (r : Row S.toBook)

/-- Error from leading prediction for payment divided by power.
Used at **real nonzero** powers (at that leg; the others can be
complex). -/
def payError (a : Atom S.toBook) : KC :=
  (S.portion s G e cap r).pay 0 a / r.power a.2 -
    ((S.bias s G a.2 : KC) + r.pace a.2 0 +
      S.swapRate s G a.2 • r.power (S.bond a.2))

def fluxError (l : S.Wave → K) : KC :=
  (S.portion s G e cap r).ww 0 l -
    ∫ᶻ i, if S.side i = e then r.power i * (l i : KC) else 0 ∂tabZ S.Wave

def omegaError (v : Ribbon) : KC :=
  omega ((S.portion s G e cap r).jump 0) v -
    ∫ᶻ i, if S.side i = e then r.power i * S.response s G v i else 0 ∂tabZ S.Wave

/-- Tested onset uses unordered bonds; here written as a half per leg. -/
def testError (v : Ribbon) : KC :=
  S.tested s G 0 ((S.portion s G e cap r).jump 0) ((S.portion s G e cap r).pay 0) v -
    ∫ᶻ i, if S.side i = e then
      r.power i * (S.response s G v i +
        S.swapRate s G i • (r.power (S.bond i) * S.reaction s G v i / 2))
    else 0 ∂tabZ S.Wave

variable [Temper]

structure Prices : Prop where
  jump :
    Price (s.reward e - s.ny (s.v 230.469)) ((S.portion s G e cap r).jump 0)
  high (a) : a ∉ LowMark s →
    Price (2 * s.reward e - s.fy (s.v 210)) ((S.portion s G e cap r).jump 0 a)
  flux (l) : Rot s S.toBook l →
    Price (2 * s.reward e - s.fy (s.v 210)) (S.fluxError s G e cap r l)
  omega (v) : Det.Eligible s 0 v → Price 0 v →
    Price (2 * s.reward e - s.fy (s.v 210)) (S.omegaError s G e cap r v)
  pay (a) : S.side a.2 = e →
    r.power a.2 ≠ 0 → conj (r.power a.2) = r.power a.2 →
    Price (s.reward e - s.ny (s.v 230.48)) (S.payError s G e cap r a)
  test (v) : Det.Eligible s 0 v → Sized s G 0 v →
    Price (2 * s.reward e - s.ny (s.v 230.48)) (S.testError s G e cap r v)

structure Lipschitz (r' : Row S.toBook) (z : ℝ) : Prop where
  jump :
    Price (s.reward e - s.ny (s.v 230.469) + z)
      ((S.portion s G e cap r).jump 0 - (S.portion s G e cap r').jump 0)
  high (a) : a ∉ LowMark s →
    Price (2 * s.reward e - s.fy (s.v 210) + z)
      ((S.portion s G e cap r).jump 0 a - (S.portion s G e cap r').jump 0 a)
  flux (l) : Rot s S.toBook l →
    Price (2 * s.reward e - s.fy (s.v 210) + z)
      (S.fluxError s G e cap r l - S.fluxError s G e cap r' l)
  omega (v) : Det.Eligible s 0 v → Price 0 v →
    Price (2 * s.reward e - s.fy (s.v 210) + z)
      (S.omegaError s G e cap r v - S.omegaError s G e cap r' v)
  pay (a) : S.side a.2 = e →
    r.power a.2 ≠ 0 → conj (r.power a.2) = r.power a.2 →
    r'.power a.2 ≠ 0 → conj (r'.power a.2) = r'.power a.2 →
    Price (s.reward e - s.ny (s.v 230.48) + z)
      (S.payError s G e cap r a - S.payError s G e cap r' a)
  test (v) : Det.Eligible s 0 v → Sized s G 0 v →
    Price (2 * s.reward e - s.ny (s.v 230.48) + z)
      (S.testError s G e cap r v - S.testError s G e cap r' v)

end Seats

namespace Seats
variable (S : Seats) (s : Stage) (G : Rest) [Temper]

structure PriceList : Prop where
  prices {e cap r} : 10 ≤ cap → cap ≤ s.shelves →
    Mint.Range s e r → S.Prices s G e cap r
  lip {e cap r r' z} : 10 ≤ cap → cap ≤ s.shelves →
    Mint.Range s e r → Mint.Range s e r' →
    Mint.Move s e r r' z → S.Lipschitz s G e cap r r' z

end Seats

/-! ## Adjustments -/

namespace Album

variable (a : Album) (s : Stage) (G : Rest)

/-- Product of nominal amplitudes. -/
def nominal (w : Word a.Wave) : K :=
  (w.ink.map (fun i => a.amp i.2)).prod

/-- Jump column from the whole lock, both orientations. -/
def column (h : a.Lock) : Ribbon :=
  let m := (a.lock h).ink
  let T := (a.scene s G).brew (sandbox a.toBook 0)
  a.nominal (a.lock h) •
    (T.jump (waves a.toBook m) m 0 + T.jump (waves a.toBook m.flip) m.flip 0)

/-- Packet on Reserve columns. -/
def packet (x : a.Lock → K) : Ribbon :=
  fun n => ∫ᶻ h, if a.lockTeam h = .reserve then x h • a.column s G h n else 0 ∂tabZ a.Lock

/-- Can jitter the signs of Reserve locks to give zero above a certain
cutoff (in the low marks); can pay any error there at the vault
rate. -/
structure Adjust (z : Zed) : Prop where
  jitter : ∃ x : a.Lock → K, Lifts x ∧
    (∀ h, Price (s.ny (s.v 230.214)) (|x h| - 1)) ∧
    ∀ n ∈ LowMark s, z < |n.key| → a.packet s G x n = 0
  pay {y : Ribbon} {p} : Padded y → keep s 0 y = y → conjR y = y → revR y = y →
    Price p y → ∃ x : a.Lock → K, Lifts x ∧ Price (p - s.vault) x ∧
      ∀ n ∈ LowMark s, z < |n.key| → a.packet s G x n = y n

end Album

/-! ## Tanner decoding -/

namespace Book

/-- Switch off the microscopic adjustment when calibrating locks. -/
abbrev booth (b : Book) (s : Stage) (G : Rest) : Prism s b :=
  { b.scene s G with delta := 0 }

abbrev instrument (b : Book) (s : Stage) (G : Rest) : Det.Input b :=
  (b.booth s G).input (b.scene s G)

end Book

namespace Album

variable (a : Album) (s : Stage) (G : Rest) (k : a.Net)

/-- Decoded payoff on an upward tone, measured on test ribbons.
The DC reading is for real ribbons only; it includes the opposite
orientation as well. `instrument` uses calibrated locks. -/
def payoff (l : ℕ) (d : a.Probe → Fin 4) (i : Beat) (v : Ribbon) : KC :=
  let z := ∫ᶻ p,
    if a.layer p = l ∧ a.tone p = i then
      KC.I ^ (d p).val *
        (a.nominal (a.probe p) • Det.Tanner.signal a k s G (a.instrument s G) p v)
    else 0 ∂tabZ a.Probe
  if i = 0 then 2 * (z.re : KC) else z

variable [Temper]

/-- Decode for the low coordinates. All prices are tested on the panel. -/
def Decode : Prop :=
  ∀ {l} {y : Beat → Ribbon}, Rows y Set.univ →
    (∀ i, s.Need l i → Padded (y i)) →
    conjR (y 0) = y 0 →
    (∀ i v, s.Need l i → Panel s G i v →
      Price (s.digit l - 0.89 * Det.repFee s) (omega (y i) v)) →
    ∃ d, Lifts d ∧ ∀ i v, s.Need l i → Panel s G i v →
      Price (s.digit l - 0.6 * Det.repFee s) (a.payoff s G k l d i v - omega (y i) v)

end Album

/-! ## The economic contract -/

namespace Seats

variable [Temper]
variable (S : Seats) (s : Stage) (G : Rest) (t : Anchor.Step)

/-- Fees at locks and probe activations for the final step. -/
structure Fees : Prop where
  /-- Unit locks actually ring at ordinary price up to a small allowance. -/
  charge (h) :
    Price (-(s.fy 1)) ((S.instrument s G).j h) ∧
    Low (s.fy 1) ((S.instrument s G).j h)
  dim (h v) : Det.Eligible s 0 v → Sized s G 0 v →
    Price (-s.ny (s.v 230.461))
      ((S.instrument s G).t h (Det.dimmer v) / (S.instrument s G).j h)
  lock (h v) : Det.Eligible s 0 v → Sized s G 0 v →
    Price (-s.ny (s.v 230.461))
      ((S.instrument s G).t h v / (S.instrument s G).j h)
  probe (p) :
    Price (s.digit (S.layer p) - s.ny (s.v 230.20))
      (S.nominal (S.probe p) • (S.instrument s G).jP p)
  probe_test (p v) : Det.Eligible s (ear (S.tone p)) v →
    Sized s G (ear (S.tone p)) v →
    Price (s.digit (S.layer p) - s.ny (s.v 230.461))
      (S.nominal (S.probe p) • (S.instrument s G).tP p v)

/-- Benefits of ready seats. -/
structure Benefits [Casting] : Prop extends PriceList S s G where
  valid : (S.scene s G).Valid
  noSlow : (S.scene s G).NoSlow
  booth_valid : (S.booth s G).Valid
  renders : (S.instrument s G).Renders s G
  lifts_reaction (v) : Det.Eligible s 0 v → Lifts (S.reaction s G v)
  bond_reaction (v i) : S.reaction s G v (S.bond i) = S.reaction s G v i
  conj_reaction (v i) : Det.Eligible s 0 v → conjR v = v →
    conj (S.reaction s G v i) = S.reaction s G v i
  conj_response (v i) : Det.Eligible s 0 v → conjR v = v →
    conj (S.response s G v i) = S.response s G v i
  price_reaction (v) : Det.Eligible s 0 v → Sized s G 0 v →
    Price (-s.ny (s.v 230.46)) (S.reaction s G v)
  price_response (v) : Det.Eligible s 0 v → Sized s G 0 v →
    Price (Det.inkPrice s - s.ny (s.v 230.39)) (S.response s G v)

  adjust : t ≠ .solo → ∀ {w z}, Thin s G w → w ≤ s.fy s.b' →
    (∀ a : Soft.Mark, z < |a.key| → ¬Price (-w) a.key.val) →
    S.Adjust s G z
  fees : t = .tanner → S.Fees s G
  lifts_signal : t = .tanner → ∀ {k}, S.Chair s k → k.Valid s →
    ∀ {i v}, Det.Eligible s (ear i) v →
      LiftsOn (fun p => Det.Tanner.signal S.toAlbum k s G (S.instrument s G) p v)
        {p | S.tone p = i}
  decode : t = .tanner → ∀ {k}, S.Chair s k → k.Valid s → S.Decode s G k

end Seats
end

class MintTheory [Temper] [Casting] : Prop where
  benefit [Zoom] {s : Stage} {G t} {S : Seats} :
    S.Ready s G t → s.Valid → Calm s G → S.Benefits s G t

  panel_price [Zoom] {s : Stage} {G i y p} :
    s.Valid → Calm s G → Tick s i → Padded y → keep s i y = y →
    (∀ v, Panel s G i v → Price p (omega y v)) →
    ∀ a ∈ LowMark s, Price (p - s.fy (s.v 230.20)) (y a)

namespace Seats.Ready
export MintTheory (benefit)
end Seats.Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
