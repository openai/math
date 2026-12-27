module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Buys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Cash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SPlace

/-!
# Uniform finite bounds: interface

For a fixed coefficient system, widths b and short time scale L,
an index i controls an axis bound n(i) and a pool of windows; the
fee may be chosen growing polynomially with n. Here are the receipts
we need this one fee to cover, namely

* clearance threshold (cash), coefficient of the cost estimate;
* split fee, the binary-cut loss;
* transfer fee. The conclusion here is *after* separating connector
  colours; we formulate as an elimination principle, to have the
  guard information right where needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket

open Common Raw Stars P4 P2 _root_.CategoryTheory CategoryTheory

variable (S : Finset Nat.Primes) (d : ℝ)

/-- Uniform depth as pole. -/
def ticket : Wide.Pole (Place ℚ) :=
  Finsupp.indicator (Splaces ℚ S).toFinite.toFinset (fun _ _ => -d)

variable {S}

lemma ticket_eq {v} (h : v ∈ Splaces ℚ S) : ticket S d v = -d := by
  classical simp [ticket,Finsupp.indicator_apply,h]

lemma ticket_supp {v} (h : v ∉ Splaces ℚ S) : ticket S d v = 0 := by
  classical simp [ticket,Finsupp.indicator_apply,h]

variable (S)

lemma ticket_le {d e} (h : d ≤ e) : ticket S e ≤ ticket S d := by
  intro v; by_cases p : v ∈ Splaces ℚ S
  · rw [ticket_eq _ p, ticket_eq _ p]; exact neg_le_neg h
  · rw [ticket_supp _ p, ticket_supp _ p]

lemma ticket_deg : Wide.deg (ticket S d) = Nat.card (SPlace ℚ S) * (-d) := by
  simp [Wide.deg,ticket,Set.ncard_eq_toFinset_card _ (Splaces ℚ S).toFinite]

variable (M : FRep (GalS ℚ S))

/-- Uncoloured. -/
abbrev white (w : Window) : Spoke := fun _ => w

/-- Guard condition for binary detection from T at depth d, detecting by L,R
at depth e with middle given by profile balance. -/
def Fork (T L R : Spoke) (d e : ℝ) : Prop :=
  Guards (.ofSeam (T.profile - L.profile)) (.ofSeam (T.profile - R.profile))
    (Pole.uniform (ticket S d - ticket S e))

structure Dye (x : Window) (w : Spoke) : Prop where
  le : w ≤ white x
  hue : (Node.glob S).Hue w

def Alone (w : Spoke) : Prop :=
  ∃ f, ∀ g : G, w g ≠ 0 → M.spin (GalS.proj ℚ S (g⁻¹)) = f

/-- Detection after painting the receiving connector. Read as follows.
Suppose we detect vanishing ("quiet") after dyeing this window alone:
we already know quietness for monochrome dyes wherever readable from
the given sending depth by a direct single guard, and empty-middle forks close quietness
under recombination (going down in depth). Then we know quietness of
the undyed window at the quoted net depth. -/
def Blends (x : Window) (d e : ℝ) : Prop :=
  ∀ quiet : Spoke → ℝ → Prop,
  (∀ w q, Dye S x w → Alone S M w →
    (∀ v, w.Buys v (ticket S d v) (ticket S q v)) → quiet w q) →
  (∀ w l r p q, Dye S x w → Dye S x l → Dye S x r →
    w = l + r → e ≤ p → p ≤ q → Fork S w l r p q → quiet l q → quiet r q → quiet w p) →
  quiet (white x) e

/-- Budget on a pool of test windows. -/
structure Wallet (b L : ℝ) (n : ℕ) (pool : Set Window) (fee : ℝ) : Prop where
  one : 1 ≤ fee
  large : b ≤ fee
  zero : 0 ∈ pool
  cash (x : Window) (hx : x ∈ pool) : b + (white x).cash 1 b * n ≤ fee
  absorb : Real.log (Nat.card M.obj) * ((1 + (Nat.card (SPlace ℚ S) : ℝ)) / b) ≤ fee
  split (m a b : Window) (s : ShortWind L (white (m + a + b)))
    (t : m + a + b ∈ pool) (l : m + a ∈ pool) (r : m + b ∈ pool)
    (sep : Disjoint (tsupport a) (tsupport b)) (d : ℝ) :
    Fork S (white (m + a + b)) (white (m + a)) (white (m + b)) d (d + fee)
  crossing (x : Window) (hx : x ∈ pool) (s : ShortWind L (white x))
    (live : ∃ t, 0 < x t) (d e : ℝ) (he : fee ≤ e)
    (cost : ∀ t : ℝ, 0 < x t → Real.exp (-t) * e + fee ≤ d) :
    Blends S M x d e

namespace Gear

abbrev Funds (g : Gear) (fee : ℝ) (pool : Set Window) :=
  Wallet g.S g.M g.b g.L g.V.card pool fee

end Gear

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
