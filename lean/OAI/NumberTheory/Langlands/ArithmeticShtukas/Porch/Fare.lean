module

public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.ATBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Kiosk

/-!
# Posting through an unlimited category

To post ratios, we display both sides in a common Ac with unbounded
lengths, so even ambient objects can be displayed. For moving the
ledger we restrict this posting category to the atrium. The whole
reader (not just the objects in a motion) is carried over.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Porch

open scoped Ac
open LatticeModifications Coat

variable {C D T : Ac.{0}} [Abel C] [Abel D] [Abel T]
  [EMeasured C] [EMeasured D] [Measured T]

/-- Level posting on a category of finite lengths into a category
of possibly infinite lengths. -/
structure Fare (f : AF T C) : Prop where
  exact : f.Exact
  size (x : T) : elen C (f x) = ENNReal.ofReal (len T x)

namespace Fare

variable {f : AF T C}

theorem incl : Fare (foyer C).incl where
  exact := (foyer C).incl_exact
  size x := (ENNReal.ofReal_toReal x.2).symm

theorem via (h : Fare f) {g : AF C D} (e : g.Exact)
    (s : ∀ x, elen D (g x) = elen C x) :
    Fare (f.seq g) where
  exact := h.exact.seq e
  size x := (s (f x)).trans (h.size x)

variable (h : Fare f)

include h in
theorem finite (x : T) : elen C (f x) ≠ ⊤ := by
  rw [h.size]
  exact ENNReal.ofReal_ne_top

def carriage : AF T (foyer C).cat :=
  (foyer C).lift f h.finite

theorem carriage_incl : h.carriage.seq (foyer C).incl = f := (foyer C).lift_incl ..

theorem scales : h.carriage.Scales 1 where
  exact := by
    apply AF.Exact.of_seq _ (foyer C).incl_faithful
    rw [h.carriage_incl]
    exact h.exact
  len_mul x := by
    rw [one_mul]
    change (elen C (f x)).toReal = _
    rw [h.size, ENNReal.toReal_ofReal ((len T).nonneg x)]
  nonneg := zero_le_one

include h in
theorem faithful : f.Faithful := by
  rw [← h.carriage_incl]
  exact h.scales.faithful_one.seq (foyer C).incl_faithful
