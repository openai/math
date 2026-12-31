module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tickets
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ledger

/-!
# Globally numbered registers at all required rates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Measurements Drawer _root_.Filter Selection BX Ledger

namespace Ordinary

def drawerRate (o : OrdFrame) (t : PosReal) (n : ℕ) (i : Fin n.factorial) : PosReal :=
  ⟨t.val / (fac n ^ 2 * o.R n) * width (some i) ^ 2 / fac n, by
    have := t.2
    have := fp n
    have := o.R_pos n
    have := positive (some i)
    positivity⟩

def columns (o : OrdFrame) (t : PosReal) (n : ℕ) : Drawer n.factorial → Spool
 | none => .empty
 | some i => spool (drawerRate o t n i)

def FitsAll (o : OrdFrame) (t : PosReal) (n : ℕ) : Prop :=
  ∀ i, Ledger.Fits ((panel o t n).coil (some i)) (drawerRate o t n i)

/-- Number the repetitions, with slot outmost (see Ledger). -/
def layout (o : OrdFrame) (t : PosReal) (n : ℕ) (fit : FitsAll o t n) :
    (panel o t n).Layout (columns o t n)
 | none => Ledger.blank (Slot t n)
 | some i => Ledger.log (n := n) _ _ (fit i) t
     (((crown o).belt n).spool (some i)).index (fun _ => Equiv.prodComm ..)

lemma fits_all (h : CoherentCounts repetitions) (o : OrdFrame) {t : PosReal} (ht : Tick t) :
    ∀ᶠ n in atTop, FitsAll o t n := by
  filter_upwards [rate o ht] with n k i
  let w := (drum o t).w n
  have : 0 ≤ w := (drum o t).nonneg n
  exact fits_coil (Slot t n) h (w / fac n ^ 2 * width (some i) ^ 2 / fac n)
    (by positivity) _ (k i)

end Ordinary

namespace Physical

def columns (t w : PosReal) (n : ℕ) : Drawer n.factorial → Spool
 | none => spool (t.val * w.val)
 | some _ => .empty

variable (u : Basis) (w t : PosReal)

/-- Number the repetitions, with slot outmost (see Ledger). -/
def layout (n : ℕ) (fit : Ledger.Fits ((panel (tuned u w) t w n).coil none) (t * w)) :
    (panel (tuned u w) t w n).Layout (columns t w n)
 | none => Ledger.log (n := n) _ _ fit t
     (fun s => K u w n × (((crown (tuned u w)).belt n).spool none).index s)
     (fun _ => (Equiv.prodComm ..).trans (Equiv.prodAssoc ..))
 | some _ => Ledger.blank (Slot t n × K u w n)

lemma fits_all (h : CoherentCounts repetitions) (ht : Tick t) :
    ∀ᶠ n in u.U.f, Ledger.Fits ((panel (tuned u w) t w n).coil none) (t*w) := by
  filter_upwards [tuned_exact u w t ht] with n k
  have rate : ((panel (tuned u w) t w n).coil none).rate = (t*w).val :=
    (Panel.rate_phys _ (spool ((tuned u w).weight n)) rfl rfl).trans k
  exact fits_coil (Slot t n × K u w n) h _ ((tuned u w).nonneg_weight n) _ rate

end Physical
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
