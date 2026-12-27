module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Hub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Pot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Positive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Lambda
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Westerly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Thaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.PanelValue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Session
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HighOn.Activation

/-!
# Sample output data

Positive sample theorem interface, including strict Selmer volume and
its archimedean counterpart.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
open Common P4 Interpolation

variable (Y : SampleSeed) (n : ℕ) (ms : Y.coeff.ι → Symbol (Y.obj n))

/-- Arithmetic exponent in the volume formula, using strict cocycles
and the fixed normalized de Rham basis `Y.bp`. -/
@[expose] def valuation (S : Finset Nat.Primes) (p : Nat.Primes) : ℤ :=
  (Y.obj n).drop (Y.δ n) S p (fun i => (ms i).z p) (Y.bp n p)

/-- Arithmetic exponent throughout the positive range (using the pool). -/
@[expose] def bill (S : Finset Nat.Primes) (p : Nat.Primes) : ℤ :=
  (Y.obj n).thawIx S p (fun i => (ms i).z p)
    (fun i => Hodge.Tangent.mk (Hodge.base p) _ (Y.bp n p i))

theorem bill_eq_valuation (hm : Y.major n) (hb : ∀ i, (ms i).Backed)
    {S : Finset Nat.Primes} (hS : Y.Supports S)
    {p : Nat.Primes} (hf : Y.ready n p)
    (hi : LinearIndependent ℚ_[p] (fun i => (ms i).z p)) :
    Y.bill n ms S p = Y.valuation n ms S p := by
  exact (Y.clean n hm).thaw_eq ((hS.falls n).small p) hf rfl
    (fun i => (hb i).strict p) hi (Y.bp n p) (fun _ => Y.det_obj_diagonal p n)

lemma bill_insert (hn : 0 < n) {S : Finset Nat.Primes} (hS : Y.Supports S)
    (p : Nat.Primes) {q : Nat.Primes} (hq : q ∉ S) :
    Y.bill n ms (insert q S) p = Y.bill n ms S p + padicValRat p (Y.δ n q) :=
  by
    have h := hS.falls n
    unfold bill
    rw [(Y.flow n hn).thaw_insert (h.small p) hq, ← Padic.valuation_ratCast]
    by_cases e : q = p
    · have : (Y.obj n).crys p = Y.δ n p := Y.det_obj_diagonal p n
      rw [ite_eq_left e, this, e]
    · rw [ite_eq_right e, h.seep p q e hq]

lemma valuation_insert (hm : Y.major n) (hb : ∀ i, (ms i).Backed)
    {S : Finset Nat.Primes} (hS : Y.Supports S) {p : Nat.Primes}
    (hf : (Y.obj n).Full p) (hi : LinearIndependent ℚ_[p] (fun i => (ms i).z p))
    {q : Nat.Primes} (hq : q ∉ S) :
    Y.valuation n ms (insert q S) p = Y.valuation n ms S p + padicValRat p (Y.δ n q) := by
  have hf' := (Y.ready_iff_full n hm p).mpr hf
  rw [← Y.bill_eq_valuation n ms hm hb hS hf' hi,
      ← Y.bill_eq_valuation n ms hm hb (hS.mono (Finset.subset_insert q S)) hf' hi]
  exact Y.bill_insert n ms hm.pos hS p hq

/-- Displacement class with respect to the system of local frames
on the full de Rham role. Given by the Lambda class of its panel
frame. Its **cancellation**
for elliptic pairs comes before its **evaluation** via the circle. -/
noncomputable def charge (Y : SampleSeed) (B : Basin) (n : ℕ) : Lambda.Class :=
  letI := HighOn.enabled; (SampleFrames.panel B.pool Y n).frame.val

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
