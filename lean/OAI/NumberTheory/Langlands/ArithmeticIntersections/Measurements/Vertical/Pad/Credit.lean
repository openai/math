module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.PadClosure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.BillOps

/-!
# Credit
Cargo for the catalyst argument: a stock translated along with the pad.
Key price comparison sandwiching the target transaction.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

noncomputable section

namespace Pad

open Oscillator Literal

variable {p : ℕ} [Fact p.Prime] {N L : Type} {c : LocalScene p N}
    {J : Type} {A : Pad J}

variable (c J) in
structure Cargo where
  stock {L : Type} : (J → Signal p L) → Set (Offer c.s p N L)
  drifts {L : Type} : Drifts c (stock (L := L))
  pull {L M : Type} (D : J → Signal p L) (g : M → L) :
    (fun a ↦ Offer.pull a g) '' stock D = stock (fun j ↦ D j ∘ g)

variable (A) [Finite J]

/-- Cargo has a lease of the indicated value (includes cost of pad itself). -/
@[expose] def Lease (B : Cargo c J) (x : ℝ) : Prop :=
  bill c ((A.kit c Unit).add (B.stock A.coords)) .one = Probe.scalar x

variable {A}

theorem Cargo.legal (B : Cargo c J) (h : A.Good) :
    (A.kit c L).Legal (B.stock A.coords) :=
  B.drifts.legal _ (fun j ↦ h.live c j (h.active j))

variable {D : J → Signal p L} {B : Cargo c J}
  {K : Kit c.s p N L} {T : Stamp c.s p N L}

theorem Cargo.legal_over (B : Cargo c J) (hk : K.Good) (hp : A.Good)
    (hf : A.Fresh K) (hd : ∀ j, K.Live A.time (D j)) :
    (A.over c K).Legal (B.stock (A.coords + D)) :=
  B.drifts.legal _ fun j ↦ (hp.live_over hk hf j (hp.active j)).add
    ((hd j).extend (A.sub_over c K) hk (hp.over hk hf))

variable [Finite L] {P : Probe c.D.data L}
variable [Process] [Helpers] {x : ℝ}

omit [Helpers] in
theorem Lease.bill (l : A.Lease B x) (hp : A.Good) :
    bill c ((A.kit c L).add (B.stock A.coords)) .one = Probe.scalar x := by
  have g := ((hp.kit c).add (B.legal (L := Unit) hp))
  have e := bill_pull g Stamp.legal_one (fun _ : L ↦ ())
  rw [Kit.pull_add, pull_kit, B.pull, l, Probe.pull_scalar, Stamp.pull_one] at e
  exact e

variable [Nontrivial N] [GateAPI]

theorem Lease.total (l : A.Lease B x) (hk : K.Good) (v : Vehicle c K A D)
    (hf : A.Fresh K) (ht : T.Legal K.osc) :
    total c P ((A.over c K).add (B.stock (A.coords + D))) T = (total c P K T).shift x := by
  rw [B.drifts.total P v hf hk ht, over, ← Kit.union_add,
    total_union_one hk ((v.good.kit c).add (B.legal v.good)) hf ht, l.bill v.good]
  exact (Probe.shift_eq ..).symm

theorem Cargo.exists_lease [StripAPI] (B : Cargo c J) (hp : A.Good) {r : ℝ}
    (h : Charge c 1 (A.kit c Unit) (B.stock A.coords) r) :
    ∃ x ∈ Set.Icc (A.cost c) (A.cost c + r), A.Lease B x := by
  let Q := bill c ((A.kit c Unit).add (B.stock A.coords)) .one
  have l : Probe.scalar (A.cost c) ≤ Q := by
    rw [← hp.bill]; exact bill_add
  have g := h.local_bound Stamp.legal_one
  rw [total, one_mul, total, one_mul, hp.bill, Probe.shift_eq, ← Probe.scalar_add,
    ← EReal.coe_add] at g
  have lo := Probe.price_mono l
  have hi := Probe.price_mono g
  rw [Probe.price_unit_scalar] at lo hi
  have e : (Q.price.toReal : EReal) = Q.price :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hi) (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) lo)
  refine ⟨_, ⟨EReal.coe_le_coe_iff.mp (lo.trans e.ge),
    EReal.coe_le_coe_iff.mp (e.le.trans hi)⟩, ?_⟩
  change Q = Probe.scalar _
  rw [e, Probe.scalar_unit_price]

/-- Choose neighboring cargo settings with small lease difference. -/
theorem exists_lease_pair [StripAPI] (b : ℕ → Cargo c J) {C δ : ℝ} {n : ℕ}
    (hp : A.Good)
    (h : ∀ i ≤ n, Charge c 1 (A.kit c Unit) ((b i).stock A.coords) C)
    (hn : C < n * δ) :
    ∃ i < n, ∃ x y, A.Lease (b i) x ∧ A.Lease (b (i+1)) y ∧ y ≤ x + δ := by
  choose! f hf hf' using fun i hi ↦ (b i).exists_lease hp (h i hi)
  by_contra! he
  have g : ∀ i ≤ n, A.cost c + i * δ ≤ f i := by
    intro i hi
    induction i with
    | zero => simpa using (hf 0 hi).1
    | succ i ih =>
      have hi' : i < n := hi
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (add_le_add (ih hi'.le) le_rfl).trans
        (he i hi' _ _ (hf' i hi'.le) (hf' _ hi)).le
  exact hn.not_ge (le_of_add_le_add_left ((g n le_rfl).trans (hf n le_rfl).2))

omit [Helpers] [GateAPI] [Nontrivial N] in
theorem Transfer.total_le {z S S'} (h : A.Transfer c z S S')
    (hp : A.Good) (hk : K.Good) (hf : A.Fresh K)
    (hs : (A.over c K).Legal S) (ht : T.Legal K.osc) :
    total c P (((A.tax z).over c K).add S') T ≤ total c P ((A.over c K).add S) T := by
  unfold total
  gcongr
  exact h.bill_le hp hk hf hs ht

omit [Finite L] [Helpers] [GateAPI] [Nontrivial N] [Process] in
theorem transfer_self {z} (hz : 0 ≤ z) (S : Set (Offer c.s p N L)) :
    A.Transfer c z S S := by
  intro a ha
  exact ⟨a.score, ha, .of_forall fun i l d hd ↦ by rw [sub_self, zero_mul]; positivity⟩

variable {z : ℝ} {S R : Set (Offer c.s p N L)}

private theorem reverse {B' : Cargo c J} (lx : A.Lease B x)
    (back : A.Transfer c (-z) (B'.stock (A.coords + D)) (B.stock (A.coords + D)))
    (hk : K.Good) (hf : A.Fresh K) (v : Vehicle c K A D) (ht : T.Legal K.osc) :
    (total c P K T).shift x ≤
      total c P (((A.tax z).over c K).add (B'.stock (A.coords + D))) T := by
  change (A.tax z).Transfer c (-z) _ _ at back
  have g := back.total_le (P := P) (v.good.tax z) hk hf
    (B'.legal_over hk (v.good.tax z) (hf.tax _) v.live) ht
  rw [tax_tax, add_neg_cancel, tax_zero, lx.total hk v hf ht] at g
  exact g

/-- The catalyst credit argument.

* Lower and upper cargo `B`, `B'` have leases `x`, `y`.
* `back` allows us to descend from raised intercepts to original ones,
  changing cargo from upper to lower.
* Helpers `S` at cost `r` can be raised to `R`.
* Under raised intercepts, upper cargo plus helpers offer target `a`.

Then we get the target under original intercepts at cost `r` plus lease gap.
This lemma is applied inside each context of a Charge.
-/
theorem credit {B' : Cargo c J} {y r ε : ℝ} {a : Offer c.s p N L}
    (hk : K.Good) (ht : T.Legal K.osc) (ha : K.Legal {a})
    (v : Vehicle c K A D) (hf : A.Fresh K)
    (lx : A.Lease B x) (ly : A.Lease B' y)
    (hz : 0 ≤ z)
    (back : A.Transfer c (-z) (B'.stock (A.coords + D)) (B.stock (A.coords + D)))
    (help : Charge c P (A.over c K) S r)
    (forth : A.Transfer c z S R)
    (target : Available c P
      (((A.tax z).over c K).add (B'.stock (A.coords + D) ∪ R)) a)
    (gap : y + r ≤ ε + x) :
    total c P (K.add {a}) T ≤ (total c P K T).shift ε := by
  let U := B'.stock (A.coords + D)
  let H := (A.tax z).over c K
  have g := hk.add ha
  have hu := B'.legal_over hk v.good hf v.live
  have tg := (v.good.tax z).over hk hf
  have th := (((A.tax z).sub_over c K).legal_stamp hk tg ht)
  have th' := ((A.sub_over c K).legal_stamp hk help.good ht)
  have aux : (total c P (K.add {a}) T).shift x ≤
      (total c P K T).shift ((y+r : ℝ) : EReal) :=
    calc
      _ ≤ total c P (((A.tax z).over c (K.add {a})).add U) T :=
        reverse lx back g hf (v.extend Kit.sub_add hk g) ht
      _ ≤ total c P ((H.add (U ∪ R)).add {a}) T := by
        rw [over_add, Kit.add_add, Kit.add_add, Set.union_comm {a}]
        exact total_add_mono (Set.union_subset_union_left _ Set.subset_union_left)
      _ ≤ total c P (H.add (U ∪ R)) T := by
        simpa using Charge.local_bound target th
      _ ≤ total c P ((A.over c K).add (U ∪ S)) T :=
        ((transfer_self hz U).union forth).total_le v.good hk hf (hu.union help.legal) ht
      _ ≤ (total c P ((A.over c K).add U) T).shift r := by
        rw [← Kit.add_add]
        exact (help.extend Kit.sub_add (help.good.add hu)).local_bound th'
      _ = _ := by
        rw [ly.total hk v hf ht, Probe.shift_shift, EReal.coe_add]
  rw [Probe.shift_le_iff, Probe.shift_shift, ← EReal.coe_neg, ← EReal.coe_add] at aux
  exact aux.trans (Probe.shift_mono le_rfl (EReal.coe_le_coe (by linarith)))

end Pad

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
