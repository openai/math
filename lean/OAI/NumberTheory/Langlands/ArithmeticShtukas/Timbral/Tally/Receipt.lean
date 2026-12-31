module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tally.OK.TwoSides
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Pannier.Basket
public import OAI.NumberTheory.Langlands.Recording
import OAI.NumberTheory.Langlands.Propagation

/-! Invoice (rank value for a pannier); receipt (value of that pannier bought
at a specific ACTUAL endpoint); and shadow invoice (value of washed D
bids in passive endpoint fiber). -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tally

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} {t : Timbral d}
open Filter _root_.Topology
open scoped Ac
open Capsule

variable (a : t.Tally l y) {m : Cabin} (c : a.v.Deck)

abbrev Basket (m : Cabin) := Pannier (a.Bid m)
abbrev Bought (b : a.Basket m) := ∀ i, a.Takes m (b.x i)
abbrev openAt (b : a.Basket m) (j : m.J) := b.map fun p => p j
abbrev invoice (b : a.Basket m) := rk (b.join (a.offer m c))
abbrev receipt (b : Pannier a.Seat) (z : a.Raw) := rk (b.join fun p => a.paper p z)
abbrev collected (b : a.Basket m) (z : c.band.Ends m.J) := rk (b.join (a.EP m c z))

lemma receipt_lim (b : a.Basket m) (z : c.band.Ends m.J) :
    Tendsto (fun j => a.receipt (a.openAt b j) (c.out (z j))) m.V.f
      (𝓝 (a.collected c b z)) := by
  unfold collected EP
  rw [← b.stitch (a.half m c) (X := a.topic m c) (d := a.H) (fun p j => a.paper (p j) (c.out (z j)))]
  exact (a.half m c).length _

namespace OK

variable {a : t.Tally l y} {ε : ℝ} (s : a.OK ε)
variable (c : a.v.Deck)

include s

abbrev shadow (b : a.Basket m) (z : c.band.Ends m.J) :=
  rk (b.join fun p => s.wash c z (a.offer m c p))

abbrev rig (t : Timbral d) (a : t.Tally l y) (c : a.v.Deck) (m : Cabin) :=
  (t.slide c.band).rig m.V

lemma test (b : a.Basket m) : ∃ r : (rig t a c m).actor.Test, r.gap = a.invoice c b ∧
    ∀ z, (r.sp ((rig t a c m).ep z)).gap = s.shadow c b z :=
  (t.scene c.band m).test_finSup ((s.h.valid c.band).holds _) _
    (fun i => s.offer_on c (b.x i))

lemma shadow_le (b : a.Basket m) (z : c.band.Ends m.J) :
    s.shadow c b z ≤ a.invoice c b := by
  obtain ⟨r, h, hz⟩ := s.test c b
  rw [← h, ← hz]
  have e := (washer c.band m s.h z).one
  change ((rig t a c m).ep z).scale = 1 at e
  simpa only [e, one_mul] using r.sp_gap_le ((rig t a c m).ep z)

lemma realize (b : a.Basket m) : ∃ z, a.invoice c b = s.shadow c b z := by
  obtain ⟨r, h, hz⟩ := s.test c b
  obtain ⟨z,hz'⟩ := (s.h.valid c.band).replay_gauss (fun _ : Unit => r)
  exact ⟨z,h.symm.trans ((hz' ()).trans (hz z))⟩

lemma invoice_bound {b : a.Basket m} (hb : a.Bought b) :
    a.invoice c b ≤ b.n * (a.R * a.v.bill a.w) :=
  b.rk_le fun i => (s.rank_offer c (hb i)).trans_le
    (mul_le_mul_of_nonneg_right ((s.fee_bounds _ _).2.trans (min_le_right ..)) (a.v.bill_pos _).le)

lemma shadow_lower {b : a.Basket m} (hb : a.Bought b) (z : c.band.Ends m.J) :
    a.collected c b z - s.shadow c b z ≤ b.n * a.loss ε :=
  b.sub_le fun i => (s.matchEP c (hb i) z).left

lemma shadow_upper {b : a.Basket m} (hb : a.Bought b) (z : c.band.Ends m.J) :
    s.shadow c b z - a.collected c b z ≤ b.n * a.loss ε :=
  b.sub_le fun i => (s.matchEP c (hb i) z).right

lemma lower {b : a.Basket m} (hb : a.Bought b) (z : c.band.Ends m.J) :
    a.collected c b z - a.invoice c b ≤ b.n * a.loss ε :=
  (sub_le_sub_left (s.shadow_le c b z) _).trans (s.shadow_lower c hb z)

lemma upper {b : a.Basket m} (hb : a.Bought b) :
    ∃ z, a.invoice c b - a.collected c b z ≤ b.n * a.loss ε := by
  obtain ⟨z,hz⟩ := s.realize c b
  exact ⟨z,hz ▸ s.shadow_upper c hb z⟩

end OK
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tally
