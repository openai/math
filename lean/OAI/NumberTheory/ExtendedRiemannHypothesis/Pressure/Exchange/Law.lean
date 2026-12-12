module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Defs

/-!
# Envelope comparison using tag certificates

Statement of the local comparison from ERH "Comparing arbitrary masks"
in the form we need. We state just the following case:
* two mask families on the same signals;
* full coverage (no discrepancy integral), for each index rather than
  grouping by signal; with a strict margin to each certified profile.

We don't have to assume pressure finiteness. Only masks on the thermal
(left-hand) side need profile negative at the origin.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

/-- Coverage for one signal z. Suppose `max(0,g)` is already available.
This condition lets us additionally cover `f`, in the thermal-to-cold
comparison. The excess must be paid for, point by point, by some tag;
allow a finite list of tag witnesses, each with its own positive
margin δ. -/
def TagCover {R K L X : Type} [CommRing R] [Field K] {p : ℕ}
    (D : LocalData R K p) (T : Bose R L X) (z : Signal R L X)
    (f g : PL) : Prop :=
  ∃ α : Type, Finite α ∧
    ∃ (n : α → ℕ) (l : α → PL) (δ : α → ℝ),
      (∀ a, n a ≤ p ∧ T.Tag p (n a) z (l a) ∧ 0 < δ a) ∧
      (∀ P, max 0 (g P) < f P → ∃ a,
        f P ≤ max 0 (g P) + n a * D.beta ∧ f P + δ a ≤ l a P)

/-- Compare normalized pressures of two mask families. Subject to
the coverage criterion, thermal pressure with the plus masks is no
higher than cold pressure with the minus masks (asymptotically). -/
class EnvelopeLaw : Prop where
  compare {R K L X ι : Type} [CommRing R] [Field K] [CharZero K]
    [Finite L] [Finite X] [Finite ι] {p : ℕ} [Fact p.Prime]
    (D : LocalData R K p) (T : Bose R L X)
    (plus minus : ι → Mask) (z : ι → Signal R L X)
    (hz : ∀ i, T.Taps (z i) 0) (h0 : ∀ i, (plus i).profile 0 < 0)
    (hc : ∀ i, D.TagCover T (z i) (plus i).profile (minus i).profile) :
    D.Rel (fun P t => T.normPress P t plus z) (fun H t => T.normPress H t minus z)

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
