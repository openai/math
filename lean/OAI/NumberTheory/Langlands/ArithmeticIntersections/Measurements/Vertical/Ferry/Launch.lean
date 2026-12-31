module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Dock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Straight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Desk

/-!
# Price criteria after literal extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {p : ℕ} [Fact p.Prime] {N L : Type}

open Narrow

variable {c : LocalScene p N} {P Q : Page c.s p N L} {S : Sale o c.s p N L}

/-- Price criterion in docks suffices for all desks (even checking
only identity-renaming docks). -/
lemma checks [Process] [Helpers]
    (hp : P.Good) (hq : Q.Good) (hs : P.Sub Q)
    (ha : Append c (P.kit c.frame) (Q.kit c.frame)) (R : EReal → EReal → Prop)
    (h : ∀ u : Dock c o P, u.Fresh Q (.refl _) →
      R (u.price S u.H) (u.price S (u.add Q (.refl _)))) {d : Desk c L}
    (hd : d.Tests (S.literal c) S.pins (P.kit c.frame))
    (ho : d.Open (P.kit c.frame) (Q.kit c.frame)) :
    R d.base.price (d.after (Q.kit c.frame)).base.price := by
  obtain ⟨u, he⟩ := Straight.dock hp hd
  have hd' := hd.after (hs.kit _) (hq.kit _) ha ho
  have hf := Straight.apart ho
  rw [← Straight.base hd.good hd.legal, ← Straight.base hd'.good hd'.legal,
    ← Straight.after]
  rw [he] at hf ⊢
  rw [← u.price_add]
  exact h u ((u.fresh_iff hp (fun _ _ => rfl)).mpr hf)

/-- Narrow band pricing iff actual robust pricing of this
transaction P → Q (append purchases *without* further pins). -/
theorem band_iff [Process] [Helpers]
    (hp : P.Good) (hq : Q.Good) (hs : P.Sub Q) (hroot : S.page.Sub P)
    (ha : Append c (P.kit c.frame) (Q.kit c.frame)) {a b : ℝ} :
    Band (S.literal c) S.pins (P.kit c.frame) (Q.kit c.frame) a b ↔
      ∀ (u : Dock c o P) (e), u.Fresh Q e →
        u.price S u.H + a ≤ u.price S (u.add Q e) ∧
        u.price S (u.add Q e) ≤ u.price S u.H + b := by
  constructor
  · intro h u e hf
    rw [u.price_add]
    exact h.bounds (u.tests hp hroot hf.1) ((u.fresh_iff hp hf.1).mp hf)
  · intro h
    exact
      { source := hp.kit _
        target := hq.kit _
        sub := hs.kit _
        append := ha
        bounds := checks hp hq hs ha (fun x y => x + a ≤ y ∧ y ≤ x + b)
          (fun u => h u _) }

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
