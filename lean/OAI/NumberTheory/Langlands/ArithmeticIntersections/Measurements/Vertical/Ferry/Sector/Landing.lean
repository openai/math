module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Sector
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Straight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Buy

/-!
# Prices paid for literal stock upgrades
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N L M : Type}

open Narrow

namespace Sector

variable (c : LocalScene p N) (S : Sale o c.s p N L) (K : Kit c.s p N L)
variable (Q : Page c.s p N L)

local notation "Ship" => Dock c o Q

/-- Pricing uses kit K. The actual page Q may have more stock.
The same literal policy test desks work for both. -/
structure Landing : Prop where
  virtual_ok : K.Good
  good : Q.Good
  sub : S.page.Sub Q
  osc : Q.osc = K.osc
  tests (d : Desk c L) :
    d.Tests (S.literal c) S.pins (Q.kit c.frame) ↔
    d.Tests (S.literal c) S.pins K

/-- A basket upgrade has this cost interpretation: any
test dock can take the transaction too, as specified in A.
No oscillator changes. -/
structure Expense (R : Set (Offer c.s p N L))
    (A : (u : Ship) → Page c.s p N u.M) : Prop where
  good (u : Ship) : (A u).Good
  sub (u : Ship) : u.H.Sub (A u)
  osc (u : Ship) : (A u).osc = u.H.osc
  lower (u : Ship) : u.price S u.H ≤ u.price S (A u)
  upper (r : ℝ) : Buy (S.literal c) S.pins K R r ↔
    ∀ u : Ship, u.price S (A u) ≤ u.price S u.H + r

variable {c S K Q}

theorem at_page (hq : Q.Good) (hs : S.page.Sub Q) :
    Landing c S (Q.kit c.frame) Q :=
  ⟨hq.kit _, hq, hs, rfl, fun _ => Iff.rfl⟩

theorem at_trimmed (hk : K.Good) (hs : K.Sub (S.kit c.frame))
    (ho : S.page.osc = K.osc) :
    Landing c S K S.page :=
  ⟨hk, S.good, .refl, ho, fun _ => (through hs).symm⟩

theorem at_merged {P : Page c.s p N L} (ho : S.page.osc.Sub P.osc) (hp : P.Good) :
    Landing c S (P.kit c.frame) (S.page.append P) :=
  ⟨hp.kit _, good ho hp, Page.sub_append, merged_osc ho, fun _ => by
    rw [Page.kit_append]
    exact tests ho⟩

theorem expense [Process] [Helpers]
    (hq : Landing c S K Q)
    {R : Set (Offer c.s p N L)} (hR : Program c K R) (hl : K.Legal R)
    (A : (u : Ship) → Page c.s p N u.M)
    (hg : ∀ u, (A u).Good)
    (hs : ∀ u : Ship, u.H.Sub (A u))
    (he : ∀ u, (A u).osc = u.H.osc)
    (hk : ∀ u, (A u).kit c.frame =
      (u.H.kit c.frame).add ((fun a => a.pull u.g) '' R)) :
    Expense c S K Q R A := by
  have ht (u : Ship) := (hq.tests _).mp (u.tests hq.good hq.sub
    (e := .refl _) (fun _ _ => rfl))
  have e (u : Ship) : u.price S (A u) =
      ((u.desk S (.refl _)).after (K.add R)).base.price := by
    have i := (ht u).sub
    simp only [Desk.image, Dock.desk, Kit.rename_refl] at i
    simp only [Dock.price, hk, Desk.base, Desk.after, Desk.image, Dock.desk, Kit.rename_refl,
      Kit.pull_add, Kit.union_add, i.union_right]
  refine ⟨hg, hs, he, fun u => ?_, fun r => ?_⟩
  · rw [e]
    exact after_add_price (ht u) _
  · constructor
    · intro h u
      rw [e]
      exact h.bound (ht u)
    · intro h
      have hg₁ := hq.virtual_ok
      have hg₂ := hg₁.add hl
      refine Buy.of_bound hg₁ hg₂ (.add hR) ?_
      intro d hd
      obtain ⟨u, hu⟩ := Straight.dock hq.good ((hq.tests d).mpr hd)
      have hd' := hd.after Kit.sub_add hg₂ (.add hR) .add
      rw [← Straight.base hd.good hd.legal, ← Straight.base hd'.good hd'.legal,
        ← Straight.after, hu, ← e]
      exact h u

end Sector

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
