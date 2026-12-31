module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.River.Rig.Soundings
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Sector.Landing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Accord
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Desk

/-!
# Jointly realizing Narrow free extensions with transactions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N L : Type}

open Filter Narrow

section
variable {c : LocalScene p N} {S : Sale o c.s p N L} {P Q : Page c.s p N L}

lemma launch {a b : ℝ} (hp : P.Good) (hs : P.Sub S.page) (ho : P.osc = S.page.osc)
    (hq : Q.Good) (he : P.Sub Q)
    (h : Band (S.literal c) S.pins (P.kit c.frame) (Q.kit c.frame) a b)
    (u : Dock c o S.page) (e) (hf : u.Fresh Q e) :
    (u.add Q e).Good ∧
      u.price S u.H + a ≤ u.price S (u.add Q e) ∧
      u.price S (u.add Q e) ≤ u.price S u.H + b := by
  let w : Dock c o P := { u with sub := (hs.pull _).trans u.sub }
  have hf' : w.Fresh Q e := by
    have eq : (P.kit c.frame).osc = (S.page.kit c.frame).osc := ho
    simp only [Dock.Fresh, Kit.Fixes, Kit.Apart, Kit.pull_osc, eq]
    exact hf
  refine ⟨w.add_good hp hq he hf', ?_⟩
  rw [u.price_add]
  exact h.bounds ((u.tests S.good .refl hf.1).mono (hs.kit _))
    ((w.fresh_iff hp hf'.1).mp hf')
end

namespace River.Rig

variable {Ω : Type} {I : Type*} {f : Frame s} {R : River Ω I f p N}
variable {Ls : Ω → Type} {S : (ω : Ω) → I → Sale o s p N (Ls ω)}
variable [Nonempty I] [∀ ω, Finite (Ls ω)] [Finite L]
variable {D : R.Rig S} {κ : Casting Ls L}

/-- One transaction, free (already with a common normalization),
reaching a page on which we can read kit prices, oscillators and
records for the world `v`.

* Transaction at ω: append `Q ω`. It may use old oscillator
  variables. Subtract `c ω` when reading price after purchase.
* Resulting page at ω and sample i: `(S ω i).page.append (Q ω)`.
* Price checks are at arbitrary docks; so also after label pullback,
  arbitrary extensions etc.; fresh renaming understood.
-/
theorem witness [Sound (D.fleet κ)] {v : (D.fleet κ).World}
    (h : (D.root κ).Free v) :
    ∃ (c : Ω → ℝ) (Q : ∀ ω, Page s p N (Ls ω)),
      ∀ z : ℝ, 0 < z → ∀ᶠ ω in R.U,
        (Q ω).Good ∧ (D.spine ω).page.Sub (Q ω) ∧ (Q ω).kit f = v.k ω ∧
        ∀ i,
          Sector.Landing (R.c i) (S ω i) (v.k ω) ((S ω i).page.append (Q ω)) ∧
          Agree ((S ω i).page.append (Q ω)).recs = (v.k ω).Rel ∧
          ∀ (u : Dock (R.c i) o (S ω i).page) e, u.Fresh (Q ω) e →
            (u.add (Q ω) e).Good ∧
            u.price (S ω i) u.H + c ω ≤ u.price (S ω i) (u.add (Q ω) e) ∧
            u.price (S ω i) (u.add (Q ω) e) ≤ u.price (S ω i) u.H + (↑(c ω + z) : EReal) := by
  classical
  obtain ⟨c, hc⟩ := Sound.normalized h
  let ok ω (Q : Page s p N (Ls ω)) :=
    Q.Good ∧ (D.spine ω).page.Sub Q ∧ Q.kit f = v.k ω ∧ Agree Q.recs = (v.k ω).Rel
  let Q ω := if h : ∃ Q, ok ω Q then h.choose else (D.spine ω).page
  refine ⟨c, Q, fun z hz => (hc z hz).mono fun ω hb => ?_⟩
  have hb' := (D.bands κ ω).mp hb
  have hq : ok ω (Q ω) := by
    obtain ⟨i⟩ := ‹Nonempty I›
    have hx : ∃ Q, ok ω Q :=
      accord (c := R.c i) (D.spine ω).good (hb' i).sub (hb' i).target (hb' i).append
    simpa only [Q, dite_eq_left hx] using hx.choose_spec
  obtain ⟨hg, hs, he, hr⟩ := hq
  refine ⟨hg, hs, he, fun i => ⟨?_, ((D.spine ω).merged_agree i hs).trans hr, ?_⟩⟩
  · rw [← he]
    refine Sector.at_merged ?_ hg
    rw [← (D.spine ω).osc]
    exact hs.osc
  · specialize hb' i
    rw [← he] at hb'
    exact launch (D.spine ω).good ((D.spine ω).sub i) ((D.spine ω).osc i) hg hs hb'

end River.Rig

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
