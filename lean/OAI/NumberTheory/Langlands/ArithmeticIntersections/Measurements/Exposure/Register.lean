module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Shop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Simultaneous

/-!
# Implanting observations at cash apertures
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Vertical Oscillator Filter

variable {p : ℕ} [Fact p.Prime] {N L M : Type} [Finite L] [Finite M]
variable {w : Window p N} {m : Sale (X := L) w} {z : w.State L}

namespace Implements

variable (i : Implements m z) (v : Lens w L)
include i

/-- The normalized price of the independent installation. -/
theorem pays : v.Pays m.ask ↔ v.Pays (fun n => (z n).val) := by
  refine ⟨fun h ε he => (h ε he).mono fun n g s hs =>
    (s.cash_mono (i.lower n)).trans (g s hs), fun h ε he => ?_⟩
  filter_upwards [h _ (half_pos he), i.upper _ (half_pos he)] with n g k
  intro s hs
  refine (s.cash_mono k).trans ?_
  rw [Socket.cash_shift]
  refine (add_le_add_left (g s hs) _).trans ?_
  rw [add_assoc, ← EReal.coe_add, add_halves]

/-- Repeatably free: after installation, even testing at arbitrary
compatible extensions, another installation costs nothing. -/
theorem repeatable (p : ∀ᶠ n in w.U, ∀ s ∈ v n, Installed (w.c n) (m.K n) s) :
    v.Pays m.ask := by
  intro ε he
  filter_upwards [i.free _ (i.gives v p) ε he] with n g
  intro s hs
  rw [← Probe.price_shift]
  exact Probe.price_mono (g s hs)

/-- Normalized infinitesimal cost iff free observation. In particular,
after installation the observation is free. -/
theorem till (h : v.Shops) (hz : ∀ n, Resident (w.c n) (z n)) :
    v.Pays m.ask ↔ w.Free v.till z :=
  (i.pays v).trans (h.free hz).symm

end Implements

namespace Family

variable {I : ℕ → Type*} [∀ n, Nonempty (I n)]
variable (F : Family p N I)

/-- Uniform low cost across simultaneous samples = low cost in every
section, so exact valuation meaning is obtained via the spectra in
every section. -/
theorem cash_iff (v : ∀ n j, Scope (F.c n j).D.data L)
    (x : ∀ n j, Probe (F.c n j).D.data L) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in F.U, ∀ j, (v n j).Costs (x n j) ε) ↔
      ∀ i : (n : ℕ) → I n,
        Lens.Pays (w := F.window i) (fun n => v n (i n)) (fun n => x n (i n)) := by
  refine ⟨fun h i ε he => (h ε he).mono fun _ g => g _, fun h ε he => ?_⟩
  let P n j := (v n j).Costs (x n j) ε
  have this (n) : ∃ j, P n j → ∀ k, P n k := by
    by_cases g : ∀ k, P n k
    · exact ⟨Classical.ofNonempty,fun _ => g⟩
    · obtain ⟨k,hk⟩ := not_forall.mp g
      exact ⟨k,fun p => (hk p).elim⟩
  choose i hi using this
  exact (h i ε he).mono fun n g => hi n g

end Family
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
