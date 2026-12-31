module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Reef
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Fir
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Stem

/-!
# The unary solution, raw (i.e., not recentred)

A compatible family along a pin, eventually representing the unary
sector data at every branch on enough widening. Detectability here
is local to this same family.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED Slot Filter
open scoped NNReal
open Cap hiding Cost

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V]
variable [Division] [TorsionData] [Code.Phases]
variable {h : V → ℝ} {w : Widths}
variable (W : World (Chart.little K) w h)
variable {S : Type} [SMul ℝ≥0 S] {c : Catalog S (Pole K)} {μ : Mix S V}

variable [Quartic] [Package] [ActorLaws] {M : ℕ}

structure Vocal (z : ℕ) (p : V) (x : ℕ) (u : V) (v : Place ℚ) (b : ℝ) (G : stage W M) :
    Prop where
  pin : 1 ≤ b
  mem (l) : G l ∈ W.B.slot W.E _ (perch K x v b)
  sector (l) : ∀ᶠ t : ℝ in atTop, ∀ i,
    let D := t • wing K x v
    G l - offer W.B W.E i l ∈ (W.B.slot W.E _ (D - b • tack K x v) ⊔
      (ch1 W z p M x u i).slot W.E (J M) D 1 : Submodule W.E.R _)
  detect : ∀ᶠ t : ℝ in atTop,
    let D := t • wing K x v
    let S := W.B.slot W.E _ (D - b • tack K x v)
    (⨅ i, S ⊔ (ch1 W z p M x u i).slot W.E (J M) D 1) ≤ S
  bid (r : Request W M) :
    Bid W.E (horn W x v b) (wing K x v) (tack K z (dock false))
      r.t (b*r.p.price) r.p.loss (G r.inputKey) (hum W x u + hum W z p)

variable {W} {z x : ℕ} {p u : V} {v : Place ℚ} {b b' : ℝ} {G G' : stage W M}

theorem Vocal.compat (g : Vocal W z p x u v b G) (g' : Vocal W z p x u v b' G')
    (le : b ≤ b') (l : dial W M) :
    G' l - G l ∈ W.B.slot W.E _ (perch K x v b' - b • tack K x v) := by
  have hc := W.excellent.radial.closed
  obtain ⟨t,ht,detect,g₀,g₁⟩ := ((eventually_ge_atTop (b'-1)).and
    (g.detect.and ((g.sector l).and (g'.sector l)))).exists
  rw [perch, ← wing_pull K (zero_le_one.trans g.pin) ht, Budget.slot_inf hc]
  constructor
  · exact sub_mem (g'.mem l) (Budget.slot_mono hc (perch_mono K x v le) (g.mem l))
  · apply detect
    rw [Submodule.mem_iInf]
    intro i
    rw [← sub_sub_sub_cancel_right (G' l) (G l) (offer W.B W.E i l)]
    refine sub_mem ((sup_le_sup_right (Budget.slot_mono hc ?_) _) (g₁ i)) (g₀ i)
    exact sub_le_sub_left (smul_le_smul_of_nonneg_right le (tack_nonneg ..)) _

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
