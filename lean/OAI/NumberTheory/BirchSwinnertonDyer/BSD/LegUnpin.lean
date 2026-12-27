module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlassAQ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PinInversion

/-!
# Main leg-pin and flexibility results

The flexibility conclusions are `loose_bounded` and `loose_rat`.
Note that `unpinned_arch` works even for unbounded plots,
though it gives flexibility only on bounded plots.
For rational coefficients we have flexibility in general.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open P2 SharedCat

/-- Supported over the archimedean rational place (no anchor). -/
def P2.Pole.ArchOnly (p : Pole) : Prop :=
  ∀ x, H x = 0 → p x = 0

namespace P4.WX

variable {C : Context} (W : WX C) (g : Glass C.R)

private theorem unpinned_clear (l : Cut W.L) (p : Cut W.P)
    (hp : ∀ i, (p.val i).ArchOnly)
    (h : Leg.Priced p.val l.val) :
    W.Unpinned (.clear _) l p := by
  exact W.single_arch _ l p hp h

/-- Legs invert at archimedean pins under the polynomial price condition. -/
theorem unpinned_arch (l : Cut W.L) (p : Cut W.P)
    (hp : ∀ i, (p.val i).ArchOnly)
    (h : Leg.Priced p.val l.val) :
    W.Unpinned g l p :=
  (W.unpinned_clear l p hp h).push g

/-- Rationally, arbitrary pins, still with polynomial price. -/
theorem unpinned_rat (l : Cut W.L) (p : Cut W.P)
    (hp : ∀ i, (p.val i).IsPin)
    (h : Leg.Priced p.val l.val) :
    W.Unpinned (.rat _) l p := by
  exact W.mixed Fare.batch_unpinned l p hp h

/-- Full forests integrally for bounded plots. -/
theorem loose_bounded (hb : W.b.Bounded) :
    W.Loose g := by
  apply loose_of_unpinned
  intro l w
  obtain ⟨d, h0, h⟩ := exists_ge_ge (0 : Ctrl W.b.u ℝ) w
  let p := d • Ctrl.const W.b.u Pole.H
  have pos : 0 ≤ p := by
    intro i x
    exact mul_nonneg (h0 i) (Pole.H_nonneg x)
  have mass : P2.mass p = d := by
    ext i
    change (d i • Pole.H).width = _
    rw [Pole.width_smul, Pole.width_H, mul_one]
  have arc (i) : (p i).ArchOnly := by
    intro x hx
    change d i * Pole.H x = 0
    rw [hx, mul_zero]
  exact ⟨⟨p, pos⟩, mass.symm ▸ h, W.unpinned_arch g _ _ arc (Leg.priced_bounded hb _ _)⟩

/-- Full forests rationally on general plots. -/
theorem loose_rat : W.Loose (.rat _) := by
  apply loose_of_unpinned
  intro l w
  obtain ⟨d, h0, h⟩ := exists_ge_ge (0 : Ctrl W.b.u ℝ) w
  obtain ⟨p, pos, pin, _, mass, price⟩ := Leg.exists_priced_pin l.val d h0 0
  exact ⟨⟨p, pos⟩, mass.symm ▸ h, W.unpinned_rat l _ pin price⟩

end P4.WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
