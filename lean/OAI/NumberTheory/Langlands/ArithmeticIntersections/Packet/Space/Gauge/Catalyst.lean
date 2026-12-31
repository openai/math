module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Charge
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight

/-!
# The catalyst charge estimate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open _root_.Filter
open scoped Topology

namespace Space.Gauge

variable {S : Space} {α : Type*} {l : Filter α} {t : α → ℝ}
variable {h : S.Gauge} {c : IsScale l t} {M K C V : α → Cut S} {X : Cut S}

/-- Potential (cost + t times rank) asymptotically minimal among covers.
We only require error o(t). -/
structure Catalyst (h : S.Gauge) (c : IsScale l t) (C : α → Cut S) : Prop where
  paid : ∀ᶠ i in l, h.Paid (C i)
  minimal {Z : α → Cut S} (z : ∀ᶠ i in l, C i ≤ Z i ∧ h.Paid (Z i)) :
    c.Le (fun i => h.cash (C i) + t i * (C i).rk) (fun i => h.cash (Z i) + t i * (Z i).rk)

namespace Catalyst

/-- Intersecting the catalyst with a flat cut produces low cost. -/
theorem upper (m : h.Catalyst c C) (x : h.Flat X) :
    c.Le (fun i => h.cash (C i ⊓ X)) (fun i => t i * X.rk) := by
  have p := h.paid_flat x
  refine (m.minimal (Z := fun i => C i ⊔ X) (m.paid.mono fun _ k =>
    ⟨le_sup_left, k.sup p⟩)).transfer ?_
  filter_upwards [m.paid, c.pos] with i k tpos
  have s := k.submod p
  rw [h.cash_flat x] at s
  linarith [mul_le_mul_of_nonneg_left ((C i).rk_sup_le X) tpos.le]

private theorem bound (m : h.Catalyst c C) (x : h.Flat X) {r : ℝ} (hr : 0 ≤ r)
    (b : ∀ᶠ i in l, h.Budget r (fun W =>
      W.cut (V i) ≤ W.cut (M i) ∧ W.cut (V i) ≤ W.cut X ∧ W.cut (V i) ≤ W.cut (C i)))
    {Z : α → Cut S} (z : ∀ᶠ i in l, K i ≤ Z i ∧ h.Paid (Z i)) :
    c.Le (fun i => r * ((V i).rk - (M i).gap (K i) - (X ⊓ C i).rk))
      (fun i => h.cash (Z i) - h.cash (Z i ⊔ X) + t i * (Z i ⊓ X).rk) := by
  refine (m.minimal (Z := fun i => Z i ⊓ X ⊔ C i)
    ((z.and m.paid).mono fun _ k =>
      ⟨le_sup_right, (k.1.2.inf (h.paid_flat x)).sup k.2⟩)).transfer ?_
  filter_upwards [z, m.paid, b, c.pos] with i k p a tp
  have e := a.save_triple_loss hr k.2 x p fun _ => id
  have s := mul_le_mul_of_nonneg_left (Cut.gap_anti_right k.1 (M i)) hr
  have f := Cut.rk_mono (inf_le_inf (inf_le_right (a := Z i) (b := X)) (le_refl (C i)))
  have g := Cut.rk_sup_le (Z i ⊓ X) (C i)
  linarith only [s, e, mul_le_mul_of_nonneg_left f hr, mul_le_mul_of_nonneg_left g tp.le]

/-- Charge X by a triple overlap with the catalyst. Rates can approach u from below;
V has asymptotic effective mass (net of miss and intersection) at least v times t. -/
theorem charge (m : h.Catalyst c C) (x : h.Flat X) {u v debt : ℝ} (hu : 0 < u)
    (form : X.rk - debt = u * v)
    (net : c.Le (fun i => v * t i) (fun i => (V i).rk - (M i).gap (K i) - (X ⊓ C i).rk))
    (b : ∀ r < u, ∀ᶠ i in l, h.Budget r (fun W =>
      W.cut (V i) ≤ W.cut (M i) ∧ W.cut (V i) ≤ W.cut X ∧ W.cut (V i) ≤ W.cut (C i))) :
    h.Charge c K X debt := by
  refine ⟨x, ?_⟩
  intro Z z
  have lim : Tendsto (fun r => r * v) (𝓝[<] u) (𝓝 (u*v)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const v)
  have k : c.Le (fun i => u * v * t i)
      (fun i => h.cash (Z i) - h.cash (Z i ⊔ X) + t i * (Z i ⊓ X).rk) := by
    apply c.le_of_close_left lim
    filter_upwards [Ioo_mem_nhdsLT hu] with r hr
    simp only [mul_assoc]
    exact (net.const_mul hr.1.le).trans (m.bound x hr.1.le (b r hr.2) z)
  rw [← form] at k
  refine k.transfer (.of_forall fun i => ?_)
  rw [Cut.rk_sup]
  exact le_of_eq (by ring)

end Catalyst
end Space.Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
