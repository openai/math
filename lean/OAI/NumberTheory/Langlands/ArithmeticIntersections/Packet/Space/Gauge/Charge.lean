module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Cash
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.IsScale.Asym
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.FlatSpan
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight

/-!
# Asymptotic charging
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open _root_.Filter Set
open scoped Topology

namespace Space.Gauge

variable {S : Space} {α : Type*} {l : Filter α} {t : α → ℝ}

/-- Y is flat, and joining it into an object covering the seed K
decreases cost plus t times rank, up to t times debt and little-oh of t. -/
structure Charge (h : S.Gauge) (c : IsScale l t) (K : α → Cut S) (Y : Cut S)
    (debt : ℝ) : Prop where
  flat : h.Flat Y
  save {Z : α → Cut S} (z : ∀ᶠ i in l, K i ≤ Z i ∧ h.Paid (Z i)) :
    c.Le (fun i => h.cash (Z i ⊔ Y) + t i * (Z i ⊔ Y).rk)
      (fun i => h.cash (Z i) + t i * (Z i).rk + t i * debt)

variable {h : S.Gauge} {c : IsScale l t} {K L Z : α → Cut S} {X Y : Cut S} {d e : ℝ}

namespace Charge

open Langlands

theorem mono (x : h.Charge c K X d) (e : ∀ᶠ i in l, K i ≤ L i) : h.Charge c L X d :=
  ⟨x.flat, fun z => x.save ((z.and e).mono fun _ i => ⟨i.2.trans i.1.1, i.1.2⟩)⟩

theorem weaken (x : h.Charge c K X d) (le : d ≤ e) : h.Charge c K X e :=
  ⟨x.flat, fun z => (x.save z).trans (c.of_eventually (c.pos.mono fun _ p =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left le p.le)))⟩

theorem bot : h.Charge c K ⊥ 0 := ⟨h.flat_bot, fun _ =>
  c.of_eventually (.of_forall fun _ => by simp)⟩

theorem sup (x : h.Charge c K X d) (y : h.Charge c K Y e) : h.Charge c K (X ⊔ Y) (d + e) := by
  refine ⟨x.flat.sup y.flat, ?_⟩
  intro Z z
  simp only [← sup_assoc]
  refine ((x.save z).add (y.save (Z := fun i => Z i ⊔ X)
    (z.mono fun _ k => ⟨k.1.trans le_sup_left, k.2.sup (h.paid_flat x.flat)⟩))).transfer
      (.of_forall fun i => ?_)
  exact le_of_eq (by ring)

theorem sup_zero (x : h.Charge c K X 0) (y : h.Charge c K Y 0) :
    h.Charge c K (X ⊔ Y) 0 := by
  simpa using x.sup y

theorem lower (x : h.Charge c K X d)
    (z : ∀ᶠ i in l, K i ≤ Z i ∧ h.Paid (Z i)) :
    c.Le (fun i => t i * X.gap (Z i)) (fun i => h.cash (Z i) + t i * d) := by
  refine (x.save z).transfer (.of_forall fun i => ?_)
  rw [Cut.gap_eq, sup_comm X]
  linarith [h.cash_nonneg (Z i ⊔ X)]

/-- If we can charge arbitrarily close subobjects of X, we can charge X. -/
theorem approx (f : h.Flat X)
    (e : ∀ ε : ℝ, 0 < ε → ∃ Y, h.Charge c K Y d ∧ Y ≤ X ∧ X.gap Y ≤ ε) :
    h.Charge c K X d := by
  refine ⟨f, ?_⟩
  intro Z z
  refine c.relax fun ε he => ?_
  obtain ⟨Y, y, yx, g⟩ := e ε he
  apply (y.save z).transfer
  filter_upwards [z, c.pos] with i k pos
  have a := (k.2.sup (h.paid_flat y.flat)).submod (h.paid_flat f)
  rw [sup_assoc, sup_eq_right.mpr yx, h.cash_flat f, add_zero] at a
  have b : (Z i ⊔ X).rk - (Z i ⊔ Y).rk ≤ ε := by
    refine (Cut.sub_le_gap ..).trans ?_
    exact (Cut.gap_sup ..).trans (by simpa)
  linarith [h.cash_nonneg ((Z i ⊔ Y) ⊓ X), mul_le_mul_of_nonneg_left b pos.le]

variable {ι : Type*} {F : ι → Cut S}

theorem finite {a : Finset ι} {debt : ι → ℝ} (x : ∀ i ∈ a, h.Charge c K (F i) (debt i)) :
    h.Charge c K (a.sup F) (a.sum debt) := by
  classical
  induction a using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sum_empty]; exact bot
  | insert i a h' ih =>
    rw [Finset.sup_insert, Finset.sum_insert h']
    exact (x i (Finset.mem_insert_self ..)).sup (ih fun _ hi => x _ (Finset.mem_insert_of_mem hi))

theorem span (b : BddAbove (range F)) (x : ∀ i, h.Charge c K (F i) 0) :
    h.Charge c K (Cut.span F) 0 := by
  classical
  refine approx (h.flat_span b fun i => (x i).flat) ?_
  intro ε he
  obtain ⟨a, e⟩ := ((tendsto_const_nhds (x := Cut.span F)).cut_gap (Cut.tendsto_span b)).eventually
    (gt_mem_nhds (by simpa using he)) |>.exists
  have k := finite (a := a) (debt := fun _ => 0) (fun i _ => x i)
  rw [Finset.sum_const_zero] at k
  exact ⟨_, k, Finset.sup_le fun i _ => Cut.le_span b i,
    (show _ < ε from e).le⟩

end Charge

/-- Saving by first joining a flat X, before charging Y. The seed specializes
into X but has zero intersection with X. -/
theorem Charge.saving (y : h.Charge c K Y d) (x : h.Flat X) {r : ℝ} (hr : 0 ≤ r)
    (z : ∀ᶠ i in l, K i ≤ Z i ∧ h.Paid (Z i))
    (disj : ∀ᶠ i in l, Disjoint (K i) X)
    (b : ∀ᶠ i in l, h.Budget r (fun W => W.cut (K i) ≤ W.cut X)) :
    c.Le (fun i => t i * Y.gap X + r * (2 * (K i).rk - (Z i).rk))
      (fun i => h.cash (Z i) + t i * (Z i).rk + t i * d) := by
  refine (y.lower (Z := fun i => Z i ⊔ X)
    (z.mono fun _ k => ⟨k.1.trans le_sup_left, k.2.sup (h.paid_flat x)⟩)).transfer ?_
  filter_upwards [z, disj, b, c.pos] with i k di a pos
  have e := a.save hr k.2 x (fun W s => ⟨W.cut_mono k.1, s⟩)
  have g : Y.gap X ≤ Y.gap (Z i ⊔ X) + (Z i).rk := by
    refine (Y.gap_triangle (Z i ⊔ X) X).trans (add_le_add le_rfl ?_)
    rw [Cut.gap_of_ge le_sup_right, sub_le_iff_le_add]
    exact Cut.rk_sup_le ..
  have f := Cut.rk_mono (sup_le k.1 (inf_le_left (b := X)))
  rw [Cut.rk_sup, (di.mono_right inf_le_right).eq_bot, Cut.rk_bot, sub_zero] at f
  linarith only [e, mul_le_mul_of_nonneg_left g pos.le, mul_le_mul_of_nonneg_left f hr]

end Space.Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
