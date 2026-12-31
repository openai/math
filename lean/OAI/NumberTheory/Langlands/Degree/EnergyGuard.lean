module

public import OAI.NumberTheory.Langlands.SliceLaw
public import OAI.NumberTheory.Langlands.Degree.EnergySlice

/-!
# One-sided energy control on slices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped ENNReal NNReal
open MeasureTheory Set

namespace Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (D : Degree L)

variable {x y z : L}

/-- Real-valued net on finite cuts. -/
def netR (t : ℝ) (x : L) : ℝ := (D x).toReal - t * rk x

omit [CutOK L] in
theorem coe_netR (hx : D x ≠ ⊥) (t) : (D.netR t x : EReal) = D.net t x := by
  rw [netR,EReal.coe_sub,D.coe_of_ne_bot hx,net]

theorem netR_super (hx : D x ≠ ⊥) (hy : D y ≠ ⊥) (t) :
    D.netR t x + D.netR t y ≤ D.netR t (x ⊔ y) + D.netR t (x ⊓ y) := by
  obtain ⟨a,b⟩ := D.finite_sup_inf hx hy
  rw [← EReal.coe_le_coe_iff,EReal.coe_add,EReal.coe_add,D.coe_netR hx,D.coe_netR hy,
    D.coe_netR a,D.coe_netR b]
  exact D.net_supermod t x y

variable (h : x ≤ y) (hx : D x ≠ ⊥) (hy : D y ≠ ⊥)

include hx hy

theorem profit_slice_bound (l : x ≤ z) (r : z ≤ y) (hz : D z ≠ ⊥) (t) :
    D.netR t z - D.netR t x ≤ (D.slice' h).profit t := by
  rw [← EReal.coe_le_coe_iff,EReal.coe_sub,D.coe_netR hx,D.coe_netR hz,D.slice'_eq _ hx hy]
  rw [show z = (⟨z,l,r⟩ : RankIcc h).val from rfl, ← D.net_slice h hx hy]
  exact net_le_profit ..

theorem profit_slice_attain (t) :
    ∃ z, x ≤ z ∧ z ≤ y ∧ D z ≠ ⊥ ∧ (D.slice' h).profit t = D.netR t z - D.netR t x := by
  obtain ⟨z,hz⟩ := (D.slice' h).exists_isOpt t
  have hf := (D.slice'_finite hx hy z).mp hz.ne_bot
  refine ⟨z.val,z.lower,z.upper,hf,?_⟩
  apply EReal.coe_injective
  rw [← hz,EReal.coe_sub,D.coe_netR hx,D.coe_netR hf,D.slice'_eq _ hx hy,D.net_slice]

theorem loss_slice (t) :
    (D.slice' h).loss t =
      (D.slice' h).profit (-t) + D.netR (-t) x - D.netR (-t) y := by
  rw [loss,D.total_slice' _ hx hy,RankIcc.rk_eq,RankIcc.val_top,netR,netR]
  ring

theorem loss_slice_bound (l : x ≤ z) (r : z ≤ y) (hz : D z ≠ ⊥) (t) :
    D.netR (-t) z - D.netR (-t) y ≤ (D.slice' h).loss t := by
  rw [D.loss_slice _ hx hy]
  linarith [D.profit_slice_bound h hx hy l r hz (-t)]

theorem loss_slice_attain (t) :
    ∃ z, x ≤ z ∧ z ≤ y ∧ D z ≠ ⊥ ∧
      (D.slice' h).loss t = D.netR (-t) z - D.netR (-t) y := by
  obtain ⟨z,l,r,hz,e⟩ := D.profit_slice_attain h hx hy (-t)
  exact ⟨z,l,r,hz,by rw [D.loss_slice _ hx hy,e,sub_add_cancel]⟩

theorem gain_mono (hyz : y ≤ z) (hz : D z ≠ ⊥) :
    (D.slice' h).gainEnergy ≤ (D.slice' (h.trans hyz)).gainEnergy := by
  apply gainEnergy_le
  intro t
  obtain ⟨w,l,r,hw,e⟩ := D.profit_slice_attain h hx hy t
  rw [e]
  exact D.profit_slice_bound _ hx hz l (r.trans hyz) hw t

theorem loss_mono (hzx : z ≤ x) (hz : D z ≠ ⊥) :
    (D.slice' h).lossEnergy ≤ (D.slice' (hzx.trans h)).lossEnergy := by
  apply lossEnergy_le
  intro t
  obtain ⟨w,l,r,hw,e⟩ := D.loss_slice_attain h hx hy t
  rw [e]
  exact D.loss_slice_bound _ hz hy (hzx.trans l) r hw t

omit hx hy

def gainAbove (x : L) := (D.slice' (le_top (a := x))).gainEnergy
def lossBelow (x : L) := (D.slice' (bot_le (a := x))).lossEnergy

theorem gainAbove_lt (rx : D.Regular x) : D.gainAbove x < ⊤ := (hn_l2_iff _ |>.mp rx.high).1

theorem lossBelow_lt (rx : D.Regular x) : D.lossBelow x < ⊤ := (hn_l2_iff _ |>.mp rx.low).2

theorem slice_finite_guard (fx : D x ≠ ⊥) (fy : D y ≠ ⊥)
    (g : D.gainAbove x < ⊤) (l : D.lossBelow y < ⊤) :
    D.sliceEnergy h < ⊤ := by
  rw [sliceEnergy_lt_top,hn_l2_iff]
  exact ⟨fx,fy,(D.gain_mono _ fx fy le_top D.top_ne_bot).trans_lt g,
    (D.loss_mono _ fx fy bot_le D.bot_ne_bot).trans_lt l⟩

theorem slice_finite_regular (rx : D.Regular x) (ry : D.Regular y) :
    D.sliceEnergy h < ⊤ :=
  D.slice_finite_guard _ rx.finite ry.finite (D.gainAbove_lt rx) (D.lossBelow_lt ry)

theorem regular_on_slice (rx : D.Regular x) (ry : D.Regular y) (a : RankIcc h) :
    (D.slice' h).Regular a ↔ D.Regular a.val := by
  rw [regular_iff, D.sliceEnergy_nest _ rx.finite ry.finite,
    D.sliceEnergy_nest _ rx.finite ry.finite]
  refine ⟨fun p => ?_, fun ra =>
    ⟨D.slice_finite_regular _ rx ra, D.slice_finite_regular _ ra ry⟩⟩
  apply D.regular_iff.mpr
  exact ⟨(D.subdivide bot_le a.lower).trans_lt
    (ENNReal.add_lt_top.mpr ⟨(D.regular_iff.mp rx).1,p.1⟩),
    (D.subdivide a.upper le_top).trans_lt
    (ENNReal.add_lt_top.mpr ⟨p.2,(D.regular_iff.mp ry).2⟩)⟩

theorem regular_finite_all (rx : D.Regular x) : D.energy < ⊤ :=
  (D.energy_le_split rx.finite).trans_lt (ENNReal.add_lt_top.mpr (D.regular_iff.mp rx))

theorem regular_bot_iff : D.Regular ⊥ ↔ D.hn.L2 := by
  rw [regular_iff,sliceEnergy_all,energy_lt_top,D.sliceEnergy_self D.bot_ne_bot]
  simp

theorem regular_top_iff : D.Regular ⊤ ↔ D.hn.L2 := by
  rw [regular_iff,sliceEnergy_all,energy_lt_top,D.sliceEnergy_self D.top_ne_bot]
  simp

theorem regular_guard (d : D.hn.L2) (fx : D x ≠ ⊥)
    (g : D.gainAbove x < ⊤) (l : D.lossBelow x < ⊤) : D.Regular x :=
  D.regular_iff.mpr
    ⟨D.slice_finite_guard _ D.bot_ne_bot fx (D.gainAbove_lt (D.regular_bot_iff.mpr d)) l,
     D.slice_finite_guard _ fx D.top_ne_bot g (D.lossBelow_lt (D.regular_top_iff.mpr d))⟩

theorem hn_slice' (tx : D.Tight x) (ty : D.Tight y) :
    (D.slice' h).hn = D.hn.slice h := by
  rw [D.slice'_eq _ tx.ne_bot ty.ne_bot]
  exact hn_slice h tx ty

theorem regular_tight (d : D.hn.L2) (tx : D.Tight x) : D.Regular x := by
  refine ⟨tx.ne_bot, ?_, ?_⟩
  · rw [D.hn_slice' _ D.tight_bot tx]; exact d.slice _
  · rw [D.hn_slice' _ tx D.tight_top]; exact d.slice _

theorem grid_lt_iff {n} (C : FlagChain L n) :
    D.gridEnergy C < ⊤ ↔ ∀ k, D.Regular (C.cut k) :=
  ⟨D.regular_of_grid C,fun rx =>
    ENNReal.sum_lt_top.mpr fun _ _ => D.slice_finite_regular _ (rx _) (rx _)⟩

end Degree

end OAI.NumberTheory.Langlands
