module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Refine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.SheetBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter
open scoped ENNReal Topology

namespace Wire

variable {C : Type*} [Category* C] [Abelian C] {J : Type*}

/-- Raising off a decrement X to take us into nonnegative widths. -/
structure SlotLift (p : Pole) (x : Cut Pole) where
  bump : Pole
  nonneg : 0 ≤ bump
  fresh : apart x.val bump
  high : 0 ≤ (p + bump - x.val).width

theorem slotLift_exists (p : Pole) (x : Cut Pole) : Nonempty (SlotLift p x) := by
  obtain ⟨q,hq,hf,h⟩ := PoleSite.fresh x.2 (posPart_nonneg (x.val.width - p.width))
  refine ⟨⟨q,hq,hf,?_⟩⟩
  change q.width = _ at h
  simp [h]

  linarith [le_posPart (x.val.width - p.width)]

section Slots

variable (W : Wire C) {p : Pole} {x : Cut Pole} (l : SlotLift p x)

/-- The slot ending at `p` and starting at `p-x`, using an auxiliary increase. -/
abbrev slotObj : C := (W.cut (sub_le_self (p + l.bump) x.2)).quot

def slotEval : W.obj p ⟶ W.slotObj l :=
  W.incl (le_add_of_nonneg_right l.nonneg) ≫ (W.cut (sub_le_self _ x.2)).proj

lemma kernel_slotEval :
    kernelSubobject (W.slotEval l) = W.cut (sub_le_self p x.2) := by
  rw [slotEval, Subobject.kernel_comp, ←Subobject.pull_bot, Subobject.pull_proj_bot,
    W.pull_cut]
  apply W.cut_congr
  rw [show p + l.bump - x.val = p - x.val + l.bump by abel]
  calc
    _ = (p - x.val + l.bump) ⊓ (p - x.val + x.val) := by rw [sub_add_cancel]
    _ = p - x.val := by
      rw [← add_inf, inf_comm l.bump, (Pole.apart_iff x.2 l.nonneg).mp l.fresh, add_zero]

variable {W} [Length C]

lemma Standard.len_slotObj (hw : W.Standard) :
    len (W.slotObj l) = x.val.width := by
  have h := l.high
  have h' := h.trans (Pole.width_le_width (sub_le_self _ x.2))
  rw [slotObj, len_quot, W.size_cut, hw, hw, posPart_eq_self.mpr h', posPart_eq_self.mpr h,
    Pole.width_sub]
  abel

end Slots

variable (W : Wire C) (p : Pole) (x : J → Cut Pole)

lemma ker_finset (hx : Pairwise fun i j => apart (x i).val (x j).val) (s : Finset J) :
    s.inf (fun i => W.cut (sub_le_self p (x i).2)) =
      W.cut (sub_le_self p (show 0 ≤ ∑ i ∈ s, (x i).val from
        Finset.sum_nonneg (fun i _ => (x i).2))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, ←W.cut_refl]
    exact W.cut_congr _ _ (by simp)
  | @insert a s ha ih =>
    rw [Finset.inf_insert, ih, W.meet]
    apply W.cut_congr
    rw [Finset.sum_insert ha]
    ext z
    change min (p z - _ ) (p z - _) = p z - (_ + _)
    by_cases h : (x a).val z = 0
    · rw [h, sub_zero, zero_add, min_eq_right]
      exact sub_le_self _ ((Finset.sum_nonneg (s := s) (fun i _ => (x i).2)) z)
    · have hz : (∑ i ∈ s, (x i).val) z = 0 := by
        rw [Pole.sum_apply]
        exact Finset.sum_eq_zero (fun i hi => (hx (ne_of_mem_of_not_mem hi ha).symm z).resolve_left h)
      rw [hz, sub_zero, add_zero, min_eq_left]
      exact sub_le_self _ ((x a).2 z)

variable [Length C]

variable {W} in
lemma Standard.len_ker_finset (hw : W.Standard)
    (hx : Pairwise fun i j => apart (x i).val (x j).val) (s : Finset J) :
    len (s.inf (fun i => W.cut (sub_le_self p (x i).2))).quot =
      min (len (W.obj p)) (∑ i ∈ s, (x i).val.width) := by
  rw [ker_finset W p x hx, len_quot, W.size_cut, hw, hw, Pole.width_sub, Pole.width_sum]
  have h : 0 ≤ ∑ i ∈ s, (x i).val.width :=
    Finset.sum_nonneg (fun i _ => Pole.width_nonneg (x i).2)
  generalize p.width = w
  generalize ∑ i ∈ s, (x i).val.width = u at *
  change max w 0 - max (w-u) 0 = min (max w 0) u
  grind

variable [Length.Complete C]

/-- Common kernel of evaluations for any set of decrements. -/
def localKernel : Subobject (W.obj p) :=
  ⨅ i, W.cut (sub_le_self p (x i).2)

lemma localKernel_eq (l : ∀ i, SlotLift p (x i)) :
    W.localKernel p x = ⨅ i, kernelSubobject (W.slotEval (l i)) := by
  simp [localKernel, kernel_slotEval]

variable {W}

/-- One-axis formula: quotient by the common kernel for drops on disjoint cells
has length equal to the lesser of available section length and total mass.
The latter may be infinite. We allow general decrements on disjoint supports. -/
theorem Standard.len_localKernel_quot (hw : W.Standard)
    (hx : Pairwise fun i j => apart (x i).val (x j).val) :
    ENNReal.ofReal (len (W.localKernel p x).quot) =
      min (ENNReal.ofReal (len (W.obj p))) (⨆ s : Finset J, ∑ i ∈ s, ENNReal.ofReal (x i).val.width) := by
  have hcont : Continuous (fun A : Subobject (W.obj p) => len A.quot) := by
    simp_rw [len_quot]
    exact continuous_const.sub continuous_size
  have h := tendsto_finset_inf (fun i => W.cut (sub_le_self p (x i).2))
  apply tendsto_nhds_unique (ENNReal.tendsto_ofReal ((hcont.tendsto _).comp h))
  simp only [Function.comp_apply, hw.len_ker_finset p x hx, ENNReal.ofReal_min,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => Pole.width_nonneg (x i).2)]
  exact tendsto_const_nhds.min ENNReal.hasSum

end Wire

namespace Cell

/-- A drop on the cell, with nonnegative real depth. -/
def dropCut (c : Cell) (s : NNReal) : Cut Pole :=
  ⟨(s:ℝ) • c.pole, smul_nonneg s.coe_nonneg c.pole_nonneg⟩

lemma width_dropCut (c : Cell) (s : NNReal) :
    (c.dropCut s).val.width = s * c.mass := by
  simp [dropCut]

lemma apart_dropCut {c d : Cell} (h : Disjoint c.set d.set) (s t : NNReal) :
    apart (c.dropCut s).val (d.dropCut t).val := by
  intro x
  by_cases hx : x ∈ c.set
  · right
    change (t:ℝ) * d.set.indicator 1 x = 0
    simp [Set.indicator_of_notMem (Set.disjoint_left.mp h hx)]
  · left
    change (s:ℝ) * c.set.indicator 1 x = 0
    simp [hx]

end Cell

/-- The cell specialization of the one-axis formula. -/
theorem Wire.Standard.len_drop_quot
    {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {J : Type*} {W : Wire C} (hw : W.Standard)
    (p : Pole) (c : J → Cell) (s : J → NNReal)
    (hc : Pairwise fun i j => Disjoint (c i).set (c j).set) :
    ENNReal.ofReal (len (W.localKernel p (fun i => (c i).dropCut (s i))).quot) =
      min (ENNReal.ofReal (len (W.obj p))) (⨆ t : Finset J,
        ∑ i ∈ t, ENNReal.ofReal ((s i : ℝ) * (c i).mass)) := by
  rw [hw.len_localKernel_quot]
  · simp_rw [Cell.width_dropCut]
  · exact fun _ _ h => Cell.apart_dropCut (hc h) _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
