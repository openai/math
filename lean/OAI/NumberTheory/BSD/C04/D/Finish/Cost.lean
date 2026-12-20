module

public import Mathlib.Topology.Order.WithTop
public import OAI.NumberTheory.BSD.C04.D.Finish.DCut
public import OAI.NumberTheory.BSD.C14.Dual.Basic
public import OAI.NumberTheory.BSD.C03.Transport.Defs

/-!
# Cost inequality for transport

Reformulate price convergence for dual cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Transport.Link

open HeckeWeil.AR Filter OrderDual
open scoped Topology HeckeWeil.AR.DualLen

variable {ι : Type*} {u : Ultrafilter ι}
variable {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable {P : Transport u A B}
variable {X : ∀ i, (A i).Bundle} {x : B.Bundle}
variable (l : P.Link X x)
variable {U : ∀ i, (X i).DCut} {V : x.DCut}

theorem tendsto_dual_len (k : l.fiber.relDCut U V) :
    Tendsto (fun i => len (U i)) u (𝓝 (len V)) :=
  P.limit.tendsto_dual_len_one k

theorem lower (k : l.fiber.relDCut U V) (r : ℝ)
    (h : ∀ s > r, ∀ᶠ i in (u : Filter ι), (X i).DGood (U i) ∧ (X i).fee (U i) ≤ s) :
    x.DGood V ∧ x.fee V ≤ r := by
  have hu : x.Good (ofDual V) ∧ x.mass - r ≤ x.price (ofDual V) := by
    rw [← k.undual.eq]
    refine l.upper _ _ fun t ht => ?_
    obtain ⟨s, hs, hs'⟩ := exists_between (show r < x.mass - t from lt_sub_comm.mp ht)
    filter_upwards [h s hs, l.tendsto_mass.eventually
      (lt_mem_nhds (lt_sub_iff_add_lt.mp hs'))] with i ⟨hg, hi⟩ hm
    refine ⟨hg.good, ?_⟩
    rw [Bundle.price_ofDual]
    exact le_sub_comm.mp (hi.trans (lt_sub_iff_add_lt.mpr hm).le)
  exact ⟨hu.1, sub_le_comm.mp hu.2⟩

theorem fee_le_of_le (k : l.fiber.relDCut U V)
    {r : ℝ} {f : ι → ℝ} (ht : Tendsto f u (𝓝 r))
    (h : ∀ᶠ i in (u : Filter ι), (X i).DGood (U i) ∧ (X i).fee (U i) ≤ f i) :
    x.DGood V ∧ x.fee V ≤ r :=
  l.lower k r fun _ hs =>
    (h.and (ht.eventually (ge_mem_nhds hs))).mono fun _ ⟨⟨hg, hi⟩, he⟩ => ⟨hg, hi.trans he⟩

theorem cost_le (k : l.fiber.relDCut U V)
    {r : WithTop ℝ}
    (h : ∀ s : ℝ, r < ↑s → ∀ᶠ i in (u : Filter ι), (X i).cost (U i) ≤ ↑s) :
    x.cost V ≤ r := by
  cases r with
  | top => exact le_top
  | coe r =>
    exact Bundle.cost_le_coe.mpr (l.lower k r fun _ hs =>
      (h _ (WithTop.coe_lt_coe.mpr hs)).mono fun _ hi => Bundle.cost_le_coe.mp hi)

theorem cost_le_of_le (k : l.fiber.relDCut U V)
    {r : WithTop ℝ} {f : ι → WithTop ℝ} (ht : Tendsto f u (𝓝 r))
    (h : ∀ᶠ i in (u : Filter ι), (X i).cost (U i) ≤ f i) :
    x.cost V ≤ r :=
  l.cost_le k fun _ hs =>
    (h.and (ht.eventually (ge_mem_nhds hs))).mono fun _ ⟨hi, he⟩ => hi.trans he

theorem cost_le_of_le_coe (k : l.fiber.relDCut U V)
    {r : ℝ} {f : ι → ℝ} (ht : Tendsto f u (𝓝 r))
    (h : ∀ᶠ i in (u : Filter ι), (X i).cost (U i) ≤ ↑(f i)) :
    x.cost V ≤ ↑r :=
  l.cost_le_of_le k ((WithTop.continuous_coe.tendsto r).comp ht) h

theorem cost_le_tendsto (k : l.fiber.relDCut U V)
    {r : WithTop ℝ} (ht : Tendsto (fun i => (X i).cost (U i)) u (𝓝 r)) :
    x.cost V ≤ r :=
  l.cost_le_of_le k ht (.of_forall fun _ => le_rfl)

theorem eventually_lt_cost (k : l.fiber.relDCut U V)
    {r : WithTop ℝ} (h : r < x.cost V) :
    ∀ᶠ i in (u : Filter ι), r < (X i).cost (U i) := by
  by_contra he
  apply h.not_ge
  exact l.cost_le_of_le k tendsto_const_nhds
    ((u.eventually_not.mpr he).mono fun _ hi => not_lt.mp hi)

/-- Recovery of a dual cut: transport, all good, fee converges. -/
def DRecover (U : ∀ i, (X i).DCut) (V : x.DCut := l.fiber.dcut U) : Prop :=
  l.Recover (fun i => ofDual (U i)) (ofDual V)

theorem lift_drecover [P.IsOnto] (h : x.DGood V) : ∃ U, l.DRecover U V :=
  l.lift_recover h.good

variable {l}

namespace DRecover

theorem recover (h : l.DRecover U V) :
    l.Recover (fun i => ofDual (U i)) (ofDual V) :=
  h

theorem all (h : l.DRecover U V) : ∀ i, (X i).DGood (U i) := h.recover.all

theorem rel (h : l.DRecover U V) : l.fiber.relDCut U V := h.recover.rel

theorem good (h : l.DRecover U V) : x.DGood V := h.recover.good

theorem tendsto (h : l.DRecover U V) :
    Tendsto (fun i => (X i).fee (U i)) u (𝓝 (x.fee V)) :=
  l.tendsto_mass.sub h.recover.tendsto

theorem tendsto_cost (h : l.DRecover U V) :
    Tendsto (fun i => (X i).cost (U i)) u (𝓝 (x.cost V)) := by
  rw [h.good.cost_eq, show (fun i => (X i).cost (U i)) = fun i => ↑((X i).fee (U i)) from
    funext fun i => (h.all i).cost_eq]
  exact (WithTop.continuous_coe.tendsto _).comp h.tendsto

end DRecover

variable (l)

/-- Constructor using good cuts, transport and an upper bound on the limiting fee
(along the family) by the fee at the limit. -/
theorem drecover (g : ∀ i, (X i).DGood (U i)) (k : l.fiber.relDCut U V)
    (gv : x.DGood V)
    (h : ∀ s > x.fee V, ∀ᶠ i in (u : Filter ι), (X i).fee (U i) ≤ s) :
    l.DRecover U V := by
  have t : Tendsto (fun i => (X i).fee (U i)) u (𝓝 (x.fee V)) := by
    apply tendsto_order.2
    constructor
    · intro s hs
      have hs' : ↑s < x.cost V := by
        rw [gv.cost_eq]; exact WithTop.coe_lt_coe.mpr hs
      filter_upwards [l.eventually_lt_cost k hs'] with i hi
      rw [(g i).cost_eq] at hi
      exact WithTop.coe_lt_coe.mp hi
    · intro s hs
      obtain ⟨s', h₁, h₂⟩ := exists_between hs
      exact (h s' h₁).mono fun _ hi => hi.trans_lt h₂
  refine ⟨g, k.undual, gv.good, ?_⟩
  simp_rw [Bundle.price_ofDual]
  exact l.tendsto_mass.sub t

theorem drecover_of_tendsto (g : ∀ i, (X i).DGood (U i)) (k : l.fiber.relDCut U V)
    (gv : x.DGood V) (h : Tendsto (fun i => (X i).fee (U i)) u (𝓝 (x.fee V))) :
    l.DRecover U V :=
  l.drecover g k gv fun _ hs => h.eventually (ge_mem_nhds hs)

end OAI.NumberTheory.BSD.AC.Transport.Link
