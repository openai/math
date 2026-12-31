module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Chamber
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Cost
public import OAI.NumberTheory.Langlands.LProfile.Shave
public import OAI.NumberTheory.Langlands.Degree.CapacityRecovery

/-!
# Pure pair and singleton rim formula

`strand` is the scalar chamber value for a pure pair. Its asymptote is
given by degree; it is continuous under increasing exhaustion. A single
extra challenge with spectator mask gives a rank formula using two pure
pairs.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}

/-- Single pure edge. -/
def strand (M : Source s) (a b : ℝ) (P : LProfile G) :=
  rk (diag (M.seat a) (M.seat b) P) / M.k.mult

variable [T2Space G] [SecondCountableTopology G] [KernelAPI]
  (M : Source s) (a b : ℝ) (P : LProfile G)

lemma strand_paid :
    strand M a b P =
      (M.seat b).space.degree.capacity ((M.seat b).kernel P) (max a 0) := by
  rw [strand, rk_diag_paid]
  exact mul_div_cancel_left₀ _ M.mu_pos.ne'

lemma strand_zero (hb : b ≤ P.mass) : strand M a b P = 0 := by
  have h : (M.seat b).kernel P = ⊥ := by
    refine (eq_of_le_of_rk_ge bot_le ?_).symm
    rw [Slot.rk_kernel,
      max_eq_right (sub_nonpos.mpr (show (M.seat b).w ≤ P.mass from hb)), mul_zero, rk_bot]
  rw [strand_paid, h, Degree.capacity_bot]

open scoped RankMetric in
lemma strand_tendsto {F : ℕ → LProfile G} (hf : Monotone F)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (P z))) :
    Tendsto (fun n => strand M a b (F n)) atTop (𝓝 (strand M a b P)) := by
  have hl (n) : F n ≤ P := fun z =>
    ge_of_tendsto (ht z) ((eventually_ge_atTop n).mono fun _ h => hf h z)
  exact ((continuous_rk.tendsto _).comp
    (tendsto_diag _ _ hf hl (P.tendsto_mass_of_le hl ht))).div_const _

lemma strand_asymptote {k : ℝ} (hk : 0 < k) (hb : b = k + P.mass)
    {e : ℝ} (h : dKernel M P k = dModel M P k e) :
    Tendsto (fun v => strand M v b P - v*(M.k.mult*k)) atTop
      (𝓝 (-(M.k.mult * (k*P.moment + e)))) := by
  let x := M.seat b
  have hw : 0 ≤ x.w := show 0 ≤ b by rw [hb]; exact add_nonneg hk.le P.mass_nonneg
  have hd : x.space.degree (x.kernel P) = dModel M P k e := by
    rw [Bundle.degree_apply]
    unfold Slot.kernel Slot.space Slot.room
    rw [x.paid_eq hw, show x.w = _ from hb]
    exact h
  have hr : rk (x.kernel P) = M.k.mult * k := by
    rw [x.rk_kernel, show x.w = _ from hb, add_sub_cancel_right, max_eq_left hk.le]
  have hh := x.space.degree.tendsto_capacity_sub (x.kernel P)
  rw [hr, hd, dModel, EReal.tendsto_coe] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
  rw [strand_paid, max_eq_left hv]

variable {T U : Room R} (L : Trace T) (Q : LProfile G)

namespace Chamber

def single (L : Trace T) (Q : LProfile G) : Chamber s T :=
  ⟨.empty,.empty,{⟨Q,L⟩}⟩

open Ctx

lemma single_rank (y x : Slot s) :
    rk ((single L Q).cut y x P) =
      (T.space.rank - rk L.val) * rk (diag y x (Q+P)) + rk L.val * rk (diag y x P) := by
  let e := (Iso.assoc T x.room y.room).symm
  have eq : (single L Q).cut y x P =
      cyl e.emb (cyl (.inr ..) (diag y x P) ⊓ L.val.boxPlus (diag y x (Q+P))) := by
    simp only [single, cut, eval, Wing.eval_empty, top_inf_eq, rimCut, Finset.inf_singleton]
    rw [add_comm P Q, box_cyl, ← bond_diag, ← bond_diag, cyl_inf, cyl_sup]
    simp only [cyl_cyl, cyl_bond]
    rw [sup_comm]; rfl
  rw [eq, rk_cyl_iso, cyl_inr]
  let d := diag y x P
  let f := diag y x (Q+P)
  have hd : f ≤ d := diag_anti y x (fun z => le_add_of_nonneg_left (Q.nonneg z))
  have hg := Sb.gap_tLeft_sub_boxPlus L.val d f
  rw [gap, gap, inf_eq_right.mpr hd, Sb.rk_tLeft_sub] at hg
  change T.space.rank * _ - _ = (T.space.rank - _) * _ at hg
  change _ = _ * rk f + _ * rk d
  linarith only [hg]

lemma single_val :
    (single L Q).val M a b P =
      (T.space.rank - rk L.val) * strand M a b (Q+P) + rk L.val * strand M a b P := by
  rw [val, single_rank, strand, strand, add_div, mul_div_assoc, mul_div_assoc]

end Chamber

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
