module

public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C07.Separator.Billed
public import OAI.NumberTheory.BSD.C07.Pair.Mean.Bound
import OAI.NumberTheory.BSD.C07.Separator.Prices
import OAI.NumberTheory.BSD.C14.Dual.Sat
import OAI.NumberTheory.BSD.C03.Strict

/-!
# Billing trial hits

Pass from a cone fee bound to `Trial.Billed` for the hits: these
intersect a cone condition with a limit on cost from an integral kernel.
Here the latter cost is absorbed by the slot degree budget.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter OrderDual
open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD
open Separator

variable {A : AC}

namespace BDiag.Pre

variable [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
  {x : RDiag A pr}

public theorem cost_iInf_ker_le_mass [SlotAPI] (hx : x.Pre V)
    {y : RDiag A pr} (hy : y.Pre V)
    (B : Box) {ι : Type*} [Finite ι] (f : ι → (x ⟶ᴰ y)) :
    (x.slot B B.m).cost (toDual (⨅ i, ((f i).slot B B.m).fiber.ker)) ≤
      (x.slot B B.m).mass := by
  rw [AC.Bundle.cost_le_iff, sub_self, WithBot.coe_zero, ofDual_toDual]
  let g i := (f i).tape B.m
  have hf (s : Finset ι) :
      0 ≤ (x.tape B.m).deg (⨅ i ∈ s, (g i).fiber.ker) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [(hx.tape_neutral B.m).1]
    | insert i s hi ih =>
      rw [Finset.iInf_insert, inf_comm]
      refine ih.trans (((g i).deg_le _).trans (add_le_of_nonpos_right ?_))
      simpa using (hy.tape_neutral B.m).2 _
  rw [← Obj.Hom.map_comap_of_surjective (hx.eval_fiber_surjective le_rfl)
    (⨅ i, ((f i).slot B B.m).fiber.ker)]
  refine le_trans ?_ ((x.eval B B.m).deg_le_map_of_injective
    (hx.eval_fiber_injective le_rfl) _)
  rw [Obj.Hom.comap_iInf]
  have ker (i) :
      (x.eval B B.m).fiber.comap ((f i).slot B B.m).fiber.ker = (g i).fiber.ker := by
    rw [← Obj.Hom.ker_comp, ← AC.Bundle.Hom.comp_fiber, (f i).natural_eval,
      AC.Bundle.Hom.comp_fiber, Obj.Hom.ker_comp,
      Obj.Hom.ker_eq_bot.mpr (hy.eval_fiber_injective le_rfl), Obj.Hom.comap_bot]
  simp_rw [ker]
  let := Fintype.ofFinite ι
  simpa using hf Finset.univ

public theorem cost_ker_le_mass [SlotAPI] (hx : x.Pre V)
    {y : RDiag A pr} (hy : y.Pre V)
    (B : Box) (f : x ⟶ᴰ y) :
    (x.slot B B.m).cost (toDual (f.slot B B.m).fiber.ker) ≤
      (x.slot B B.m).mass := by
  simpa using hx.cost_iInf_ker_le_mass hy B (fun _ : Unit => f)

public theorem slot_cost_nonneg [SlotAPI] (hx : x.Pre V) {B : Box} {w : ℝ} (h : B.m ≤ w)
    (U : (x.slot B w).DCut) : 0 ≤ (x.slot B w).cost U := by
  by_cases hu : (x.slot B w).DGood U
  · rw [hu.cost_eq, WithTop.coe_nonneg]
    exact sub_nonneg.mpr (hx.slot_price_le_mass h hu.good)
  · exact le_of_le_of_eq le_top (((x.slot B w).cost_eq_top U).mpr hu).symm

end BDiag.Pre

namespace C07.Trial.Billed
open C07.Separator

variable {B : Box} {S : A.Bundle} {d : Dial} {hit : ℝ → Sig → S.DCut} {K : ℝ}

/-- Charges a cone by its fee alone. -/
public theorem of_mean
    (hm : ∀ {X D : ℝ}, d.Good B X → 0 < D → D ≤ X → ∀ k,
      MeanBound S (hit · k) X D K (singleFee B d.a d.c D)) :
    Billed K B S d hit := by
  intro X D hg hd hx k
  obtain ⟨_,_,hm',hi⟩ := hm hg hd hx k
  exact .of_meas hm' hi

private theorem fee_nonneg {X D : ℝ} (hg : d.Good B X) (hd : 0 < D) (hx : D ≤ X) :
    0 ≤ singleFee B d.a d.c D :=
  le_trans (div_nonneg (mul_nonneg B.band.lower_pos.le B.pos.le) B.band.ell_pos.le)
    (floor_le_singleFee hg hd hx)

public theorem mono (h : Billed K B S d hit) {L : ℝ} (hL : K ≤ L) :
    Billed L B S d hit := by
  intro X D hg hd hx k
  exact (h hg hd hx k).relax (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL
      (mul_nonneg hd.le S.rank_nonneg)) (fee_nonneg hg hd hx)))

/-- Modify off the good interval. -/
public theorem congr (h : Billed K B S d hit) {hit' : ℝ → Sig → S.DCut}
    (hh : ∀ {e}, d.Good B e → hit' e = hit e) :
    Billed K B S d hit' := by
  intro X D hg hd hx k
  refine (h hg hd hx k).mono ?_ le_rfl
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with e he
  rw [hh (hg.mono le_rfl ((sub_nonneg.mpr hx).trans_lt he.1) he.2.le)]

/-- Submodularity adds charges. -/
public theorem inf {L : ℝ} {hit' : ℝ → Sig → S.DCut}
    (h : Billed K B S d hit) (h' : Billed L B S d hit')
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hn : ∀ U, 0 ≤ S.cost U) :
    Billed (K + L) B S d (fun e k => hit e k ⊓ hit' e k) := by
  intro X D hg hd hx k
  refine ((h hg hd hx k).add (h' hg hd hx k)).mono ?_ ?_
  · filter_upwards with e
    exact (WithTop.toENNReal_mono ((le_add_of_nonneg_right (hn _)).trans
      (S.cost_submod _ _))).trans WithTop.toENNReal_add_le
  · have := S.rank_nonneg
    have := fee_nonneg hg hd hx
    rw [mul_add, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Scaled cost transfer (e.g. tensor spectator or integral isomorphism). -/
public theorem transfer (h : Billed K B S d hit) {T : A.Bundle}
    {hit' : ℝ → Sig → T.DCut} {r : ℝ} (hr : 0 ≤ r) (he : T.rank = r * S.rank)
    (hl : ∀ e k, T.cost (hit' e k) ≤ (r : WithTop ℝ) * S.cost (hit e k)) :
    Billed K B T d hit' := by
  intro X D hg hd hx k
  refine ((h hg hd hx k).scale (ENNReal.ofReal r)).mono ?_ ?_
  · filter_upwards with e
    rw [← WithTop.toENNReal_coe_mul hr]
    exact WithTop.toENNReal_mono (hl e k)
  · rw [he, ← ENNReal.ofReal_mul hr]
    exact (congrArg ENNReal.ofReal (by ring)).le

/-- Pay a charge by total slot mass. -/
public theorem of_mass [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr} {x : RDiag A pr}
    (hx : x.Pre V) (hK : 0 ≤ K) (hd : x.DegreeBound K)
    {hit : ℝ → Sig → (x.slot B B.m).DCut}
    (h : ∀ e k, (x.slot B B.m).cost (hit e k) ≤ (x.slot B B.m).mass) :
    Billed (4 * (1 + 2 * K)) B (x.slot B B.m) d hit := by
  intro X D hg hD hx'
  have hs : (x.slot B B.m).mass ≤
      (x.slot B B.m).rank * (4 * (1 + 2 * K)) * singleFee B d.a d.c D := by
    rw [hx.slot_rank, mul_assoc, mul_assoc]
    refine (hd _ _).trans (mul_le_mul_of_nonneg_left ?_ x.rho_nonneg)
    simpa only [mul_assoc] using budget_le_singleFee hK hg hD hx'
  intro k
  refine (Bill.const (c := ENNReal.ofReal (x.slot B B.m).mass)).mono
    (Eventually.of_forall fun e => WithTop.toENNReal_mono (h e k)) ?_
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_sub_cancel, mul_comm,
    ← ENNReal.ofReal_mul hD.le]
  exact ENNReal.ofReal_le_ofReal (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs hD.le)

end C07.Trial.Billed
end OAI.NumberTheory.BSD
