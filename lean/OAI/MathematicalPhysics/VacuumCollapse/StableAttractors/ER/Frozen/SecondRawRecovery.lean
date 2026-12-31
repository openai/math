module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TimeMask -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QSecant -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.WaveEinsteinSuperposition -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Determination of spacetime jets from Cauchy jets

If the spatial Cauchy data agree to order n and n-1, and the
equation residuals agree to order n-2, the fields agree to order n
in spacetime.

Here for the reduced Einstein system with given settings, and
its linearization. No dependence on how the field equations arose:
we take the *jet* of a possibly nonzero residual as datum; this
in particular lets us work at seam points (see Aug.Seam).

Reduce via secant to a linear equation, and use quantitative
recovery for the latter (with bound zero).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

open Set Filter Topology Wave
open Gauge -- internal

-- begin internal

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E} {n : ℕ}

lemma of_agree (h : JEq x n f g) :
    ordinary.Sym n (fun y => f y - g y) x (fun _ => 1) 0 := by
  refine .of_one_cost (.of_ev (.all (h.left.sub h.right))) fun w hw _ => ?_
  simp only [pds_sub w (h.left.lower hw) (h.right.lower hw), h.jets w hw, sub_self]
  exact .zero

lemma to_agree (hf : CAt n f x) (hg : CAt n g x)
    (h : ordinary.Sym n (f-g) x (fun _ => 1) 0) : JEq x n f g := by
  refine ⟨hf, hg, fun w hw => ?_⟩
  rw [← sub_eq_zero, ← pds_sub w (hf.lower hw) (hg.lower hw)]
  obtain ⟨_, _, hb⟩ := (h.bound_one w hw).factor
  apply Ev.const_iff.mp
  exact hb.mono fun b => by simpa using! b.2

end

-- end internal

section

variable {z : X 4} {n : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equality of the jets of the Cauchy data, with regularity. -/
public structure Agree (z : X 4) (n : ℕ) (u v : X 4 → E) : Prop where
  two : 2 ≤ n
  left : CAt n u z
  right : CAt n v z
  field : JEq z.tail n (u ∘ X.cons (z 0)) (v ∘ X.cons (z 0))
  speed : JEq z.tail (n-1 : ℕ) (pd 0 u ∘ X.cons (z 0)) (pd 0 v ∘ X.cons (z 0))

namespace Agree

-- begin internal

section
variable {u v : X 4 → E} (a : Agree z n u v)
include a

lemma value : u z = v z := by simpa using a.field.value

lemma lo : 2 ≤ (n : ℕ∞) := by exact_mod_cast a.two

lemma back : (↑(n-2 : ℕ) : ℕ∞) + 2 ≤ n := by exact_mod_cast (Nat.sub_add_cancel a.two).le

lemma low : ∀ᶠ y in 𝓝 z, CAt 2 u y ∧ CAt 2 v y :=
  (a.left.lower a.lo).ev_nat.and (a.right.lower a.lo).ev_nat

end

-- end internal

/-- Spacetime determination for general linear equations. -/
public lemma recover {ι : Type} [Fintype ι] {u v f p : X 4 → ι → E}
    (a : Agree z n u v) (hr : JEq z (n-2 : ℕ) f p)
    {A : LinearEq ι} (hA : CAt (n-2 : ℕ) A z)
    (eqn : ∀ᶠ y in 𝓝 z,
      (A y).acc (u-v) y + (f y - p y) = pds [0, 0] (u-v) y) :
    JEq z n u v := /-impl-/ by
  apply to_agree a.left a.right
  refine TimeMask.linear_reach ?_
    (.all (subset_closure (mem_interior_iff_mem_nhds.mpr eqn)))
    (.of_one_cost (.of_ev (.all hA)) fun _ _ _ => .const _) (of_agree hr) .refl
  refine TimeMask.start (.of_ev (.all (a.left.sub a.right))) (of_agree a.field) fun _ => ?_
  simp only [zero_mul]
  refine (of_agree a.speed).congr (.all ?_)
  intro
  have ht : Tendsto (X.cons (z 0)) (𝓝 z.tail) (𝓝 z) := by
    simpa using (cAt_cons (k := 0) (z 0) z.tail).continuousAt.tendsto
  exact (ht.eventually a.low).mono fun _ h => pd_sub _ (h.1.diff (by decide)) (h.2.diff (by decide))

end Agree
end

variable {z : X 4} {d : Frozen} {g u v : TenF} {n : ℕ}

namespace Agree

-- begin internal

lemma secant_reg {k : ℕ∞} {Q : QEq IdS} (hu : CAt (k+1) u z) (hv : CAt (k+2) v z)
    (h : ∀ g ∈ segment ℝ (v z) (u z), Q.Reg (k+1) z g) :
    CAt k (Q.secant u v) z := by
  have hs : CAt k (slots v (pd 0 v)) z := by
    refine CAt.pi_iff.mpr fun i => ?_
    simp only [Slot.slots_pds]
    exact CAt.pi_iff.mp (hv.pds _ (add_le_add le_rfl (by exact_mod_cast Slot.word_length i))) i.2
  have hj := hu.jet (hu.pd 0 le_rfl)
  exact CAt.chain (f := fun y => (y, jet u (pd 0 u) y, slots v (pd 0 v) y))
    (QSym.line_reg h) (contDiffAt_id.prodMk (hj.prodMk hs))

-- end internal

/-- Determination for the metric equation. -/
public lemma raw (a : Agree z n u v) (hd : CAt ⊤ d.data z) (ht : Temporal (unpack (u z)))
    (hr : JEq z (n-2 : ℕ) (d.F u) (d.F v)) : JEq z n u v := /-impl-/ by
  -- Near z both metrics are close to u(z).
  obtain ⟨r, hp, sub⟩ := Metric.mem_nhds_iff.mp (temporal_eventually ht)
  have ht' : ∀ᶠ y in 𝓝 z, ∀ g ∈ segment ℝ (v y) (u y), Temporal (unpack g) := by
    filter_upwards [a.left.continuousAt (Metric.ball_mem_nhds _ hp),
      a.right.continuousAt (Metric.ball_mem_nhds _ hp)] with y hu hv
    change v y ∈ Metric.ball (v z) r at hv
    rw [← a.value] at hv
    exact fun _ hg => sub ((convex_ball _ _).segment_subset hv hu hg)

  -- Subtract using the secant coefficient.
  refine a.recover hr (secant_reg (Q := d.qeq)
    (a.left.lower ((add_le_add le_rfl (by decide)).trans a.back)) (a.right.lower a.back)
    (fun _ hg => qeq_reg (hd.lower le_top) (ht'.self_of_nhds _ hg))) ?_
  filter_upwards [ht', (hd.lower (show 1 ≤ _ from le_top)).ev_nat, a.low] with y ht hd huv
  rw [QSym.secant_acc (fun _ hg => qeq_reg hd (ht _ hg)) huv.1 huv.2,
    d.F_eq_acc (ht _ (right_mem_segment ..)) huv.1,
    d.F_eq_acc (ht _ (left_mem_segment ..)) huv.2]
  rw [sub_add_sub_comm, add_sub_cancel, add_sub_cancel]
  exact (pds_sub [0, 0] huv.1 huv.2).symm

end Agree

public lemma linF_germ_sub (d : Frozen) (g : TenF) (hu : CAt 2 u z) (hv : CAt 2 v z) :
    d.linF g (u-v) =ᶠ[𝓝 z] d.linF g u - d.linF g v := /-impl-/ by
  filter_upwards [hu.ev_nat, hv.ev_nat] with _ hu hv using d.linF_apply_sub g hu hv

public lemma linF_germ (d : Frozen) (hg : ContinuousAt g z)
    (ht : Temporal (unpack (g z))) (hu : CAt 2 u z) :
    ∀ᶠ y in 𝓝 z, (d.eWave g y).acc u y + d.linF g u y = pds [0, 0] u y := /-impl-/ by
  filter_upwards [hu.ev_nat, hg.eventually (temporal_eventually ht)] with y hu ht
  rw [linF_eq_acc d ht hu, add_sub_cancel]
  rfl

/-- Determination for the linearization in the metric argument. -/
public lemma Agree.linear (a : Agree z n u v)
    (hd : CAt ⊤ d.data z) (hg : CAt n g z) (ht : Temporal (unpack (g z)))
    (hr : JEq z (n-2 : ℕ) (d.linF g u) (d.linF g v)) : JEq z n u v := /-impl-/ by
  have hu := a.left.lower a.lo
  have hv := a.right.lower a.lo
  refine a.recover hr (eWave_cAt (hg.lower a.back) ht (hd.lower le_top)) ?_
  filter_upwards [linF_germ_sub d g hu hv,
    linF_germ d hg.continuousAt ht (show CAt _ (u-v) z from hu.sub hv)] with y hs he
  rw [hs] at he
  exact he

public lemma linF_reg_at {k : ℕ∞} (ht : Temporal (unpack (g z)))
    (hg : CAt (k+2) g z) (hd : CAt k d.data z) (hu : CAt (k+2) u z) :
    CAt k (d.linF g u) z := /-impl-/ by
  refine CAt.congr ((hu.pds [0, 0] le_rfl).sub ((eWave_cAt hg ht hd).acc hu)) ?_
  exact (linF_germ d hg.continuousAt ht (hu.lower le_add_self)).mono fun _ h =>
    eq_sub_of_add_eq' h

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen
