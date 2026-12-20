module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Energy
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Split
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Moments
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.PDBound
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TailUI
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls

/-!
# Tightness and vanishing for centered grading
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Energy Sheet Filter Topology

variable {β : Beta}

open OAI.NumberTheory.HeckeWeil.AR in
private theorem tight_trace_zero {B : Blocks} {v : Dims B}
    {L : ℕ → Type*} [∀ i, RankLat (L i)] {l : Filter ℕ}
    {d : ∀ i, Deg (L i) (Form v)} {e : ℕ → Euler v}
    (hd : ∀ i, (d i).EI (e i))
    (he : Tendsto e l (𝓝 0))
    {M} (hm : ∀ i, total (L i) = M)
    {b : ℕ → ℝ} (hb : Tendsto b l (𝓝 0))
    (h : ∀ i, ((d i).test 1).energy ≤ b i) : Deg.EITight l d := by
  intro p
  have f i := (hd i).test p.sq_nonneg
  refine SLaw.UI2.mk
    ⟨M, Eventually.of_forall fun i => ((f i).slope_mass.trans (hm i)).le⟩
    (Eventually.of_forall fun i => (f i).slope_square)
    (fun ε hε => ⟨0, le_rfl, ?_⟩)
  have t := (((((hb.add (he.norm.mul_const (‖(1 : Form v)‖ ^ 2))).const_mul 2).sqrt.div_const 1
    ).mul_const (p.sq.dot 1)).pow 2).div_const 2
  simp only [norm_zero, zero_mul, add_zero, mul_zero, Real.sqrt_zero, zero_div,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at t
  refine (t.eventually (gt_mem_nhds hε)).mono fun i hi => ?_
  rw [(f i).slope_tail]
  exact ((Deg.Ineq.bound_of_pd (hd i).ineq (hd i).toEBase zero_lt_one
    (one_smul ℝ _).le (h i)).test p.sq_nonneg).s_le.trans hi.le

variable {C : Sheet} [C.Tensor] {u : Ultrafilter ℕ}
  {I : Type} [Fintype I] [DecidableEq I]

theorem Plane.tendsto_amp
    {e : ℕ → β.Euler (Fin 2)} {E} (he : Tendsto e u (𝓝 E))
    {X : ℕ → C.Ob} {A : ∀ i, ((X i).word I).Col} {n : ℕ}
    (ha : ∀ i, Nat.card (A i).I = n) :
    Tendsto (fun i => (e i).amp I (A i)) u (𝓝 ((n : ℝ) • E.word I)) := by
  simp only [Euler.amp, ha, Euler.word]
  exact tendsto_const_nhds.smul (tendsto_finsetSum _ fun j _ =>
    ((β.select (Prod.mk j)).euler.continuous_of_finiteDimensional.tendsto _).comp he)

namespace Sample.ValidSeq

variable [C.Length] [C.Rectangle] [C.Complete] [C.Linear KB]
    {S : Finset TBin} {s : ℕ → Sample C β} (h : ValidSeq u S s)
include h

theorem tendsto_ce (x) : Tendsto (fun i => (s i).ce x) u (𝓝 0) := by
  simpa only [ce, Function.comp_apply, EReal.toReal_zero, zero_div] using
    ((EReal.tendsto_toReal (by simp) (by simp)).comp (h.tendsto_withinV x)).div_const 2

variable [C.Ab] [C.Biexact] [C.PureRects] [C.ProductLength] [C.Compatible KB]
    [PowerService] [PowerGradeService]

theorem vanish : Plane.Vanish u (fun i => (s i).cen) := by
  intro p
  have hp := EReal.tendsto_coe.mpr (h.tendsto_ce (p ()).x)
  rw [EReal.coe_zero] at hp
  refine hp.congr fun i => Eq.symm (((h.valid i).isolated_ce (PProbe.qs p) _
    (PProbe.xs p) () (by intros; rfl)).trans ?_)
  change ((Nat.card Unit * (s i).ce (p ()).x : ℝ) : EReal) = _
  simp

variable [Nonempty I] [GradedEI.{1}]

theorem tight_cen (q : ℕ → I → UQuat) {A : ∀ i, ((s i).gr.word I).Col} {n : ℕ}
    (ha : ∀ i, Nat.card (A i).I = n) :
    Deg.EITight u (fun i => ((s i).cen.phase (q i)).lat (A i)) := by
  refine tight_trace_zero (fun i => (h.valid i).cen.ei _ _) ?_ (M := n) ?_
    (b := fun i => Plane.traceCost I n (s i).ce) ?_ ?_
  · simpa only [Euler.word, map_zero, Finset.sum_const_zero, smul_zero] using
      Plane.tendsto_amp h.tendsto_centeredE ha
  · intro i
    change (A i).total.rk = _
    rw [Ob.Col.rk_total, Ob.word_rk_one (h.valid i).cen.rk, mul_one, ha]
  · rw [← show Plane.traceCost I n 0 = 0 by simp [Plane.traceCost]]
    exact ((tendsto_finsetSum _ fun j _ => (((h.tendsto_ce _).const_mul _).const_mul _
      ).sqrt).pow _).div_const _
  · intro i
    rw [← ha i]
    exact (h.valid i).cen_iso.trace ((h.valid i).cen.ei _ _).toEBase

end Sample.ValidSeq
end OAI.NumberTheory.BSD.RADCOM.C11
