module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Weave
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.SingleAngleApertures
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Steer
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Structure

/-!
# Silence where gates are shut

On such a region each cell velocity is zero, not just
independent of the latest angles. It has pushed mean
zero, so can be recovered from its oscillation by
Neumann series. The oscillation is zero there by the
gating condition. Each term of that series is local
in labels, so we're done.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField Set SymbolAlgebra DifferentialLayer

section

open Filter Topology

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A]
  [CompleteSpace A] [Algebra ℚ A] {c : DifferentialLayer.Cell A} {g : Gauge A} {p gap : ℝ}

theorem silence_of_zero_push (hc : c.Good g p gap) (h : 100 * p < gap)
    {v} (hv : g.vec.B v p) {P} (I : c.Ideal P) {f}
    (hf : P (f - c.avg f)) (hf' : c.push (c.h v) f = 0) : P f := by
  let t := hc.transfer h hv
  let R : A →+ A := c.avg - t.pushAdd
  have hcore (n : ℕ) : P (f - R^[n] f) := by
    induction n with
    | zero => simpa using I.zero
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← sub_add_sub_cancel f (R f), ← map_sub]
      have heq : R f = c.avg f := by change c.avg f - c.push _ f = _; rw [hf', sub_zero]
      rw [heq]
      exact I.add hf (I.sub (I.avg ih) (I.push_core _ ih))
  obtain ⟨s, hsize⟩ := hc.equiv.full f
  have hb (n : ℕ) : g.B (R^[n] f) (s + n * (3 * p - gap)) := by
    induction n with
    | zero => simpa using hsize
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      rw [← add_sub_assoc]
      exact ((hc.estimates h).bill.push_gap (i := 0) (j := 0) hv ih).symm
  have hd := hc.equiv.summable_decay_nat
    (by linarith only [hc.nn, h]) hb
  simpa using I.closed.mem_of_tendsto (tendsto_const_nhds.sub hd.tendsto_atTop_zero)
    (Eventually.of_forall hcore)

end

section

variable {A : Type} [CommRing A] [Algebra ℚ A] [TopologicalSpace A]
  {J : ℕ} {s : DifferentialLayer.Stack A J} {z : DifferentialLayer.Run A J} {k : Node J}
  {P} (I : ∀ i, (s.cell i).Ideal P)
  (hv : ∀ i : Slot J, i.succ ≤ k → DifferentialLayer.VPred P (z.X i).1)
include I hv

theorem offset_zero (j) : j ≤ k → DifferentialLayer.VPred P (Glue.offset s z j).1 := by
  induction j using Fin.induction with
  | zero =>
    exact fun _ _ => (I 0).zero
  | succ i ih =>
    intro hi
    rw [Glue.offset, Fin.induction_succ]
    have hd := ((I i).displ_core (z.F i.castSucc) (hv i hi)).1
    exact fun a => (I i).add (ih (Fin.castSucc_lt_succ.le.trans hi) a)
      ((I i).mul_left (s.ell i.castSucc) (hd a))

end

public section

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
  {w : World I} {s : Score w J} {O : Set AsymptoticVector3}

/-- Silence on a region (specified by label only). -/
structure Silence (s : Score w J) (z : DifferentialLayer.Run w.Sym J)
    (k : Node J) (O : Set AsymptoticVector3) : Prop where
  v (i : Slot J) : i.succ ≤ k → ∀ p ∈ w.S, p.2.1 ∈ O →
    A.vec (w.here p) (z.X i).1 = 0
  offset (j) : j ≤ k → ∀ p ∈ w.S, p.2.1 ∈ O →
    A.vec (w.here p) (Glue.offset s.stack z j).1 = 0

theorem Score.Gated.osc_of_inactive {f} (hf : s.Gated f) (hw : w.OK)
    {i} (off : ∀ x, x.1 ∈ w.W → s.Active i x → x.1 ∉ O) :
    ∀ p ∈ w.S, p.2.1 ∈ O → (s.cell i).osc f (w.here p) = 0 := by
  intro p hp hx
  refine sub_eq_zero.mpr (avg_local hw i ?_ p hp hx).symm
  rintro ⟨t, x, θ⟩ hq hl k hk r
  have gate : (x, θ) ∈ s.gate i (r • Pi.single k 1) := by
    by_contra h
    refine off _ hq.2.1 ⟨_, ?_, h⟩ hl
    intro j hj
    have : j ≠ k := by rintro rfl; contradiction
    simp [this]
  simpa [ea] using hf _ hq _ _ gate

theorem Score.OK.silence {g : LayerSplice.Stock w.Sym}
    {t : Terms J} {z : DifferentialLayer.Run w.Sym J} {k : Node J}
    (ok : s.OK) (hz : Glue.Weave s.stack g t z k)
    (ho : IsOpen O) (off : ∀ i x, x.1 ∈ w.W → s.Active i x → x.1 ∉ O) :
    Silence s z k O := by
  let s' := { s with core := Oᶜ }
  have h' : s'.OK :=
    { ok with core := by simpa [s', Set.sdiff_eq] using ok.world.open_W.inter ho }
  have ideal (i) : (s.stack.cell i).Ideal s'.Seal := h'.ideal i
  have v (i : Slot _) (hi : i.succ ≤ k) : DifferentialLayer.VPred s'.Seal (z.X i).1 := by
    refine fun a => silence_of_zero_push (hz.setup.cell i).toGood (hz.bill i).wide
      (hz.norm_v i hi) (ideal i) ?_ (congrFun (hz.gate i hi).1 a)
    intro p hp hO
    exact ((hz.region.X i).1 a).1.2.osc_of_inactive ok.world (off i) p hp (not_not.mp hO)
  exact {
    v i hi p hp hO := funext fun a => v i hi a p hp (not_not.mpr hO)
    offset j hj p hp hO := funext fun a => offset_zero ideal v j hj a p hp (not_not.mpr hO) }

end
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
