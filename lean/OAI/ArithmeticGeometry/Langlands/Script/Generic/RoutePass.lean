module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Site.Route
import OAI.ArithmeticGeometry.Langlands.Script.Generic.LegPass
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Keep
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# The global legs meet the goals
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED ED.Torsion ED.Code Filter
open scoped Ac Scalar

variable [Division] [TorsionData] {d : Type} [Fintype d]
variable {C : Ac.{0}} [Scalar C] [Abel C] [Measured C] {Y : C}
variable {I T : Type} [Fintype I]
variable {A : Demand d Y I T} {l : Ultrafilter (Param d)} {P : Packet A l}
variable [Phases] [Tensor C] {p : Plan P} {ζ : ℝ}

namespace Site

open CategoryTheory.Langlands

variable (H : Site p ζ)

private def check (c : Param d) (b : H.g.J) (r : Row d I) : Mor (Vec I Y) (H.g.B b) :=
  (H.s b).y.eqn r (fun i => proj Y i ≫ₐ H.g.out b) c

private theorem check_pass (c : Param d) (b : H.g.J) (r : Row d I) (v : El (Vec I Y))
    (h : H.check c b r v = 0) :
    (H.s b).y.Pass c r (fun i => H.g.out b (proj Y i v)) := by
  simpa only [check, Read.Pass, Read.eqn, Mor.sum_apply, Mor.seq_apply] using h

variable [TorsionLaws] [Division.Laws] [PhaseLaws] [UnaryLaws] [InfiniteLaws]

private theorem fit_x (b : H.g.J) (r : Row d I) (hr : r ∈ H.tests b) (c : Param d) :
    Fits (H.s b).x.op ((H.s b).x.seat.translate c) r
      (fun i => ∑ k, p.f k c • H.a b i k) := by
  simp only [Fits, Seat.translate_read, H.eval, Packet.pick]
  refine Mor.ext fun v => ?_
  simp only [Mor.sum_apply, Mor.seq_apply, Mor.zero_apply]
  exact H.left c (P.p c v) (P.sol c ⟨v, rfl⟩) b r hr
variable [TensorScalar C]

private theorem pass (c : Param d) (j : p.J) (b : H.g.J) (r : Row d I)
    (hr : r ∈ H.tests b) :
    wrap (H.leg c j) ≫ₐ H.D ◁ₐ H.check c b r = 0 := by
  have h := p.fan.pass_leg (H.s b) r (H.u b) (H.a b) (H.fit_x b r hr) j c
  simp only [Fits, Rep.left_apply, Seat.translate_read] at h
  simp only [check, Read.eqn, tMap_sum, wl_seq, Mor.seq_sum, ← Mor.seq_assoc,
    wrap_proj, H.leg_out]
  simp only [Mor.seq_assoc, ← Mor.seq_sum]
  exact (congrArg (_ ≫ₐ ·) h).trans (Mor.seq_zero ..)

variable [TensorMeasured C]

open Fintype

private theorem cost_goal (c : Param d) (j : p.J) (t : T) :
    loss (wrap (H.leg c j)) (A.input t) (A.goal t c) ≤
      card I * (card p.fan.B * (card p.K * (2 * (ζ * len C H.D)))) := by
  let q (k : Σ b, ↥(H.tests b)) := H.check c k.1 k.2.val
  refine (loss_tests q (A.dst t) (A.goal t c) ?_ (H.leg c j)
    (fun k => H.pass c j k.1 _ k.2.property) (A.input t)).trans
      (cost_sum (fun i => H.cost_leg c j i t))
  exact fun v h₁ h₂ => H.right t c v h₁ (fun b r hr =>
    H.check_pass c b r v (h₂ ⟨b, r, hr⟩))

end Site

open Fintype

/-- Uniform loss multiplier. -/
def Plan.cost (p : Plan P) : ℝ :=
  card p.J * (card I * (card p.fan.B * (card p.K * 2)))

variable [TorsionLaws] [Division.Laws] [PhaseLaws] [UnaryLaws] [InfiniteLaws]
variable [TensorMeasured C] [TensorScalar C]

theorem Site.cost_cross (H : Site p ζ) (c : Param d) (t : T) :
    loss (wrap (H.cross c)) (A.input t) (A.goal t c) ≤ p.cost * (ζ * len C H.D) := by
  have e : wrap (H.cross c) = ∑ j, wrap (H.leg c j) ≫ₐ
      bipro.incl (fun _ => H.D) j ▷ₐ Vec I Y := by
    refine wrap_eq _ fun i => ?_
    rw [Mor.sum_seq, Site.cross]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Mor.seq_assoc, wr_seq_wl, ← wl_seq_wr, ← Mor.seq_assoc, wrap_proj]
  rw [e]
  simp only [Plan.cost, mul_assoc]
  exact (loss_sum ..).trans (Site.cost_sum (fun j =>
    (loss_post ..).trans (H.cost_goal c j t)))

end OAI.ArithmeticGeometry.Langlands.Script.Generic
