module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Site
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Fan.Cross
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Grid.GridDiagonal
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Geo
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Global route through μ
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

variable (H : Site p ζ)

def disp (k : p.K) (j : p.J) (q : p.fan.B) : Leg Y H.D H.D :=
  H.g.diag fun b => (H.s b).disp (P.W+P.W) (H.u b) (p.fan.l k j q)

/-- Each coefficient coming from the packet is merged and then the
displacement coefficient is read. -/
def leg (c : Param d) (j : p.J) (i : I) : Leg Y P.O H.D :=
  ∑ q, p.fan.r q c • (∑ k, p.a i k ▷ₐ Y ≫ₐ H.g.mu ≫ₐ H.disp k j q)

def cross (c : Param d) (i : I) : Leg Y P.O H.E :=
  ∑ j, H.leg c j i ≫ₐ bipro.incl (fun _ => H.D) j ▷ₐ Y

section

variable [TorsionLaws]

theorem leg_out (b : H.g.J) (c : Param d) (j : p.J) (i : I) :
    H.leg c j i ≫ₐ H.D ◁ₐ H.g.out b =
      P.O ◁ₐ H.g.out b ≫ₐ p.fan.leg (H.s b) (H.u b) (H.a b i) j c := by
  simp only [leg, disp, Grid.mu, Fan.leg, Fan.cord, Mor.sum_seq, Scalar.smul_seq, Mor.seq_sum,
    Scalar.seq_smul, Mor.seq_assoc, Grid.diag_out]
  refine Finset.sum_congr rfl fun q _ => congrArg (_ • ·)
    (Finset.sum_congr rfl fun k _ => ?_)
  rw [← Mor.seq_assoc (Grid.diag ..), Grid.diag_out, Rep.seq, Reads.disp_eq, mul_comm,
    a, wr_seq, Mor.seq_assoc, ← Mor.seq_assoc (p.a i k ▷ₐ Y), wr_seq_wl,
    ← wl_seq_wr, Mor.seq_assoc, Mor.seq_assoc]

theorem cross_out (b : H.g.J) (c : Param d) (i : I) :
    H.cross c i ≫ₐ H.E ◁ₐ H.g.out b =
      P.O ◁ₐ H.g.out b ≫ₐ p.fan.cross (H.s b) (H.u b) (H.a b i) c := by
  rw [cross, Fan.cross, Mor.sum_seq, Mor.seq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Mor.seq_assoc, wr_seq_wl, ← wl_seq_wr, ← Mor.seq_assoc, leg_out, Mor.seq_assoc]

end

variable [TensorMeasured C]

private theorem cost (t : T) (i : I) (k : p.K) (j : p.J) (q : p.fan.B) :
    loss (p.a i k ▷ₐ Y ≫ₐ H.g.mu ≫ₐ H.disp k j q) (A.input t) (A.dst t i) ≤
      2 * (ζ * len C H.D) := by
  have h : (p.a i k ▷ₐ Y).push ((tLeft P.O).sub (A.input t)) ≤
      (A.support i).tensor (A.input t) := by
    rw [← Sb.top_tensor, Sb.push_tensor, Mor.aid_push, Mor.push_top]
    exact Sb.tensor_mono (p.support i k) le_rfl
  rw [two_mul]
  refine (leak_pre _ _ h _).trans ?_
  exact (leak_seq ..).trans (add_le_add (H.leak_mu t i) (H.loss_disp t i k j q))

open Fintype

omit [Division] [TorsionData] [Phases] in
theorem cost_sum {M : Type} [Fintype M] {f : M → ℝ} {r : ℝ} (h : ∀ m, f m ≤ r) :
    ∑ m, f m ≤ card M * r := by
  simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ f r (fun m _ => h m)

theorem cost_leg [TensorScalar C] (c : Param d) (j : p.J) (i : I) (t : T) :
    loss (H.leg c j i) (A.input t) (A.dst t i) ≤
      card p.fan.B * (card p.K * (2 * (ζ * len C H.D))) := by
  refine (loss_sum ..).trans (cost_sum (fun q => ?_))
  rw [Scalar.smul_mor, ← TensorScalar.right]
  exact (loss_post ..).trans ((loss_sum ..).trans (cost_sum (fun k => H.cost t i k j q)))

end Site

end OAI.ArithmeticGeometry.Langlands.Script.Generic
