module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VacuumFrame
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.SpacetimeVolumeAndDivergence
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pairing
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Correction
import OAI.Analysis.AsymptoticField.SkewCorrection

/-!
# Pressure induced by a stress

Paper III Part N. Price of reducing a stress to tangential form:
skew correction costs nothing in pressure; isotropic correction costs
a local gauge (`Shot.OK.psi_reduce`). Apply to a stress with just one row:
the gauge is exactly a normal component, giving the transition operator
as pressure after reduction (`Shot.OK.tr_pressure`).

This yields the key horizontal representation through a Newton gradient
(`Shot.OK.tr_horizontal`): after reduction only horizontal label derivatives
enter under the integral.

Also here, through all orders, the pressure jet formula (`Shot.OK.cds_psi`)
used in gate synthesis.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

open Matrix in
lemma STF.annihilate {K M : AsymptoticMatrix3} (hk : Kᵀ = -K) (hst : STF M) (a : 𝓡) :
    contract (K - a • 1) M = 0 := by
  have h := trace_transpose (K * M)
  rw [transpose_mul, hst.1, trace_mul_comm, hk, neg_mul, trace_neg] at h
  simp [contract, sub_mul, hk, hst.2, show (K * M).trace = 0 from neg_eq_self.mp h]

theorem STF.contract_lead {M : AsymptoticMatrix3} (h : STF M) (l : Lamp) (S) :
    contract (l.lead S) M = contract S M := by
  have e := STF.annihilate (transpose_wedge (S *ᵥ l.N) l.C) h (-(l.C ⬝ᵥ (S *ᵥ l.N)))
  rw [neg_smul, sub_neg_eq_add] at e
  rw [Lamp.lead, sub_sub, contract, Matrix.transpose_sub, sub_mul, Matrix.trace_sub,
      ← contract, ← contract, e, sub_zero]

namespace Shot
open Matrix

variable {Ω : Set AsymptoticVector3}

theorem push_component (s : Shot) (m : AsymptoticVector3 → AsymptoticVector3) (j) :
    (fun y => s.push Ω m y j) = s.push Ω (fun y => m y j) :=
  funext fun _ => (MovingDomain.put_map (fun u : AsymptoticVector3 => u j) rfl).symm

theorem push_row (s : Shot) (S : AsymptoticVector3 → AsymptoticMatrix3) (i) :
    (fun y => s.push Ω S y i) = s.push Ω (fun y => S y i) :=
  funext fun _ => (MovingDomain.put_map (fun u : AsymptoticMatrix3 => u i) rfl).symm

namespace OK
variable {s : Shot} {K : AsymptoticVector3 → AsymptoticMatrix3} {d : AsymptoticVector3 → 𝓡}
variable (hs : s.OK Ω) (ho : OpenRep Ω)
include hs ho

lemma div_free (hk : Source Ω K) (hsk : ∀ x ∈ Ω, (K x)ᵀ = -K x) :
    cdiv univ (s.push Ω (s.div K)) = 0 := by
  have hd := (hs.div_adj ho hk).src
  obtain ⟨L, hL, sub, hi⟩ := hd.tucked
  have chart := hs.toIsChange ho
  refine (chart.cdiv_put (K := L) ⟨L, hL, .rfl, sub⟩ hd.reg hi).trans ?_
  refine chart.put_unique (fun x hx => ?_) (fun _ _ => rfl)
  have e : EqOn (MovingDomain.sdivAt s.Y K) (s.div K) Ω :=
    fun _ hy => hs.sdivAt ho hy (hk.reg.regAt (ho.isOpen.mem_nhds hy))
  rw [← MovingDomain.divAt_congr .rfl (e.eventuallyEq_of_mem (ho.isOpen.mem_nhds hx)),
    chart.div_sdivAt hx hk.reg hsk]; rfl

lemma cgrad_push (hd : Source Ω d) :
    cgrad univ (s.push Ω d) = s.push Ω (s.grad d) := by
  obtain ⟨L, hL, sub, hi⟩ := hd.tucked
  have chart := hs.toIsChange ho
  exact (chart.cgrad_put (K := L) ⟨L, hL, .rfl, sub⟩ hd.reg hi).trans
    (chart.put_congr (fun _ _ => rfl) (fun _ hx => hs.gradAt hx d))

lemma div_iso (hd : Source Ω d) :
    EqOn (s.div (fun y => d y • 1)) (s.grad d) Ω :=
  fun _ hx => hs.div_isotropic ho hx (hd.reg.regAt (ho.isOpen.mem_nhds hx))

lemma grad_source (hd : Source Ω d) : Source Ω (s.grad d) :=
  (hs.div_adj ho (hd.smul_right (.const 1))).src.congr (hs.div_iso ho hd).symm

end OK

/-- Physical pressure. -/
def psi (s : Shot) (Ω : Set AsymptoticVector3)
    (S : AsymptoticVector3 → AsymptoticMatrix3) : AsymptoticVector3 → 𝓡 :=
  NearlyInternal.cNewtonDiv (s.push Ω (s.div S))

/-- Instantaneous reduction; kills the normal. -/
def reduce (s : Shot) (S : AsymptoticVector3 → AsymptoticMatrix3)
    (x : AsymptoticVector3) : AsymptoticMatrix3 := (s x).L.lead (S x)

/-- Scalar correction. -/
def gauge (s : Shot) (S : AsymptoticVector3 → AsymptoticMatrix3) (x : AsymptoticVector3) : 𝓡 :=
  (s x).L.C ⬝ᵥ (S x *ᵥ (s x).L.N)

/-- Skew correction. -/
def spin (s : Shot) (S : AsymptoticVector3 → AsymptoticMatrix3)
    (x : AsymptoticVector3) : AsymptoticMatrix3 :=
  wedge (S x *ᵥ (s x).L.N) (s x).L.C

def oneRow (i : Fin 3) (m : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) : AsymptoticMatrix3 :=
  vecMulVec (asymptoticUnitVec i) (m x)

theorem oneRow_source {m} (hm : Source Ω m) (i) :
    Source Ω (oneRow i m) :=
  hm.map ((RegularOn.const (asymptoticUnitVec i)).vecMulVec hm.reg) fun _ _ hx => by simp [oneRow, hx]

namespace OK
variable {s : Shot} {S T : AsymptoticVector3 → AsymptoticMatrix3}
  {d : AsymptoticVector3 → 𝓡} {m : AsymptoticVector3 → AsymptoticVector3}
variable (hs : s.OK Ω)
include hs

private theorem col_source (h : Source Ω S) :
    Source Ω (fun x => S x *ᵥ (s x).L.N) :=
  h.map (h.reg.mulVec hs.regL.snd.fst) fun _ _ hx => by simp [hx]

theorem gauge_source (h : Source Ω S) : Source Ω (s.gauge S) :=
  (hs.col_source h).dot_left hs.regL.snd.snd.fst

theorem spin_source (h : Source Ω S) : Source Ω (s.spin S) :=
  let c := hs.regL.snd.snd.fst
  let n := (hs.col_source h).reg
  h.map ((n.vecMulVec c).sub (c.vecMulVec n)) fun _ _ hx => by simp [spin, wedge, hx]

theorem reduce_source (h : Source Ω S) : Source Ω (s.reduce S) :=
  (h.sub (hs.spin_source h)).sub ((hs.gauge_source h).smul_right (.const 1))

theorem reduce_act : Act Ω (Source Ω) s.reduce :=
  ⟨.source, fun h => (hs.reduce_source h).reg, fun e _ hx => congrArg _ (e hx),
    fun _ _ _ _ _ _ => by
      simp only [reduce, Pi.add_apply, Pi.smul_apply, Lamp.lead_add, Lamp.lead_smul]⟩

variable (ho : OpenRep Ω)
include ho

theorem push_div (h : Source Ω S) (i) :
    (fun x => s.push Ω (s.div S) x i) = cdiv univ (fun x => s.push Ω S x i) := by
  have a : EqOn (fun x => s.div S x i) (MovingDomain.divAt s.Y (fun x => S x i)) Ω := by
    intro x hx
    dsimp only
    rw [← hs.sdivAt ho hx (h.reg.regAt (ho.isOpen.mem_nhds hx))]
    rfl
  rw [s.push_component, hs.push_congr ho a, s.push_row]
  obtain ⟨L, hL, sub, hi⟩ := h.tucked
  exact ((hs.toIsChange ho).cdiv_put (K := L) ⟨L, hL, .rfl, sub⟩ (h.reg.rowApply i)
    (fun _ hx hL => hi _ hx fun e => hL (by rw [e]; rfl))).symm

theorem div_reduce (S) : EqOn (s.div (s.reduce S)) (s.divT (s.reduce S)) Ω :=
  hs.div_eq_divT ho fun _ hx => (hs.spot _ hx).lamp.lead_mul_N _

variable [NearlyInternal.ColKernelTheory]

theorem regular_psi (h : Source Ω S) : Regular (s.psi Ω S) :=
  let hm := (hs.div_adj ho h).src
  NearlyInternal.cNewtonDiv_op.reg (hs.regular_push ho hm) (hs.bounded_push ho hm)

theorem psi_as (h : Source Ω S) :
    s.psi Ω S = NearlyInternal.cNewton (cdiv univ (s.push Ω (s.div S))) :=
  let hm := (hs.div_adj ho h).src
  (NearlyInternal.cNewton_cdiv (hs.regular_push ho hm) (hs.bounded_push ho hm)).symm

theorem clap_psi (h : Source Ω S) :
    clap univ (s.psi Ω S) = -cdiv univ (s.push Ω (s.div S)) := by
  rw [hs.psi_as ho h]
  have hm := (hs.div_adj ho h).src
  exact NearlyInternal.clap_cNewton (RegularOn.cdiv (hs.regular_push ho hm) uniqueDiffOn_univ)
    ((hs.bounded_push ho hm).cdiv _)

theorem psi_sub (h : Source Ω S) (g : Source Ω T) :
    s.psi Ω (fun y => S y - T y) = s.psi Ω S - s.psi Ω T := by
  have a : EqOn (s.div (fun y => S y - T y)) (s.div S - s.div T) Ω := fun _ hx =>
    let n := ho.isOpen.mem_nhds hx
    hs.div_sub ho hx (h.reg.regAt n) (g.reg.regAt n)
  have b : s.push Ω (s.div S - s.div T) =
      s.push Ω (s.div S) - s.push Ω (s.div T) := MovingDomain.put_sub
  have hm := (hs.div_adj ho h).src
  have hn := (hs.div_adj ho g).src
  rw [psi, hs.push_congr ho a, b]
  exact NearlyInternal.cNewtonDiv_op.sub (hs.regular_push ho hm) (hs.regular_push ho hn)
    (hs.bounded_push ho hm) (hs.bounded_push ho hn)

theorem psi_iso (hd : Source Ω d) :
    s.psi Ω (fun y => d y • 1) = -s.push Ω d := by
  have r := hs.regular_push ho hd
  have b : cdiv univ (cgrad univ (s.push Ω d)) = clap univ (s.push Ω d) :=
    funext fun _ => RegularAt.cdiv_cgrad (RegularOn.regAt r Filter.univ_mem)
  rw [hs.psi_as ho (hd.smul_right (.const 1)), hs.push_congr ho (hs.div_iso ho hd),
    ← hs.cgrad_push ho hd, b]
  exact NearlyInternal.cNewton_clap r (hs.bounded_push ho hd)

theorem psi_skew (h : Source Ω S) (hk : ∀ x ∈ Ω, (S x)ᵀ = -S x) :
    s.psi Ω S = 0 := by
  rw [hs.psi_as ho h, hs.div_free ho h hk]
  exact NearlyInternal.cNewton_op.zero

/-- Price in pressure for instantaneous reduction: a local gauge. -/
theorem psi_reduce (h : Source Ω S) :
    s.psi Ω (s.reduce S) = s.psi Ω S + s.push Ω (s.gauge S) := by
  have hg := hs.gauge_source h
  have hk := hs.spin_source h
  refine (hs.psi_sub ho (h.sub hk) (hg.smul_right (.const 1))).trans ?_
  rw [hs.psi_sub ho h hk, hs.psi_iso ho hg,
      hs.psi_skew ho hk (fun _ _ => transpose_wedge _ _), sub_zero, sub_neg_eq_add]

omit hs ho in
private theorem cds_cNewtonDiv {f : AsymptoticVector3 → AsymptoticVector3}
    (r : Regular f) (b : BoundedSupport f) (vs x) :
    cds univ vs (NearlyInternal.cNewtonDiv f) x =
      ∑ i, cds univ (vs ++ [asymptoticUnitVec i]) (NearlyInternal.cNewton (fun y => f y i)) x := by
  unfold NearlyInternal.cNewtonDiv
  rw [cds_sum (fun i _ => RegularOn.cdr ((NearlyInternal.cPDNewton_op i).reg
      (RegularOn.apply r i) (b.apply i)) uniqueDiffOn_univ trivial)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [cds_append, ← NearlyInternal.dirDerivWithin_cNewton (RegularOn.apply r i) (b.apply i)]
    rfl

private theorem rows (h : Source Ω S) (vs x) :
    cds univ vs (s.psi Ω S) x =
      ∑ i, cds univ (vs ++ [asymptoticUnitVec i])
        (NearlyInternal.cNewtonDiv (fun y => s.push Ω S y i)) x := by
  have hm := (hs.div_adj ho h).src
  rw [psi, cds_cNewtonDiv (hs.regular_push ho hm) (hs.bounded_push ho hm)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [hs.push_div ho h, NearlyInternal.cNewton_cdiv (RegularOn.rowApply (hs.regular_push ho h) i)
      ((hs.bounded_push ho h).rowApply i)]

/-- Double-divergence formula, through any order. -/
theorem cds_psi (h : Source Ω S) (vs : List AsymptoticVector3) (x) :
    cds univ vs (s.psi Ω S) x =
      ∑ i, ∑ j, cds univ (vs ++ [asymptoticUnitVec i, asymptoticUnitVec j])
        (NearlyInternal.cNewton (fun y => s.push Ω S y i j)) x := by
  rw [hs.rows ho h]
  exact Finset.sum_congr rfl fun i _ => by
    rw [cds_cNewtonDiv (RegularOn.rowApply (hs.regular_push ho h) i)
      ((hs.bounded_push ho h).rowApply i)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem psi_oneRow (hm : Source Ω m) (i) :
    s.psi Ω (oneRow i m) = dirDerivWithin univ (asymptoticUnitVec i)
      (NearlyInternal.cNewtonDiv (s.push Ω m)) := by
  have p : s.push Ω (oneRow i m) = oneRow i (s.push Ω m) :=
    funext fun _ => MovingDomain.put_map (vecMulVec (asymptoticUnitVec i)) (by simp)
  funext x
  refine (hs.rows ho (oneRow_source hm i) [] x).trans ?_
  rw [p, Finset.sum_eq_single i]
  · rw [show (fun y => oneRow i (s.push Ω m) y i) = s.push Ω m by
      ext; simp [oneRow, vecMulVec, asymptoticUnitVec]]
    rfl
  · intro j _ hj
    rw [show (fun y => oneRow i (s.push Ω m) y j) = 0 by
      ext; simp [oneRow, vecMulVec, asymptoticUnitVec, hj], NearlyInternal.cNewtonDiv_op.zero]
    exact dirDerivWithin_const ..
  · simp

/-- Transition by stress pressure. -/
theorem tr_pressure (hm : Source Ω m) (i) {x} (hx : x ∈ Ω) :
    s.tr Ω m x i = s.psi Ω (s.reduce (oneRow i m)) (s.Y x) := by
  have a : s.gauge (oneRow i m) x = ((s x).L.normal *ᵥ m x) i := by
    rw [gauge, oneRow, outer_mulVec, dotProduct_smul, (hs.spot _ hx).lamp.normal_mul,
      dotProduct_comm (m x)]
    simp [asymptoticUnitVec]
  rw [hs.psi_reduce ho (oneRow_source hm i), hs.psi_oneRow ho hm,
      Pi.add_apply, hs.push_apply ho _ hx, a]
  unfold tr leray
  rw [Pi.sub_apply, NearlyInternal.cLeray, hs.push_apply ho _ hx, Lamp.proj, sub_mulVec, one_mulVec,
      Pi.sub_apply]
  abel

/-- Horizontal factorization of the transfer through Newton kernels.
Only horizontal label derivatives are needed. -/
theorem tr_horizontal (hm : Source Ω m) (i) {x} (hx : x ∈ Ω) :
    s.tr Ω m x i = ∑ j, NearlyInternal.cPDNewton j
      (s.push Ω (fun y => s.divT (s.reduce (oneRow i m)) y j)) (s.Y x) := by
  rw [hs.tr_pressure ho hm i hx, psi, hs.push_congr ho (hs.div_reduce ho _)]
  simp only [NearlyInternal.cNewtonDiv, s.push_component]

end OK
end Shot
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
