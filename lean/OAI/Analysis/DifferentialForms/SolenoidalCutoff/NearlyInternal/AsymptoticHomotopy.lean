module

public import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Theory
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid
public import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift

/-!
# Solenoidal lift by curl homotopy

Following `SmoothRepresentative.Lift`: lift a regular solenoidal vector field with
exact support constraint (physical ball of any positive Col radius),
restoring exact divergence on the raw side by curl homotopy.
-/

open OAI.Analysis.AsymptoticField SmoothRepresentative
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.DifferentialForms

public noncomputable section

namespace SolenoidalCutoff.NearlyInternal

open Set Function Metric
open scoped ContDiff FastCol FastVector

variable [Scale] {r : 𝓡} {R : RepresentativeSequence ℝ}

/-- The correction from the curl homotopy is negligible if the
divergence error was negligible (even on growing polynomial balls). -/
theorem bog_correction {f : RepresentativeSequence (R3 → R3)}
    (hp : PolyGrowth R) (hr : Ev i, 0 < R i)
    (hf : Ev i, ContDiff ℝ ∞ (f i))
    (hs : Ev i, support (f i) ⊆ closedBall 0 (R i))
    (hd : ∀ y : RepresentativeSequence R3, PolyGrowth y → Rapid
      (fun i => coordDivergence (f i) (y i))) (x : RepresentativeSequence R3) :
    Rapid ((fun i => curl (bogCurl 0 (R i) (f i)) (x i)) - fun i => f i (x i)) := by
  have hc : Ev i, Continuous (coordDivergence (f i)) :=
    hf.mono fun _ h => (contDiff_coordDivergence h (k := ∞) (by simp)).continuous
  obtain ⟨y, hy⟩ := holds_exists.mp ((hr.and hc).mono fun i h =>
    (isCompact_closedBall 0 (3 * R i)).exists_isMaxOn
      (nonempty_closedBall.mpr (mul_nonneg (by norm_num) h.1.le))
      h.2.norm.continuousOn)
  have hp' : PolyGrowth y :=
    ((PolyGrowth.const 3).mul hp).mono (hy.mono fun _ h =>
      (mem_closedBall_zero_iff.mp h.1).trans (le_abs_self _))
  apply ((PolyGrowth.const Bog.totalCost).mul hp).mul_bound_rapid (hd y hp')
  filter_upwards [hr, hf, hs, hc, hy] with i hr hf hs hc hy
  rw [Pi.sub_apply, Bog.curl_bogCurl hr (hf.of_le (by decide)) hs, Pi.sub_apply,
    sub_right_comm, sub_self, zero_sub, norm_neg]
  exact ((Bog.bogDiv_est ℝ 0 hr).norm_le hc.continuousOn
    (fun _ hz => hy.2 hz) (x i) trivial).trans <|
    mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)

/-- Lift of a compact divergence-free vector field to smooth compact
divergence-free packets, including information on the intermediate
lift (so one can estimate derivatives of the packets). -/
theorem RegOn.exists_packet_ball {f : AsymptoticVector3 → AsymptoticVector3} (hf : Regular f)
    (hr : 0 < r) (hR : Represents R r)
      (hs : ∀ x, r < AsymptoticField.clen x → f x = 0) (hd : cdiv univ f = 0) :
    let g := fun x : CEu 3 => CEu.ofVc (f x.toVc)
    ∃ F : RepresentativeSequence (R3 → R3),
      let G := fun i => curl (bogCurl 0 (R i) (F i))
      SMRep F g ∧
      (Ev i, support (F i) ⊆ closedBall 0 (R i)) ∧
      RepOn G g univ ∧
      Ev i, ContDiff ℝ ∞ (G i) ∧ support (G i) ⊆ closedBall 0 (R i) ∧ coordDivergence (G i) = 0 := by
  intro g
  have hg : Regular g :=
    CEu.ofVc_smooth.regOn.after (hf.after CEu.toVc_smooth.regOn)
  have ho : ∀ x : CEu 3, r < cmag x → g x = 0 := by
    intro x hx
    have he : cmag x = AsymptoticField.clen x.toVc :=
      (represents_reprSeq x).cmag.eq (VRep.clen (represents_reprSeq x))
    exact hs x.toVc (he ▸ hx)
  obtain ⟨F, hF, hc, hk⟩ := RegOn.exists_sMRep_ball hg hr hR ho
  have hp := Represents.zero.lt hR hr
  refine ⟨F, hF, hk, ?_, (hp.and hk).mono fun i h => Bog.curl_bogCurl_prop h.1 (hc i) h.2⟩
  intro x y _ hx
  refine (hF.repOn trivial hx).congr_rapid (bog_correction hR.poly hp (holds_of_all hc) hk ?_ x)
  intro u hu
  obtain ⟨z, hz⟩ : ∃ z : CEu 3, Represents u z := poly_iff_represents.mp hu
  exact ((hF.coordDivergence isOpen_univ).repOn trivial hz).zero_iff.mp (congrFun hd z.toVc)

end SolenoidalCutoff.NearlyInternal

end

end OAI.Analysis.DifferentialForms
