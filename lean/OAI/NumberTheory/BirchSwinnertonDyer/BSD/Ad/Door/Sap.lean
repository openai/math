module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Bark.Sway
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Poles of sheet values

Via a matrix eigenvalue bound.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Filter _root_.Topology Topology

lemma clears {f : ℂ → ℂ} {z} (h : MeromorphicAt f z) :
    ∀ᶠ n : ℕ in atTop, AnalyticAt ℂ (fun w => (w-z)^n * f w) z := by
  obtain ⟨k,hk⟩ := h
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  simp_rw [add_comm k l,pow_add,mul_assoc]
  exact ((analyticAt_id.sub analyticAt_const).pow _).mul hk

lemma meromorphic_of_norm_le {I : Type*} [Fintype I] {g : I → ℂ → ℂ}
    {f : ℂ → ℂ} {z} (hg : ∀ i, MeromorphicAt (g i) z)
    (hf : ∀ᶠ w in 𝓝[≠] z, AnalyticAt ℂ f w)
    (h : ∀ᶠ w in 𝓝[≠] z, ‖f w‖ ≤ ∑ i, ‖g i w‖) :
    MeromorphicAt f z := by
  obtain ⟨n,hn,hg⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.mpr (fun i => clears (hg i)))).exists
  use n
  simp only [smul_eq_mul]
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [hf] with w hw
    exact (((analyticAt_id.sub analyticAt_const).pow n).mul hw).differentiableAt
  · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    simp only [sub_self, zero_pow hn.ne', zero_mul]
    have cont : ContinuousAt (fun w => ∑ i, ‖(w-z)^n * g i w‖) z :=
      tendsto_finsetSum _ fun i _ => (hg i).continuousAt.norm
    apply squeeze_zero_norm' (a := fun w => ∑ i, ‖(w-z)^n * g i w‖)
    · filter_upwards [h] with w hw
      simp_rw [norm_mul,← Finset.mul_sum]
      gcongr
    · simpa [hn.ne'] using cont.tendsto.mono_left nhdsWithin_le_nhds

namespace Bark
variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {U : Strip K}
    (X : Bark U.R)

/-- Eigenvalue bound. -/
lemma leaf_bound {I : Type*} [Fintype I] (d : Module.Basis I U.R X.S)
    (a : U.R →+* ℂ) (x : X.Leaf a) (s : X.S) :
    ‖x.1 s‖ ≤ ∑ p : I × I, ‖a (d.repr (s * d p.1) p.2)‖ := by
  obtain ⟨i,hi⟩ : ∃ i, x.1 (d i) ≠ 0 := by
    by_contra! h
    simpa [h] using X.eval_eq_sum d a 1 x
  obtain ⟨m,-,hm⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x.1 (d i)‖) ⟨i,Finset.mem_univ _⟩
  rw [Fintype.sum_prod_type]
  refine le_trans (b := ∑ j, ‖a (d.repr (s * d m) j)‖) ?_
    (Finset.single_le_sum (f := fun i => ∑ j, ‖a (d.repr (s * d i) j)‖)
      (fun _ _ => by positivity) (Finset.mem_univ m))
  apply le_of_mul_le_mul_right _ ((norm_pos_iff.mpr hi).trans_le (hm i (Finset.mem_univ _)))
  rw [← norm_mul, ← map_mul,X.eval_eq_sum d,Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hm j hj) (norm_nonneg _)

lemma meromorphic_leaf (f : ℂ → X.S →+* ℂ) (z : ℂ)
    (hC : ∀ c, MeromorphicAt (fun w => f w (X.C c)) z)
    (hz : MeromorphicAt (fun w => f w X.z) z)
    (s : X.S) (h : ∀ᶠ w in 𝓝[≠] z, AnalyticAt ℂ (fun w => f w s) w) :
    MeromorphicAt (fun w => f w s) z := by
  let d := Module.finBasis U.R X.S
  let a w := (f w).comp X.A
  have hg (r : U.R) : MeromorphicAt (fun w => a w r) z := by
    induction r using U.induction with
    | C c => exact hC c
    | z => exact hz
    | add r r' e e' => simpa only [map_add] using! e.add e'
    | mul r r' e e' => simpa only [map_mul] using! e.mul e'
    | inv u e => simpa only [U.unitInv] using! e.inv
  exact meromorphic_of_norm_le (g := fun (p : _ × _) w => a w (d.repr (s * d p.1) p.2))
    (fun _ => hg _) h (Eventually.of_forall fun w => X.leaf_bound d (a w) ⟨f w,rfl⟩ s)

end Bark

namespace Bark

variable {B : Latch} (X : Bark B.R) (t : Tip B.U)

/-- The descended sheet on the punctured disk when fan is trivial. -/
@[expose] def sap (x : X.End t) (w : ℂ) := X.breeze t x (qlog w)

lemma sap_C (x) (w) (a) : X.sap t x w (X.C a) = B.σ a := X.breeze_C ..

lemma sap_z (x) {w : ℂ} (hw : t.floor < (qlog w).im) (hw0 : w ≠ 0) :
    X.sap t x w X.z = w :=
  (X.breeze_z t x hw).trans (qexp_qlog hw0)

lemma sap_qexp (h : X.fan t = 1) (x) {v : ℂ} (hv : t.floor < v.im) :
    X.sap t x (qexp v) = X.breeze t x v := by
  obtain ⟨n,e⟩ := (qexp_eq ..).mp (qexp_qlog (qexp_ne v))
  rw [sap,e,X.breeze_add t x hv,h]
  simp

lemma sap_z_eventually (x) : (fun w => X.sap t x w X.z) =ᶠ[𝓝[≠] 0] id := by
  filter_upwards [qlog_tendsto.eventually (high_im t.floor), self_mem_nhdsWithin]
    with w hw hw0 using X.sap_z t x hw hw0

open Plate

lemma sap_continuous (h : X.fan t = 1) (x) :
    ∀ᶠ w in 𝓝[≠] 0, ContinuousAt (X.sap t x) w := by
  rw [← qexp_high, eventually_map]
  filter_upwards [high_im t.floor] with v hv
  rw [ContinuousAt,X.sap_qexp t h x hv,
    ← (strict_qexp v).map_nhds_eq (mul_ne_zero (qexp_ne v) Complex.two_pi_I_ne_zero),
    tendsto_map'_iff]
  refine (X.continuous_breeze t x hv).tendsto.congr' ?_
  filter_upwards [t.open_half.mem_nhds hv] with v hv using (X.sap_qexp t h x hv).symm

lemma sap_meromorphic (h : X.fan t = 1) (x) (s) :
    MeromorphicAt (fun w => X.sap t x w s) 0 := by
  refine X.meromorphic_leaf _ _
    (by intro; simp only [sap_C]; exact .const ..)
    ((MeromorphicAt.id 0).congr (X.sap_z_eventually t x).symm) _ ?_
  filter_upwards [X.sap_continuous t h x,
    eventually_nhdsNE_eventually_nhds_iff.mpr (X.sap_z_eventually t x)] with w hw hz
  exact X.analytic_at _ _ hw (by intro; simp only [sap_C]; exact analyticAt_const)
    (analyticAt_id.congr (hz.mono fun _ e => e.symm)) s

end Bark
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
