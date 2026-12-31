module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sound
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Radiance
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Flip
import OAI.NumberTheory.Langlands.BlochKato.TP.IPCSquare
import OAI.NumberTheory.Langlands.BlochKato.TP.Spot

/-!
# Price even a whole batch of sections when total volume is bounded

Cf. shrinking to a singleton in Book and using the price there
(Spot and Price). When the total volume of a high rectangle is bounded
we don't have to shrink; here is the price as-is, in the world X.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio

open Analysis.Langlands

open Scale _root_.Filter
open scoped ENNReal _root_.Topology

variable {tick : Unit} [Epoch tick]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

private theorem bounded {f : ℕ → ℝ} {v : ℝ} (hf : Tendsto f uf.f (𝓝 v)) :
    Limited (uf.cls f) := by
  obtain ⟨n, hn⟩ := exists_nat_gt |v|
  apply limited_iff.mpr
  refine ⟨n, ?_⟩
  have hm : ∀ᶠ i in uf.f, |f i| ≤ n :=
    (hf.abs.eventually (gt_mem_nhds hn)).mono fun _ hi => le_of_lt hi
  ultra [hm] with i hm
  exact hm

theorem Aura.Sound.tableau_X_size
    {A : Aura K} {R : Rates K} (h : A.Sound R) (I : Batch) {d : HD I K} {f}
    (t : A.Tableau d f) {v : ℝ}
    (hv : Tendsto (sheetMass A.P A.b f) uf.f (𝓝 v)) :
    A.Z.Stone ((A.dust I).X.W d) ∧
    A.Z.length ((A.dust I).X.W d) = 2 * ENNReal.ofReal v := by
  let := h.rig.grid
  let U := A.shade 2
  have u : U.OK := h.shade_ok 2
  have w := (h.shadow 2 I).X_eq
    (h.plumb_fold t (h.clear I.alloySize) (bounded hv))
    ((A.pierces 2 h.fixture.decorated.vertical).epi_W h.ink_ok u t.high)
    (h.lit I.alloySize t.high)
  rw [Raw.eta_W u t.high] at w
  obtain ⟨w⟩ := w
  let e := (Submodule.equivMapOfInjective _ Raw.eta_inj _).trans w.symm
  have p : A.Z.length (U.w d) = 2 * ENNReal.ofReal v := by
    rw [U.w_eq t.draw]
    have hc := weight_tendsto_of_approx (approx_light 2)
    rw [ENNReal.ofReal_ofNat] at hc
    refine tendsto_nhds_unique (A.T.tendsto_lane_length (M := fun n (_ : I n) => U.M n)
      (fun n i => U.X n (f n i))) ?_
    refine (ENNReal.Tendsto.mul hc (.inr ENNReal.ofReal_ne_top)
      (ENNReal.tendsto_ofReal hv) (.inr (by simp))).congr' ?_
    filter_upwards [(t.draw.high _ _).mp t.high] with n hn
    unfold sheetMass
    rw [finsum_eq_sum_of_fintype, ENNReal.ofReal_sum_of_nonneg, mul_assoc,
      Finset.mul_sum]
    · refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [u.length _ _ (hn i), ENNReal.ofReal_mul (u.nonneg _)]
      rfl
    · exact fun _ _ => finprod_nonneg fun j => div_nonneg (le_max_right _ _) (u.pos j).le
  have s : A.Z.Stone (U.w d) :=
    A.T.stone_sub_of_length (Eventually.of_forall fun _ => le_rfl) _
      (p.trans_ne (by finiteness))
  exact ⟨s.of_bijective (A.Z.equivar_linearMap e.symm.toLinearMap) e.symm.bijective,
    (A.Z.length_equiv e).symm.trans p⟩

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP
