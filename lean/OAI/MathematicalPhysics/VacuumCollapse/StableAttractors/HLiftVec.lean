module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Internal vector lift toolbox

The scalar lift transported componentwise via an Auerbach basis in the
target. Common to `Embedding` and `Approx`.
`pack` produces a `finrank`-indexed family of torus distributions;
`unpack` is its left inverse up to a.e. on the domain.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HLiftVec

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter MeasureTheory Set
open scoped ContDiff

open Torus

abbrev Idx (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Fin (Module.finrank ℝ E)

variable {d n k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Set (X d)} {L r : ℝ} {f g : X d → E}
  {u v : Idx E → D d}

def pack (s : Set (X d)) (L : ℝ) (f : X d → E) (i : Idx E) : D d :=
  hLift s L (Auer.proj E i ∘ f)

def unpack (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : ℝ) (u : Idx E → D d) : X d → E :=
  ∑ i, Auer.incl E i ∘ hUnpack L (u i)

lemma pack_congr (hs : HGeom s L) (he : f =ᵐ[volIn s] g) : pack s L f = pack s L g :=
  funext fun _ => hLift_congr hs (he.fun_comp _)

lemma pack_bd (hs : HGeom s L) (hf : MemH n f s) (i) :
    (tor d).Bd n (pack s L f i) (liftCost d n L * hNorm n f s) := by
  apply ((hf.clm _).lift hs).mono
  exact mul_le_mul_of_nonneg_left ((hf.norm_clm _).trans
    (mul_le_of_le_one_left (hNorm_nonneg ..) (Auer.proj_le E i))) (liftCost_nonneg ..)

lemma pack_has (hs : HGeom s L) (hf : MemH n f s) (i) : (tor d).Has n (pack s L f i) :=
  (pack_bd hs hf i).has

lemma pack_has₀ (hs : HGeom s L) (hf : MemH n f s) (i) : (tor d).Has 0 (pack s L f i) :=
  (pack_has hs hf i).lower (by positivity)

lemma pack_add (hs : HGeom s L) (hf : MemH n f s) (hg : MemH n g s) :
    pack s L (f+g) = pack s L f + pack s L g := by
  funext i
  rw [Pi.add_apply, pack, pack, pack, ← (hf.clm _).lift_add (hg.clm _) hs]
  exact congrArg _ (funext fun _ => map_add ..)

lemma pack_smul (hs : HGeom s L) (hf : MemH n f s) (a : ℝ) :
    pack s L (a • f) = (a : ℂ) • pack s L f := by
  funext i
  rw [Pi.smul_apply, pack, pack, ← (hf.clm _).lift_smul hs]
  exact congrArg _ (funext fun _ => map_smul ..)

lemma unpack_mem (hu : ∀ i, (tor d).Has n (u i)) (hL : 1 ≤ L) :
    MemH n (unpack E L u) univ :=
  memH_sum fun i _ => ((hu i).unpack hL).clm _

lemma unpack_bound {b : Idx E → ℝ} (hu : ∀ i, (tor d).Bd n (u i) (b i)) (hL : 1 ≤ L) :
    hNorm n (unpack E L u) univ ≤ ∑ i, unpackCost d n * L^d * b i := by
  unfold unpack
  apply (hNorm_sum_le (fun i _ => ((hu i).has.unpack hL).clm _)).trans
  apply Finset.sum_le_sum
  intro i _
  exact (((hu i).has.unpack hL).norm_clm _).trans ((mul_le_of_le_one_left (hNorm_nonneg ..)
    (Auer.incl_le ..)).trans ((hu i).unpack_le hL))

lemma unpack_bound' (hu : ∀ i, (tor d).Bd n (u i) r) (hL : 1 ≤ L) :
    hNorm n (unpack E L u) univ ≤ Module.finrank ℝ E * (unpackCost d n * L^d * r) := by
  simpa [Idx] using unpack_bound hu hL

lemma unpack_embed (hu : ∀ i, (tor d).Bd n (u i) r) (hL : 1 ≤ L) (hn : d + 2*k < 2*n) :
    CBd k (unpack E L u) (Module.finrank ℝ E * (unpackCost d n * r)) := by
  rw [unpack, Finset.sum_fn, show _ * _ = ∑ _i : Idx E, unpackCost d n * r by simp [Idx]]
  apply CBd.sum
  intro i _
  have hb := (hu i).unpack_embed hL hn
  exact (hb.clm _).mono (mul_le_of_le_one_left hb.nonneg (Auer.incl_le ..))

lemma unpack_fast (hu : ∀ i, Fast (u i)) (hL : 1 ≤ L) :
    ContDiff ℝ ∞ (unpack E L u) := by
  rw [unpack, Finset.sum_fn]
  apply ContDiff.sum
  exact fun i _ => (Auer.incl E i).contDiff.comp (hUnpack_fast (hu i) hL)

lemma unpack_support (hL : 1 ≤ L) :
    tsupport (unpack E L u) ⊆ Metric.closedBall 0 (2 * L) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  refine fun x hx => by_contra fun hx' => hx ?_
  rw [unpack, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have he : x ∉ tsupport (hUnpack L (u i)) := fun h => hx' (hUnpack_support _ hL h)
  rw [Function.comp_apply, image_eq_zero_of_notMem_tsupport he, map_zero]

lemma unpack_pack (hs : HGeom s L) (hf : MemH n f s) :
    unpack E L (pack s L f) =ᵐ[volIn s] f := by
  filter_upwards [eventually_all.mpr
    (fun i => (hf.clm (Auer.proj E i)).unpack_lift hs)] with x hx
  rw [unpack, Finset.sum_apply]
  simp only [pack, Function.comp_apply, hx]
  exact Auer.sum _

lemma unpack_add (hu : ∀ i, (tor d).Has 0 (u i)) (hv : ∀ i, (tor d).Has 0 (v i)) (hL : 1 ≤ L) :
    unpack E L (u+v) =ᵐ[volume] unpack E L u + unpack E L v := by
  filter_upwards [eventually_all.mpr (fun i => (hu i).unpack_add (hv i) hL)] with x hx
  simp only [unpack, Pi.add_apply, Finset.sum_apply, Function.comp_apply, hx, map_add,
    Finset.sum_add_distrib]

lemma unpack_sub (hu : ∀ i, (tor d).Has 0 (u i)) (hv : ∀ i, (tor d).Has 0 (v i)) (hL : 1 ≤ L) :
    unpack E L (u-v) =ᵐ[volume] unpack E L u - unpack E L v := by
  filter_upwards [eventually_all.mpr (fun i => (hu i).unpack_sub (hv i) hL)] with x hx
  simp only [unpack, Pi.sub_apply, Finset.sum_apply, Function.comp_apply, hx, map_sub,
    Finset.sum_sub_distrib]

lemma unpack_smul (hu : ∀ i, (tor d).Has 0 (u i)) (hL : 1 ≤ L) (a : ℝ) :
    unpack E L ((a : ℂ) • u) =ᵐ[volume] a • unpack E L u := by
  filter_upwards [eventually_all.mpr (fun i => (hu i).unpack_smul hL a)] with x hx
  simp only [unpack, Pi.smul_apply, Finset.sum_apply, Function.comp_apply, hx, map_smul,
    Finset.smul_sum]

lemma via_unpack (hL : 1 ≤ L) (hu : ∀ i, (tor d).Has n (u i))
    (he : unpack E L u =ᵐ[volIn s] f) :
    hNorm n f s ≤ hNorm n (unpack E L u) univ := by
  have hm := unpack_mem hu hL
  rw [← (hm.mono (subset_univ s)).norm_congr he]
  exact hm.norm_mono (subset_univ s)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HLiftVec
