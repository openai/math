module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Space
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SmoothPayloads
public import OAI.Analysis.IncompressibleFlow.Vorticity.PeriodicEvolution
public import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra
import OAI.Analysis.VectorCalculus.Complex
import OAI.Analysis.Calculus.JetBounds.Pointwise


open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector FastNormed ContDiff

/-! ## Completeness -/

namespace SolX

lemma complete {r : ℝ} (hr : 0 < r) (L : ℝ) :
    CompleteSpace (SolG r L) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  choose g hg using fun x => cauchySeq_tendsto_of_complete
    ((eval x).uniformContinuous.comp_cauchySeq hf)
  change ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)) at hg
  have per : IsPer L g :=
    fun i x => tendsto_nhds_unique (hg _) ((hg x).congr (fun n => ((f n).per i x).symm))
  obtain ⟨A, hA⟩ := hf.isBounded_range.exists_norm_le
  have jets k := limit_jetNorm_of_pointwise (m := k) isOpen_univ hr
    (Eventually.of_forall fun n => ((f n).gevOn _).weaken (hA _ (mem_range_self _)))
    (fun x _ => hg x)
  have sol x : coordDivergence g x = 0 := by
    refine tendsto_nhds_unique (f := fun n => coordDivergence (f n) x) (l := atTop) ?_
      (tendsto_const_nhds.congr (fun n => ((f n).div _).symm))
    refine tendsto_finsetSum _ (fun i _ =>
      (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp ?_)
    have h := ((jets 1).2 1 le_rfl).tendsto_at (mem_univ x)
    let v : Fin 1 → R3 := fun _ => unitVec i
    have h' := ((ContinuousMultilinearMap.apply ℝ _ R3 v).continuous.tendsto _).comp h
    change Tendsto (fun n => iteratedFDeriv ℝ 1 (⇑(f n)) x v) atTop
      (𝓝 (iteratedFDeriv ℝ 1 g x v)) at h'
    simpa only [iteratedFDeriv_one_apply] using! h'
  let v := ofGev g hr per (fun k => (jets k).1) sol
  refine ⟨v, Metric.tendsto_atTop.2 ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf _ (half_pos hε)
  refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [dist_eq_norm, norm_gev_le_iff]
  intro k
  exact JetBoundOn.of_pointwise isOpen_univ hr ((eventually_ge_atTop N).mono fun m hm =>
      ((f n - f m).gevOn _).weaken (by rw [← dist_eq_norm]; exact (hN n hn m hm).le))
    (fun x _ => tendsto_const_nhds.sub (hg x))

end SolX

/-! ## Unpacking -/

namespace SmTime

variable {m : ℕ} {L : ℝ} (f : SmTime m L)

lemma cxr : CxRPer ∞ L (fun t => ⇑(f t)) univ where
  slice t _ := ⟨(f t).smooth, (f t).per⟩
  bdd k _ :=
    ⟨_, fun t _ => (SolX.norm_eq (f.order k t)).ge.trans ((f.order k).norm_apply_le t)⟩
  tendsto k _ t _ := by
    rw [univ_inter]
    refine (tendsto_iff_norm_sub_tendsto_zero.mp ((f.order k).isCad.right t)).congr fun s => ?_
    exact SolX.norm_eq _

abbrev air (t : ℝ) (x : R3) := ofRealVec ℂ (f t x)

lemma air_cxr (hL : 0 < L) : CxRPer ∞ L f.air univ :=
  f.cxr.lin0 hL (.map (ofRealVec ℂ))

lemma air_div (t) : coordDivergence (f.air t) = 0 := by
  funext x
  simp [coordDivergence_ofRealVec, (f t).div]

lemma air_jet (t) : JetBoundOn m 1 1 (f.air t) univ ‖f t‖ :=
  fun x _ => ((f t).jetAt x).map_of_le_one _
    ((ofRealVec ℂ).opNorm_le_bound zero_le_one (by simp))

end SmTime

/-!
## Periodizing a stream of packets

Lifting a stream to a periodic velocity history.
Left limits also lift to genuine packets since we have positive
orders available; in particular the result lies in SmTime.
-/

private lemma cadence {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X → Y} (m : IsClosedEmbedding g) {f}
    (h : IsCad (g ∘ f)) : IsCad f := by
  have lift {l : Filter ℝ} [l.NeBot] (p : ∃ y, Tendsto (g ∘ f) l (𝓝 y)) :
      ∃ x, Tendsto f l (𝓝 x) := by
    obtain ⟨y, hy⟩ := p
    obtain ⟨x, rfl⟩ := m.isClosed_range.mem_of_tendsto hy (Eventually.of_forall fun _ => ⟨_, rfl⟩)
    exact ⟨x, m.tendsto_nhds_iff.mpr hy⟩
  exact ⟨fun t => m.tendsto_nhds_iff.mpr (h.right t), fun t => lift (h.left t),
    lift h.top, lift h.bot⟩

variable {n : ℕ} {R L : ℝ}

private lemma closed_pkt :
    IsClosedEmbedding ⇑(Sm.incl (p := .packet R) (m := n + 1)) := by
  refine ⟨Sm.incl.isometry.isEmbedding, ?_⟩
  let d (x : R3) : Sm (n + 1) →L[ℝ] ℝ :=
    (BUC.evalCLM ℝ x).comp ((BUCLin.coordDivergence.lift n).comp Sm.buc.toContinuousLinearMap)
  have eq : range (Sm.incl (p := .packet R) (m := n + 1)) =
      (⋂ x, {f | d x f = 0}) ∩ (⋂ x ∉ Metric.closedBall 0 R, {f | Sm.eval x f = 0}) := by
    ext f
    simp only [mem_inter_iff, mem_iInter, mem_ofPred]
    refine Iff.trans (b := (Sm.Mask.packet R).allows f) ?_ ?_
    · exact ⟨by rintro ⟨g, rfl⟩; exact g.allowed, fun h => ⟨f.mask _ h, rfl⟩⟩
    exact and_congr funext_iff (forall_congr' fun _ => not_imp_comm)
  rw [eq]
  exact (isClosed_iInter fun _ => isClosed_eq (d _).continuous continuous_const).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (Sm.eval _).continuous
      continuous_const)

private lemma PktStream.isCad_pkt (f : PktStream n R) : IsCad f.pkt := by
  have h : IsCad (pkt (f.atOrder (n + 1))) :=
    cadence closed_pkt (f.isCad_all _)
  exact h.map (Sm.lower n.le_succ).continuous

namespace Pkt

variable (l : 0 < L) (h : R < L / 2)

/-- Periodize to a solenoidal periodic field. -/
def boundField (f : Pkt n R) : Sol n L :=
  SolX.ofBC _ _ (isPer_periodize _ f)
    (fun k => (JetBoundOn.periodize (hj := (f.bc k).bound) l h f.support_subset).bcOn zero_lt_one)
    (by rw [coordDivergence_periodize l h f.support_subset,
      f.divg_eq_zero, periodize_zero]; exact fun _ => rfl)

lemma bound_norm (f : Pkt n R) : ‖boundField l h f‖ ≤ ‖f‖ :=
  SolX.norm_le_iff.mpr (JetBoundOn.periodize (hj := f.bound) l h f.support_subset)

lemma compact_packet (f : Pkt n R) : HasCompactSupport (⇑f) :=
  .of_support_subset_isCompact (isCompact_closedBall ..) f.support_subset

private def wrap : Pkt n R →L[ℝ] Sol n L :=
  ({ toFun := boundField l h
     map_add' := fun _ _ =>
       SolX.ext (congrFun (periodize_add l (compact_packet _) (compact_packet _)))
     map_smul' := fun _ _ => SolX.ext (congrFun (periodize_smul ..))
   } : Pkt n R →ₗ[ℝ] Sol n L).mkContinuous 1 fun f =>
    (bound_norm l h f).trans (one_mul _).ge

end Pkt

namespace PktStream

/-- Periodize the stream. Use when `L` is positive and the support fits;
then it also pays no more in the operating norm. -/
def wrap (L : ℝ) (f : PktStream n R) : SmTime n L :=
  Classical.epsilon fun w => ‖w‖ ≤ ‖f‖ ∧ ∀ t, ⇑(w t) = periodize L (f t)

variable (l : 0 < L) (h : R < L / 2) (f : PktStream n R)
include l h

lemma wrap_spec : ‖f.wrap L‖ ≤ ‖f‖ ∧ ∀ t, ⇑(f.wrap L t) = periodize L (f t) := by
  let w : SmTime n L :=
    SmTime.mk (fun t => Pkt.wrap l h (f.pkt t)) fun k =>
      (isCad_pkt (f.atOrder k)).map (Pkt.wrap l h).continuous
  refine Classical.epsilon_spec (p := fun w : SmTime n L =>
    ‖w‖ ≤ ‖f‖ ∧ ∀ t, ⇑(w t) = periodize L (f t)) ⟨w, ?_, fun _ => rfl⟩
  exact SmTime.norm_le_iff.mpr fun t =>
    (Pkt.bound_norm l h (f.pkt t)).trans (f.norm_apply_le t)

lemma wrap_congr {g : PktStream n R} {t} (e : f t = g t) :
    f.wrap L t = g.wrap L t :=
  SolX.ext (congrFun (by rw [(wrap_spec l h f).2, e, (wrap_spec l h g).2]))

lemma wrap_core (t) {x} (hx : ‖x‖ < L / 2) : f.wrap L t x = f t x := by
  rw [(wrap_spec l h f).2]
  exact periodize_of_norm l (f.support_subset t) (by linarith only [h, hx])

end PktStream

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
