module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.Separating
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.Lit

/-!
# Disintegration of the mean at a displacement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise

variable {F L : Level} {C : Casting} {ω : Sample}

/-- Follow selected colors above the given displacement. -/
def trail (z : F.Time) (h : F ≤ L) (s : Set L.G) : Set L.Time :=
  TimeType.g ⁻¹' s ∩ Level.restrTime h ⁻¹' {z}

def Free (z : F.Time) : Prop :=
  z ≠ 1 ∧ ∃ L, ∃ h : F ≤ L, gammaTotal L (trail z h {1}) = 0

variable {z : F.Time}

lemma trail_t (h : F ≤ L) {s} {y} (hy : y ∈ trail z h s) : y.t = z.t :=
  congrArg TimeType.t (show Level.restrTime h y = z from hy.2)

lemma trail_good (ne : z ≠ 1) (h : F ≤ L) (s) : Good (trail z h s) := by
  refine ⟨(finite_range (fun g : L.G => (⟨z.t,g⟩ : L.Time))).subset ?_ |>.isCompact, ?_⟩
  · exact fun y hy => ⟨y.g, TimeType.ext (trail_t _ hy).symm rfl⟩
  · intro hp
    exact ne (by simpa using (show Level.restrTime h 1 = z from hp.2).symm)

lemma trail_base (z : F.Time) : trail z le_rfl univ = {z} := by ext; simp [trail]

def Follow (z : F.Time) (w : Place F) (m : ℝ≥0∞) : Prop :=
  Tendsto (fun i : Ici F => gammaTotal i (trail z i.property (key i.property w)))
    atTop (𝓝 m)

lemma Free.recover (hz : Free z) (d : ∀ L : Level, Place L → Measure L.Time)
    (proj : ∀ {L M : Level} (h : L ≤ M) (x : Place L) (I), MeasurableSet I → 1 ∉ I →
      d L x I = ∑' y : {y | Level.below h y = x}, d M y (Level.restrTime h ⁻¹' I))
    (fix : ∀ L x, ∀ᵐ y ∂d L x, y.g • x = x)
    (marg : ∀ {L} (h : F ≤ L) (s), ∑' x, d L x (trail z h s) = gammaTotal L (trail z h s))
    (w : Place F) : Follow z w (d F w {z}) := by
  let D {L} (h : F ≤ L) (x : Place L) :=
    ((d L x).restrict (Level.restrTime h ⁻¹' {z})).map TimeType.g
  have eq {L} (h : F ≤ L) (x : Place L) (s) : D h x s = d L x (trail z h s) := by
    have hs : MeasurableSet s := (to_countable s).measurableSet
    rw [Measure.map_apply TimeType.measurable_g hs,
      Measure.restrict_apply (hs.preimage TimeType.measurable_g)]
    rfl
  let P : Pair F := {
    D := D
    mass := gammaTotal F {z}
    fin := (gammaTotal_lt_top _ isCompact_singleton hz.1.symm).ne
    total := fun h => by
      simp only [eq,marg]
      rw [trail,preimage_univ,univ_inter]
      exact gammaTotal_preimage_restr h (measurableSet_singleton _) hz.1.symm
    consistent := fun h k x s => by
      have hg := trail_good hz.1 h s
      have e : trail z (h.trans k) (Level.restr k ⁻¹' s) = Level.restrTime k ⁻¹' trail z h s := by
        ext; simp [trail, Level.restrTime_trans]
      simp only [eq,e]
      exact proj k x _ hg.1.measurableSet hg.2
    fixed := fun h x => by
      rw [eq]
      exact measure_mono_null inter_subset_left (ae_iff.mp (fix _ x))
    nontrivial := by
      simp only [eq,marg]
      exact hz.2
  }
  simpa only [Follow,P,eq,marg,trail_base] using P.recover w

lemma Free.follow (hz : Free z) (w : Place F) :
    Follow z w (ENNReal.ofReal (F.mass w) * gamma F w {z}) := by
  refine hz.recover (fun L x => ENNReal.ofReal (L.mass x) • gamma L x) ?_ ?_ ?_ w
  · intro L M h x I hi ne
    simp only [Measure.smul_apply, smul_eq_mul,
      gamma_preimage_restr _ _ h hi ne]
    rw [← Level.tsum_ofReal_mass_below h x, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun y => by rw [show Level.below h y = x from y.property]
  · intro L x
    rw [ae_iff,Measure.smul_apply,ae_iff.mp (ae_gamma_smul _ _),smul_zero]
  · exact fun _ _ => (gammaTotal_apply _ _).symm

lemma Law.disintegrate (hc : C.Law) (hz : Free z)
    (dark : ∀ᵐ ω ∂C.P, ω ∈ C.residual → C.xi F ω {z} = 0)
    (w : Place F) :
    Paid C.P ((C.event F w).indicator fun ω => C.xi F ω {z})
      (ENNReal.ofReal (F.mass w) * gamma F w {z}) := by
  let d (L : Level) (x : Place L) := (C.P.restrict (C.event L x)).bind (C.xi L)
  have eq {L : Level} (x : Place L) {I} (hi : MeasurableSet I) :
      d L x I = ∫⁻ ω, (C.event L x).indicator (fun ω => C.xi L ω I) ω ∂C.P := by
    rw [Measure.bind_apply hi (C.xi L).aemeasurable,
      lintegral_indicator (C.measurable_event ..)]
  have m {L : Level} (x : Place L) {I} (hi : MeasurableSet I) :
      Measurable ((C.event L x).indicator fun ω => C.xi L ω I) :=
    ((C.xi L).measurable_coe hi).indicator (C.measurable_event ..)
  refine ⟨(m _ (measurableSet_singleton _)).aemeasurable, ?_⟩
  rw [← eq _ (measurableSet_singleton _)]
  refine tendsto_nhds_unique (hz.recover d ?_ ?_ ?_ w) (hz.follow w)
  · intro L M h x I hi ne
    have hj : MeasurableSet (Level.restrTime h ⁻¹' I) := hi.preimage (by fun_prop)
    simp only [eq _ hi, eq _ hj]
    rw [← lintegral_tsum (fun _ => (m _ hj).aemeasurable)]
    refine lintegral_congr_ae ?_
    filter_upwards [hc.project h] with ω p
    by_cases l : ω ∈ C.event L x
    · obtain ⟨y,k,rfl⟩ := Lit.lift l h
      rw [tsum_eq_single (⟨y,rfl⟩ : {z | Level.below h z = Level.below h y})]
      · rw [indicator_of_mem l, indicator_of_mem k, p I hi ne]
      · intro z ne
        exact indicator_of_notMem (fun b => ne (Subtype.ext (Lit.unique b k))) _
    · rw [indicator_of_notMem l]
      refine (ENNReal.tsum_eq_zero.mpr fun y => indicator_of_notMem (fun k => ?_) _).symm
      exact l ((show Level.below h y = x from y.prop) ▸ Lit.below k h)
  · intro L x
    have meas : MeasurableSet {y : L.Time | ¬ y.g • x = x} :=
      (to_countable {g : L.G | ¬ g • x = x}).measurableSet.preimage TimeType.measurable_g
    rw [ae_iff, eq _ meas, lintegral_eq_zero_iff (m _ meas)]
    filter_upwards [hc.support L x] with ω s
    by_cases k : ω ∈ C.event L x
    · rw [indicator_of_mem k]
      exact ae_iff.mp (s k)
    · exact indicator_of_notMem k _
  · intro L h s
    have meas := (trail_good hz.1 h s).1.measurableSet
    simp only [eq _ meas]
    rw [← lintegral_tsum (fun _ => (m _ meas).aemeasurable), ← C.lintegral_xi _ meas]
    refine lintegral_congr_ae ?_
    filter_upwards [hc.project h, dark] with ω p d0
    rcases C.case ω L with b|⟨x,k⟩
    · have van : C.xi L ω (trail z h s) = 0 :=
        measure_mono_null inter_subset_right ((p _ (measurableSet_singleton _) hz.1.symm).trans (d0 b))
      exact (ENNReal.tsum_eq_zero.mpr fun x => indicator_of_notMem (b x) _).trans van.symm
    · rw [tsum_eq_single x]
      · exact indicator_of_mem k _
      · exact fun y ne => indicator_of_notMem (fun b => ne (Lit.unique b k)) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
