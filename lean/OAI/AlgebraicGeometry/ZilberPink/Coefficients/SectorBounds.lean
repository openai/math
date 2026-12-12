module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreData
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Growth
public import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier
import OAI.NumberTheory.Transcendence.Eff.QE
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps

/-!
# Transferring sector bounds between markings

Semialgebraic pieces have finitely many path components, and the change of
marking is constant on each one.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open Filter
open scoped _root_.Topology Matrix.Norms.Operator
open PurePeriod Geo FlagGeneration.LogLattice

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

variable {Y : Type} [SACoord Y] [TopologicalSpace Y] [SASpace Set.univ Y]
  {u : Ultrafilter Y} {B : Y → ℝ}
  {a : Y → (line E).H.Mark}

private lemma piece {p : Y → Prop} (s : SA Set.univ p)
    (e : ∀ᶠ y in (u : Filter Y), p y) :
    ∃ D ∈ (u : Filter Y), IsPathConnected D ∧ D ⊆ {y | p y} := by
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have := SATopology.assemblyStep
  have := SASpace.subtype s
  obtain ⟨n,U,c⟩ := SATopology.exists_good_cover Set.univ (Subtype p)
  have : ∀ᶠ y in (u : Filter Y), ∃ i, y ∈ Subtype.val '' U i := by
    filter_upwards [e] with y hy
    obtain ⟨i,hi⟩ := c.cover ⟨y,hy⟩
    exact ⟨i,_,hi,rfl⟩
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp this
  obtain ⟨_,z,hz,_⟩ := hi.exists
  have := (c.contractible i ⟨z,hz⟩).space
  refine ⟨_,hi, IsPathConnected.image
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance) continuous_subtype_val, ?_⟩
  rintro y ⟨w,-,rfl⟩
  exact w.property

public lemma transfer {X : Panel 2 (line E).H Ix} (ca : Continuous a)
    {p : Y → Prop} (s : SA Set.univ p) (e : ∀ᶠ y in (u : Filter Y), p y)
    (b : Y → (line E).H.Mark) (cb : ContinuousOn b {y | p y})
    (l : ∀ y, p y → coord (b y) = coord (a y))
    (g : Soft u B (fun y => (X.P (b y)).val)) :
    Soft u B (fun y => (X.P (a y)).val) := by
  obtain ⟨D,large,c,d⟩ := piece s e
  have := isPathConnected_iff_pathConnectedSpace.mp c
  obtain ⟨y,hy⟩ := nonempty_of_mem large
  let k z (hz : z ∈ D) := loc_of_eq (l z (d hz))
  let M := GeneralLinearGroup.map (algebraMap ℚ ℂ) (X.shift _ _ (k y hy))
  refine ((Soft.const M.val).mul g).congr ?_
  filter_upwards [large] with z hz
  have sh : X.shift _ _ (k z hz) = X.shift _ _ (k y hy) :=
    X.shift_eq ⟨_,(cb.mono d).domRestrict⟩ ⟨_,ca.comp continuous_subtype_val⟩
      (fun x : D => k x x.prop) ⟨z,hz⟩ ⟨y,hy⟩
  rw [X.P_eq _ _ (k z hz), sh]
  rfl

-- Copy of private piece in FlagGeneration.LogLattice.Moderate (to avoid rebuild churn).
private lemma sector {u : Ultrafilter ℂ} (hu : (u : Filter ℂ) ≤ 𝓝[≠] 0)
    {p : ℂ → Prop} (hp : ∀ᶠ w in 𝓝[≠] 0, p w) :
    ∃ s : ℂ → Prop, SA Set.univ s ∧ (∀ᶠ w in (u : Filter ℂ), s w) ∧
      ContinuousOn iq {w | s w} ∧ ∀ w, s w → p w := by
  obtain ⟨r,pos,pr⟩ := (Metric.nhds_basis_ball.inf_principal _).eventually_iff.mp hp
  let d (w : ℂ) := dist w 0 < r ∧ w ≠ 0
  have sa : SA Set.univ d :=
    (SA.self.dist SA.zero |>.lt SA.const_univ).and (SA.self.eq SA.zero).not
  have ev : ∀ᶠ w in (u : Filter ℂ), d w := hu (inter_mem
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ pos)) self_mem_nhdsWithin)
  have slit : SA Set.univ (fun w => w ∈ Complex.slitPlane) :=
    (SA.zero.lt SA.self.re).or (SA.self.im.eq SA.zero).not
  by_cases h : Complex.slitPlane ∈ u
  · exact ⟨_,sa.and slit,ev.and h, fun _ hw =>
      continuousWithinAt_const.mul (continuousWithinAt_id.clog hw.2),
      fun _ hw => pr hw.1⟩
  refine ⟨_,sa.and slit.not,ev.and (Ultrafilter.compl_mem_iff_notMem.mpr h),
    fun w hw => continuousWithinAt_const.mul ?_,fun _ hw => pr hw.1⟩
  have info {v : ℂ} (hv : d v ∧ v ∉ Complex.slitPlane) :
      v.re < 0 ∧ v.im = 0 := by
    have := hv.2
    change ¬(0 < v.re ∨ v.im ≠ 0) at this
    push Not at this
    exact ⟨this.1.lt_of_ne (fun e => hv.1.2 (Complex.ext e this.2)), this.2⟩
  exact (Complex.continuousWithinAt_log_of_re_neg_of_im_zero (info hw).1 (info hw).2).mono
    (fun _ hv => (info hv).2.ge)

/-- Transfer from growth on a turn of a meridian. -/
public lemma transfer_turn {X : Panel 2 (line E).H Ix}
    (ca : Continuous a)
    (w : Y → ℂ) (cw : Continuous w) (sw : SA Set.univ w)
    (tw : Tendsto w u (𝓝[≠] 0)) (g : Soft u B (fun y => (w y)⁻¹))
    (m : ℂ → (line E).H.Mark) (j : ℂ → ℂ)
    (jm : ∀ᶠ z in high, coord (m z) = j (q z))
    (ja : ∀ y, coord (a y) = j (w y))
    (cm : ∀ᶠ z in high, ContinuousAt m z)
    (s : Soft turn cost (fun z => (X.P (m z)).val)) :
    Soft u B (fun y => (X.P (a y)).val) := by
  have hp : ∀ᶠ z in 𝓝[≠] (0:ℂ), coord (m (iq z)) = j z ∧ ContinuousAt m (iq z) := by
    have ti : Tendsto iq (𝓝[≠] 0) high := turn_le_high
    filter_upwards [ti.eventually (jm.and cm), self_mem_nhdsWithin] with z hz ne
    rwa [q_iq ne] at hz
  obtain ⟨p,sp,ep,ci,v⟩ := sector (u := u.map w) tw hp
  refine transfer ca (sp.comp sw) ep (m ∘ iq ∘ w) ?_ ?_ ?_
  · intro y hy
    exact (v _ hy).2.comp_continuousWithinAt (f := iq ∘ w)
      ((ci _ hy).comp cw.continuousAt.continuousWithinAt (fun _ h => h))
  · exact fun y hy => (v _ hy).1.trans (ja y).symm
  · have t : Tendsto (iq ∘ w) u turn := (tendsto_map.comp tw)
    refine s.pull t (g.norm.congr ?_)
    filter_upwards [tw self_mem_nhdsWithin] with y ne
    rw [norm_inv,cost,Function.comp_apply,q_iq ne]

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily
