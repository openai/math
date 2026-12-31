module

import OAI.NumberTheory.Langlands.Profile.Weight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Mechanic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.EnergyBox
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.OpenBar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.Horizon
import OAI.LieTheory.Langlands.Ops
import OAI.NumberTheory.Langlands.LieInstance

/-!
# Projecting a full phase to a Lie quotient

Use smooth tests downstairs to get separation:
at fixed band length choose one separator and pay energy
of its pullback for the translated, scaled ones.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase

open Profile Arith _root_.MeasureTheory Set Filter Multiplicative Topology TimeGroup
open scoped NNReal ENNReal

variable {G J : Type} [Group G] [Group J]
  [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
  [TopologicalSpace J] [MeasurableSpace J] [BorelSpace J] [IsCompactLie J]
  {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {l : t.Label G} {m : PrimeMotion P G} (p : l.Phase m)
  [HaveTapeTransfer] (f : G →ₜ* J)

include p

private def moved (B : Box L) (Y : Profile J) : Profile J :=
  let d : ℝ≥0 := ⟨B.age,B.pos.le⟩
  d • (Y.left (ofAdd B.band.lo,1))

set_option backward.isDefEq.respectTransparency.types false in
private theorem work (B : Box L) (Y : Profile J) (reg : l.Regular (Y.pull f)) :
    l.Regular ((moved B Y).pull f) ∧
    (l.energy ((moved B Y).pull f).signal).toReal =
      B.age ^ 2 * B.band.lower * (l.energy (Y.pull f).signal).toReal := by
  let X := (Y.pull f).signal
  let Z := X.left (ofAdd B.band.lo,1)
  let d : ℝ≥0 := ⟨B.age * Real.exp (B.band.lo / 2), mul_nonneg B.pos.le (Real.exp_pos _).le⟩
  have fn : ((moved B Y).pull f).signal.toFun = d • Z.toFun := by
    funext z
    have e : Real.exp (z.1.toAdd / 2) =
        Real.exp (B.band.lo / 2) * Real.exp ((-B.band.lo + z.1.toAdd) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    change _ = (d:ℝ) * Z z
    simp [moved,Z,X,d]
    rw [e]
    change (_ * _) * (B.age * _) = (B.age * Real.exp _) * _
    ring
  have tr : l.energy Z = l.energy X :=
    p.isEnergy.mul_left X.isSignal X.nonneg _
  rw [← p.energy_ne_top, fn,p.isEnergy.smul Z.isSignal Z.nonneg,tr]
  refine ⟨ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    ((p.energy_ne_top _).mpr reg), ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]
  change (B.age * Real.exp _) ^ 2 * _ = _
  rw [mul_pow, show Real.exp (B.band.lo / 2) ^ 2 = B.band.lower by
    rw [sq, ← Real.exp_add, add_halves]; rfl]

variable [ModesTheory.{0}] [WaveTheory.{0}]

set_option backward.isDefEq.respectTransparency.types false in
private theorem blueprint {x : ℝ} (hx : 0 < x) (hx' : x ≤ L)
    {K U : Set J} (hk : IsCompact K) (hu : IsOpen U) (ku : K ⊆ U) :
    ∃ Y : Profile J, l.Regular (Y.pull f) ∧ LowerSemicontinuous Y ∧
      (∀ z, Y z ≤ 1) ∧
      (∀ z, 0 < Y z → z.1.toAdd ∈ Ioo 0 x ∧ z.2 ∈ U) ∧
      (∀ z, z.1.toAdd ∈ Ioo 0 x → z.2 ∈ K → Y z = 1) := by
  let D : Box L := ⟨⟨0,x,hx,by simpa⟩,1,one_pos⟩
  let A : Profile J := D.openBar MeasurableSet.univ
  have bar z : A z = ({z | z.1.toAdd ∈ Ioo 0 x ∧ z.2 ∈ univ}).indicator (fun _ => 1) z := rfl
  have ha : l.Regular (A.pull f) := by
    have e : A.pull f = D.openBar MeasurableSet.univ := by
      ext z
      simp [A,pull_apply,Box.coe_openBar,Box.interiorBar,indicator]
      split_ifs with h k k <;> first | rfl | exact (h ⟨k.1,trivial⟩).elim | exact (k ⟨h.1,trivial⟩).elim
    rw [e]
    exact (p.label.regular_profile p.tape D).congr p.label p.tape (D.openBar_ae_eq _).symm
  have ck : IsCompact ((toAdd ⁻¹' Icc 0 x) ×ˢ K) :=
    IsCompact.prod (show IsCompact (Icc (0:ℝ) x) from isCompact_Icc) hk
  obtain ⟨Z,hz,s,bnd,one⟩ := button ck
    ((hu.preimage continuous_snd).mem_nhdsSet.mpr fun _ hz => ku hz.2) 1 one_pos
  have reg : l.Regular (Z.pull f) := p.regular_test
    ⟨hz.smooth.comp_hom (TimeGroup.map f), (Z.pull f).hasCompactSupport⟩
  refine ⟨A ⊓ Z, by rw [show (A ⊓ Z).pull f = A.pull f ⊓ Z.pull f from rfl]; exact ha.inf p.label p.tape reg,
    (D.openBar_lsc _ isOpen_univ).inf hz.smooth.continuous.lowerSemicontinuous,
    fun z => inf_le_right.trans (bnd z),fun z h => ?_,fun z hx hz => ?_⟩
  · rw [Profile.inf_apply, lt_min_iff] at h
    refine ⟨?_,s h.2.ne'⟩
    by_contra e
    exact h.1.ne' ((bar z).trans (indicator_of_notMem (fun h => e h.1) _))
  · rw [Profile.inf_apply,bar,indicator_of_mem, show Z z = 1 from
      subset_of_mem_nhdsSet one ⟨Ioo_subset_Icc_self hx,hz⟩,min_self]
    exact ⟨hx,trivial⟩

private theorem separates (hf : Function.Surjective f) (full : t.Full) :
    (l.post f).Separation := by
  intro K U hk hu ku
  refine ⟨L,p.tape.pos,fun x hx hx' => ?_⟩
  obtain ⟨Y,reg,lsc,b,s,one⟩ := p.blueprint f hx hx' hk hu ku
  let c := (l.energy (Y.pull f).signal).toReal
  refine ⟨fun a => a*c,?_,fun B len => ?_⟩
  · have u : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using u.mul_const c
  let M := moved B Y
  let g (z : TimeGroup J) := ((ofAdd B.band.lo,1) : TimeGroup J)⁻¹ * z
  have mem z : (g z).1.toAdd ∈ Ioo 0 x ↔ z.1.toAdd ∈ B.band.interior := by
    simp [g,← len,FBand.interior,FBand.len,neg_add_eq_sub]
  have snd z : (g z).2 = z.2 := by simp [g]
  have eq z : M z = B.age * Y (g z) := rfl
  have upper : M.toFun ≤ B.interiorBar U := by
    intro z
    unfold Box.interiorBar
    rw [eq]
    rcases (Y.nonneg_apply (g z)).eq_or_lt with h|h
    · rw [← h,mul_zero]
      exact indicator_nonneg (fun _ _ => B.pos.le) _
    · have hz := s _ h
      rw [snd,mem] at hz
      rw [indicator_of_mem]; swap; · exact hz
      exact mul_le_of_le_one_right B.pos.le (b _)
  obtain ⟨r,w⟩ := p.work f B Y reg
  have rr : (l.post f).Regular M := (p.label.regular_post p.tape f hf M).mpr r
  refine ⟨M,rr,?_,?_,upper,?_⟩
  · intro z a ha
    have e := lsc.comp (show Continuous g from continuous_const.mul continuous_id')
    filter_upwards [e z (a / B.age) ((div_lt_iff₀' B.pos).mpr ha)] with z hz
    exact (div_lt_iff₀' B.pos).mp hz
  · intro z
    unfold Box.interiorBar
    rw [indicator]
    split
    · rename_i hz
      rw [eq,one _ ((mem z).mpr hz.1) ((snd z).symm ▸ hz.2),mul_one]
    · exact M.nonneg _
  · have fit : M.pull f ≤ B.profile := by
      intro z
      refine (upper (TimeGroup.map f z)).trans ?_
      rw [Box.interiorBar, indicator]
      split
      · rename_i hz
        rw [Box.profile, Box.bar, bar_mem _ _ (show z ∈ rect B.band.lo B.band.hi univ from ⟨Ioo_subset_Ioc_self hz.1,trivial⟩)]
        exact le_max_left ..
      · exact B.profile.nonneg z
    have h := p.energy_fit full r fit
    rw [w] at h
    rw [p.label.qdeg_post p.tape f hf]
    refine le_trans (le_add_of_nonneg_right (mul_nonneg (mass_nonneg (M.pull f)) (moment_nonneg (M.pull f)))) ?_
    exact le_of_eq (h.symm.trans (by dsimp only [c]; ring))

/-- Phase descends on each surjective Lie quotient of a full phase label.
No assumption of prior compatibility with another level. -/
theorem quotient_full (hf : Function.Surjective f) (full : t.Full) :
    (l.post f).Phase (m.map f) where
  tape := p.tape
  label := p.label.post f hf
  separation := p.separates f hf full
  subset := p.subset
  motion := ⟨p.motion.places,p.motion.sparse,
    fun h => f.continuous.comp (p.motion.continuous h),
    fun _ => f.continuous.measurable.comp (p.motion.measurable _)⟩
  horizon := by
    have eq : (m.map f).measure = fun q => (m.measure q).map f := by
      funext q
      by_cases h : q ∈ m.retained
      · rw [(m.map f).measure_of_mem h, m.measure_of_mem h,
          (m.map f).law_eq_map q
            (f.continuous.measurable.comp (p.motion.measurable q)).aemeasurable,
          m.law_eq_map q (p.motion.measurable q).aemeasurable, Measure.map_map (show Measurable f from f.continuous.measurable) (p.motion.measurable _)]
        rfl
      · rw [(m.map f).measure_of_notMem h,m.measure_of_notMem h, Measure.map_zero]
    unfold PrimeMotion.Horizon
    rw [eq]
    exact HorizonLaw.map p.horizon f hf
  localAt := by
    intro q h
    have loc := p.localAt h
    constructor
    · intro B w a b s le ms
      exact loc.disjoint B w le ((show Measurable f from f.continuous.measurable) ms)
    · intro j B C w a b s e c ms
      have k := loc.cross w e c ((show Measurable f from f.continuous.measurable) ms)
      have eq :
          (· * m.h q e ^ j) ⁻¹' (f ⁻¹' s) =
          f ⁻¹' ((· * f (m.h q e) ^ j) ⁻¹' s) := by ext; simp
      rw [eq] at k
      exact k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase
