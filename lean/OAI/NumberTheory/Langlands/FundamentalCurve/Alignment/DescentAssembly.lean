module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Alignment.Capture
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignmentBoost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalRunnerMorphAPI
import OAI.NumberTheory.Langlands.RunnerMorphOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SmallHullPoint
import OAI.SetTheory.Langlands.SmallIndex.SmallBorel

/-! # Descending attainment along extensions, by capturing over small hulls. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Alignment

open SetTheory.Langlands

open Filter ED ArithmeticIntersections Arith Cardinal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G] {L : ℝ} {A B : Arena G L}

private lemma cover_hull [HullAPI]
    {R S : Arith} [S.Full] [S.Trimmed] {Λ} (ec : R.EC Λ)
    {f : Map R S} (hf : f.Strong) :
    ∃ (ι : Type 1) (T : ι → Arith) (_ : ∀ i, (T i).Full)
      (j : ∀ i, Map R (T i)) (g : ∀ i, Map (T i) S)
      (l : Filter ι) (_ : l.NeBot) (_ : CountableInterFilter l),
      (∀ i, (T i).Trimmed) ∧ (∀ i, (T i).SizeLE Λ) ∧
      (∀ i, (j i).Strong) ∧ (∀ i, (g i).Strong) ∧
      (∀ i, (j i).seq (g i) = f) ∧
      (∀ i, Function.Injective (g i).token) ∧
      (∀ u : TimeGroup G → S.Token, ∀ᶠ i in l, ∀ z, u z ∈ Set.range (g i).token) := by
  classical
  have := SmallHull.neBot S ec.large
  let p (h : S.SmallHull Λ) := ∃ j : Map R h.S, j.Strong ∧ j.seq h.m = f
  have ei : ∀ᶠ h in S.hullFilter Λ, p h := SmallHull.eventually_map ec.size f hf
  obtain ⟨w,hw⟩ := ei.exists
  let r (i) := if p i then i else w
  have this (i) : p (r i) := by dsimp [r]; split <;> assumption
  choose j hj seq using this
  refine ⟨_, fun i => (r i).S, fun _ => inferInstance, j, fun i => (r i).m,
    S.hullFilter Λ, inferInstance, ?_, fun _ => inferInstance,
    fun i => (r i).size, hj, fun i => (r i).strong, seq, fun i => (r i).inj, ?_⟩
  · constructor
    intro s hs mem
    rcases s.eq_empty_or_nonempty with rfl|h
    · simp
    obtain ⟨f,rfl⟩ := hs.exists_eq_range h
    change ∀ᶠ h in S.hullFilter Λ, h ∈ ⋂₀ (Set.range f)
    simp only [Set.sInter_range,Set.mem_iInter]
    exact SmallHull.eventually_forall' (by simp) fun n => mem _ ⟨n,rfl⟩
  intro u
  have : PolishSpace G := by
    let := TopologicalSpace.metrizableSpaceMetric G
    infer_instance
  have eu : ∀ᶠ h in S.hullFilter Λ, ∀ z, u z ∈ Set.range h.m.token :=
    SmallHull.eventually_forall ((SmallIndex.polish _).card.trans ec.large.continuum_lt.le)
      (fun z => SmallHull.eventually_token Λ (u z))
  filter_upwards [ei, eu] with i hi hi'
  change p i at hi
  rw [show r i = i from ite_eq_left hi]
  exact hi'

variable [Division] [Division.Laws] [PencilExtension.{0}] [IntervalAPI]
    [SetupPricesAPI] [EvalMPAPI] [HeightAPI]
    [ResolutionAPI false] [BasedTestAPI] [BasedLiftAPI false] [BasedUniqueAPI]
    [PhaseCarriesAPI] [Jet.SetupAPI] [OptimizationAPI]
    [RunnerMorphAPI] [HullAPI]

lemma descend {f : Map A.R B.R} [B.R.Trimmed]
    (h : RunnerMorph f A.l A.m A.s B.l B.m B.s)
    {Λ} (ec : A.R.EC Λ)
    {b : TimeMode G} {d : ℝ} (ha : B.H.Attains b d) : A.H.Attains b d := by
  obtain ⟨ι, T, full, j, g, l, neBot, count, trim, size, hj, hg, seq, inj, cap⟩ :=
    cover_hull (G := G) ec h.strong
  choose P t w m s r using fun i =>
    RunnerMorphAPI.forward A.phase A.valid (hj i)
  let D (i : ι) : Arena G L :=
    @Arena.mk _ _ _ _ _ _ _ (T i) (full i) _ _ _ _ _ (r i).right (r i).right_valid
  have morph (i) : RunnerMorph (g i) (D i).l (D i).m (D i).s B.l B.m B.s := by
    refine (r i).of_seq ?_ (hg i)
    rwa [seq]
  obtain ⟨i, hi⟩ := (Arena.attain (A := D) (B := B) morph inj cap ha).exists
  obtain ⟨ret⟩ := ec.returns (j i) (hj i) (trim i) (size i)
  obtain ⟨_, hb⟩ := (RunnerMorphAPI.back (r i) ec.large.cof_gt ret).exists
  obtain ⟨k,hk⟩ := hb.embedding
  change ((m i).heightRep (s i) false).Attains b d at hi
  change (A.m.heightRep A.s false).Attains b d
  obtain ⟨ι, _, e, hc, hind, he⟩ := hi
  refine ⟨ι, inferInstance, fun a => k (e a), hc,
    hind.map' (k.toLinearMap.restrictScalars ℝ) (LinearMap.ker_eq_bot.mpr k.injective),
    fun a => ?_⟩
  obtain ⟨L,hL⟩ := he a
  exact ⟨L, fun z => by rw [← hk, k.inner_map_map, hL]⟩

theorem attainDescent : AttainDescentAPI where
  attains := by
    intro G _ _ _ _ _ L I U R _ P t S _ Q t' l m s l' m' s' p f ec h b d ha
    obtain ⟨Λ, ec⟩ := ec
    let A : Arena G L := @Arena.mk _ _ _ _ _ _ _ R ec.full P t l m s h.left.toUnitPhase h.left_valid
    let B : Arena G L :=
      @Arena.mk _ _ _ _ _ _ _ S h.right.arith Q t' l' m' s' h.right.toUnitPhase h.right_valid
    have : B.R.Trimmed := h.right.trimmed
    exact descend (A := A) (B := B) h.runnerMorph ec ha

end OAI.NumberTheory.Langlands.FundamentalCurve.Alignment
