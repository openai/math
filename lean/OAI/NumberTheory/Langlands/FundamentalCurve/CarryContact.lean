module

import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MapIdeal
public import OAI.NumberTheory.Langlands.TestCompare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseAPI
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalCoordinates
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Persistence of Lie-level contact ideals

Use the same strict marker in the mapped tape. We only have to transport
a lower bound: written as `etched`, it goes across by naturality of ideal
action and of saturation on rational cuts. Then the upper bound in the
target gives the needed inclusion; mass gives equality in the limit.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Preserve

open ArithmeticIntersections Arith TapeMap _root_.MeasureTheory

variable {B B' : Base} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G]
  {m : PrimeMotion B.P G} (hm : m.IsLevel)
  {f : Map B.R B'.R} (hf : f.Matches B.P B'.P Set.univ)

include hm hf in
private theorem intensity [EvalMPAPI] :
    (m.extend f B'.P).intensity = m.intensity := by
  have e : (m.extend f B'.P).law = m.law := by
    funext p
    have mp := f.eval_mp (hf.eq (Set.mem_univ p))
    rw [(m.extend f B'.P).law_eq_map p ((hm.measurable_h p).comp mp.measurable).aemeasurable,
      m.law_eq_map p (hm.measurable_h p).aemeasurable]
    unfold PrimePlaces.law
    rw [← mp.map_eq, Measure.map_map (hm.measurable_h p) mp.measurable]
    rfl
  unfold PrimeMotion.intensity PrimeMotion.wave
  rw [e]
  rfl

variable [PhaseAPI] [Ambient B.R] [Ambient B'.R]
include hf in
private theorem marker
    {L} {t : Tape B.P L} {l : t.Label G} (h : l.Phase m) (g : l.Gear)
    {w A C} (o : l.BraidOK w 0 A C) {I} (k : l.etched w A C I) :
    (l.map f B'.P).BraidOK w 0 A C ∧ (l.map f B'.P).etched w A C (f.ideal I) := by
  have s := LabelAPI.map (hf.mono (Set.subset_univ _)) h.tape h.label
  have r {X} (hx : l.RegularLsc X) : (l.map f B'.P).RegularLsc X :=
    ⟨s.regular hx.regular,hx.lsc⟩
  refine ⟨⟨r o.prior,r o.left,r o.right,o.apart,o.broad⟩,?_⟩
  have p := f.c.sub_mono k
  have hw := (Profile.mass_nonneg A).trans o.left_lt.le
  rw [f.exactC.sub_sup, f.sub_sat_of_rational _ (g.rational o.left.regular hw),
    f.sub_sat_of_rational _ (g.rational o.right.regular hw), f.sub_act] at p
  unfold Tape.Label.etched
  rw [s.kernel, s.kernel]
  exact p
variable [B.Valid] [B'.Valid] [GearTheory] [ContactTheory] [EvalMPAPI]
include hm hf

theorem keeps : B.KeepsContact B' f m := by
  let n := m.extend f B'.P
  have ni : n.intensity = m.intensity := intensity hm hf
  suffices eq : ∀ b, InCone m.intensity b →
      f.ideal (m.contactIdeal b) = n.contactIdeal b by
    refine ⟨ni, eq _, fun hv e b hb => ?_⟩
    change _ = n.contactDepth _ _
    rw [PrimeMotion.contactDepth, PrimeMotion.contactDepth, f.loss_ideal hv, eq _ hb]
  obtain ⟨t,l,ht,h⟩ := hm.hasWitness
  have match₁ := hf.mono (Set.subset_univ t.uses)
  have ht' := TapeAPI.full_map match₁ ht
  have h' := PhaseAPI.phase_map match₁ h
  have hn : n.IsLevel :=
    ⟨hm.retained_mem,
      fun p hp => (hm.continuous_h p hp).comp (f.continuous_eval ..),
      fun p => (hm.measurable_h p).comp (f.continuous_eval ..).measurable,
      h'.horizon, ⟨_,_,ht',h'⟩⟩
  have sm : l.Speaks m := ⟨ht,_,h,Filter.Eventually.of_forall fun _ => rfl⟩
  have sn : (l.map f B'.P).Speaks n := ⟨ht',_,h',Filter.Eventually.of_forall fun _ => rfl⟩
  have g := GearTheory.gear sm
  have lm := contactLaw hm
  have ln := contactLaw hn
  have x := f.law_ideal lm.ideal.toIdealLaw
  have y : IdealLaw m.intensity n.contactIdeal := by rw [← ni]; exact ln.ideal.toIdealLaw
  intro b hb
  symm
  apply Ideal.eq_of_mass_le _ ((y.mass hb).trans (x.mass hb).symm).le
  obtain ⟨a,d,ca,cd,cov,ta,td⟩ := lm.finite.paired hb
  apply le_of_tendsto_of_tendsto'
    (y.tendsto (Filter.Eventually.of_forall fun i => lm.cone (cd i)) hb td)
    (x.tendsto (Filter.Eventually.of_forall fun i => lm.cone (ca i)) hb ta)
  intro i
  obtain ⟨_,_,_,ok,pos,-,-,-,k,p⟩ := (lm.braid sm).marker (ca i) (cd i) (cov i)
  obtain ⟨ok',k'⟩ := marker hf h g ok ((lm.ideal.tracks _ sm).lower g ok (ca i) k)
  exact (ln.ideal.tracks _ sn).upper_of_etch (GearTheory.gear sn)
    (ln.braid sn).braid_mark ok' pos (cd i) p k'

end OAI.NumberTheory.Langlands.FundamentalCurve.Preserve

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
theorem proveContactPersistenceAPI [TapeMap.PhaseAPI] [GearTheory] [ContactTheory] [EvalMPAPI]
    (input : ∀ B : Base, [B.Valid] → Ambient B.R ∧ B.P.Valid) : ContactPersistenceAPI := by
  constructor
  intro B B' _ _ f _ _ _ _ _ _ m hp hs hm
  obtain ⟨a,b⟩ := input B
  obtain ⟨a',b'⟩ := input B'
  exact Preserve.keeps hm ⟨hs,b,b',fun _ => hp.place _ _⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
