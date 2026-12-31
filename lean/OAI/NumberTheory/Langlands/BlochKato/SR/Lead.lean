module

public import OAI.NumberTheory.Langlands.BlochKato.SR.BeamFee
import OAI.NumberTheory.Langlands.BlochKato.PhaseScript
import OAI.NumberTheory.Langlands.PhaseUnfold
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Selecting one ordinary beam at each corner
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open HS Lab EN _root_.MeasureTheory _root_.Filter
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes} {A : Lab finiteKit} {E : Engine B}

open TimeGroup

/-- Choice of leading beam, horizontal or a variable leg. -/
inductive Lead (B : Surface G) (p : Nat.Primes)
| hor
| rel (i : PhasePair G p → ℤ) (hi : Measurable i)

namespace Lead

open Analysis.Langlands

variable (j : Lead B p) (s : Script B.D A) (t : DuetTorch B p)

abbrev leg (B : Surface G) (p : Nat.Primes) (i : PhasePair G p → ℤ) (z) :=
  phaseLeg (B.phi p) (i z) z

def beam (z : PhasePair G p) : Beam :=
  match j with
  | .hor => .h
  | .rel i _ => .leg (i z)

abbrev tone (z) := s.beam z (j.beam z)
abbrev share (z) := B.contact z (j.beam z) t.r
abbrev target (z) := j.share t z • j.tone s z

def plain (E : Engine B) (x : State E.X A) (z : PhasePair G p) : ℝ :=
  match j with
  | .hor => E.Jaxis false s x p z.1
  | .rel i _ => E.Jrel s x (leg B p i z)

def glint (E : Engine B) (x : State E.X A) (z) :=
  (E.ray p t.r).J x (j.target s t z) z - j.share t z * j.plain s E x z

lemma share_pos (z) : 0 < j.share t z := by
  cases j
  · exact zero_lt_one
  · exact lt_min zero_lt_one (mul_pos t.hr (Age.u_pos _))

lemma share_le (z) : j.share t z ≤ 1 := by
  cases j
  · exact le_rfl
  · exact min_le_left ..

lemma tone_good (v : s.Valid) (z) : (j.tone s z).Good := by
  cases j
  · exact v.axis_good ..
  · exact v.rel_good ..

lemma bounded : ∃ C, ∀ z x y, |j.tone s z x y| ≤ C := by
  cases j with
  | hor =>
    obtain ⟨C,-,h⟩ := (B.depth p (B.side false s.peak)).bounded
    exact ⟨C, fun z x y => (s.abs_see_le_peak (B.readAxis false p z.1) x y).trans
      (le_of_abs_le (h _))⟩
  | rel i _ =>
    obtain ⟨C,h⟩ := (B.age s.peak).bounded
    exact ⟨C, fun z x y => (s.abs_see_le_peak (B.readRel (leg B p i z)) x y).trans
      (le_of_abs_le (h _))⟩

variable [SecondCountableTopology G]

private lemma quasi_countable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : ℤ → α → β} (q : ∀ n, Measure.QuasiMeasurePreserving (f n) μ ν)
    {i : α → ℤ} (hi : Measurable i) : Measure.QuasiMeasurePreserving (fun z => f (i z) z) μ ν := by
  have g : Measurable (fun z => f (i z) z) :=
    (measurable_from_prod_countable_left
      (f := fun x => f x.2 x.1) (fun n => (q n).measurable)).comp
      (measurable_id.prodMk hi)
  refine ⟨g,.mk fun S m n => ?_⟩
  rw [Measure.map_apply g m]
  have h : ∀ w, μ (f w ⁻¹' S) = 0 :=
    fun w => (Measure.map_apply (q w).measurable m).symm.trans ((q w).absolutelyContinuous n)
  exact measure_mono_null (fun z hz => Set.mem_iUnion.mpr ⟨i z,hz⟩) (measure_iUnion_null h)

lemma quasi_leg (B : Surface G) {i} (hi : Measurable i) :
    Measure.QuasiMeasurePreserving (leg B p i) (legMeasure G p) (kappa G) :=
  quasi_countable (quasiMeasurePreserving_phaseLeg p _) hi

lemma tone_meas : Measurable (j.tone s) := by
  cases j with
  | hor => exact (s.measurable_axis false p).comp measurable_fst
  | rel i hi => exact s.measurable_rel.comp (quasi_leg B hi).measurable

lemma share_meas : Measurable (j.share t) := by
  cases j with
  | hor => exact measurable_const
  | rel i hi => exact measurable_const.min (measurable_const.mul
      (Age.continuous_u.measurable.comp (quasi_leg B hi).measurable))

lemma target_meas : Measurable (j.target s t) :=
  (j.share_meas t).smul (j.tone_meas s)

variable {s}

lemma plain_meas (h : E.CoreLaw) (x) (s : Script B.D A) :
    AEMeasurable (j.plain s E x) (legMeasure G p) := by
  cases j with
  | hor =>
    exact ((h.axis false p).meas x _ (s.measurable_axis false p).aemeasurable).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  | rel i hi =>
    exact (h.rel.meas x _ s.measurable_rel.aemeasurable).comp_quasiMeasurePreserving (quasi_leg B hi)

lemma plain_lip (h : E.CoreLaw) (v : s.Valid) (x y) :
    ∀ᵐ z ∂legMeasure G p,
      |j.plain s E x z - j.plain s E y z| ≤ dist x y * dist ((j.tone s z).state E.X) 0 := by
  cases j with
  | hor =>
    have q : Measure.QuasiMeasurePreserving Prod.fst (legMeasure G p) (phaseMeasure G p) :=
      Measure.quasiMeasurePreserving_fst
    filter_upwards [q.ae ((h.axis false p).lip x y)] with z hz
    exact hz _ (v.axis_good ..)
  | rel i hi =>
    filter_upwards [(quasi_leg B hi).ae (h.rel.lip x y)] with z hz
    exact hz _ (v.rel_good ..)

omit [SecondCountableTopology G] in
lemma glint_zero (s : Script B.D A) (h : E.CoreLaw) (z) :
    j.glint s t E 0 z = 0 := by
  have u : j.plain s E 0 z = 0 := by
    cases j
    · exact (h.axis _ _).zero_left ..
    · exact h.rel.zero_left ..
  rw [glint,(h.ray t.good t.hr).zero_left,u,mul_zero,sub_zero]

variable (h : E.CoreLaw) (v : s.Valid) {L : ℝ}
    (g : ∀ z, dist ((j.tone s z).state E.X) 0 ≤ L)
include h v g

lemma glint_lip (x y) :
    ∀ᵐ z ∂legMeasure G p, |j.glint s t E x z - j.glint s t E y z| ≤ 2*L * dist x y := by
  have : IsCone E.X := h.cone
  filter_upwards [j.plain_lip h v x y,(h.ray t.good t.hr).lip x y] with z h₁ h₂
  have hv := j.tone_good s v z
  have hn := j.share_pos t z
  have hb := mul_le_of_le_one_left
    (show 0 ≤ dist ((j.tone s z).state E.X) 0 from dist_nonneg) (j.share_le t z)
  rw [glint,glint,sub_sub_sub_comm,← mul_sub,
    show 2*L * dist x y = dist x y * L + dist x y * L by ring]
  refine (abs_sub ..).trans (add_le_add ((h₂ _ (hv.smul hn.le)).trans
    (mul_le_mul_of_nonneg_left ?_ dist_nonneg)) ?_)
  · rw [Tone.state_smul _ hv hn.le,dist_dilate_zero _ hn.le]
    exact hb.trans (g _)
  · rw [abs_mul,abs_of_pos hn]
    refine (mul_le_of_le_one_left (abs_nonneg _) (j.share_le t z)).trans ?_
    exact h₁.trans (mul_le_mul_of_nonneg_left (g _) dist_nonneg)

lemma glint_int (x) : Integrable (j.glint s t E x) (legMeasure G p) := by
  have m := ((h.ray t.good t.hr).meas x _ (j.target_meas s t).aemeasurable).sub
    ((j.share_meas t).aemeasurable.mul (j.plain_meas h x s))
  refine (integrable_const (2*L*dist x 0)).mono' m.aestronglyMeasurable ?_
  filter_upwards [j.glint_lip t h v g x 0] with z hz
  rwa [glint_zero _ _ _ h,sub_zero] at hz

end Lead
end OAI.NumberTheory.Langlands.BlochKato.SR
