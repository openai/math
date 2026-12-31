module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.Virtual
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.SkyBohr

/-!
# Virtual cost and mixed inequality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

namespace SpecSky

open Multiplicative
open scoped Analysis.Langlands.Frobenius Matrix Real Topology ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
variable {s : SpecSky E S h}
variable {x y z : Virtual G}

def total : Virtual G →+ Grid G := spec.comp (realize 0)

@[simp] lemma total_slot (d) (f : Profile G) : total (slot d f) = spec f := by
  simp [total]

lemma mild_total (x : Virtual G) : Mild (total x) := mild_spec _

variable [T2Space G]

lemma Shiny.fast (hx : Shiny x) (s : SpecSky E S h) : s.Fast (total x) :=
  (hx.realized _).fast _

lemma Shiny.melts (hx : Shiny x) (s : SpecSky E S h) :
    s.Melts bohrSpacing (fun r ↦ spec (realize r x)) (total x) := by
  refine via_slots x ?_ ?_ ?_
  · simp only [map_zero]
    exact s.fast_zero.melts
  · intro a b i j
    simp only [map_add]
    exact i.add j
  · intro d _
    simp only [realize_slot, total_slot]
    exact s.spacing_melts (hx d) d

variable [SecondCountableTopology G]

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
lemma realize_disjoint (hd : Disjoint x.support y.support) :
    ∀ᶠ r in (bohrSpacing : Filter ℝ), ∀ z, realize r x z * realize r y z = 0 := by
  refine via_slots x (by simp) ?_ ?_
  · intro a b i j
    filter_upwards [i,j] with r ha hb z
    simp [add_mul, ha, hb]
  · intro d h1
    refine via_slots y (by simp) ?_ ?_
    · intro a b i j
      filter_upwards [i,j] with r ha hb z
      simp [-realize_slot, mul_add, ha, hb]
    · intro e h2
      simp only [realize_slot]
      exact spacing_disjoint _ _ (Finset.disjoint_iff_ne.mp hd d h1 e h2)

lemma tendsto_virtual_cross (s : SpecSky E S h) (hy : Shiny y) (hd : Disjoint x.support y.support) :
    Tendsto (fun r ↦ rawCross S s.averaged (realize r x) (realize r y)) bohrSpacing
      (𝓝 (s.cross (total x) (total y))) := by
  refine via_slots x ?_ ?_ ?_
  · simp [rawCross, Profile.coe_zero]
  · intro a b i j
    rw [map_add, cross_add_left (mild_total _) (mild_total _) (hy.fast s)]
    refine (i.add j).congr fun _ ↦ ?_
    rw [map_add, Profile.coe_add]
    unfold rawCross
    rw [rawForward_add_left, rawForward_add_right, add_add_add_comm]
    all_goals exact Profile.isSignal _
  intro d h1
  refine And.right (a := s.Fast (total y)) ?_
  refine via_slots y ?_ ?_ ?_
  · simp [s.fast_zero, rawCross, Profile.coe_zero]
  · intro a b i j
    rw [map_add, cross_add_right (mild_total _) i.1 j.1]
    refine ⟨i.1.add j.1, (i.2.add j.2).congr fun _ ↦ ?_⟩
    rw [map_add, Profile.coe_add]
    unfold rawCross
    rw [rawForward_add_left, rawForward_add_right, add_add_add_comm]
    all_goals exact Profile.isSignal _
  · intro e h2
    simp only [realize_slot, total_slot]
    exact ⟨(hy e).fast s, s.spacing_cross _ (hy e) (Finset.disjoint_iff_ne.mp hd d h1 e h2)⟩

section
omit [T2Space G] [SecondCountableTopology G]

/-- Virtual energy: the limit of energies of realizations. -/
def e (_s : SpecSky E S h) (x : Virtual G) : ℝ≥0∞ :=
  (bohrSpacing.map (fun r ↦ E (realize r x))).lim

lemma tendsto_e (s : SpecSky E S h) (x) :
    Tendsto (fun r ↦ E (realize r x)) bohrSpacing (𝓝 (s.e x)) :=
  (bohrSpacing.map (fun r ↦ E (realize r x))).le_nhds_lim

@[simp] lemma e_slot (s : SpecSky E S h) (d) (f : Profile G) :
    s.e (slot d f) = E f := by
  refine tendsto_nhds_unique (s.tendsto_e _) (tendsto_const_nhds.congr fun r ↦ ?_)
  rw [realize_slot, coe_roll]
  exact (s.input.mul_left f.isSignal f.nonneg _).symm

@[simp] lemma e_zero (s : SpecSky E S h) : s.e 0 = 0 := by
  simpa [Profile.coe_zero, s.input.zero] using s.e_slot 0 0

def Paid (s : SpecSky E S h) (x : Virtual G) (a : ℝ) : Prop :=
  (s.e x : EReal) ≤ a

variable {a b : ℝ}

lemma Paid.nonneg (h : s.Paid x a) : 0 ≤ a := by
  exact_mod_cast (EReal.coe_ennreal_nonneg _).trans h

lemma Paid.mono (h : s.Paid x a) (le : a ≤ b) : s.Paid x b :=
  le_trans h (by exact_mod_cast le)

lemma paid_slot (d) (f : Profile G) : s.Paid (slot d f) a ↔ (E f : EReal) ≤ a := by
  simp [Paid]

lemma Paid.finite (h : s.Paid x a) : s.e x ≠ ⊤ := by
  have ht := lt_of_le_of_lt h (EReal.coe_lt_top _)
  exact fun he ↦ by simp [he] at ht

end

variable {a b : ℝ}

omit [T2Space G] in
lemma Paid.product (hx : s.Paid x a) (hy : s.Paid y b) : s.Paid (fuse x y) (a*b) := by
  have hmul := ENNReal.Tendsto.mul (s.tendsto_e x) (.inr hy.finite)
    (s.tendsto_e y) (.inr hx.finite)
  have h : s.e (fuse x y) ≤ s.e x * s.e y := by
    refine le_of_tendsto_of_tendsto (s.tendsto_e _) hmul ?_
    filter_upwards [(s.tendsto_e x).eventually_ne hx.finite,
      (s.tendsto_e y).eventually_ne hy.finite] with r hx hy
    rw [realize_fuse]
    exact s.input.conv (realize r x).isSignal (realize r x).nonneg hx
      (realize r y).isSignal (realize r y).nonneg hy
  refine le_trans (show (s.e (fuse x y):EReal) ≤ ↑(s.e x * s.e y) by exact_mod_cast h) ?_
  rw [EReal.coe_ennreal_mul, EReal.coe_mul]
  exact mul_le_mul hx hy (EReal.coe_ennreal_nonneg _) (by exact_mod_cast hx.nonneg)

lemma mixed_virtual (s : SpecSky E S h) (z) (hy : Shiny y) (hd : Disjoint x.support y.support) :
    (s.e (z+x+y) : EReal) + s.e z ≤
      s.e (z+x) + (s.e (z+y) : EReal) + s.cross (total x) (total y) := by
  rw [← EReal.coe_ennreal_add, ← EReal.coe_ennreal_add]
  have hr := (EReal.tendsto_coe_ennreal.mpr
    ((s.tendsto_e (z+x)).add (s.tendsto_e (z+y)))).prodMk_nhds
    (EReal.tendsto_coe.mpr (s.tendsto_virtual_cross hy hd))
  have ht := Tendsto.comp (EReal.continuousAt_add (.inr (by simp)) (.inr (by simp))) hr
  refine le_of_tendsto_of_tendsto
    (EReal.tendsto_coe_ennreal.mpr ((s.tendsto_e _).add (s.tendsto_e _))) ht ?_
  filter_upwards [realize_disjoint hd] with r h
  simp only [comp_apply, EReal.coe_ennreal_add, map_add, Profile.coe_add]
  exact s.mixed (realize r z).isSignal (realize r x).isSignal (realize r y).isSignal
    (realize r z).nonneg (realize r x).nonneg (realize r y).nonneg (ae_of_all _ h)

lemma Paid.union (hx : s.Paid x a) (hy : s.Paid y b)
    (ky : Shiny y) (hd : Disjoint x.support y.support) :
    s.Paid (x+y) (a+b+s.cross (total x) (total y)) := by
  have h := s.mixed_virtual 0 ky hd
  simp only [zero_add, e_zero, EReal.coe_ennreal_zero, add_zero] at h
  rw [Paid, EReal.coe_add, EReal.coe_add]
  exact h.trans (add_le_add (add_le_add hx hy) le_rfl)

/-- Budget on defect. -/
structure Budget (s : SpecSky E S h) (x : Virtual G) (a : ℝ) : Prop where
  shiny : Shiny x
  paid : s.Paid x (a+s.q (total x))

omit [SecondCountableTopology G] in
lemma Paid.budget (hx : s.Paid x a) (kx : Shiny x) : s.Budget x a :=
  ⟨kx, hx.mono (le_add_of_nonneg_right (kx.fast s).nonneg)⟩

omit [SecondCountableTopology G] in
lemma Budget.zero : s.Budget 0 0 :=
  Paid.budget (by simp [Paid]) Shiny.zero

lemma Budget.union (hx : s.Budget x a) (hy : s.Budget y b)
    (hd : Disjoint x.support y.support) : s.Budget (x+y) (a+b) := by
  refine ⟨hx.shiny.add hy.shiny, (hx.paid.union hy.paid hy.shiny hd).mono ?_⟩
  rw [map_add, q_add (hx.shiny.fast s) (hy.shiny.fast s)]
  exact le_of_eq (by ring)

/-- Lower-bound stage. -/
def Lower (s : SpecSky E S h) : Prop := ∀ f : Profile G, s.Q (spec f) ≤ E f

omit [SecondCountableTopology G] in
lemma Lower.virtual (h : s.Lower) (hx : Shiny x) : (s.q (total x) : EReal) ≤ s.e x := by
  refine le_of_tendsto_of_tendsto' (EReal.tendsto_coe.mpr (hx.melts s).q)
    (EReal.tendsto_coe_ennreal.mpr (s.tendsto_e _)) fun r ↦ ?_
  rw [← ((hx.realized r).fast s).coe_Q]
  exact_mod_cast h _

lemma Lower.overlap (hl : s.Lower) (hz : Shiny z) (ky : Shiny y)
    (hx : s.Budget (z+x) a) (hy : s.Budget (z+y) b) (hd : Disjoint x.support y.support) :
    s.Budget z (a+b) := by
  refine ⟨hz, (EReal.addLECancellable_coe (s.q (total (z+x+y)))).add_le_add_iff_left.mp ?_⟩
  have h := ((add_le_add (hl.virtual (hx.shiny.add ky)) le_rfl).trans
    (s.mixed_virtual z ky hd)).trans (add_le_add (add_le_add hx.paid hy.paid) le_rfl)
  refine h.trans (le_of_eq ?_)
  simp only [← EReal.coe_add]
  congr 1
  rw [map_add _ (z+x), q_add (hx.shiny.fast s) (ky.fast s),
    map_add _ z x, map_add _ z y, q_add (hz.fast s) (ky.fast s),
    cross_add_left (mild_total _) (mild_total _) (ky.fast s)]
  ring

end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections
