module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.LogicLadder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Press.Title
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Docket.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Company
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DeckStatUnder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.StationPlot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Show
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SpherePureStress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Giant

/-!
# Climbing the vacuum ladder

See PRS I.K.

Instead of realizing a continuum (or a countable family) of successful
vacua simultaneously up the frequencies, we'll track equivalence
classes of successful outcomes. It's the class that will stabilize,
and even be predicted with high probability. We need only pairwise
couplings to prove coherence of classes.

* Abstract lemmas: extracting the majority class (`seated_hp`);
  local coherence gives stabilization (`hall_eq`).
* Relative path components with period refinement (`OnSite`, `OnArm`);
  assembling a ladder, given acceptable vertices.
* Statistical realization with all the choices. From `ladderAPI_of_late`
  on. Localize to one edge at a time; apply the Press laws; join
  acceptable realizations (eventual winning component); arrange
  filling requirements; assemble.

Proves the `LadderAPI` contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Logic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open Ultra Stat Filter MeasureTheory Set

/-! ## Conditioning an internal event

No measurability assumptions on success. Work with outer probability of failure. -/

theorem tail_section {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (S : Set (X × X)) {t : ℝ} (ht : 0 ≤ t) :
    t * μ.real {x | ¬ μ.real (Prod.mk x ⁻¹' S) ≤ t} ≤ (μ.prod μ).real S := by
  have hT := measurableSet_toMeasurable (μ.prod μ) S
  have markov := mul_meas_ge_le_lintegral₀ (μ := μ)
    (measurable_measure_prodMk_left (ν := μ) hT).aemeasurable (ENNReal.ofReal t)
  rw [← Measure.prod_apply hT, measure_toMeasurable] at markov
  have h := ENNReal.toReal_mono (measure_ne_top _ _) markov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] at h
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) ht) h
  intro x hx
  have less := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr (not_le.mp hx).le
  exact less.trans (measure_mono (preimage_mono (subset_toMeasurable _ _)))

section

variable {I : Type} [Fintype I] {p q : ℕ}

/-- Pair of independent draws. -/
def joinPair (z : (I → ℝ) × (I → ℝ)) : Bool × I → ℝ :=
  Sum.elim z.1 z.2 ∘ Equiv.boolProdEquivSum _

theorem pairLaw :
    MeasurePreserving joinPair ((gaussLaw I).prod (gaussLaw I)) (gaussLaw (Bool × I)) :=
  ((measurePreserving_piCongrLeft (fun _ => gaussOne) (Equiv.boolProdEquivSum I)).symm _).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ => gaussOne))

theorem enlarge {S T : Set (I → ℝ)} (h : GaussGood 1 q S) (hle : S ⊆ T) :
    GaussGood 1 q T :=
  (measureReal_mono (compl_subset_compl.mpr hle)).trans h

theorem cond {E : (I → ℝ) → (I → ℝ) → Prop}
    (h : GaussGood 1 (p + q) {ω : Bool × I → ℝ |
      E (fun i => ω (false, i)) (fun i => ω (true, i))}) :
    GaussGood 1 q {x | GaussGood 1 p {y | E x y}} := by
  unfold GaussGood at *
  rw [Nat.cast_add, add_mul, neg_add, Real.exp_add] at h
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos (-((p : ℝ) * max 1 1)))
  exact le_trans (tail_section (gaussLaw I) {z | E z.1 z.2}ᶜ (Real.exp_pos _).le)
    (le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (pairLaw.measure_preimage_le
      {ω | E (fun i => ω (false, i)) (fun i => ω (true, i))}ᶜ)) h)

end

section

variable {I : Hy Type} [∀ [UIdx], Fintype I]

theorem paid {E : Family ((I → ℝ) → Prop)}
    (h : ∀ᶠ (ω : Family (I → ℝ)) in gauss I 1, Ev (E ω)) (p : ℕ) :
    Ev (GaussGood 1 p {ω | E ω}) := by
  obtain ⟨S, hs, h⟩ := h p
  have he : Ev (∀ ω, ω ∈ S → E ω) := ev_forall'.mpr fun ω => ev_imp.mpr (h ω)
  filter_upwards [hs, he] with _ hs he
  exact enlarge hs (fun _ => he _)

theorem cond_hp (p : ℕ) (E : Family ((I → ℝ) → (I → ℝ) → Prop))
    (h : ∀ᶠ (ω : Family (Bool × I → ℝ)) in gauss (Bool × I) 1,
      Ev (E (fun i => ω (false, i)) (fun i => ω (true, i)))) :
    ∀ᶠ (x : Family (I → ℝ)) in gauss I 1, Ev (GaussGood 1 p {y | E x y}) := by
  intro q
  refine ⟨{x | GaussGood 1 p {y | E x y}}, ?_, fun _ => id⟩
  exact (paid h (p+q)).mono cond

end

/-! ## Majority class -/

section

variable {I : Type} [Fintype I] {X : Type}

/-- A partial equivalence (not required reflexive). -/
structure PER (R : X → X → Prop) : Prop where
  symm : ∀ ⦃x y⦄, R x y → R y x
  trans : ∀ ⦃x y z⦄, R x y → R y z → R x z

/-- The "majority class". For a large majority of noises there are
candidates, and every candidate is in this class. -/
def Wins (R : X → X → Prop) (C : (I → ℝ) → X → Prop) (x : X) : Prop :=
  GaussGood 1 2 {ω | (∃ y, C ω y) ∧ ∀ y, C ω y → R x y}

/-- Successful draw from the majority class. -/
def Seated (R : X → X → Prop) (C : (I → ℝ) → X → Prop) (ω : I → ℝ) : Prop :=
  (∃ x, C ω x) ∧ ∀ x, C ω x → Wins R C x

variable {R S : X → X → Prop} {C : (I → ℝ) → X → Prop} {x y : X} {ω : I → ℝ}

theorem Wins.of_right (hx : Wins R C x) (h : ∀ ⦃z⦄, R x z → S y z) : Wins S C y :=
  enlarge hx fun _ ⟨he, ha⟩ => ⟨he, fun _ hz => h (ha _ hz)⟩

theorem Wins.mono (hx : Wins R C x) (h : ∀ ⦃x z⦄, R x z → S x z) : Wins S C x :=
  hx.of_right (fun _ hz => h hz)

theorem Wins.rel (hr : PER R) (hx : Wins R C x) (hy : Wins R C y) : R x y := by
  obtain ⟨ω, ⟨⟨z, hz⟩, h₁⟩, _, h₂⟩ := (GaussGood.inter hx hy).nonempty
  exact hr.trans (h₁ z hz) (hr.symm (h₂ z hz))

theorem Wins.iff (hr : PER R) (hx : Wins R C x) : Wins R C y ↔ R y x :=
  ⟨fun hy => hy.rel hr hx, fun h => hx.of_right fun _ => hr.trans h⟩

theorem Seated.eq {I' : Type} [Fintype I'] {C' : (I' → ℝ) → X → Prop} {ω' : I' → ℝ}
    (hr : PER R) (h : Seated R C ω) (h' : Seated R C' ω')
    (bridge : ∀ x, C ω x → ∀ y, C' ω' y → R x y) :
    Wins R C = Wins R C' := by
  obtain ⟨x, hx⟩ := h.1
  obtain ⟨y, hy⟩ := h'.1
  have hx' : Wins R C' x := ((h'.2 y hy).iff hr).mpr (bridge x hx y hy)
  funext z
  exact propext ((h.2 x hx).iff hr |>.trans (hx'.iff hr).symm)

theorem Seated.exists (h : Seated R C ω) : ∃ x, Wins R C x :=
  h.1.imp h.2

end

/-- If candidates are available with high probability, and any two
candidates are related with high probability in an independent pair of
draws, then with high probability all candidates won. -/
theorem seated_hp {I : Hy Type} [∀ [UIdx], Fintype I] {X : Type}
    (R : Hy (X → X → Prop)) (C : Family ((I → ℝ) → X → Prop))
    (single : ∀ᶠ (ω : Family (I → ℝ)) in gauss I 1, Ev (∃ x, C ω x))
    (pair : ∀ᶠ (ω : Family (Bool × I → ℝ)) in gauss (Bool × I) 1,
      Ev (∀ x, C (fun i => ω (false, i)) x → ∀ y, C (fun i => ω (true, i)) y → R x y)) :
    ∀ᶠ (ω : Family (I → ℝ)) in gauss I 1, Ev (Seated R C ω) := by
  have h := cond_hp 3 (fun ω ω' => ∀ x, C ω x → ∀ y, C ω' y → R x y) pair
  filter_upwards [single, h] with ω he ha
  filter_upwards [he, ha, paid (E := fun ω => ∃ x, C ω x) single 3] with _ he ha hex
  refine ⟨he, fun x hx => enlarge (hex.inter ha) ?_⟩
  exact fun _ ⟨hb, hp⟩ => ⟨hb, hp x hx⟩

/-! ## Stabilizing votes along a change of parameters

The high-frequency and high-accuracy thresholds on different edges of
the ladder need not be globally bounded. So we'll change parameters as
we go. Compare the frequency homotopy PRS I.K. We encode all this
logistics in an eventual-majority class.
-/

open scoped Topology

/-- Frequency and period in the required band. -/
def Band (n : ℝ) (p : ℕ) := Real.log n ^ 2 ≤ p ∧ p ≤ Real.log n ^ 4

def pitch (s : ℕ) : ℕ := 2^(s+1)
def freq (s : ℕ) : ℝ := Real.exp (Real.sqrt (pitch s))

theorem pitch_next (s : ℕ) : pitch (s+1) = 2 * pitch s := pow_succ' 2 _

theorem pitch_two (s : ℕ) : 2 ≤ pitch s :=
  le_self_pow₀ (by decide) (Nat.succ_ne_zero _)

theorem pitch_lt (s : ℕ) : s < pitch s :=
  lt_of_le_of_lt (Nat.le_succ s) (Nat.lt_two_pow_self)

theorem one_le_freq (s : ℕ) : 1 ≤ freq s :=
  Real.one_le_exp (Real.sqrt_nonneg _)

theorem freq_sq (s : ℕ) : Real.log (freq s) ^ 2 = pitch s := by
  rw [freq, Real.log_exp, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem freq_next (s : ℕ) : freq s ≤ freq (s+1) :=
  Real.exp_le_exp.mpr (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by
    rw [pitch_next]; exact Nat.le_mul_of_pos_left _ (by decide))))

theorem freq_four (s : ℕ) : pitch (s+1) ≤ Real.log (freq s) ^ 4 := by
  rw [pitch_next, Nat.cast_mul, Nat.cast_ofNat, show 4=2+2 from rfl, pow_add, freq_sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast pitch_two s) (Nat.cast_nonneg _)

theorem band (s : ℕ) : Band (freq s) (pitch s) :=
  ⟨(freq_sq s).le, le_trans (Nat.cast_le.mpr (by rw [pitch_next]; omega)) (freq_four s)⟩

theorem band_next {s : ℕ} {n : ℝ} (h : n ∈ Icc (freq s) (freq (s+1))) :
    Band n (pitch (s+1)) := by
  have hn := (one_le_freq s).trans h.1
  have hlog {x y : ℝ} (hx : 1 ≤ x) (hle : x ≤ y) (p : ℕ) :
      Real.log x ^ p ≤ Real.log y ^ p :=
    pow_le_pow_left₀ (Real.log_nonneg hx) (Real.log_le_log (one_pos.trans_le hx) hle) _
  exact ⟨(hlog hn h.2 2).trans_eq (freq_sq _),
    (freq_four s).trans (hlog (one_le_freq s) h.1 _)⟩

theorem huge_freq {s : Hy ℕ} (hs : Huge 2 ↑s) : Huge 2 (freq s) := by
  apply Huge.exp
  intro x hx
  filter_upwards [hs _ (hx.map (· ^ 2))] with _ h
  exact Real.lt_sqrt_of_sq_lt (h.trans (Nat.cast_lt.mpr (pitch_lt s)))

theorem tiny_step [Freq] {x : Hy ℝ} (h : Ev (|x| ≤ Real.exp (-Freq.N))) : Tiny x := by
  refine tiny_iff.mpr fun m => ?_
  obtain ⟨b, hb⟩ := eventually_atTop.1 <|
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [Freq.huge.const_lt b, Freq.huge.pos, h] with _ hi hn h
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (pow_nonneg hn.le _)) (hb _ hi.le)

section

variable {A : Type}

theorem sweep_base {a b ε : ℝ} (f : ℝ → A) (hab : a ≤ b) (he : 0 < ε)
    (h : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → x ≤ y → |y-x| ≤ ε → f x = f y) :
    f a = f b := by
  refine isPreconnected_Icc.induction₂ (fun x y => f x = f y) ?_
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  intro x hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x he), self_mem_nhdsWithin]
    with y hd hy
  have hd : |y-x| ≤ ε := by rw [← Real.dist_eq]; exact (Metric.mem_ball.mp hd).le
  rcases le_total x y with hle | hle
  · exact h x y hx hy hle hd
  · exact (h y x hy hx hle (by rw [abs_sub_comm]; exact hd)).symm

theorem sweep {a b : Hy ℝ} (f : Hy (ℝ → A)) (hab : Ev (a ≤ b)) (n : Hy ℝ)
    (h : ∀ x y : Hy ℝ, Ev (x ∈ Icc a b) → Ev (y ∈ Icc a b) → Ev (x ≤ y) →
      Ev (|y-x| ≤ Real.exp (-n)) → Ev (f x = f y)) :
    Ev (f a = f b) := by
  have he : Ev (∀ x y, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      |y-x| ≤ Real.exp (-n) → f x = f y) := by
    simpa only [ev_forall, ev_imp] using h
  filter_upwards [hab, he] with _ hab he
  exact sweep_base f hab (Real.exp_pos _) he

end

/-- Allowed aperture of the chart. -/
structure Wide (w b : Hy ℝ) : Prop where
  large : Ev (10^6 ≤ b)
  above : Ev (w ≤ b)
  bound : b ≲[sharp] 1

theorem Wide.between {w a b x : Hy ℝ} (ha : Wide w a) (hb : Wide w b)
    (h : Ev (x ∈ Icc a b)) : Wide w x := by
  have large : Ev (10^6 ≤ x) :=
    (ha.large.and h).mono fun hh => hh.1.trans hh.2.1
  refine ⟨large, (ha.above.and h).mono fun hh => hh.1.trans hh.2.1,
    sharp.bound_one.mpr (sharp.down ?_ (sharp.bound_one.mp hb.bound))⟩
  filter_upwards [large, h] with _ hl hx
  rw [abs_of_nonneg (le_trans (by norm_num) hl)]
  exact hx.2.trans (le_abs_self _)

theorem wide {w b : Hy ℝ} (hs : Std 2 b) (hl : Ev (10^6 ≤ b)) (hw : Ev (w ≤ b)) :
    Wide w b :=
  ⟨hl, hw, sharp.bound_one.mpr (Budget.ok_level hs)⟩

section

variable {X : Type}

/-- Predicate indexed by frequency, period and width. -/
abbrev Ballot (X : Type) := ℝ → ℕ → ℝ → X → Prop

/-- Inner eventuality: along canonical frequencies/pitches. -/
def Roof (v : Ballot X) (b : ℝ) (x : X) : Prop :=
  ∀ᶠ s in atTop, v (freq s) (pitch s) b x

/-- Outer eventuality: over apertures. -/
def Hall (v : Ballot X) (x : X) : Prop :=
  ∀ᶠ b in atTop, Roof v b x

local notation "N" => Freq.N

/-- Local consistency of votes under changes in frequency,
period-doubling and changes of width. -/
structure Coherent (w : Hy ℝ) (v : Hy (Ballot X)) : Prop where
  cross [Freq] [Later] {n : Hy ℝ} {p : Hy ℕ} {a b : Hy ℝ} :
    Ev (Band N p) → Ev (Band n p) → Wide w a → Wide w b →
    Ev (N ≤ n) → Tiny (n-N) → Tiny (b-a) →
    Ev (v N p a = v n p b)
  double [Freq] [Later] {p : Hy ℕ} {b : Hy ℝ} :
    Ev (Band N p) → Ev (Band N (2*p)) → Wide w b → Ev (v N p b = v N (2*p) b)

namespace Coherent

variable {v : Hy (Ballot X)} {w a b : Hy ℝ} {s : Hy ℕ} (hc : Coherent w v)
include hc

/-- Advance one canonical frequency: first double period, then sweep. -/
theorem roll (hs : Huge 2 ↑s) (hb : Wide w b) :
    Ev (v (freq s) (pitch s) b = v (freq (s+1)) (pitch (s+1)) b) := by
  have hn := huge_freq hs
  have h₁ : Ev (v (freq s) (pitch s) b = v (freq s) (pitch (s+1)) b) := by
    let : Freq := ⟨freq s, hn.of_level (by decide)⟩
    have : Later := ⟨hn⟩
    simp only [pitch_next]
    refine hc.double (.of_forall (band _)) (.of_forall ?_) hb
    intro
    rw [← pitch_next]
    exact band_next (left_mem_Icc.mpr (freq_next s))
  have h₂ : Ev (v (freq s) (pitch (s+1)) b = v (freq (s+1)) (pitch (s+1)) b) := by
    refine sweep (fun x => v x (pitch (s+1)) b) (.of_forall (freq_next _)) (freq (s+1))
      (fun x y hx hy hle hd => ?_)
    have hx' := hn.mono (hx.mono fun h => h.1)
    let : Freq := ⟨x, hx'.of_level (by decide)⟩
    have : Later := ⟨hx'⟩
    refine hc.cross (hx.mono band_next) (hy.mono band_next) hb hb hle (tiny_step ?_)
      (Tiny.of_zero (.of_forall (sub_self _)))
    filter_upwards [hd, hx] with _ hd hx
    exact hd.trans (Real.exp_le_exp.mpr (neg_le_neg hx.2))
  filter_upwards [h₁, h₂] with _ h₁ h₂ using h₁.trans h₂

omit hc in
theorem limit_eq {A : Type} [Preorder A] [IsDirectedOrder A] {a : A}
    {f : A → X → Prop} (h : ∀ u, a ≤ u → f a = f u) :
    (fun x => ∀ᶠ u in atTop, f u x) = f a := by
  have : Nonempty A := ⟨a⟩
  funext x
  apply propext
  constructor
  · intro he
    obtain ⟨u, hu, hx⟩ := ((eventually_ge_atTop a).and he).exists
    rwa [h u hu]
  · intro hx
    filter_upwards [eventually_ge_atTop a] with u hu
    rwa [← h u hu]

theorem roof_eq (hs : Huge 2 ↑s) (hb : Wide w b) :
    Ev (Roof v b = v (freq s) (pitch s) b) := by
  have hr : Ev (∀ u, s ≤ u →
      v (freq u) (pitch u) b = v (freq (u+1)) (pitch (u+1)) b) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu =>
      hc.roll (hs.mono (hu.mono Nat.cast_le.mpr)) hb
  filter_upwards [hr] with _ hr
  refine limit_eq (a := s) (f := fun u => v (freq u) (pitch u) b) ?_
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => rfl
  | succ u hu ih => exact ih.trans (hr u hu)

theorem widen_base [Freq] [Later] {p : Hy ℕ} (hp : Ev (Band N p))
    (ha : Wide w a) (hb : Wide w b) (hle : Ev (a ≤ b)) :
    Ev (v N p a = v N p b) :=
  sweep (v N p) hle N fun _ _ hx hy _ hd =>
    hc.cross hp hp (ha.between hb hx) (ha.between hb hy) (.of_forall le_rfl)
      (Tiny.of_zero (.of_forall (sub_self _))) (tiny_step hd)

theorem widen (hs : Huge 2 ↑s)
    (ha : Wide w a) (hb : Wide w b) (hle : Ev (a ≤ b)) :
    Ev (Roof v a = Roof v b) := by
  let : Freq := ⟨freq s, (huge_freq hs).of_level (by decide)⟩
  have : Later := ⟨huge_freq hs⟩
  filter_upwards [hc.roof_eq hs ha, hc.roof_eq hs hb,
    hc.widen_base (.of_forall (band s)) ha hb hle] with _ hx hy he
  exact hx.trans (he.trans hy.symm)

/-- At any old aperture above threshold, and any sufficiently
remote canonical frequency, the vote already agrees with the
eventual class. Both the ballot itself and the aperture here are
"old" — standard of level two — so to check eventuality over
apertures, we need only compare at old ones. -/
theorem hall_eq (hv : Std 2 v) (hs : Huge 2 ↑s) (hold : Std 2 b) (hb : Wide w b) :
    Ev (Hall v = v (freq s) (pitch s) b) := by
  have std : Std 2 (fun x => b ≤ x → Roof v b = Roof v x) := by ustd [hv, hold]
  have he : Ev (∀ x, b ≤ x → Roof v b = Roof v x) := by
    refine std.ev_forall.mpr fun x hx => ev_imp.mpr fun hle =>
      hc.widen hs hb (wide hx ?_ ?_) hle
    · filter_upwards [hb.large, hle] with _ h hle using h.trans hle
    · filter_upwards [hb.above, hle] with _ h hle using h.trans hle
  filter_upwards [he, hc.roof_eq hs hb] with _ he hr
  exact (limit_eq he).trans hr

end Coherent

end

/-! ## Moving through a change in macro parameters -/

open scoped unitInterval

section

variable {X : Type}

/-- Cross-links. -/
def Relates (R : X → X → Prop) (A B : X → Prop) :=
  ∀ x, A x → ∀ y, B y → R x y

theorem PER.relates {R : X → X → Prop} (hr : PER R) {S : I → X → Prop}
    (h : ∀ i, ∃ x, S i x) :
    PER (fun i j => Relates R (S i) (S j)) where
  symm _ _ h x hx y hy := hr.symm (h y hy x hx)
  trans _ j _ a b x hx y hy :=
    let ⟨z, hz⟩ := h j
    hr.trans (a x hx z hz) (b z hz y hy)

/-- Small arcs suffice to bridge a continuous path. -/
theorem PER.span {R : I → I → Prop} (hr : PER R) (U : I → I → Prop)
    (hn : ∀ i, ∀ᶠ j in 𝓝 i, U i j)
    (h : ∀ f : I → I, Continuous f → (∀ t, U (f 0) (f t)) → R (f 0) (f 1)) :
    R 0 1 := by
  refine isPreconnected_univ.induction₂ R ?_ (fun _ _ _ _ _ _ h => hr.trans h)
    (fun _ _ _ _ h => hr.symm h) trivial trivial
  have : LocallyPathConnectedSpace I :=
    Convex.locallyPathConnectedSpace ℝ (convex_Icc _ _)
  intro i _
  rw [nhdsWithin_univ]
  filter_upwards [pathComponentIn_mem_nhds (hn i)] with j hj
  obtain ⟨f, hf⟩ := hj
  have hi := h f f.continuous (fun t => by rw [f.source]; exact hf t)
  rwa [f.source, f.target] at hi

end

end

/-! ## Pitch refinement along the ladder -/

section

open Cyl Render Filter
open scoped Topology unitInterval Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Travel at all sufficiently high factorial periods.
In use `S` will pass to multiples. -/
def Travel (k : ℕ) (S : ℕ → Tensor → Prop) (x y : Tensor) : Prop :=
  ∀ᶠ i : ℕ in atTop, (cdGauge k).Links (S i.factorial) x y

section

variable {k m : ℕ} {x y z : Tensor} {S T : ℕ → Tensor → Prop}

theorem Travel.symm (h : Travel k S x y) : Travel k S y x :=
  h.mono fun _ h => h.symm

theorem Travel.trans (h : Travel k S x y) (h' : Travel k S y z) : Travel k S x z :=
  (h.and h').mono fun _ hh => hh.1.trans (cdGauge_valid k) hh.2

theorem travel_per : PER (Travel k S) :=
  ⟨fun _ _ => Travel.symm, fun _ _ _ => Travel.trans⟩

theorem Travel.enlarge (h : Travel k S x y) (hsub : ∀ ⦃q z⦄, S q z → T q z) :
    Travel k T x y :=
  h.mono fun _ h => h.mono fun _ hz => hsub hz

theorem travel_of_links {p : ℕ} {s : Tensor → Prop} (hp : 0 < p)
    (h : (cdGauge k).Links s x y) (hsub : ∀ q, p ∣ q → ∀ ⦃z⦄, s z → S q z) :
    Travel k S x y :=
  (eventually_ge_atTop p).mono fun _ hi => h.mono (hsub _ (Nat.dvd_factorial hp hi))

abbrev OnSite (k m : ℕ) (M : ℝ) (g : Tensor) :=
  Travel k (fun p => Goal k m p M g)

abbrev OnArm (k m : ℕ) (M : ℝ) (g : I → Tensor) :=
  Travel k (fun p h => ∃ s, Goal k m p M (g s) h)

variable {M M' : ℝ} {g : Tensor} {u : I → Tensor}

theorem onSite {p : ℕ} (hp : 0 < p) (h : (cdGauge k).Links (Goal k m p M g) x y) :
    OnSite k m M g x y :=
  travel_of_links hp h (fun _ hd _ hz => hz.of_dvd hd)

theorem OnSite.weaken (h : OnSite k m M g x y) (hM : 0 < M') (hle : M' ≤ M) :
    OnSite k m M' g x y :=
  h.enlarge (fun _ _ hz => hz.mono hM hle)

theorem OnSite.onArm {t : I} (h : OnSite k m M (u t) x y) : OnArm k m M u x y :=
  h.enlarge (fun _ _ hz => ⟨t, hz⟩)

end

/-- Can finish the desired ladder, starting at this anchor. -/
def Live (k m : ℕ) (gas : Ladder Seed) (M : ℕ → ℝ) (budget : ℕ → ℕ) (x : Tensor) :=
  ∃ p raw, RawTrack k m gas M budget p raw ∧ raw.anchor = x

def Landing (k amount : ℕ) (x : Tensor) :=
  Damping.Damped coreLevel x → Cone.Center.Dock amount k x

/-- Accepted choices can be joined over this leg (edge) of the gas ladder. -/
def Leg (k m : ℕ) (accept : ℝ → Seed → Tensor → Prop) (M : ℝ) (g : I → Seed) : Prop :=
  (∃ y, accept M (g 1) y) ∧
  ∀ x y, accept M (g 0) x → accept M (g 1) y → OnArm k m M (fun s => (g s).1) x y

theorem assemble {k m : ℕ} {accept : ℝ → Seed → Tensor → Prop}
    {gas : Ladder Seed} {M : ℕ → ℝ} {budget : ℕ → ℕ} {x : Tensor}
    (glue : gas.Glue)
    (weaken : ∀ {a a' g y}, accept a g y → 0 < a' → a' ≤ a → accept a' g y)
    (self : ∀ {a g y}, accept a g y → OnSite k m a g.1 y y)
    (leg : ∀ n b a, 2 ≤ a → Leg k m accept a (gas.arm n b))
    (stub : ∀ n a amount, 2 ≤ a → ∃ y, accept a (gas.stub n 1) y ∧ Landing k amount y)
    (hM : ∀ n, 2 ≤ M n) (anchor : accept (M 0) gas.anchor x) :
    Live k m gas M budget x := by
  -- Choose vertices: after the anchor, each main spine vertex
  -- needs to be acceptable for both adjacent accuracies.
  have hpos n := zero_lt_two.trans_le (hM n)
  have hm n : ∃ y, accept (M n) (gas.spine n 1) y ∧
      accept (M (n+1)) (gas.spine (n+1) 0) y := by
    obtain ⟨y, hy⟩ := (leg n false _ ((hM n).trans (le_max_left _ (M (n+1))))).1
    rw [← glue.step]
    exact ⟨y, weaken hy (hpos _) (le_max_left ..), weaken hy (hpos _) (le_max_right ..)⟩
  choose v hv hv' using hm
  choose w hw hd using fun n => stub n _ (budget n) (hM n)
  let start : ℕ → Tensor := (Nat.casesOn · x v)
  let L (n : ℕ) (b : Bool) := if b then v n else start n
  let R (n : ℕ) (b : Bool) := if b then w n else v n
  have hL n b : accept (M n) (gas.arm n b 0) (L n b) := by
    cases b
    · cases n with
      | zero => exact anchor
      | succ n => exact hv' n
    · change accept (M n) (gas.stub n 0) (v n)
      rw [← glue.seam]
      exact hv n
  have hR n b : accept (M n) (gas.arm n b 1) (R n b) := by
    cases b
    · exact hv n
    · exact hw n
  -- Pick increasing periods for all the links required.
  let G (n p : ℕ) (b : Bool) (s : I) := Goal k m p (M n) (gas.arm n b s).1
  have periods (n : ℕ) : ∀ᶠ i : ℕ in atTop, 2 ≤ i.factorial ∧
      ∀ b, G n i.factorial b 0 (L n b) ∧ G n i.factorial b 1 (R n b) ∧
        (cdGauge k).Links (fun y => ∃ s, G n i.factorial b s y) (L n b) (R n b) := by
    refine Eventually.and ((eventually_ge_atTop 2).mono fun _ hi =>
      Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial (by decide) hi)) ?_
    refine eventually_all.mpr fun b => ?_
    filter_upwards [self (hL n b), self (hR n b),
      (leg n b _ (hM n)).2 _ _ (hL n b) (hR n b)] with _ hl hr h
    exact ⟨hl.left, hr.left, h⟩
  obtain ⟨φ, hφ, h⟩ := extraction_forall_of_eventually periods
  -- Assemble the arms.
  choose f l r goal _ cont using fun n b => ((h n).2 b).2.2
  let raw : Ladder Tensor := ⟨(fun n => f n false), (fun n => f n true)⟩
  have arm (n b) : raw.arm n b = f n b := by cases b <;> rfl
  refine ⟨fun n => (φ n).factorial, raw, {
      step := fun n => (r n false).trans (l (n+1) false).symm
      seam := fun n => (r n false).trans (l n true).symm
      large := fun n => (h n).1
      step_dvd := fun n => Nat.factorial_dvd_factorial (hφ.monotone n.le_succ)
      cont := fun n b t => by rw [arm]; exact cont n b t
      goal := fun n b t => by rw [arm]; exact goal n b t
      left := fun n b => by rw [arm, l]; exact ((h n).2 b).1
      right := fun n b => by rw [arm, r]; exact ((h n).2 b).2.1
      dock := fun n => ?_
    }, l 0 false⟩
  have e : raw.stub n 1 = w n := r n true
  rw [e]
  exact hd n

open Ultra DeckStat

/-! ## Returning -/

/-- To transfer an internal universal, it's enough to test on old
values if all data are old. -/
theorem test {X : Type} (n : ℕ) {p : Hy (X → Prop)}
    (hp : Std n p) (h : ∀ x : Hy X, Std n x → Ev (p x)) : Ev (∀ x, p x) :=
  hp.ev_forall.mpr h

abbrev Prepared (n : ℕ) (gas : Ladder Seed) (P : Plan) :=
  P.TwinReady n Set.univ (met gas.anchor.1) (lightOf gas.anchor)

def Victory (k m : ℕ) (gas : Ladder Seed) (P : Plan) (M : ℕ → ℝ) (budget : ℕ → ℕ) :=
  ∃ pitch raw, RawTrack k m gas M budget pitch raw ∧
    ∃ d : TwinDraw, d.Valid k P (met raw.anchor) (M 0)

/-- Sufficient to realize the itinerary after moving each group of
choices onto its assigned level: gas track on level one; anchor
filling plan and accuracies on level two. -/
theorem ladderAPI_of_late (ok : ∀ k m, ∃ least : Hy ℕ, Std 1 least ∧
      ∀ (n : Hy ℕ) (gas : Hy (Ladder Seed)) (P : Hy Plan)
        (M : Hy (ℕ → ℝ)) (budget : Hy (ℕ → ℕ)),
        Std 1 n → Std 1 gas → Ev (least ≤ n) → Ev (GasTrack n gas) →
        Std 2 P → Huge 1 P.B → Ev (Prepared n gas P) →
        Std 2 M → Ev (∀ i, 2 ≤ M i) → Ev (Victory k m gas P M budget)) :
    LadderAPI := by
  refine ⟨fun k m => eventually_atTop.2 ?_⟩
  obtain ⟨least, hl, good⟩ := ok k m
  have h : Ev (∀ n, least ≤ n → ∀ gas, GasTrack n gas →
      ∃ B, ∀ P, Prepared n gas P → B ≤ P.B →
        ∀ M budget, (∀ i, 2 ≤ M i) → Victory k m gas P M budget) := by
    refine test 1 (by ustd [hl]) (fun n hn => ev_imp.mpr fun hle =>
      test 1 (by ustd [hn]) fun gas hg => ev_imp.mpr fun hgas =>
        ev_exists.mpr ⟨↑(giant 2), ?_⟩)
    have hn' := hn.mono (by decide : 1 ≤ 2)
    have hg' := hg.mono (by decide : 1 ≤ 2)
    have hf := std_giant (by decide : 0 < 2)
    refine test 2 (by ustd [hn', hg', hf]) fun P hP => ev_imp.mpr fun hp =>
      ev_imp.mpr fun hb => test 2 (by ustd [hg', hP]) fun M hM =>
        ev_forall.mpr fun budget => ev_imp.mpr fun hm => ?_
    have huge : Huge 1 ↑(giant 2) := fun _ hx => hx.lt_giant_real (by decide)
    exact good n gas P M budget hn hg hle hgas hP (huge.mono hb) hp hM hm
  obtain ⟨i, hi⟩ := h.exists_point
  exact ⟨@least i, hi⟩

end

section

open Ultra Stat Stat.D Render Cyl Press Studio Filter
open scoped Topology unitInterval Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "Tune" => Stat.D.Tune
local notation "N" => Freq.N

/-! ## Working locally on a gas ladder

Fix the calendar order; pay for its regularity in advance. Each edge of
the ladder will have its own calendar and width requirement. -/

abbrev depth : Hy ℕ := giant 1

theorem depth_std : Std 1 depth := std_giant (by decide)
theorem depth_huge : Huge 0 ↑depth := fun _ hx => hx.lt_giant_real (by decide)
theorem below_depth (k : ℕ) : Ev (k ≤ depth) :=
  ((Std.const (k := 0) k).lt_giant (by decide : 0 < 1)).mono le_of_lt

/-- Cost on the macro order for calendar depth l (before accounting for caps). -/
def price (l : ℕ) := gasBudget (4000+l)

abbrev cal (K : Hy (Set Core)) : Hy Calendar := ⟨2, 1, depth, K⟩

structure SeedArc (n : ℕ) (g : I → Seed) : Prop where
  seed : ∀ i, MacroSeed n (g i)
  cont : ∀ i, (seedC (gasMode 2) n).Tendsto g (𝓝 i) (g i)

theorem SeedArc.const {n : ℕ} {y : Seed} (h : MacroSeed n y) : SeedArc n (fun _ => y) := by
  refine ⟨fun _ => h, fun _ _ he => .of_forall fun _ => ?_⟩
  rw [sub_self]
  exact seedC_solid.valid.zero_of_nonneg he.le

abbrev Stations (g : I → Seed) := stationed '' Set.range g

def Across (l : ℕ) (g : I → Seed) : Prop :=
  ∀ i, (dataC (gasMode 2) (3000+l)).Tendsto (stationed ∘ g) (𝓝 i) (stationed (g i))

section

variable [StationAPI] [Render.BridgeAPI]

theorem SeedArc.setup {n l : ℕ} {g : I → Seed} (h : SeedArc n g)
    (hl : 100 + densityLevel ≤ l) (hp : price l ≤ n) :
    Setup (gasMode 2) 1 l (Stations g) ∧ Across l g := by
  have hm : 4000+l ≤ n := (le_gasBudget _).trans hp
  have hc : (seedC (gasMode 2) (4000+l)).Compact (Set.range g) := by
    rw [← Set.image_univ]
    refine (seedC_drop hm).compact (Gauge.compact_image isCompact_univ
      (fun i _ => (h.seed i).mem) (fun i _ => ?_))
    rw [nhdsWithin_univ]
    exact h.cont i
  have h₀ : 1000 + (3000+l) ≤ 4000+l := by omega
  have hr : ∀ y ∈ Set.range g, Plot (gasMode 2) 1 y := by
    rintro _ ⟨i, rfl⟩
    exact (h.seed i).reg.plot
  have hg : ∀ y ∈ Set.range g, Damping.Gentle (gasBudget (4000+l)) y.1 := by
    rintro _ ⟨i, rfl⟩
    exact (h.seed i).gentle.of_le hp
  constructor
  · refine setup_stationed_plot isCut_two one_pos hl h₀ hc hr ?_ (fun y hy _ => hg y hy)
    rintro _ ⟨i, rfl⟩
    exact ((h.seed i).gentle.of_le (by omega)).damped
  · obtain ⟨_, C, hC, lip⟩ := StationAPI.high_plot h₀ hc hr (fun y hy _ => hg y hy)
    intro i ε he
    filter_upwards [(seedC_drop hm).tendsto (h.cont i) _ (div_pos he hC)] with j hj
    simpa only [Function.comp_apply, mul_div_cancel₀ _ hC.ne'] using lip ⟨j, rfl⟩ ⟨i, rfl⟩ hj

theorem calendar {n : Hy ℕ} {g : Hy (I → Seed)} (hp : Ev (price depth ≤ n))
    (sg : Std 1 g) (hg : Ev (SeedArc n g)) :
    Calendar.Classic (cal (Stations g)) ∧ Ev (Across depth g) := by
  have h : Ev (Setup (gasMode 2) 1 depth (Stations g) ∧ Across depth g) := by
    filter_upwards [hg, below_depth _, hp] with _ hg hl hp using hg.setup hl hp
  obtain ⟨hs, hc⟩ := ev_and.mp h
  refine ⟨Calendar.classic (depth_std.map₂ sg fun l g => Calendar.mk 2 1 l (Stations g))
    depth_huge hs ?_, hc⟩
  refine .of_forall ?_
  rintro _ _ ⟨_, -, rfl⟩
  rfl

theorem calendar_one {n : Hy ℕ} {y : Hy Seed} (hp : Ev (price depth ≤ n))
    (sy : Std 1 y) (hy : Ev (MacroSeed n y)) :
    Calendar.Classic (cal {stationed y}) := by
  simpa only [Stations, Set.range_const, Set.image_singleton] using
    (calendar hp (sy.map fun y _ => y) (hy.mono SeedArc.const)).1

end

def chart (n : ℝ) (l : ℕ) (b : ℝ) : Chart := ⟨b, Real.log n * Real.sqrt l, l⟩

/-- Family and aperture threshold. -/
structure Layout (K : Hy (Set Core)) (w : Hy ℝ) : Prop where
  classic : Calendar.Classic (cal K)
  std : Std 1 w
  large : Ev (10^6 ≤ w)
  room : Ev (∀ d ∈ K, ∀ x, x ≠ 0 → Chart.Roomy w (d.g x))

section

variable {K : Hy (Set Core)} {w b : Hy ℝ} {p : Hy ℕ}

theorem layout [RoomAPI] (h : Calendar.Classic (cal K)) : ∃ w, Layout K w :=
  let ⟨w, hw, hl, hr⟩ := RoomAPI.room h
  ⟨w, h, hw, hl, hr⟩

theorem raise {α : Type} {x : Hy α} (hx : Std 1 x) : Std 2 x := hx.mono (by decide)

theorem paid_sharp {x : Hy ℝ} (hx : Std 2 x) : x ≲[sharp] 1 :=
  sharp.bound_one.mpr (Budget.ok_level hx)

theorem Layout.wide (h : Layout K w) : Wide w w :=
  Logic.wide (raise h.std) h.large (.of_forall le_rfl)

theorem Layout.protect [RoomAPI] [Freq] [Later] (h : Layout K w)
    (hp : Ev (Band N p)) (hb : Wide w b) : Guard K (chart N depth b) p := by
  have hc : Chart.Valid (chart N depth b) :=
    ⟨hb.large, hb.bound, depth_huge, paid_sharp (raise (depth_std.map Nat.cast)), .of_forall rfl⟩
  refine ⟨⟨hp, fun d hd => ?_, fun _ hd => h.classic.bg hd⟩, hc, fun d hd =>
    RoomAPI.clear h.classic hd hc (.of_forall le_rfl) ?_⟩
  · filter_upwards [h.classic.setup, hd] with _ hs hd
    exact (hs.loops hd).of_dvd (one_dvd _)
  · filter_upwards [h.room, hd, hb.above] with _ hw hd hab x hx
    exact (hw _ hd x hx).mono hab

theorem period_pos [Freq] {c : Hy Chart} (hg : Guard K c p) : Ev (0 < p) :=
  hg.reg.huge.pos.mono Nat.cast_pos.mp

end

section

variable [Tape]

structure Tuned (k : ℕ) (t : Tune) : Prop where
  good : t.Good
  ag : t.ag = Tape.ag
  delta : t.δ = Tape.δ
  level : k + 110 ≤ t.k

theorem tuned (k j : ℕ) : ∃ t, Tuned k t ∧ j ≤ t.k :=
  ⟨⟨Tape.ag, Tape.δ, max (100+auxLevel) (max (k+110) j)⟩,
    ⟨⟨Tape.goodAg, Tape.goodDelta, le_max_left ..⟩, rfl, rfl,
     (le_max_left ..).trans (le_max_right ..)⟩,
    (le_max_right ..).trans (le_max_right ..)⟩

structure Request (k : ℕ) (t : Tune) (M : Hy ℝ) : Prop extends Tuned k t where
  std : Std 2 M
  high : Ev (2 ≤ M)

variable {k m : ℕ} {t : Tune}

theorem Request.frame [Freq] [Later] {M : Hy ℝ} {K : Hy (Set Core)} {w : Hy ℝ}
    (hr : Request k t M) (h : Layout K w) {p : Hy ℕ} : Frame (cal K) t k M p :=
  ⟨h.classic, .of_forall rfl, hr.good, hr.ag, hr.delta, hr.level,
    hr.high, (paid_sharp hr.std).mono sharp_le, .of_forall (one_dvd _)⟩

/-! ## The winning component -/

abbrev candidate (t : Tune) (l : ℕ) (d : Core) (n : ℝ) (p : ℕ) (b : ℝ) :=
  Reads n t l (chart n l b) d p

def vote (k m : ℕ) (t : Tune) (l : ℕ) (M : ℝ) (d : Core) : Ballot Tensor :=
  fun n p b => Wins (OnSite k m M d.g) (candidate t l d n p b)

/-- Eventual winning component. Depends on tune and calendar depth
but not the family in the calendar; this lets us localize. -/
def Accept (k m : ℕ) (t : Tune) (l : ℕ) (M : ℝ) (y : Seed) : Tensor → Prop :=
  Hall (vote k m t l M (stationed y))

section

variable {l : ℕ} {M M' : ℝ} {y : Seed} {x : Tensor}

theorem Accept.weaken (h : Accept k m t l M y x) (hp : 0 < M') (hle : M' ≤ M) :
    Accept k m t l M' y x :=
  h.mono fun _ hw => hw.mono fun _ hx =>
    Wins.mono hx (fun _ _ h => h.weaken hp hle)

theorem Accept.self (h : Accept k m t l M y x) : OnSite k m M y.1 x x :=
  let ⟨_, hw⟩ := h.exists
  let ⟨_, hx⟩ := hw.exists
  Wins.rel travel_per hx hx

end

variable [Title] {M w b : Hy ℝ} {K : Hy (Set Core)}

section

variable {d : Hy Core} (H : Layout K w) (R : Request k t M) (hd : Ev (d ∈ K))
include H R hd

theorem success (m : ℕ) [Freq] [Later] {p : Hy ℕ} (G : Guard K (chart N depth b) p) :
    ∀ᶠ (ω : Family Dice) in odds,
      Ev (Seated (OnSite k m M d.g) (candidate t depth d N p b) ω) := by
  refine seated_hp («I» := NoiseSlot) _ _ ?_ ?_
  · filter_upwards [Title.station (R.frame H) G hd m 0 R.good.kpos] with ω hs
    exact hs.mono fun h => h.1
  · filter_upwards [Title.pair (R.frame H) G hd m] with ω he
    filter_upwards [period_pos G, he] with _ hp he x hx y hy
    exact onSite hp (he x hx y hy)

/-- Extract successful coupled draws to identify winning components. -/
theorem coherent [RoomAPI] (m : ℕ) : Coherent w (vote k m t depth M d) where
  double hp hq hb := by
    have G := H.protect hp hb
    have G' := H.protect hq hb
    obtain ⟨ω, ha, hb, he⟩ :=
      ((success H R hd m G).and ((success H R hd m G').and
        (Title.double (R.frame H) G G' hd m))).exists
    filter_upwards [ha, hb, period_pos G', he] with _ ha hb hq he
    exact ha.eq travel_per hb (fun x hx y hy => onSite hq (he x hx y hy))
  cross := by
    intro f later n p a b hp hq ha hb hle hn hdif
    have G := H.protect hp ha
    have hg := Later.huge.mono hle
    let g : Freq := ⟨n, hg.of_level (by decide)⟩
    have G' : @Guard g K (chart n depth b) p := by
      let : Freq := g
      have : Later := ⟨hg⟩
      exact H.protect hq hb
    let : Freq := f
    obtain ⟨ρ, hρ, he⟩ :=
      Title.cross g (R.frame H) G G' hd hle hn hdif (.of_forall rfl) m
    have hs := (Cross.tendsto_gauss_inj hρ).eventually (success H R hd m G)
    have hpos := period_pos G
    let : Freq := g
    have : Later := ⟨hg⟩
    obtain ⟨ω, ha, hb, he⟩ := (hs.and ((success H R hd m G').and he)).exists
    filter_upwards [ha, hb, hpos, he] with _ ha hb hp he
    exact ha.eq travel_per hb (fun x hx y hy => onSite hp (he x hx y hy))

end

end

-- From here on we can compute the eventual class at one frequency.

local instance : Freq :=
  ⟨freq (giant 3), (huge_freq (fun _ hx => hx.lt_giant_real (by decide))).of_level (by decide)⟩

local instance : Later := ⟨huge_freq (fun _ hx => hx.lt_giant_real (by decide))⟩

abbrev period : Hy ℕ := pitch (giant 3)

theorem period_band : Ev (Band N period) := .of_forall (band _)

section

variable [Tape] [RoomAPI] [Title] {k m : ℕ} {t : Tune} {M : Hy ℝ}

section

variable {K : Hy (Set Core)} {w b : Hy ℝ}

theorem result (H : Layout K w) (R : Request k t M) (m : ℕ) (sb : Std 2 b) (hb : Wide w b)
    {y : Hy Seed} (sy : Std 2 y) (hd : Ev (stationed y ∈ K)) :
    Ev (Accept k m t depth M y = vote k m t depth M (stationed y) N period b) :=
  (coherent H R hd m).hall_eq (by ustd [raise depth_std, R.std, sy])
    (fun _ hx => hx.lt_giant_real (by decide)) sb hb

theorem nominated (H : Layout K w) (R : Request k t M) (m : ℕ)
    (sb : Std 2 b) (hb : Wide w b) {y : Hy Seed} (sy : Std 2 y) (hd : Ev (stationed y ∈ K)) :
    ∀ᶠ (ω : Family Dice) in odds, Ev (∀ x, candidate t depth (stationed y) N period b ω x →
      Accept k m t depth M y x) := by
  filter_upwards [success H R hd m (H.protect period_band hb)] with ω hs
  filter_upwards [hs, result H R m sb hb sy hd] with _ hs he
  rw [he]
  exact hs.2

end

/-! ## On a leg

Measure steps in the macro gauge. Traverse with fixed frequency,
period, aperture; compare to the eventual class just at the endpoints. -/

variable [StationAPI] [Render.BridgeAPI] {n : Hy ℕ}

theorem leg (R : Request k t M) (m : ℕ)
    (hp : Ev (price depth ≤ n))
    {g : Hy (I → Seed)} (sg : Std 1 g) (hg : Ev (SeedArc n g)) :
    Ev (Leg k m (Accept k m t depth) M g) := by
  obtain ⟨hc, hcont⟩ := calendar hp sg hg
  obtain ⟨w, H⟩ := layout hc
  let C : Hy Calendar := cal (Stations g)
  let d : Hy (I → Core) := stationed ∘ g
  have mem (i : Hy I) : Ev (d i ∈ C.K) := .of_forall ⟨_, ⟨i, rfl⟩, rfl⟩
  have G := H.protect period_band H.wide
  let U : Hy (I → I → Prop) := fun i j => C.macroG (d j - d i) (Real.exp (-N))
  let V : Hy (I → Tensor → Prop) := fun i => vote k m t depth M (d i) N period w
  let road : Hy (I → I → Prop) := fun i j =>
    Relates (OnArm k m M (fun s => (g s).1)) (V i) (V j)
  have hV : Ev (∀ i, ∃ x, V i x) := by
    refine ev_forall.mpr fun i => ?_
    obtain ⟨_, hs⟩ := (success H R (mem i) m G).exists
    exact hs.mono Seated.exists
  -- Short arc. The Press coupling applies since all the stations stay Nearby.
  have step : Ev (∀ f : I → I, Continuous f → (∀ s, U (f 0) (f s)) → road (f 0) (f 1)) := by
    refine ev_forall.mpr fun f => ev_imp.mpr fun cf => ev_imp.mpr fun hf => ?_
    have hm : Ev (∀ s, d (f s) ∈ C.K) := ev_forall.mpr fun s => mem (f s)
    have hc : Ev (∀ s, C.macroG.Tendsto (d ∘ f) (𝓝 s) (d (f s))) := by
      filter_upwards [hcont, cf] with _ hg cf s ε he
      exact (cf.tendsto s).eventually (hg _ ε he)
    have hn (s : Hy I) : Nearby C (d (f s)) (d (f 0)) :=
      ⟨Real.exp (-N), hf.mono fun h => h s,
        (tiny_step (.of_forall (abs_of_pos (Real.exp_pos _)).le)).little⟩
    have he := Title.interval (d := d ∘ f) (R.frame H) G hm hc hn m
    obtain ⟨ω, ha, hb, he⟩ := ((success H R (mem (f 0)) m G).and
      ((success H R (mem (f 1)) m G).and he)).exists
    filter_upwards [ha, hb, period_pos G, he] with _ ha hb hp he x hx y hy
    -- Via the bridge, travel from x to y via winning candidates a and b.
    obtain ⟨a, ca⟩ := ha.1
    obtain ⟨b, cb⟩ := hb.1
    have left := Wins.rel travel_per hx (ha.2 a ca)
    have right := Wins.rel travel_per (hb.2 b cb) hy
    refine Travel.trans (OnSite.onArm (t := f 0) left)
      (Travel.trans ?_ (OnSite.onArm (t := f 1) right))
    refine travel_of_links hp (he a ca b cb) ?_
    rintro q hd z ⟨s, hz⟩
    exact ⟨f s, hz.of_dvd hd⟩
  -- Compare at endpoints only, then span by internal connectedness.
  have endpt (i : I) : Ev (Accept k m t depth M (g i) = V i) :=
    result H R m (raise H.std) H.wide ((raise sg).map fun g => g i) (mem i)
  filter_upwards [step, hcont, hV, endpt 0, endpt 1] with _ step hc hV h₀ h₁
  have per : PER road := travel_per.relates hV
  have h := per.span U (fun i => hc i _ (Real.exp_pos _)) step
  rw [Leg, h₀, h₁]
  exact ⟨hV 1, fun x y hx => h x hx y⟩

/-! ## Stub tips

Pay in advance for both the calendar and the cap at any stub tip.
For that cap we may want to enlarge the aperture beyond the threshold
for the statistical construction alone. This is fine for the vote. -/

/-- Tuning that will allow the filling requirement at stub tips. -/
structure Access (k m : ℕ) (n : Hy ℕ) (t : Tune) : Prop extends Tuned k t where
  land {y : Hy Seed} {M : Hy ℝ} {a : Hy ℕ} :
    Std 1 y → Std 1 M → Std 1 a → Ev (2 ≤ M) →
    Ev (MacroSeed n y) → Ev (Cone.Center.Berth n y) →
    Ev (∃ x, Accept k m t depth M y x ∧ Landing k a x)

/-- Macro order can pay for calendars and allow filling with arbitrarily
high tuning (for the deck argument). -/
structure Supports (k m : ℕ) (n : Hy ℕ) : Prop where
  high : Ev (price depth ≤ n)
  tune : ∀ j, ∃ t, Access k m n t ∧ j ≤ t.k

theorem supports [Docket.API] (k m : ℕ) :
    ∃ least : Hy ℕ, Std 1 least ∧ ∀ n : Hy ℕ, Std 1 n → Ev (least ≤ n) → Supports k m n := by
  obtain ⟨cost, height, dock⟩ := Docket.API.dock k
  refine ⟨_, depth_std.map (fun l => max (price l) (cost l)), fun n sn hn => ?_⟩
  obtain ⟨hp, hc⟩ := ev_and.mp (hn.mono max_le_iff.mp)
  refine ⟨hp, fun j => ?_⟩
  obtain ⟨t, ht, hj⟩ := tuned k (max height j)
  refine ⟨t, ⟨ht, ?_⟩, (max_le_iff.mp hj).2⟩
  intro y M a sy sM sa high hy berth
  obtain ⟨w, H⟩ := layout (calendar_one hp sy hy)
  obtain ⟨b, sb, hbw, hl, fill⟩ := dock H.std sy sn depth_std sa depth_huge hc hy berth
  have R : Request k t M := ⟨ht, raise sM, high⟩
  have hd : Ev (stationed y ∈ ({stationed y} : Set Core)) := .of_forall rfl
  have hb := wide (raise sb) hl hbw
  have G := H.protect period_band hb
  have hcap := fill ht.good ht.ag ht.delta (max_le_iff.mp hj).1
    (.of_forall rfl) (.of_forall le_rfl) G
  have ha := nominated H R m (raise sb) hb (raise sy) hd
  have hs := Title.station (R.frame H) G hd m 0 ht.good.kpos
  -- One draw for acceptance, candidates with station tests, and filling.
  obtain ⟨ω, ha, hs, hcap⟩ := (ha.and (hs.and hcap)).exists
  filter_upwards [ha, hs, hcap, period_pos G] with _ ha hs hcap hpos
  obtain ⟨x, hx⟩ := hs.1
  refine ⟨x, ha x hx, fun hdam => ?_⟩
  have hg := (hs.2.1 x hx).1
  obtain ⟨z, hz, rfl⟩ := hx
  exact hcap z hz (hs.2.2 z hz) ⟨_, hpos, hg.base.echo, hdam⟩

/-! ## Live at the anchor -/

variable {gas : Hy (Ladder Seed)} {target : Hy (ℕ → ℝ)} {budget : Hy (ℕ → ℕ)}

section

variable (H : Supports k m n) (sg : Std 1 gas) (hg : Ev (GasTrack n gas))
  (high : Ev (∀ i, 2 ≤ target i))
include H sg hg high

/-- Test both leg and tip requirements on old inputs; get the full
internal hypotheses for assembly. -/
theorem live (A : Access k m n t) :
    Ev (∀ x, Accept k m t depth (target 0) gas.anchor x → Live k m gas target budget x) := by
  have legs : Ev (∀ i b a, 2 ≤ a → Leg k m (Accept k m t depth) a (gas.arm i b)) := by
    refine test 1 (by ustd [depth_std, sg]) fun i si =>
      test 1 (by ustd [depth_std, sg, si]) fun b sb =>
        test 1 (by ustd [depth_std, sg, si, sb]) fun a sa => ev_imp.mpr fun ha => ?_
    exact leg ⟨A.toTuned, raise sa, ha⟩ m H.high (by ustd [sg, si, sb])
      (hg.mono fun h => ⟨h.seed i b, h.cont i b⟩)
  have tips : Ev (∀ i a j, 2 ≤ a → ∃ y, Accept k m t depth a (gas.stub i 1) y ∧ Landing k j y) := by
    refine test 1 (by ustd [depth_std, sg]) fun i si =>
      test 1 (by ustd [depth_std, sg, si]) fun a sa =>
        test 1 (by ustd [depth_std, sg, si, sa]) fun _ sj => ev_imp.mpr fun ha => ?_
    exact A.land (by ustd [sg, si]) sa sj ha
      (hg.mono fun h => h.seed i true 1) (hg.mono fun h => h.berth i)
  filter_upwards [hg, high, legs, tips] with _ hg hi legs tips x
  exact assemble hg.toGlue Accept.weaken Accept.self legs tips hi

open DeckStat Stat.Rehearsal

/-- Diagonalize to get the anchoring estimates at all orders
together with ladder success, and start the disk construction. -/
theorem render [Gas.BoundsAPI]
    [YSpaceAPI] [Wave.Data] [DeckAPI] [Ri.API] [EAlg.GeometryAPI]
    (st : Std 2 (target 0)) :
    ∃ r : Family (Dice → Tensor),
      (∀ᶠ (ω : Family Dice) in odds,
        Ev (Live k m gas target budget (r ω) ∧ Pure Set.univ (met (r ω)))) ∧
      Ri.Fork (met gas.anchor.1) (lightOf gas.anchor) (fun ω => met (r ω)) := by
  have sy := sg.map Ladder.anchor
  have hc := calendar_one H.high sy (hg.mono GasTrack.anchor)
  obtain ⟨w, L⟩ := layout hc
  have G := L.protect period_band L.wide
  obtain ⟨crew, _, hq, hs⟩ := DeckAPI.live G
  let d : Hy Core := stationed gas.anchor
  have hd : Ev (d ∈ ({d} : Set Core)) := .of_forall rfl
  let Z : Hy (Tensor → Prop) := fun x => Live k m gas target budget x ∧ Pure Set.univ (met x)
  have ok (i : ℕ) : ∀ᶠ (ω : Family Dice) in odds, Ev (∃ x, Z x ∧
      Anchorage N i d depth Tape.δ (Tape.master N (chart N depth w) period) ω x) := by
    -- One tune through the whole ladder for this order i.
    obtain ⟨t, A, hi⟩ := H.tune (2*i+1)
    have R : Request k t (target 0) := ⟨A.toTuned, st, high.mono fun h => h 0⟩
    have ha := nominated L R m (raise L.std) L.wide (raise sy) hd
    -- At the anchor we also want order 2 to use vacuum in physical variables.
    have ht : 2 + 110 ≤ t.k := by
      have h := R.good.k
      rw [auxLevel_eq] at h
      have := bottomLevel_lb
      omega
    have R' : Request 2 t (target 0) := { R with level := ht }
    filter_upwards [ha, Title.station (R'.frame L) G hd m i hi] with ω ha hs
    filter_upwards [ha, hs, live (budget := budget) H sg hg high A] with _ ha hs hl
    obtain ⟨x, hx⟩ := hs.1
    obtain ⟨goal, stamp⟩ := hs.2.1 x hx
    rw [A.delta] at stamp
    exact ⟨x, ⟨hl x (ha x hx), fun _ hz _ => goal.base.vac.einstein goal.base.good
      goal.base.cd (by rw [region_two]; exact hz)⟩, stamp⟩
  -- Optimize anchoring order and continue to both disks.
  obtain ⟨r, hr, ha⟩ := hc.moor hd Tape.goodAg Tape.goodDelta (.of_forall (one_dvd _))
    hq id (fun _ => Z) ok
  have ctx : Ri.Context d :=
    ⟨hc.bg hd, hc.exactData hd, (hc.sound hd).mono (fun h => ⟨_, h⟩), hc.halo hd⟩
  exact ⟨r, hr, Ri.API.fork (crew := crew) G.reg Tape.goodAg Tape.goodDelta hd ctx
    (hs hd).1 L.std (hs hd).2 hq ha⟩

end

end

/-! ## Simultaneous realization of anchor filling and ladder

As in the assembly for statistical realization (Rehearsal). Here both
legs use the shape that includes the vertex. -/

open DeckStat Stat.Rehearsal Set

/-- Setup family for the deck argument (with its offset bound and
evolution tolerance), such that a weld and two successful evolutions
give the desired legs. -/
def PlanData (k m j : ℕ) (P : Plan) (y : Seed) (M : ℝ)
    (x : (ℝ → DeckStat.Setup) × ℝ × ℝ) : Prop :=
  Setup.Family x.1 j P x.2.1 univ (met y.1) (lightOf y) ∧ x.2.2 ∈ Ioc 0 x.2.1 ∧
    ∀ g, Receipt k m M x.2.2 P x.1 univ g → ∃ d : TwinDraw, d.Valid k P g M

theorem plan [Gas.CoreAPI] [CurvatureAPI] [EAlg.GeometryAPI] [TwinCache]
    (k m : ℕ) {n j : ℕ} {P : Plan} {y : Seed} {M : ℝ} (hj : 80 ≤ j)
    (hn : price j ≤ n) (hy : MacroSeed n y)
    (hp : P.TwinReady n univ (met y.1) (lightOf y)) (hm : 2 ≤ M) : ∃ x, PlanData k m j P y M x := by
  have hn₁ : 4000+j ≤ n := (le_gasBudget _).trans hn
  have hu : Plan.Under (j+20) univ (met y.1) (lightOf y) := by
    obtain ⟨_, hc⟩ := hy.mem
    refine seed_under (y := y) (α := 2) hy.metric_mem ⟨_, hc.2.2⟩ one_pos hy.reg.echo
      hy.gentle hy.reg.good ?_ ?_ (by omega) (by omega)
    · rw [ExactSeed, hy.reg.exact]
      exact fun _ _ => rfl
    · rw [region_two]
      exact fun _ _ h => h
  obtain ⟨δ, F, hf, h⟩ := TwinCache.make hj hu (hp.of_le (by omega))
  obtain ⟨τ, hτ, make⟩ := h M hm
  refine ⟨(F, δ, τ), hf, hτ, ?_⟩
  rintro g ⟨_, _, hℓ, hw, he⟩
  unfold Evolved at he
  choose r _ _ _ back using he
  exact make hℓ le_rfl hw r back

public theorem provider [Gas.BoundsAPI]
    [Gas.CoreAPI] [CurvatureAPI] [EAlg.GeometryAPI] [TwinCache]
    [StationAPI] [Render.BridgeAPI] [Tape] [RoomAPI] [Title]
    [YSpaceAPI] [Wave.Data] [DeckAPI] [Ri.API] [Docket.API]
    [Cache] [Rh.Bridge] [Rf.F.ReturnAPI] : LadderAPI := by
  refine ladderAPI_of_late fun k m => ?_
  obtain ⟨least, hl, ok⟩ := supports k m
  refine ⟨least, hl, ?_⟩
  intro n gas P target budget sn sg hn hg sP hB hp st high
  have H := ok n sn hn
  -- Take setup constants on level two.
  have h : Ev (∃ x, PlanData k m depth P gas.anchor (target 0) x) := by
    filter_upwards [below_depth 80, H.high, hg, hp, high] with _ hj hn hg hp hi
    exact plan k m hj hn hg.anchor hp (hi _)
  obtain ⟨x, sx, hx⟩ :=
    (Std.ev_exists (k := 2) (by ustd [raise depth_std, raise sg, sP, st])).mp h
  have hf (i : ℕ) :
      Ev (Setup.Family x.1 i P x.2.1 univ (met gas.anchor.1) (lightOf gas.anchor)) := by
    filter_upwards [hx, below_depth i] with _ hx hi
    exact hx.1.mono hi hx.1.pos le_rfl
  have s₀ := st.map (· 0)
  -- Find the three solutions with a single noise draw.
  obtain ⟨r, hr, hfork⟩ := render (budget := budget) H sg hg high s₀
  obtain ⟨ω, ha, hrec⟩ := meet k m sP hB (sx.map Prod.fst) (sx.map fun p => p.2.1)
    hf s₀ (sx.map fun p => p.2.2) (hx.mono fun h => h.2.1) hfork
    {ω : Family Dice | Ev (Live k m gas target budget (r ω))}
    (hr.mono fun _ h => ev_and.mp h)
  filter_upwards [ha, hx, hrec] with _ ha hx hr
  obtain ⟨p, raw, htrack, eq⟩ := ha
  refine ⟨p, raw, htrack, hx.2.2 _ ?_⟩
  rwa [eq]

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Vacuum.Logic.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Logic
