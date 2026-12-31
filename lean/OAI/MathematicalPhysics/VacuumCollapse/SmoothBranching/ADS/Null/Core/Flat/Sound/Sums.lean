module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.Harmonic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Common
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Finite sums with budgets

For the core harmonic estimates. We do arithmetic up to sub-power
losses. The main tools will be absolute sums `Mass`, square-sums
`Energy`, and square-sums of marginal masses `Marg`, with duality.
We also set up our basic summation objects (ledgers restricted to
frequency cubes) and lattice harmonic sums.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.Sound

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Ultra.Grow

open Micro Ultra RM
open scoped Real FastInstances FastInstances.Normed

section Abstract

variable {I J K : Type}

section Internal

open scoped Classical

/-- Absolute sum. -/
def total (s : Finset I) (f : I → ℝ) := ∑ i ∈ s, |f i|

theorem total_nonneg (s : Finset I) (f : I → ℝ) : 0 ≤ total s f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Image of a projection. -/
def image (s : Finset I) (p : I → J) := s.image p

/-- Single fiber of a projection. -/
def strand (s : Finset I) (p : I → J) (j : J) := s.filter (fun i => p i = j)

/-- Fiber masses. -/
def loads (s : Finset I) (p : I → J) (f : I → ℝ) (j : J) :=
  total (strand s p j) f

theorem loads_nonneg (s : Finset I) (p : I → J) (f : I → ℝ) (j : J) :
    0 ≤ loads s p f j :=
  total_nonneg ..

variable {s : Finset I} {p : I → J} {j : J}

theorem mem_image : j ∈ image s p ↔ ∃ i ∈ s, p i = j :=
  Finset.mem_image

theorem mem_strand {i : I} : i ∈ strand s p j ↔ i ∈ s ∧ p i = j :=
  Finset.mem_filter

theorem to_image (p : I → J) {i : I} (hi : i ∈ s) : p i ∈ image s p :=
  mem_image.mpr ⟨i, hi, rfl⟩

theorem strand_subset (s : Finset I) (p : I → J) (j : J) :
    strand s p j ⊆ s := Finset.filter_subset ..

theorem sum_strand {G : Type} [AddCommMonoid G] {t : Finset J}
    (hp : ∀ i ∈ s, p i ∈ t) (f : I → G) :
    ∑ j ∈ t, ∑ i ∈ strand s p j, f i = ∑ i ∈ s, f i :=
  Finset.sum_fiberwise_of_maps_to hp f

theorem total_loads {t : Finset J} (hp : ∀ i ∈ s, p i ∈ t) (f : I → ℝ) :
    total t (loads s p f) = total s f := by
  simp_rw [total, abs_of_nonneg (loads_nonneg ..)]
  exact sum_strand hp _

theorem test_loads {t : Finset J} (hp : ∀ i ∈ s, p i ∈ t) (f : I → ℝ) (g : J → ℝ) :
    total t (fun j => loads s p f j * g j) = total s (fun i => f i * g (p i)) := by
  simp_rw [total, abs_mul, abs_of_nonneg (loads_nonneg ..)]
  rw [← sum_strand hp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [loads, total, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [(mem_strand.mp hi).2]

theorem loads_off (hj : j ∉ image s p) (f : I → ℝ) :
    loads s p f j = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact (hj (mem_image.mpr ⟨i, mem_strand.mp hi⟩)).elim

end Internal

section External

variable {s : Hy (Finset I)} {p : Hy (I → J)} {j : Hy J} {i : Hy I}

theorem eimage (hj : Ev (j ∈ image s p)) :
    ∃ i : Hy I, Ev (i ∈ s) ∧ Ev (p i = j) := by
  obtain ⟨i, hi⟩ := ev_exists.mp (hj.mono mem_image.mp)
  exact ⟨i, ev_and.mp hi⟩

theorem estrand (hi : Ev (i ∈ strand s p j)) :
    Ev (i ∈ s) ∧ Ev (p i = j) := ev_and.mp (hi.mono mem_strand.mp)

end External

variable [Request] [Design] [Scene]

/-- Absolute sum bounded by A (as everywhere here, up to faint losses). -/
def Mass (s : Hy (Finset I)) (f : Hy (I → ℝ)) (A : Hy ℝ) : Prop :=
  total s f ≲[faint] A

/-- Root-sum-of-squares bounded by A. -/
def Energy (s : Hy (Finset I)) (f : Hy (I → ℝ)) (A : Hy ℝ) : Prop :=
  rss s f ≲[faint] A

/-- Root-sum-of-squares of fiber masses bounded by A. -/
def Marg (s : Hy (Finset I)) (p : Hy (I → J)) (f : Hy (I → ℝ)) (A : Hy ℝ) : Prop :=
  Energy (image s p) (loads s p f) A

variable {s : Hy (Finset I)} {f g : Hy (I → ℝ)} {A B : Hy ℝ}

namespace Mass

theorem bound (hf : Mass s f A) : total s f ≲[faint] A := hf

theorem vac (h : ∀ i : Hy I, Ev (i ∈ s) → Mass s f A) : Mass s f A := by
  by_cases hs : Ev s.Nonempty
  · have hs' : Ev (∃ i, i ∈ s) := hs
    obtain ⟨i, hi⟩ := ev_exists.mp hs'
    exact h i hi
  · have : Ev (total s f = 0) := by
      filter_upwards [ev_not.mpr hs] with _ hs
      rw [Finset.not_nonempty_iff_eq_empty.mp hs, total, Finset.sum_empty]
    unfold Mass
    ugrow [this]

theorem weaken (hf : Mass s f A) (h : A ≲[faint] B) : Mass s f B := by
  unfold Mass
  ugrow [hf.bound, h]

theorem via (hf : Mass s f A) {t : Hy (Finset J)} {g : Hy (J → ℝ)}
    (h : Ev (total t g = total s f)) : Mass t g A := by
  unfold Mass
  ugrow [hf.bound, h]

theorem dom (hf : Mass s f A) (h : ∀ i : Hy I, Ev (i ∈ s) → g i ≲[faint] f i) :
    Mass s g A := by
  apply vac
  intro i hi
  have : Nonempty I := by obtain ⟨_, _⟩ := hi.exists_point; exact ⟨i⟩
  obtain ⟨C, hC, _, hb⟩ := faint.uniform (· ∈ s) g f h
  have : Ev (0 ≤ total s g ∧ total s g ≤ C * total s f) := by
    filter_upwards [hb] with _ hb
    refine ⟨total_nonneg .., ?_⟩
    rw [total, total, Finset.mul_sum]
    exact Finset.sum_le_sum hb
  unfold Mass
  ugrow [this, hf.bound, hC]

theorem scale (hf : Mass s f A) (c : Hy ℝ) :
    Mass s (fun i => f i * c) (A * c) := by
  have : Ev (total s (fun i => f i * c) = total s f * |c|) := by
    apply Ev.of_forall
    intro
    simp only [total, abs_mul, Finset.sum_mul]
  unfold Mass
  ugrow [this, hf.bound]

theorem pay (hf : Mass s f A) (c : Hy ℝ)
    (h : ∀ i : Hy I, Ev (i ∈ s) → g i ≲[faint] f i * c)
    (hc : A * c ≲[faint] B) : Mass s g B :=
  ((hf.scale c).dom h).weaken hc

theorem pull (hf : Mass s f A) (p : Hy (J → I)) {t : Hy (Finset J)}
    (hp : Ev (∀ j ∈ t, p j ∈ s)) (hi : Ev (Set.InjOn p t)) :
    Mass t (fun j => f (p j)) A := by
  classical
  have : Ev (0 ≤ total t (fun j => f (p j)) ∧ total t (fun j => f (p j)) ≤ total s f) := by
    filter_upwards [hp, hi] with _ hp hi
    refine ⟨total_nonneg .., ?_⟩
    unfold total
    rw [← Finset.sum_image (f := fun i => |f i|) hi]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact hp j hj
  unfold Mass
  ugrow [this, hf.bound]

theorem subset (hf : Mass s f A) {t : Hy (Finset I)} (h : Ev (t ⊆ s)) :
    Mass t f A :=
  hf.pull (fun i => i) (h.mono fun h _ hi => h hi) (.of_forall (by intro _ _ _ _ _ e; exact e))

theorem plus (hf : Mass s f A) (hg : Mass s g A) :
    Mass s (fun i => |f i| + |g i|) A := by
  have : Ev (total s (fun i => |f i| + |g i|) = total s f + total s g) := by
    apply Ev.of_forall
    intro
    simp only [total, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => abs_of_nonneg (by positivity)
  unfold Mass
  ugrow [this, hf.bound, hg.bound]

/-- Sum by fibers. -/
theorem project {t : Hy (Finset J)} {g : Hy (J → ℝ)} (hg : Mass t g A)
    (p : Hy (I → J)) (hp : Ev (∀ i ∈ s, p i ∈ t))
    (h : ∀ j : Hy J, Ev (j ∈ t) → Mass (strand s p j) f (g j)) :
    Mass s f A :=
  (hg.dom (g := loads s p f) h).via (hp.mono fun hp => (total_loads hp _).symm)

theorem project_image {p : Hy (I → J)} {g : Hy (J → ℝ)} (hg : Mass (image s p) g A)
    (h : ∀ j : Hy J, Ev (j ∈ image s p) → Mass (strand s p j) f (g j)) :
    Mass s f A :=
  hg.project p (.of_forall fun _ => to_image p) h

theorem count (hs : ↑s.card ≲[faint] A) :
    Mass s (fun _ => 1) A := by
  unfold Mass total
  simpa using hs

theorem finite_type [Finite I] (s : Hy (Finset I)) : Mass s (fun _ => 1) 1 := by
  let := Fintype.ofFinite I
  apply count
  have : Ev (0 ≤ (s.card : ℝ) ∧ (s.card : ℝ) ≤ Fintype.card I) := by
    apply Ev.of_forall
    intro
    exact ⟨by positivity, by exact_mod_cast Finset.card_le_univ s⟩
  ugrow [this]

theorem cases_finite [Finite J] (p : Hy (I → J))
    (h : ∀ j : Hy J, Ev (j ∈ image s p) → Mass (strand s p j) f A) :
    Mass s f A := by
  refine (((finite_type (image s p)).scale A).project_image ?_).weaken (by ugrow [])
  exact fun j hj => (h j hj).weaken (by ugrow [])

theorem support (t : Hy (Finset I)) (ht : Ev (t ⊆ s))
    (ho : Ev (∀ i ∈ s, i ∉ t → f i = 0)) (hf : Mass t f A) :
    Mass s f A := by
  apply hf.via
  filter_upwards [ht, ho] with _ ht ho
  exact (Finset.sum_subset ht (fun i hi ni => abs_eq_zero.mpr (ho i hi ni))).symm

theorem point (hf : Mass s f A) {i : Hy I} (hi : Ev (i ∈ s)) :
    f i ≲[faint] A := by
  have : Ev (|f i| ≤ total s f) := hi.mono fun hi =>
    Finset.single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) hi
  ugrow [this, hf.bound]

theorem norm_sum {X : Type} [SeminormedAddCommGroup X] {F : Hy (I → X)}
    (h : Mass s (fun i => ‖F i‖) A) : ‖∑ i ∈ s, F i‖ ≲[faint] A := by
  have : Ev (‖∑ i ∈ s, F i‖ ≤ total s fun i => ‖F i‖) := by
    apply Ev.of_forall
    intro
    simpa only [total, abs_norm] using norm_sum_le s F
  ugrow [this, h.bound]

theorem sum (hf : Mass s f A) : (∑ i ∈ s, f i) ≲[faint] A := by
  have : Ev (|∑ i ∈ s, f i| ≤ total s f) := .of_forall (Finset.abs_sum_le_sum_abs ..)
  ugrow [this, hf.bound]

end Mass

namespace Energy

theorem bound (hf : Energy s f A) : rss s f ≲[faint] A := hf

theorem self (s : Hy (Finset I)) (f : Hy (I → ℝ)) : Energy s f (rss s f) := by
  unfold Energy
  ugrow []

theorem weaken (hf : Energy s f A) (h : A ≲[faint] B) : Energy s f B := by
  unfold Energy
  ugrow [hf.bound, h]

theorem iff_sq : Energy s f A ↔ Mass s (fun i => f i ^ 2) (A ^ 2) := by
  have : Ev (rss s f ^ 2 = total s (fun i => f i ^ 2)) := by
    apply Ev.of_forall
    intro
    simp [rss_sq, total]
  unfold Energy Mass
  constructor <;> intro h <;> ugrow [this, h]

theorem sq (hf : Energy s f A) : Mass s (fun i => f i ^ 2) (A ^ 2) :=
  iff_sq.mp hf

theorem vac (h : ∀ i : Hy I, Ev (i ∈ s) → Energy s f A) : Energy s f A :=
  iff_sq.mpr (Mass.vac fun i hi => (h i hi).sq)

theorem dom (hf : Energy s f A) (h : ∀ i : Hy I, Ev (i ∈ s) → g i ≲[faint] f i) :
    Energy s g A := iff_sq.mpr (hf.sq.dom fun i hi => by ugrow [h i hi])

theorem scale (hf : Energy s f A) (c : Hy ℝ) :
    Energy s (fun i => f i * c) (A * c) := by
  refine iff_sq.mpr (hf.sq.pay (c ^ 2) ?_ ?_)
  · intros; ugrow []
  · ugrow []

theorem pay (hf : Energy s f A) (c : Hy ℝ)
    (h : ∀ i : Hy I, Ev (i ∈ s) → g i ≲[faint] f i * c)
    (hc : A * c ≲[faint] B) : Energy s g B :=
  ((hf.scale c).dom h).weaken hc

theorem pull (hf : Energy s f A) (p : Hy (J → I)) {t : Hy (Finset J)}
    (hp : Ev (∀ j ∈ t, p j ∈ s)) (hi : Ev (Set.InjOn p t)) :
    Energy t (fun j => f (p j)) A :=
  iff_sq.mpr (hf.sq.pull p hp hi)

theorem subset (hf : Energy s f A) {t : Hy (Finset I)} (h : Ev (t ⊆ s)) :
    Energy t f A := iff_sq.mpr (hf.sq.subset h)

theorem plus (hf : Energy s f A) (hg : Energy s g A) :
    Energy s (fun i => |f i| + |g i|) A :=
  iff_sq.mpr ((hf.sq.plus hg.sq).dom fun _ _ => by ugrow [])

theorem project {t : Hy (Finset J)} {g : Hy (J → ℝ)} (hg : Energy t g A)
    (p : Hy (I → J)) (hp : Ev (∀ i ∈ s, p i ∈ t))
    (h : ∀ j : Hy J, Ev (j ∈ t) → Energy (strand s p j) f (g j)) :
    Energy s f A :=
  iff_sq.mpr (hg.sq.project p hp fun j hj => (h j hj).sq)

theorem cases_finite [Finite J] (p : Hy (I → J))
    (h : ∀ j : Hy J, Ev (j ∈ image s p) → Energy (strand s p j) f A) :
    Energy s f A :=
  iff_sq.mpr (.cases_finite p fun j hj => (h j hj).sq)

theorem support (t : Hy (Finset I)) (ht : Ev (t ⊆ s))
    (ho : Ev (∀ i ∈ s, i ∉ t → f i = 0)) (hf : Energy t f A) :
    Energy s f A := by
  refine iff_sq.mpr (.support t ht ?_ hf.sq)
  filter_upwards [ho] with _ ho i hi ni
  rw [ho i hi ni]; simp

theorem point (hf : Energy s f A) {i : Hy I} (hi : Ev (i ∈ s)) :
    f i ≲[faint] A := by ugrow [hf.sq.point hi]

/-- Cauchy-Schwarz. -/
theorem test (hf : Energy s f A) (hg : Energy s g B) :
    Mass s (fun i => f i * g i) (A * B) := by
  have : Ev (0 ≤ total s (fun i => f i * g i) ∧
      total s (fun i => f i * g i) ≤ rss s f * rss s g) := by
    apply Ev.of_forall
    intro
    refine ⟨total_nonneg .., ?_⟩
    simpa [total, rss, abs_mul] using sum_mul_le_rss s (|f ·|) (|g ·|)
  unfold Mass
  ugrow [this, hf.bound, hg.bound]

/-- Duality. -/
theorem dual (h : ∀ (w : Hy (I → ℝ)) (B : Hy ℝ), Energy s w B →
    Mass s (fun i => f i * w i) (A * B)) :
    Energy s f A := by
  have : Ev (rss s f ^ 2 = total s (fun i => f i * f i)) := by
    apply Ev.of_forall
    intro
    simp [rss_sq, total, ← pow_two]
  unfold Energy
  ugrow [this, (h _ _ (self s f)).bound]

theorem product (hf : Energy s f A) {t : Hy (Finset J)} {g : Hy (J → ℝ)}
    (hg : Energy t g B) :
    Energy (s ×ˢ t) (fun i => f i.1 * g i.2) (A * B) := by
  have : Ev (rss (s ×ˢ t) (fun i => f i.1 * g i.2) ^ 2 = rss s f ^ 2 * rss t g ^ 2) := by
    apply Ev.of_forall
    intro
    simp only [rss_sq, Finset.sum_product, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  unfold Energy
  ugrow [this, hf.bound, hg.bound]

theorem strands (hf : Energy s f A) (p : Hy (I → J))
    {t : Hy (Finset J)} (hp : Ev (∀ i ∈ s, p i ∈ t)) :
    Energy t (fun j => rss (strand s p j) f) A := by
  have : Ev (rss t (fun j => rss (strand s p j) f) ^ 2 = rss s f ^ 2) := by
    filter_upwards [hp] with _ hp
    simp only [rss_sq]
    exact sum_strand hp _
  unfold Energy
  ugrow [this, hf.bound]

end Energy

variable {p : Hy (I → J)}

namespace Marg

theorem energy_image (hf : Marg s p f A) : Energy (image s p) (loads s p f) A := hf

/-- We can measure the marginal well on any finite set. -/
theorem energy (hf : Marg s p f A) (t : Hy (Finset J)) : Energy t (loads s p f) A := by
  classical
  suffices h : Energy (image s p ∪ t) (loads s p f) A from
    h.subset (.of_forall (by intro; exact Finset.subset_union_right))
  refine Energy.support _ ?_ ?_ hf.energy_image
  · apply Ev.of_forall; intro; exact Finset.subset_union_left
  · exact .of_forall fun _ _ n => loads_off n _

theorem test (hf : Marg s p f A) {w : Hy (J → ℝ)} (hw : Energy (image s p) w B) :
    Mass s (fun i => f i * w (p i)) (A * B) :=
  (hf.energy_image.test hw).via (.of_forall (test_loads (fun _ => to_image p) f w).symm)

theorem dual (h : ∀ (w : Hy (J → ℝ)) (B : Hy ℝ), Energy (image s p) w B →
    Mass s (fun i => f i * w (p i)) (A * B)) : Marg s p f A :=
  Energy.dual fun w B hw =>
    (h w B hw).via (.of_forall (test_loads (fun _ => to_image p) f w))

theorem strand_mass (hf : Marg s p f A) (j : Hy J) :
    Mass (strand s p j) f A :=
  (hf.energy {j}).point (i := j) (.of_forall (Finset.mem_singleton_self j))

theorem of_strands {g : Hy (J → ℝ)} (hg : Energy (image s p) g A)
    (h : ∀ j : Hy J, Ev (j ∈ image s p) → Mass (strand s p j) f (g j)) :
    Marg s p f A :=
  hg.dom h

theorem weaken (hf : Marg s p f A) (h : A ≲[faint] B) : Marg s p f B :=
  hf.energy_image.weaken h

theorem dom (hf : Marg s p f A) (h : ∀ i : Hy I, Ev (i ∈ s) → g i ≲[faint] f i) :
    Marg s p g A :=
  dual fun _ _ hw => (hf.test hw).dom fun i hi => by ugrow [h i hi]

theorem scale (hf : Marg s p f A) (c : Hy ℝ) :
    Marg s p (fun i => f i * c) (A * c) := by
  apply dual
  intro w B hw
  refine (hf.test hw).pay c ?_ (by ugrow [])
  intro i hi
  ugrow []

theorem pay (hf : Marg s p f A) (c : Hy ℝ)
    (h : ∀ i : Hy I, Ev (i ∈ s) → g i ≲[faint] f i * c)
    (hc : A * c ≲[faint] B) : Marg s p g B :=
  ((hf.scale c).dom h).weaken hc

theorem plus (hf : Marg s p f A) (hg : Marg s p g A) :
    Marg s p (fun i => |f i| + |g i|) A :=
  dual fun _ _ hw => ((hf.test hw).plus (hg.test hw)).dom fun _ _ => by ugrow []

theorem cases_finite [Finite K] (q : Hy (I → K))
    (h : ∀ k : Hy K, Ev (k ∈ image s q) → Marg (strand s q k) p f A) :
    Marg s p f A := by
  apply dual
  intro w B hw
  apply Mass.cases_finite q
  intro k hk
  apply (h k hk).test
  apply hw.subset
  apply Ev.of_forall
  intro _ j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  exact to_image p (mem_strand.mp hi).1

theorem of_inj (hf : Energy s f A) (hp : Ev (Set.InjOn p s)) :
    Marg s p f A :=
  dual fun _ _ hw => hf.test (hw.pull p (.of_forall fun _ => to_image p) hp)

theorem vac (h : ∀ i : Hy I, Ev (i ∈ s) → Marg s p f A) : Marg s p f A :=
  dual fun _ _ hw => Mass.vac fun i hi => (h i hi).test hw

theorem cs (hf : Energy s f A)
    (hg : ∀ j : Hy J, Ev (j ∈ image s p) → Energy (strand s p j) g B) :
    Marg s p (fun i => f i * g i) (A * B) :=
  of_strands ((hf.strands p (.of_forall fun _ => to_image p)).scale B) fun j hj =>
    (Energy.self _ _).test (hg j hj)

/-- Joining two marginal estimates via conservation (and with no
overcounting). -/
theorem join {L : Type} {t : Hy (Finset K)} {g : Hy (K → ℝ)} {q : Hy (K → J)}
    (hf : Marg s p f A) (hg : Marg t q g B) (σ : Hy (J → J)) (hσ : Ev (Function.Injective σ))
    {u : Hy (Finset L)} (P : Hy (L → I)) (Q : Hy (L → K))
    (hok : Ev (∀ x ∈ u, P x ∈ s ∧ Q x ∈ t ∧ q (Q x) = σ (p (P x))))
    (hi : Ev (Set.InjOn (fun x => (P x, Q x)) u)) :
    Mass u (fun x => f (P x) * g (Q x)) (A * B) := by
  have e : Energy (image s p) (fun j => loads t q g (σ j)) B :=
    (hg.energy (image (image s p) σ)).pull σ (.of_forall fun _ => to_image σ)
      (hσ.mono (by intro _ h; exact h.injOn))
  apply (hf.test e).project P (hok.mono fun h x hx => (h x hx).1)
  intro i _
  have m : Mass (strand t q (σ (p i))) g (loads t q g (σ (p i))) := by
    unfold Mass loads
    ugrow []
  have m' : Mass (strand u P i) (fun x => g (Q x)) (loads t q g (σ (p i))) := by
    apply m.pull Q
    · filter_upwards [hok] with _ h x hx
      obtain ⟨hx, he⟩ := mem_strand.mp hx
      rw [← he]
      exact mem_strand.mpr (h x hx).2
    · filter_upwards [hi] with _ h x hx y hy he
      obtain ⟨hx, hx'⟩ := mem_strand.mp hx
      obtain ⟨hy, hy'⟩ := mem_strand.mp hy
      exact h hx hy (Prod.ext (hx'.trans hy'.symm) he)
  refine m'.pay (f i) ?_ (by ugrow [])
  intro x hx
  have : Ev (f (P x) = f i) := (estrand hx).2.mono (congrArg f)
  ugrow [this]

end Marg

/-! ## Lattice sums

The loss in harmonic sums over our polynomial-sized intervals
is affordable. We'll use one criterion for many one-dimensional
bounds.
-/

private theorem log_cost (h : Ev (1 ≤ A)) (ha : A ≲[coarse] 1) :
    Real.log A ≲[faint] 1 := by
  obtain ⟨d, hd, had⟩ := BudgetPrice.huge.poly_ok_iff.mp (coarse.bound_one.mp ha)
  obtain ⟨d', hd'⟩ := std_zero_iff.mp hd
  have : Ev (0 ≤ Real.log A ∧ Real.log A ≤ d' * Real.log m⁻¹) := by
    filter_upwards [h, had, hd', BudgetPrice.huge.pos] with _ h had he hp
    refine ⟨Real.log_nonneg h, ?_⟩
    rw [← he, ← Real.log_rpow hp]
    exact Real.log_le_log (one_pos.trans_le h) ((le_abs_self _).trans had)
  have hl : Real.log m⁻¹ ≲[faint] 1 := BudgetPrice.huge.log_subpow
  ugrow [this, hl]

theorem harmonic_cost (n : Hy ℕ) (hn : ↑n ≲[coarse] 1) :
    Mass (Finset.range (n + 1)) (fun i => ((i : ℝ) + 1)⁻¹) 1 := by
  have hp : Ev (1 ≤ (n : ℝ) + 1) := .of_forall (le_add_of_nonneg_left (by positivity))
  have hl := log_cost hp (by ugrow [hn])
  have : Ev (0 ≤ total (Finset.range (n + 1)) (fun i => ((i : ℝ) + 1)⁻¹) ∧
      total (Finset.range (n + 1)) (fun i => ((i : ℝ) + 1)⁻¹) ≤
        1 + Real.log ((n : ℝ) + 1)) := by
    apply Ev.of_forall
    intro
    refine ⟨total_nonneg .., ?_⟩
    have h := harmonic_le_one_add_log (n + 1)
    unfold harmonic at h
    push_cast at h
    apply le_trans _ h
    exact Finset.sum_le_sum fun _ _ => le_of_eq (abs_of_nonneg (by positivity))
  unfold Mass
  ugrow [this, hl]

private def rank (i : ℤ) : ℕ :=
  if i < 0 then (-2 * i - 1).toNat else (2 * i).toNat

omit [Request] [Design] [Scene] in
private theorem rank_inj : Function.Injective rank := by
  intro i j h
  unfold rank at h
  split_ifs at h <;> omega

omit [Request] [Design] [Scene] in
private theorem rank_bound (i j : ℤ) :
    0 ≤ (rank (i - j) : ℝ) ∧ (rank (i - j) : ℝ) ≤ 2 * |(i : ℝ) - j| := by
  have : (rank (i - j) : ℤ) ≤ 2 * |i - j| := by
    unfold rank
    split_ifs
    · rw [abs_of_neg (by omega)]
      omega
    · rw [abs_of_nonneg (by omega)]
      omega
  exact ⟨by positivity, by exact_mod_cast this⟩

omit [Request] [Design] [Scene] in
theorem pick_max {α : Type} [LinearOrder α] (f : Hy (I → α)) {i : Hy I} (hi : Ev (i ∈ s)) :
    ∃ j : Hy I, Ev (j ∈ s) ∧ Ev (∀ i ∈ s, f i ≤ f j) := by
  obtain ⟨j, hj⟩ := ev_exists.mp (hi.mono fun hi => s.exists_max_image f ⟨i, hi⟩)
  exact ⟨j, hj.left, hj.right⟩

/-- One-dimensional mass criterion via one peak.
The summands may not decay monotonically. -/
theorem Mass.line (n : Hy (I → ℤ)) (hi : Ev (Set.InjOn n s))
    (h : ∀ i j : Hy I, Ev (i ∈ s) → Ev (j ∈ s) → Ev (|f i| ≤ |f j|) →
      (((n i : ℝ) - n j ≲[coarse] 1) ∧
      (f i * (1 + |(n i : ℝ) - n j|) ≲[faint] A))) : Mass s f A := by
  apply Mass.vac
  intro i₀ h₀
  obtain ⟨j, hj, hf⟩ := pick_max (fun i => |f i|) h₀
  let r : Hy (I → ℕ) := fun i => rank (n i - n j)
  have key (i : Hy I) (hi : Ev (i ∈ s)) :
      (↑(r i) ≲[coarse] 1) ∧ (f i ≲[faint] ((r i : ℝ) + 1)⁻¹ * A) := by
    have hr : Ev (0 ≤ (r i : ℝ) ∧ (r i : ℝ) ≤ 2 * |(n i : ℝ) - n j|) :=
      .of_forall (rank_bound ..)
    ugrow [hr, h i j hi hj (hi.mp (hf.all i))]
  obtain ⟨i, hi', hr⟩ := pick_max r h₀
  refine ((harmonic_cost _ (key i hi').1).pull r ?_ ?_).pay A (fun i hi => (key i hi).2)
    (by ugrow [])
  · exact hr.mono fun hr x hx => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hr _ hx))
  · filter_upwards [hi] with _ hi x hx y hy he
    exact hi hx hy (sub_left_inj.mp (rank_inj he))

/-- Width parameter for a lattice sum. -/
structure SpanOK (k : Hy ℝ) : Prop where
  lo : 1 ≲[faint] k
  hi : k ≲[coarse] 1

theorem high_span {C : Hy Cell} {p : Hy ℝ} (hc : BasicScale C) (hp : High C p) :
    SpanOK p := by
  constructor
  · ugrow [hp.fast]
  · ugrow [hp.fast, hc.fast, faint_coarse]

theorem SpanOK.one : SpanOK 1 := by constructor <;> ugrow []

theorem mass_ℤ {s : Hy (Finset ℤ)} {k : Hy ℝ} (hk : SpanOK k)
    (h : ∀ i j : Hy ℤ, Ev (i ∈ s) → Ev (j ∈ s) → (i : ℝ) - j ≲[faint] k) :
    Mass s (fun _ => 1) k := by
  apply Mass.line (fun i => i)
  · apply Ev.of_forall; intro; exact Set.injOn_id _
  · intro i j hi hj _
    ugrow [h i j hi hj, hk.lo, hk.hi, faint_coarse]

omit [Request] [Design] [Scene] in
theorem dist_index {n : ℕ} (x y : Hy (Λ n)) (i : Hy (Fin n)) :
    (x i : ℝ) - y i ≲ ‖freq x - freq y‖ := by
  have : Ev (|2 * Real.pi * ((x i : ℝ) - y i)| ≤ ‖freq x - freq y‖) := by
    apply Ev.of_forall
    intro
    rw [mul_sub, ← Real.norm_eq_abs]
    exact norm_le_pi_norm (freq x - freq y) i
  ugrow [this, Real.pi_pos]

/-- Spatial lattice cube given by a diameter bound. -/
structure Cube (s : Hy (Finset (Λ 3))) (k : Hy ℝ) : Prop extends SpanOK k where
  diam (x y : Hy (Λ 3)) : Ev (x ∈ s) → Ev (y ∈ s) → ‖freq x - freq y‖ ≲[faint] k

namespace Cube

variable {s : Hy (Finset (Λ 3))} {f : Hy (Λ 3 → ℝ)} {k : Hy ℝ}

theorem subset (hs : Cube s k) {t : Hy (Finset (Λ 3))} (ht : Ev (t ⊆ s)) :
    Cube t k :=
  ⟨hs.toSpanOK, fun x y hx hy =>
    hs.diam x y ((ht.and hx).mono fun e => e.1 e.2) ((ht.and hy).mono fun e => e.1 e.2)⟩

theorem width (hs : Cube s k) (i : Hy (Fin 3)) (x y : Hy (Λ 3))
    (hx : Ev (x ∈ s)) (hy : Ev (y ∈ s)) :
    (x i : ℝ) - y i ≲[coarse] 1 := by
  ugrow [dist_index x y i, hs.diam x y hx hy, hs.hi, faint_coarse]

theorem axis_mass (hs : Cube s k) (i : Hy (Fin 3)) :
    Mass (image s (· i)) (fun _ => 1) k := by
  apply mass_ℤ hs.toSpanOK
  intro a b ha hb
  obtain ⟨x, hx, ha⟩ := eimage ha
  obtain ⟨y, hy, hb⟩ := eimage hb
  have : Ev ((x i : ℝ) - y i = (a : ℝ) - b) := by
    filter_upwards [ha, hb] with _ ha hb
    rw [ha, hb]
  ugrow [dist_index x y i, hs.diam x y hx hy, this]

/-- Count one axis trivially; we are then free to work on a subset
constant along that coordinate. -/
theorem peel (hs : Cube s k) (i : Hy (Fin 3))
    (h : ∀ t : Hy (Finset (Λ 3)), Ev (t ⊆ s) →
      Ev (∀ x ∈ t, ∀ y ∈ t, x i = y i) → Mass t f A) :
    Mass s f (k * A) := by
  apply ((hs.axis_mass i).scale A).project_image
  intro j hj
  refine (h _ ?_ ?_).weaken (by ugrow [])
  · apply Ev.of_forall; intro; exact strand_subset ..
  · exact .of_forall fun _ hx _ hy =>
      (mem_strand.mp hx).2.trans (mem_strand.mp hy).2.symm

omit [Request] [Design] [Scene] in
private theorem axes (i d : Fin 3) : d = i ∨ d = i + 1 ∨ d = i + 2 := by
  fin_cases i <;> fin_cases d <;> decide

/-- Count two dimensions trivially; harmonic line criterion on the third. -/
theorem row (hs : Cube s k) (i : Hy (Fin 3))
    (h : ∀ x y : Hy (Λ 3), Ev (x ∈ s) → Ev (y ∈ s) →
      Ev (∀ d, d ≠ i → x d = y d) → Ev (|f x| ≤ |f y|) →
      f x * (1 + ‖freq x - freq y‖) ≲[faint] A) :
    Mass s f (k ^ 2 * A) := by
  refine (hs.peel (A := k * A) (i + 1) ?_).weaken (by ugrow [])
  intro t ht h1
  apply (hs.subset ht).peel (i + 2)
  intro u hu h2
  have pair : Ev (∀ x ∈ u, ∀ y ∈ u, ∀ d, d ≠ i → x d = y d) := by
    filter_upwards [hu, h1, h2] with _ hu h1 h2 x hx y hy d hd
    rcases axes i d with e|e|e
    · exact (hd e).elim
    · rw [e]; exact h1 _ (hu hx) _ (hu hy)
    · rw [e]; exact h2 _ hx _ hy
  apply Mass.line (· i)
  · filter_upwards [pair] with _ p x hx y hy he
    funext d
    by_cases e : d = i
    · rw [e]; exact he
    · exact p _ hx _ hy _ e
  · intro x y hx hy hf
    have both : Ev (x ∈ s ∧ y ∈ s ∧ ∀ d, d ≠ i → x d = y d) := by
      filter_upwards [ht, hu, pair, hx, hy] with _ ht hu p hx hy
      exact ⟨ht (hu hx), ht (hu hy), p x hx y hy⟩
    refine ⟨hs.width i x y both.left both.right.left, ?_⟩
    ugrow [h x y both.left both.right.left both.right.right hf, dist_index x y i]

theorem count (hs : Cube s k) : Mass s (fun _ => 1) (k ^ 3) := by
  refine (hs.row (A := k) 0 ?_).weaken (by ugrow [])
  intro x y hx hy _ _
  ugrow [hs.lo, hs.diam x y hx hy]

end Cube

theorem Mass.product (hf : Mass s f A) {t : Hy (Finset J)} {g : Hy (J → ℝ)}
    (hg : Mass t g B) :
    Mass (s ×ˢ t) (fun i => f i.1 * g i.2) (A * B) := by
  have : Ev (total (s ×ˢ t) (fun i => f i.1 * g i.2) = total s f * total t g) := by
    apply Ev.of_forall
    intro
    simp only [total, Finset.sum_product, abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  unfold Mass
  ugrow [this, hf.bound, hg.bound]

theorem Mass.shift {s : Hy (Finset ℤ)}
    (h : ∀ i j : Hy ℤ, Ev (i ∈ s) → Ev (j ∈ s) → (i : ℝ) - j ≲[coarse] 1)
    (c : Hy ℝ) :
    Mass s (fun i => (1 + |(i : ℝ) - c|)⁻¹) 1 := by
  apply line (fun i => i)
  · apply Ev.of_forall; intro; exact Set.injOn_id _
  · intro i j hi hj he
    refine ⟨h i j hi hj, ?_⟩
    have : Ev ((i : ℝ) - j = ((i : ℝ) - c) - ((j : ℝ) - c)) :=
      .of_forall (sub_sub_sub_cancel_right _ _ _).symm
    ugrow [this, he]

namespace Cube

variable {s : Hy (Finset (Λ 3))} {f : Hy (Λ 3 → ℝ)} {k : Hy ℝ}

theorem axis_shift (hs : Cube s k) (i : Hy (Fin 3)) (c : Hy ℝ) :
    Mass (image s (· i)) (fun n => (1 + |(n : ℝ) - c|)⁻¹) 1 := by
  apply Mass.shift
  intro a b ha hb
  obtain ⟨x, hx, ha⟩ := eimage ha
  obtain ⟨y, hy, hb⟩ := eimage hb
  have : Ev ((x i : ℝ) - y i = (a : ℝ) - b) := by
    filter_upwards [ha, hb] with _ ha hb
    rw [ha, hb]
  ugrow [this, hs.width i x y hx hy]

theorem plane (hs : Cube s k) (i : Hy (Fin 3))
    (h : ∀ x y : Hy (Λ 3), Ev (x ∈ s) → Ev (y ∈ s) →
      Ev (x i = y i) → Ev (|f x| ≤ |f y|) →
      f x * (1 + ‖freq x - freq y‖) ^ 2 ≲[faint] A) :
    Mass s f (k * A) := by
  apply hs.peel i
  intro t ht h1
  apply Mass.vac
  intro _ hx
  obtain ⟨y, hy, hm⟩ := pick_max (fun x => |f x|) hx
  have ax (d : Hy (Fin 3)) := (hs.subset ht).axis_shift d (y d)
  refine (((ax (i+1)).product (ax (i+2))).pull
    (fun x => (x (i+1), x (i+2))) ?maps ?inj).pay A ?point (by ugrow [])
  case point =>
    intro x hx
    have both : Ev (x ∈ s ∧ y ∈ s ∧ x i = y i) := by
      filter_upwards [ht, h1, hx, hy] with _ ht h1 hx hy
      exact ⟨ht hx, ht hy, h1 _ hx _ hy⟩
    have e := h x y both.left both.right.left both.right.right (hx.mp (hm.all x))
    ugrow [e, dist_index x y (i+1), dist_index x y (i+2)]
  case maps =>
    exact .of_forall fun _ hx => Finset.mem_product.mpr ⟨to_image _ hx, to_image _ hx⟩
  case inj =>
    filter_upwards [h1] with _ h1 x hx y hy e
    funext d
    rcases axes i d with he|he|he <;> rw [he]
    · exact h1 _ hx _ hy
    · exact (Prod.mk.inj e).1
    · exact (Prod.mk.inj e).2

end Cube

end Abstract

/-! ## Leaves, bands, packets

A leaf is an arbitrary subset of a ledger page. We will charge
estimates proportionally to the cost restricted to such a subset.

A band at width k has spatial frequency diameter ≲ k.
A packet also has a single component type.
-/

/-- Spatial lattice mode. -/
def zone (a : Note) : Λ 3 := space a.1

/-- Monetary cost of a leaf: square root of its share in squared fare. -/
def fee (C : Cell) (A : Ledger) (s : Finset Note) := rss s (credit C.R A.x)

variable [Request] [Design] [Scene]

structure Leaf (C : Hy Cell) (A : Hy Ledger) (s : Hy (Finset Note)) : Prop where
  base : BasicScale C
  high : High C A.p
  sub : Ev (s ⊆ A.page)

structure Band (C : Hy Cell) (k : Hy ℝ) (A : Hy Ledger) (s : Hy (Finset Note)) : Prop
    extends Leaf C A s where
  width : High C k
  below : k ≲[faint] A.p
  diam {a b : Hy Note} : Ev (a ∈ s) → Ev (b ∈ s) →
    ‖freq (zone a) - freq (zone b)‖ ≲[faint] k

structure Packet (C : Hy Cell) (k : Hy ℝ) (A : Hy Ledger) (s : Hy (Finset Note)) : Prop
    extends Band C k A s where
  pure : Ev (∀ a ∈ s, ∀ b ∈ s, a.2 = b.2)

variable {C : Hy Cell} {k : Hy ℝ} {A B : Hy Ledger} {s t : Hy (Finset Note)} {a b : Hy Note}

omit [Request] [Design] [Scene] in
theorem fee_subset (C : Hy Cell) (A : Hy Ledger) (ht : Ev (t ⊆ s)) :
    fee C A t ≲ fee C A s := by
  have : Ev (0 ≤ fee C A t ∧ fee C A t ≤ fee C A s) :=
    ht.mono fun h => ⟨rss_nonneg .., rss_subset h _⟩
  ugrow [this]

theorem fee_page (hc : BasicScale C) (A : Hy Ledger) : Ev (fee C A A.page = A.cost C) :=
  hc.radius.mono fun h => (fare_rss h.1.le ..).symm

theorem leaf_page (hc : BasicScale C) (A : Hy Ledger) (ha : High C A.p) :
    Leaf C A A.page :=
  ⟨hc, ha, .of_forall (by intro; exact Finset.Subset.refl _)⟩

namespace Leaf

theorem subset (hs : Leaf C A s) (ht : Ev (t ⊆ s)) : Leaf C A t :=
  ⟨hs.base, hs.high, by
    filter_upwards [ht, hs.sub] with _ h g
    exact h.trans g⟩

theorem mem (hs : Leaf C A s) (ha : Ev (a ∈ s)) : Ev (a ∈ A.page) :=
  (hs.sub.and ha).mono fun h => h.1 h.2

theorem size (hs : Leaf C A s) (ha : Ev (a ∈ s)) :
    ‖freq a.1‖ ≲ A.p := by
  have : Ev (‖freq a.1‖ ≤ 256 * A.p) := (hs.mem ha).mono fun h =>
    (norm_le_rad _).trans (modes_rad_bound (mem_notes.mp h).1)
  ugrow [this]

theorem zone_size (hs : Leaf C A s) (ha : Ev (a ∈ s)) :
    ‖freq (zone a)‖ ≲ A.p := by
  have : Ev (‖freq (zone a)‖ ≤ ‖freq a.1‖) := by
    apply Ev.of_forall
    intro
    rw [zone, ← freq_space]
    exact space_norm_le _
  ugrow [this, hs.size ha]

theorem visible (hs : Leaf C A s) (ha : Ev (a ∈ s))
    (hw : Ev (waveSign a.2 ≠ none)) :
    Ev (A.p ≤ rad (freq (zone a))) := by
  filter_upwards [hs.mem ha, hw] with _ h hw
  rw [zone, ← freq_space]
  exact (mem_notes.mp h).2 (Option.isSome_iff_ne_none.mpr hw)

theorem band (hs : Leaf C A s) : Band C A.p A s :=
  ⟨hs, hs.high, by ugrow [], fun ha hb => by vgrow [hs.zone_size ha, hs.zone_size hb]⟩

theorem d_min (hs : Leaf C A s) (a : Hy Note) :
    Ev (C.R⁻¹ ≤ A.d C.R a ∧ 1 ≤ A.d C.R a) := by
  have : Ev (C.R⁻¹ ≤ A.p) := by ugrow [hs.base.radius, hs.high.fast]
  filter_upwards [this, hs.high.fast.1, hs.base.radius] with _ h h1 hp
  cases e : waveSign a.2
  · simpa [Ledger.d, e] using And.intro h h1
  · have hd := massWeight_one_le hp.1 hp.2 a
    simp only [Ledger.d, massWeight, e] at hd ⊢
    exact ⟨le_add_of_nonneg_right (abs_nonneg _), hd⟩

theorem d_size (hs : Leaf C A s) (ha : Ev (a ∈ s)) : A.d C.R a ≲ A.p := by
  have hi : Ev (C.R⁻¹ ≤ A.p) := by ugrow [hs.base.radius, hs.high.fast]
  have : Ev (A.d C.R a ≤ 513 * A.p) := by
    filter_upwards [hi, hs.high.fast.1, hs.mem ha] with _ hi hp ha
    unfold Ledger.d
    split
    · linarith
    · exact massWeight_le hi hp ha
  ugrow [this, hs.d_min a]

theorem credit_eq (hs : Leaf C A s) (a : Hy Note) :
    Ev (credit C.R A.x a = √(A.d C.R a) * A.b a) := by
  filter_upwards [hs.high.fast.1] with _ hp
  cases e : waveSign a.2
  · simp only [credit, Ledger.d, Ledger.b, massWeight, e, Real.sqrt_one, one_mul]
    field_simp
  · simp only [credit, Ledger.d, Ledger.b, e]

theorem credits (hs : Leaf C A s) :
    Energy s (fun a => √(A.d C.R a) * A.b a) (fee C A s) :=
  (Energy.self s (credit C.R A.x)).dom fun a _ => by ugrow [hs.credit_eq a]

theorem energy (hs : Leaf C A s) : Energy s A.b (fee C A s * √C.R) := by
  apply (hs.credits.scale √C.R).dom
  intro a _
  ugrow [hs.base.radius, hs.d_min a]

/-- Frequency-label marginal version; only boundedly many types. -/
theorem marg_modes {f : Hy (Note → ℝ)} {F : Hy ℝ} (hf : Energy s f F) :
    Marg s Prod.fst f F := by
  apply Marg.cases_finite (·.2)
  intro i _
  refine Marg.of_inj (hf.subset ?_) ?_
  · apply Ev.of_forall; intro; exact strand_subset ..
  · apply Ev.of_forall
    intro _ x hx y hy he
    exact Prod.ext he ((mem_strand.mp hx).2.trans (mem_strand.mp hy).2.symm)

/-- Temporal gaps at fixed spatial frequency controlled by modulation. -/
theorem temporal (hs : Leaf C A s) (ha : Ev (a ∈ s)) (hb : Ev (b ∈ s))
    (hz : Ev (zone a = zone b ∧ a.2 = b.2)) :
    (a.1 0 : ℝ) - b.1 0 ≲ A.d C.R a + A.d C.R b := by
  by_cases hw : Ev (waveSign a.2 = none)
  · have : Ev (A.d C.R a = A.p) := by
      filter_upwards [hw] with _ hw
      simp [Ledger.d, hw]
    vgrow [this, dist_index a.1 b.1 0, hs.size ha, hs.size hb, hs.d_min a, hs.d_min b]
  · have : Ev (|2 * Real.pi * ((a.1 0 : ℝ) - b.1 0)| ≤
        A.d C.R a + A.d C.R b) := by
      filter_upwards [ev_not.mpr hw, hz, hs.base.radius] with _ hw hz hp
      cases e : waveSign a.2 with
      | none => exact (hw e).elim
      | some σ =>
        have he : 2 * Real.pi * ((a.1 0 : ℝ) - b.1 0) =
            defect σ (freq a.1) - defect σ (freq b.1) := by
          rw [mul_sub, defect, defect, freq_space, freq_space,
            show space a.1 = space b.1 from hz.1, freq_apply, freq_apply]
          ring
        rw [he]
        simp only [Ledger.d, massWeight, ← hz.2, e]
        apply (abs_sub _ _).trans
        gcongr <;> exact le_add_of_nonneg_left (inv_nonneg.mpr hp.1.le)
    ugrow [this, Real.pi_pos]

theorem temporal_cost (hs : Leaf C A s) (z : Hy (Λ 3)) :
    Mass (strand s zone z) (fun a => (A.d C.R a)⁻¹) 1 := by
  apply Mass.cases_finite (·.2)
  intro i _
  apply Mass.line (fun a => a.1 0)
  · apply Ev.of_forall
    intro _ a ha b hb he
    obtain ⟨ha, ia⟩ := mem_strand.mp ha
    obtain ⟨hb, ib⟩ := mem_strand.mp hb
    refine Prod.ext ?_ (ia.trans ib.symm)
    funext d
    refine Fin.cases he (fun j => ?_) d
    exact congrFun ((mem_strand.mp ha).2.trans (mem_strand.mp hb).2.symm) j
  · intro a b ha hb hf
    obtain ⟨ha, ia⟩ := estrand ha
    obtain ⟨hb, ib⟩ := estrand hb
    obtain ⟨ha, za⟩ := estrand ha
    obtain ⟨hb, zb⟩ := estrand hb
    have hz : Ev (zone a = zone b ∧ a.2 = b.2) := by
      filter_upwards [za, zb, ia, ib] with _ za zb ia ib
      exact ⟨za.trans zb.symm, ia.trans ib.symm⟩
    have ht := hs.temporal ha hb hz
    constructor
    · ugrow [ht, hs.d_size ha, hs.d_size hb, (high_span hs.base hs.high).hi]
    · ugrow [ht, hf, hs.d_min a, hs.d_min b]

theorem spatial (hs : Leaf C A s) : Marg s zone A.b (fee C A s) := by
  have e (z : Hy (Λ 3)) : Energy (strand s zone z) (fun a => (√(A.d C.R a))⁻¹) 1 := by
    refine Energy.iff_sq.mpr ((hs.temporal_cost z).pay 1 ?_ (by ugrow []))
    intro a _
    ugrow []
  refine ((Marg.cs hs.credits (fun z _ => e z)).weaken ?_).dom ?_
  · ugrow []
  · intro a _
    ugrow [hs.d_min a]

end Leaf

namespace Band

theorem cube (hs : Band C k A s) : Cube (image s zone) k := by
  refine ⟨high_span hs.base hs.width, ?_⟩
  intro x y hx hy
  obtain ⟨a, ha, ea⟩ := eimage hx
  obtain ⟨b, hb, eb⟩ := eimage hy
  have : Ev (‖freq x - freq y‖ = ‖freq (zone a) - freq (zone b)‖) :=
    (ea.and eb).mono (by intro _ e; rw [e.1, e.2])
  ugrow [this, hs.diam ha hb]

theorem mod_cost (hs : Band C k A s) :
    Mass s (fun a => (A.d C.R a)⁻¹) (k ^ 3) :=
  hs.cube.count.project_image fun z _ => hs.toLeaf.temporal_cost z

theorem subset (hs : Band C k A s) (ht : Ev (t ⊆ s)) : Band C k A t :=
  ⟨hs.toLeaf.subset ht, hs.width, hs.below, fun ha hb =>
    hs.diam ((ht.and ha).mono fun e => e.1 e.2) ((ht.and hb).mono fun e => e.1 e.2)⟩

theorem packet (hs : Band C k A s) (i : Hy LeafIx) :
    Packet C k A (strand s Prod.snd i) := by
  refine ⟨hs.subset ?_, ?_⟩
  · apply Ev.of_forall; intro; exact strand_subset ..
  · exact .of_forall fun _ hx _ hy =>
      (mem_strand.mp hx).2.trans (mem_strand.mp hy).2.symm

end Band

theorem Packet.inj (hs : Packet C k A s) : Ev (Set.InjOn Prod.fst (s : Set Note)) := by
  filter_upwards [hs.pure] with _ h x hx y hy he
  exact Prod.ext he (h _ hx _ hy)

/-! ## Matching packets

A typical summation contains two slots with a constraint that their
spatial frequencies nearly cancel. This lets us reduce to packets.
-/

private def bin (k : ℝ) (a : Note) : Λ 3 :=
  fun i => ⌊(freq (zone a) i) / (k * (2 * Real.pi))⌋

omit [Request] [Design] [Scene] in
private theorem bin_bound' {k : ℝ} (hk : 0 < k) (a : Note) :
    ‖freq (zone a) - k • freq (bin k a)‖ ≤ k * (2 * Real.pi) := by
  have hp : 0 < k * (2 * Real.pi) := by positivity
  rw [pi_norm_le_iff_of_nonneg hp.le]
  intro i
  let x := freq (zone a) i
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, freq_apply (bin _ _), Real.norm_eq_abs]
  have h₁ : (bin k a i : ℝ) ≤ x / (k * (2 * Real.pi)) := Int.floor_le _
  have h₂ : x / (k * (2 * Real.pi)) < (bin k a i : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  rw [abs_le]
  constructor <;> linarith

private theorem bin_bound (hk : High C k) (a : Hy Note) :
    ‖freq (zone a) - k • freq (bin k a)‖ ≲ k := by
  have : Ev (‖freq (zone a) - k • freq (bin k a)‖ ≤ k * (2 * Real.pi)) :=
    hk.fast.1.mono fun hk => bin_bound' (one_pos.trans_le hk) a
  ugrow [this]

private theorem bin_band (hs : Leaf C A s) (hk : High C k)
    (hp : k ≲[faint] A.p) (j : Hy (Λ 3)) :
    Band C k A (strand s (bin k) j) := by
  refine ⟨hs.subset ?_, hk, hp, ?_⟩
  · apply Ev.of_forall; intro; exact strand_subset ..
  · intro a b ha hb
    have : Ev (freq (zone a) - freq (zone b) = (freq (zone a) - k • freq (bin k a)) -
        (freq (zone b) - k • freq (bin k b))) := by
      filter_upwards [(estrand ha).2, (estrand hb).2] with _ ea eb
      rw [ea, eb, sub_sub_sub_cancel_right]
    vgrow [this, bin_bound hk a, bin_bound hk b]

private theorem bin_fee (C : Hy Cell) (A : Hy Ledger) (s : Hy (Finset Note))
    (k : Hy ℝ) (u : Hy (Finset (Λ 3))) :
    Energy u (fun j => fee C A (strand s (bin k) j)) (fee C A s) := by
  classical
  have hu : Ev (u ⊆ u ∪ image s (bin k)) := by
    apply Ev.of_forall; intro; exact Finset.subset_union_left
  apply Energy.subset _ hu
  exact (Energy.self s (credit C.R A.x)).strands _ (.of_forall fun i hi =>
    Finset.mem_union_right _ (to_image _ hi))

variable {I : Type} {u : Hy (Finset I)} {f : Hy (I → ℝ)}

private theorem offset_cube (hk : High C k) (p q : Hy (I → Note))
    (h : ∀ i : Hy I, Ev (i ∈ u) → ‖freq (zone (p i)) + freq (zone (q i))‖ ≲[faint] k) :
    Cube (image u (fun i => bin k (p i) + bin k (q i))) 1 := by
  have bd (x : Hy (Λ 3)) (hx : Ev (x ∈ image u (fun i => bin k (p i) + bin k (q i)))) :
      ‖freq x‖ ≲[faint] 1 := by
    obtain ⟨i, hi, e⟩ := eimage hx
    have : Ev (k • freq x = (freq (zone (p i)) + freq (zone (q i))) -
        ((freq (zone (p i)) - k • freq (bin k (p i))) +
        (freq (zone (q i)) - k • freq (bin k (q i))))) := by
      filter_upwards [e] with _ e
      rw [← e, freq_add, smul_add]
      abel
    vgrow [this, h i hi, bin_bound hk (p i), bin_bound hk (q i), hk.fast.1]
  exact ⟨.one, fun x y hx hy => by vgrow [bd x hx, bd y hy]⟩

/-- In an absolute-sum estimate, reduce from a band to a packet. -/
theorem Mass.packet (hs : Band C k A s) (p : Hy (I → Note))
    (hp : Ev (∀ i ∈ u, p i ∈ s)) (D : Hy ℝ)
    (h : ∀ (u' : Hy (Finset I)) (s' : Hy (Finset Note)), Ev (u' ⊆ u) →
        Packet C k A s' → Ev (∀ i ∈ u', p i ∈ s') → Mass u' f (fee C A s' * D)) :
    Mass u f (fee C A s * D) := by
  apply Mass.cases_finite (fun i => (p i).2)
  intro j _
  refine (h _ _ ?_ (hs.packet j) ?_).weaken ?_
  · apply Ev.of_forall; intro; exact strand_subset ..
  · filter_upwards [hp] with _ hp i hi
    obtain ⟨hi, e⟩ := mem_strand.mp hi
    exact mem_strand.mpr ⟨hp _ hi, e⟩
  · have : Ev (strand s Prod.snd j ⊆ s) := by
      apply Ev.of_forall; intro; exact strand_subset ..
    ugrow [fee_subset C A this]

omit [Request] [Design] [Scene] in
theorem through {I J : Type} {u u' : Hy (Finset I)} {s : Hy (Finset J)} {p : Hy (I → J)}
    (hu : Ev (u' ⊆ u)) (hp : Ev (∀ i ∈ u, p i ∈ s)) : Ev (∀ i ∈ u', p i ∈ s) :=
  (hu.and hp).mono fun h i hi => h.2 i (h.1 hi)

omit [Request] [Design] [Scene] in
theorem chain {u' u'' : Hy (Finset I)} (h : Ev (u' ⊆ u)) (h' : Ev (u'' ⊆ u')) :
    Ev (u'' ⊆ u) := by
  filter_upwards [h, h'] with _ h h'
  exact h'.trans h

/-- In an absolute-sum estimate, reduce matched leaves to packets. -/
theorem Mass.matching (hk : High C k) (hs : Leaf C A s) (ht : Leaf C B t)
    (ha : k ≲[faint] A.p) (hb : k ≲[faint] B.p) (p q : Hy (I → Note))
    (hp : Ev (∀ i ∈ u, p i ∈ s)) (hq : Ev (∀ i ∈ u, q i ∈ t))
    (h : ∀ i : Hy I, Ev (i ∈ u) → ‖freq (zone (p i)) + freq (zone (q i))‖ ≲[faint] k)
    (D : Hy ℝ)
    (pay : ∀ (u' : Hy (Finset I)) (s' t' : Hy (Finset Note)), Ev (u' ⊆ u) →
        Packet C k A s' → Packet C k B t' →
        Ev (∀ i ∈ u', p i ∈ s') → Ev (∀ i ∈ u', q i ∈ t') →
        Mass u' f (fee C A s' * fee C B t' * D)) :
    Mass u f (fee C A s * fee C B t * D) := by
  have band_pay (u' : Hy (Finset I)) (s' t' : Hy (Finset Note)) (hu : Ev (u' ⊆ u))
      (hA : Band C k A s') (hB : Band C k B t')
      (hp : Ev (∀ i ∈ u', p i ∈ s')) (hq : Ev (∀ i ∈ u', q i ∈ t')) :
      Mass u' f (fee C A s' * fee C B t' * D) := by
    refine (packet hA p hp (fee C B t' * D) ?_).weaken (by ugrow [])
    intro u₀ s₀ h₀ hs₀ hp₀
    refine (packet hB q (through h₀ hq) (fee C A s₀ * D) ?_).weaken (by ugrow [])
    intro u₁ t₁ h₁ ht₁ hq₁
    exact (pay u₁ _ _ (chain (chain hu h₀) h₁) hs₀ ht₁ (through h₁ hp₀) hq₁).weaken (by ugrow [])
  let l : Hy (I → Λ 3) := fun i => bin k (p i)
  let r : Hy (I → Λ 3) := fun i => l i + bin k (q i)
  have hr : Cube (image u r) 1 := offset_cube hk p q h
  refine ((hr.count.scale (fee C A s * fee C B t * D)).project_image ?_).weaken (by ugrow [])
  intro x _
  let u₀ : Hy (Finset I) := strand u r x
  let w : Hy (Finset (Λ 3)) := image u₀ l
  have a := bin_fee C A s k w
  have b : Energy w (fun j => fee C B (strand t (bin k) (x - j))) (fee C B t) := by
    refine (bin_fee C B t k (image w (x - ·))).pull (x - ·)
      (.of_forall fun j => to_image _) ?_
    apply Ev.of_forall
    intro
    exact sub_right_injective.injOn
  refine (((a.test b).scale D).project_image ?_).weaken (by ugrow [])
  intro j _
  apply band_pay _ _ _ _ (bin_band hs hk ha j) (bin_band ht hk hb (x-j))
  · filter_upwards [hp] with _ hp i hi
    obtain ⟨hi, e⟩ := mem_strand.mp hi
    exact mem_strand.mpr ⟨hp i (mem_strand.mp hi).1, e⟩
  · filter_upwards [hq] with _ hq i hi
    obtain ⟨hi, e⟩ := mem_strand.mp hi
    obtain ⟨hi, e'⟩ := mem_strand.mp hi
    refine mem_strand.mpr ⟨hq i hi, ?_⟩
    rw [← e, ← e']
    exact (add_sub_cancel_left (l i) _).symm
  · apply Ev.of_forall
    intro
    exact (strand_subset ..).trans (strand_subset ..)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.Sound
