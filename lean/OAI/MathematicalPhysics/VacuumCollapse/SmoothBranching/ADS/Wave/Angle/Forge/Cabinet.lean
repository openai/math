module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Forge.Transmission
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Sample
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.LatticeFace
import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMerge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTropic

/-!
# The angular solver

Internal proof for angular synthesis (ADS `isynth`).
The scores in a cabinet are functions of tape index and direction;
we want them to be spectral polynomials subject to a simple size constraint.
We parameterize a sufficient class of such scores liftably over a compact index.
This will let us do contractive inversion exactly over K (no sequential limit).

* General compact contraction mechanism.
* Keeping a rich supply of scores in a compact family.
* Specific tuning step.
* Solving, even in families.
* Reading a fixed point.
* Return to the two schedules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Forge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped ZoomCalc.ZMove.Side ZoomCalc.ZRead KArith

section
open scoped ZoomCalc.ZMerge
open ZoomCalc

/-! ## Peaks on compact sets -/

def peak [Zoom] {X : Type} (D : Set X) (f : X → K) : K :=
  open Classical in
    if h : ∃ a, IsGreatest (f '' D) a then h.choose else 0

section
variable [Zoom] [GenericTheory]
variable {X R A B : Type} [Reps X R] [Reps A B] {D : Set X} {U : Set A}

theorem peak_top (c : CompactZ D) (n : D.Nonempty) {f : X → K} (l : LiftsOn f D) :
    IsGreatest (f '' D) (peak D f) := by
  obtain ⟨x, hx, d⟩ := c.exists_isMaxOn n l
  have h : ∃ a, IsGreatest (f '' D) a :=
    ⟨f x, Set.mem_image_of_mem _ hx, by rintro _ ⟨y, hy, rfl⟩; exact d hy⟩
  rw [peak, dite_eq_left h]
  exact h.choose_spec

theorem peak_lifts (c : CompactZ D) (n : D.Nonempty) {f : A → X → K}
    (l : LiftsOn (fun p => f p.1 p.2) (U ×ˢ D)) :
    LiftsOn (fun a => peak D (f a)) U :=
  LiftsOn.maxOn l c fun a ha => peak_top c n (by zread [l]; zside [ha])

/-- Every step's result is representable again using some cabinet
index; step contracts **in the result**, not necessarily in the index.
Find exact fixed points and ensure liftability of the result even
though we make no effort to lift the selected index. -/
theorem tighten {Y Q : Type} [Reps Y Q] {V : Set Y}
    (c : CompactZ D) (n : D.Nonempty) (ca : CompactZ U) (na : U.Nonempty)
    (score : A → X → K) (step : Y → A → X → K)
    (l : LiftsOn (fun p => score p.1 p.2) (U ×ˢ D))
    (m : LiftsOn (fun p => step p.1 p.2.1 p.2.2) (V ×ˢ U ×ˢ D))
    (closed : ∀ y ∈ V, ∀ a ∈ U, ∃ b ∈ U, ∀ x ∈ D, score b x = step y a x)
    (contract : ∀ y ∈ V, ∀ a ∈ U, ∀ b ∈ U, ∀ t : K, 0 < t →
      (∀ x ∈ D, |score a x - score b x| ≤ t) →
      ∀ x ∈ D, |step y a x - step y b x| ≤ t/2) :
    ∃ index : Y → A, Set.MapsTo index V U ∧
      (∀ y ∈ V, ∀ x ∈ D, score (index y) x = step y (index y) x) ∧
      LiftsOn (fun p => score (index p.1) p.2) (V ×ˢ D) := by
  let err y a := peak D (fun x => |score a x - step y a x|)
  have el : LiftsOn (fun p => err p.1 p.2) (V ×ˢ U) :=
    peak_lifts c n (by zread [l, m] <;> zside)
  have spec {y} (hy : y ∈ V) {a} (ha : a ∈ U) :
      IsGreatest ((fun x => |score a x - step y a x|) '' D) (err y a) :=
    peak_top c n (by zread [l, m] <;> zside [hy, ha])
  have bd {y} (hy : y ∈ V) {a} (ha : a ∈ U) {x} (hx : x ∈ D) :
      |score a x - step y a x| ≤ err y a :=
    (spec hy ha).2 ⟨_, hx, rfl⟩
  have ex (y) (hy : y ∈ V) : ∃ a ∈ U, err y a = 0 := by
    obtain ⟨a, ha, d⟩ := ca.exists_isMinOn na (f := err y) (by zread [el]; zside [hy])
    refine ⟨a, ha, le_antisymm (le_of_not_gt fun pos => ?_)
      ((abs_nonneg _).trans (bd hy ha n.some_mem))⟩
    obtain ⟨b, hb, h⟩ := closed y hy a ha
    obtain ⟨x, hx, e⟩ := (spec hy hb).1
    have v := contract y hy a ha b hb _ pos
      (fun z hz => by rw [h z hz]; exact bd hy ha hz) x hx
    rw [← h x hx] at v
    dsimp only at e
    exact (half_lt_self pos).not_ge ((d hb).trans (e.symm.trans_le v))
  have : Nonempty A := ⟨na.some⟩
  choose! i mem z using ex
  have fixed (y) (hy : y ∈ V) (x) (hx : x ∈ D) :
      score (i y) x = step y (i y) x :=
    sub_eq_zero.mp (abs_nonpos_iff.mp ((bd hy (mem y hy) hx).trans_eq (z y hy)))
  refine ⟨i, mem, fixed, LiftsOn.maxOn (f := fun p a => score a p.2 - 2 * err p.1 a)
    (by unfold Function.uncurry; zread [l, el] <;> zside) ca ?_⟩
  rintro ⟨y, x⟩ ⟨hy, hx⟩
  refine ⟨⟨i y, mem y hy, by simp [z y hy]⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨u, hu, d⟩ := c.exists_isMaxOn n (f := fun x => |score a x - score (i y) x|)
    (by zread [l] <;> zside [ha, mem y hy])
  have g : score a x - score (i y) x ≤ |score a u - score (i y) u| :=
    (le_abs_self _).trans (d hx)
  change score a x - 2 * err y a ≤ score (i y) x
  rcases LE.le.eq_or_lt (abs_nonneg (score a u - score (i y) u)) with e|p
  · karith [g, e, (abs_nonneg _).trans (bd hy ha hx)]
  · have v := contract y hy a ha (i y) (mem y hy) _ p (fun _ hx => d hx) u hu
    rw [← fixed y hy u hu] at v
    karith [g, abs_sub_le (score a u) (step y a u) (score (i y) u), v, bd hy ha hu]

end

section
open Ultra
variable {R S : Type}

-- quotient germ of raw data, with exact reading

def inkSetoid (R : Type) : Setoid (Hy R) where
  r x y := Ev (x = y)
  iseqv := ⟨fun _ => .of_forall rfl,
    fun h => h.mono fun e => e.symm, fun h g => (h.and g).mono fun p => p.1.trans p.2⟩

def Ink (R : Type) := Quotient (inkSetoid R)

namespace Ink

def of (x : Hy R) : Ink R := Quotient.mk _ x

instance : Reps (Ink R) R where
  Reads a x := of x = a
  exists_reads a := ⟨_, Quotient.out_eq a⟩
  unique h g := h.symm.trans g
  congr h e := (Quotient.sound e).symm.trans h

theorem eq {a : Ink R} {x y : Hy R} (h : Reads a x) (g : Reads a y) : Ev (x = y) :=
  Quotient.exact (h.trans g.symm)

theorem full : CompactZ (Set.univ : Set (Ink R)) :=
  ⟨Set.univ, fun {x} _ => ⟨of x, Set.mem_univ _, rfl⟩,
    fun {a} _ => ⟨_, .of_forall (Set.mem_univ _), Reads.rep a⟩⟩

variable {X : Type} [Reps X R] {D : Set X}

/-- Present compact set as image of raw germs. -/
theorem resolve (c : CompactZ D) (n : D.Nonempty) :
    ∃ (U : Set (Ink R)) (pt : Ink R → X),
      CompactZ U ∧ U.Nonempty ∧ pt '' U = D ∧ LiftsOn pt U := by
  obtain ⟨T, t⟩ := c
  let U := {a : Ink R | ∃ x : Hy R, Ev (x ∈ T) ∧ Reads a x}
  have u : CompactZ U :=
    ⟨T, fun {x} e => ⟨of x, ⟨x, e, rfl⟩, rfl⟩, fun h => h⟩
  have : Nonempty X := ⟨n.some⟩
  have g : ∀ a ∈ U, ∃ b ∈ D, ∀ x : Hy R, Reads a x → Reads b x := by
    rintro a ⟨y, e, h⟩
    obtain ⟨b, hb, d⟩ := t.sound e
    exact ⟨b, hb, fun _ r => d.congr (eq h r)⟩
  choose! pt mem d using g
  have e : pt '' U = D := by
    apply Set.Subset.antisymm
    · rintro _ ⟨a, h, rfl⟩; exact mem _ h
    · intro b hb
      obtain ⟨x, e, r⟩ := t.complete hb
      have h : of x ∈ U := ⟨x, e, rfl⟩
      exact ⟨_, h, (d _ h x rfl).uniq r⟩
  exact ⟨U, pt, u, Set.image_nonempty.mp (e.symm ▸ n), e, fun x => x,
    fun {a} ha {x} => d a ha x⟩

variable [Zoom]

def sample (a : Ink (R → ℝ)) (x : Ink R) : K :=
  K.of (max (-1) (min (rep a (rep x)) 1))

theorem reads_sample {a : Ink (R → ℝ)} {x : Ink R} {f : Hy (R → ℝ)} {z : Hy R}
    (r : Reads a f) (s : Reads x z) :
    Reads (sample a x) (max (-1) (min (f z) 1)) := by
  unfold sample
  apply Reads.congr (Moderate.reads _)
  · exact ((eq (Reads.rep a) r).and (eq (Reads.rep x) s)).mono fun e => by rw [e.1, e.2]
  · refine moderate_iff.mpr ⟨0, .of_forall ?_⟩
    intro
    rw [stepR_zero]
    exact abs_le.mpr ⟨le_max_left .., max_le (by norm_num) (min_le_right ..)⟩

theorem lifts_sample : Lifts (fun p : Ink (R → ℝ) × Ink R => sample p.1 p.2) := by
  zread [@reads_sample]

theorem capture {U : Set (Ink R)} {f : Ink R → K} (l : LiftsOn f U)
    (b : ∀ x ∈ U, |f x| ≤ 1) : ∃ a, ∀ x ∈ U, sample a x = f x := by
  obtain ⟨g, m⟩ := l
  refine ⟨of g, fun x hx => ?_⟩
  have r := m hx (Reads.rep x)
  have s : Reads (of g) g := rfl
  obtain ⟨lo, hi⟩ := abs_le.mp (b x hx)
  have h := (reads_sample s (Reads.rep x)).uniq (Reads.one.neg.max (r.min .one))
  rwa [min_eq_left hi, max_eq_right lo] at h

variable [GenericTheory]

/-- Blanket of scores parameterized by ink.

Heuristically, label points of D by (clipped) ink, then output
the upper envelope after subtracting a penalty (`d`). To work for
all germs, even those who wouldn't respect point-identifications,
label points on the resolved space instead (a compact space
of germs). This family captures the unit scores that are liftable
and penalized-Lipschitz on D. -/
theorem blanket (c : CompactZ D) (n : D.Nonempty) (d : X → X → K)
    (w : LiftsOn (fun p => d p.1 p.2) (D ×ˢ D)) (z : ∀ x ∈ D, d x x = 0) :
    ∃ F : Ink (R → ℝ) → X → K, LiftsOn (fun p => F p.1 p.2) (Set.univ ×ˢ D) ∧
      ∀ f : X → K, LiftsOn f D → (∀ x ∈ D, |f x| ≤ 1) →
        (∀ x ∈ D, ∀ y ∈ D, f x - f y ≤ d x y) →
        ∃ a, Set.EqOn (F a) f D := by
  obtain ⟨U, pt, v, ne, e, l⟩ := resolve c n
  have h : Set.MapsTo pt U D := e ▸ Set.mapsTo_image ..
  refine ⟨fun a y => peak U (fun x => sample a x - d (pt x) y),
    peak_lifts v ne (by zread [l, w, lifts_sample (R:=R)] <;> zside [h]), ?_⟩
  intro f m b lip
  obtain ⟨a, g⟩ := capture (f := fun x => f (pt x)) (m.comp l h) (fun _ hx => b _ (h hx))
  refine ⟨a, fun y hy => ?_⟩
  have top := peak_top v ne (f := fun x => sample a x - d (pt x) y)
    (by zread [l, w, lifts_sample (R:=R)]; zside [h, hy])
  apply top.unique
  constructor
  · obtain ⟨x, hx, rfl⟩ := e.symm ▸ hy
    exact ⟨x, hx, by dsimp only; rw [g _ hx, z _ hy, sub_zero]⟩
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only; rw [g _ hx]; karith [lip _ (h hx) _ hy]

end Ink
end

/-! ## The cabinet for a synthesis plan -/

namespace Plan

variable [Request] [Design] [Block] (P : Plan)

abbrev fieldSet := P.tape.set ×ˢ (Set.univ : Set KS2)

/-- Acceptable score. -/
structure Score (h : K → KS2 → K) : Prop where
  lifts : LiftsOn (fun p => h p.1 p.2) P.fieldSet
  note (i : K) : i ∈ P.tape.set → Note (P.n i) (h i)

/-- Even narrower support. -/
def narrow (i b : K) := Leg b ∧ b ≤ 2*P.n i

structure TightScore (h : K → KS2 → K) : Prop extends P.Score h where
  thin (i : K) : i ∈ P.tape.set → Thin (P.narrow i) (h i)

def barrier (x y : K × KS2) :=
  2*|x.1-y.1| + mon (-20)*Cart.size (x.2.1-y.2.1)

theorem inhabited_field : P.fieldSet.Nonempty := ⟨(0, north), P.zero, Set.mem_univ _⟩

variable [GenericTheory]

theorem barrier_lifts : Lifts (fun p : (K × KS2) × K × KS2 => barrier p.1 p.2) := by
  unfold barrier
  zread [@Reads.ksph_val, Cart.lifts_size (A := KV 3)]

theorem barrier_self (x : K × KS2) : barrier x x = 0 := by simp [barrier, Cart.size_zero]

variable [IntegrationTheory] [KS2.Peter] [KBridgeTheory]

omit [KS2.Peter] in
theorem compact_field : CompactZ P.fieldSet :=
  P.tape.compact_set.prod kProb2.compact_set

theorem Score.bound {h : K → KS2 → K} (s : P.Score h) :
    ∀ x ∈ P.fieldSet, ∀ y ∈ P.fieldSet, h x.1 x.2 - h y.1 y.2 ≤ barrier x y := by
  rintro ⟨i, x⟩ ⟨hi, _⟩ ⟨j, y⟩ ⟨hj, _⟩
  have p := s.note i hi
  have d := Cart.size_nonneg (x.1-y.1)
  simp only [barrier]
  by_cases k : i = j
  · subst j
    rw [sub_self, abs_zero, mul_zero, zero_add]
    by_cases z : Cart.size (x.1-y.1) = 0
    · rw [z, Subtype.ext (sub_eq_zero.mp (Cart.size_eq_zero.mp z)), sub_self, mul_zero]
    obtain ⟨_, e⟩ := exists_exact z
    zprice +sign [d, e, (plays_stock (P.n_scale hi) p.plays).osc p.price
      (Cart.price_size.mp e.price)]
  · have v : 1 ≤ |i-j| := le_of_not_gt fun lt => k (sub_eq_zero.mp (int_small
      ((mem_chanZ.mp hi).1.sub (mem_chanZ.mp hj).1) lt))
    karith [(abs_le.mp (p.vol x)).2, (abs_le.mp ((s.note j hj).vol y)).1,
      v, mon_pos (-20) * d]

def sleeve (i b : K) :=
  cut (b/(2*P.n i)) * tap b * KS2.legendre b 0

section
omit [IntegrationTheory] [GenericTheory] [KBridgeTheory]

theorem lifts_sleeve :
    LiftsOn (fun p => P.sleeve p.1 p.2) (P.tape.set ×ˢ rack.set) := by
  unfold sleeve; zread [lifts_cut, lifts_tap, lifts_legendre, P.lifts_n]
  · zside
  · exact fun _ h => mul_ne_zero (by norm_num) (P.np h.1).ne'
  · zside
  · exact fun _ h => ⟨h.2, by constructor <;> norm_num⟩

variable {i b : K}

theorem sleeve_lifts (hi : i ∈ P.tape.set) : LiftsOn (P.sleeve i) rack.set := by
  zread [P.lifts_sleeve]; zside [hi]

theorem sleeve_supp (hi : i ∈ P.tape.set) (h : P.sleeve i b ≠ 0) :
    Range (P.n i) b := by
  have g := left_ne_zero_of_mul h
  refine ⟨tap_leg (right_ne_zero_of_mul g), le_of_not_gt fun v =>
    left_ne_zero_of_mul g (cut_high ((le_div_iff₀ ?_).mpr ?_))⟩
  · karith [P.np hi]
  · karith [v]

theorem sleeve_one (hi : i ∈ P.tape.set) (hb : b ∈ rack.set) (h : P.narrow i b) :
    P.sleeve i b = 1 := by
  rw [sleeve, cut_low ((div_le_one (by karith [P.np hi])).mpr h.2), one_mul, tap]
  exact inv_mul_cancel₀ (legendre_on hb h.1)

end

abbrev Pen := Ink (Raw (K × KS2) → ℝ)

/-- Filter the blanket scores into the permitted band using `sleeve`;
clip radially. We claim this represents all tight scores. Indeed, our
penalty `barrier` is generous enough by spectral support, so we can
represent them in the blanket, and they are fixed in this filtering
and clipping. -/
theorem cabinet :
    ∃ G : Pen → K → KS2 → K,
      LiftsOn (fun p => G p.1 p.2.1 p.2.2) (Set.univ ×ˢ P.fieldSet) ∧
      (∀ a, P.Score (G a)) ∧
      ∀ h, P.TightScore h → ∃ a, ∀ i ∈ P.tape.set, G a i = h i := by
  obtain ⟨F, l, c⟩ := Ink.blanket P.compact_field P.inhabited_field barrier
    (by zread [barrier_lifts]) (fun _ _ => barrier_self _)
  let A (a : Pen) (i) := filterBy (P.sleeve i) (fun x => F a (i, x))
  have al : LiftsOn (fun p => A p.1 p.2.1 p.2.2) (Set.univ ×ˢ P.fieldSet) := by
    have g := lifts_filter_arg (s := Set.univ ×ˢ P.tape.set) (a := fun p => P.sleeve p.2)
      (f := fun p x => F p.1 (p.2, x))
      (by zread [P.lifts_sleeve]; zside)
      (by zread [l]; zside)
    unfold A; zread [g]; zside
  let M a := peak P.fieldSet (fun p => |A a p.1 p.2|)
  have mt a := peak_top P.compact_field P.inhabited_field (f := fun p => |A a p.1 p.2|)
    (by zread [al]; zside)
  have ml : LiftsOn M Set.univ :=
    peak_lifts P.compact_field P.inhabited_field (by zread [al])
  have pos a : 0 < max 1 (M a) := one_pos.trans_le (le_max_left ..)
  let G a i := (max 1 (M a))⁻¹ • A a i
  have gl : LiftsOn (fun p => G p.1 p.2.1 p.2.2) (Set.univ ×ˢ P.fieldSet) := by
    simp only [G, Pi.smul_apply, smul_eq_mul]
    zread [al, ml]
    exact fun _ _ => (pos _).ne'
  refine ⟨G, gl, fun a => ⟨by zread [gl]; zside, fun i hi => ?_⟩, ?_⟩
  · have h : Plays (P.n i) (A a i) :=
      thin_filter (P.sleeve_lifts hi) (by zread [l]; zside [hi])
        (fun _ _ z _ => P.sleeve_supp hi z)
    refine ⟨h.smul _, fun x => ?_⟩
    have v : |A a i x| ≤ M a := (mt a).2 ⟨(i, x), ⟨hi, Set.mem_univ _⟩, rfl⟩
    unfold G; rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr (pos a)),
      ← div_eq_inv_mul]
    exact (div_le_one (pos a)).mpr (v.trans (le_max_right ..))
  · intro h s
    obtain ⟨a, e⟩ := c _ s.lifts (fun p hp => (s.note _ hp.1).vol _) (s.toScore.bound P)
    have eq (i) (hi : i ∈ P.tape.set) : A a i = h i := by
      have d : (fun x => F a (i, x)) = h i :=
        funext fun x => @e (i, x) ⟨hi, Set.mem_univ _⟩
      unfold A; rw [d]
      exact filter_fixed (P.sleeve_lifts hi) (plays_stock (P.n_scale hi) (s.note i hi).plays)
        fun _ hb z => P.sleeve_one hi hb ((s.thin i hi).support (label hb) z)
    have b : M a ≤ 1 := by
      obtain ⟨p, hp, g⟩ := (mt a).1
      refine g.symm.trans_le ?_
      dsimp only; rw [eq _ hp.1]; exact (s.note _ hp.1).vol _
    exact ⟨a, fun i hi => by unfold G; rw [max_eq_left b, inv_one, one_smul, eq i hi]⟩

end Plan
namespace Plan

/-! ## The tuning step

Scores normalized to size one. For each tape index we play the
score at nodes, multiplied by twice the weight. We compare total
channel output to two references: the target, and an ideal rendering
which, after applying our approximate parametrix, would recover the
sum of weighted scores through the corresponding angular slicer.

Thus in the update, each channel is charged only for the gap from
ideal. We recenter to enforce a tally and/or positivity. This only
adds constants, so at a fixed point the update equation can be summed
to recover the desired modes.
-/

attribute [local zread] ZMerge.reads_sum

variable [Request] [Design] [Block] (P : Plan)

abbrev Tape := K → KS2 → K

def loud (i : K) := 2 * P.W i

/-- Baseline for the constant part. -/
def tone (i : K) := if P.sat i then 1/2 else if P.repair then 0 else (1/2:K)

/-- Counter weights. On satellites, where we need no lock,
we can afford to use artificial weights. -/
def counter (C : K → Channel) (i k a : K) :=
  if P.sat i then 1 else ((C i).rate k a)⁻¹

def club (C : K → Channel) (i : K) := nodeAvg (P.counter C i)

def center (C : K → Channel) (i : K) (f : KS2 → K) :=
  nodeAvg (fun k a => f (normal k a) * P.counter C i k a) / P.club C i

def sumVol (h : Tape) (x : KS2) :=
  ∫ᶻ i, P.loud i * h i x ∂P.tape

def play (C : K → Channel) (h : Tape) (i : K) :=
  (C i).send (wire (h i))

/-- Outstanding target after transmission. -/
def balance (C : K → Channel) (f : KS2 → K) (h : Tape) :=
  f - P.sumVol (play C h)

/-- Raw update. -/
def readout (C : K → Channel) (f : KS2 → K) (h : Tape) (i : K) :=
  (P.loud i)⁻¹ •
    (filterBy (P.slice i) (P.balance C f h) + filterBy (P.tooth i) (P.sumVol h))

def bias (C : K → Channel) (f : KS2 → K) (h : Tape) (i : K) :=
  P.tone i - P.center C i (P.readout C f h i)

/-- Update each row by the raw update, correcting by a constant
to bring the counter-weighted average to the baseline. -/
def tune (C : K → Channel) (f : KS2 → K) (h : Tape) (i : K) (x : KS2) :=
  P.readout C f h i x + P.bias C f h i

structure Task (C : K → Channel) (f : KS2 → K) : Prop where
  joint : Channel.Joint C P.tape.set
  valid (i : K) : i ∈ P.tape.set → (C i).Valid (P.sat i) (width i)
  aim : P.Aim f

variable {C : K → Channel} {f : KS2 → K} {h : Tape} {i : K}

theorem tone_small (i : K) : |P.tone i| ≤ 1/2 := by
  unfold tone; split_ifs <;> norm_num

theorem lifts_tone : LiftsOn P.tone P.tape.set :=
  P.sat_patch.ite (.const _) (.const _)

theorem loud_pos (hi : i ∈ P.tape.set) : 0 < P.loud i :=
  mul_pos (by norm_num) (P.wp hi)

theorem lifts_loud : LiftsOn P.loud P.tape.set :=
  (LiftsOn.const _).mul P.lifts_W

theorem loud_price (hi : i ∈ P.tape.set) : Price 0 (P.loud i) := by
  unfold loud; zprice [P.W_price hi]

theorem Score.wire_price (s : P.Score h) (hi : i ∈ P.tape.set) (k a : K) :
    Price 0 (wire (h i) k a) :=
  (s.note i hi).price.apply _

theorem low_width (hi : i ∈ P.tape.set) : Low 1.25 (width i) := by
  zprice [width_low hi, P.e_le]

variable {P}
namespace Task

theorem live (t : P.Task C f) (hi : i ∈ P.tape.set) : Live (C i) (P.sat i) (width i) :=
  ⟨t.valid i hi, by zread [t.joint.core]; zside [hi],
   width_pos hi, width_price hi, P.low_width hi⟩

theorem counter_pos (t : P.Task C f) (hi : i ∈ P.tape.set) :
    ∀ k ∈ pitchZ.set, ∀ a ∈ spinZ.set, 0 < P.counter C i k a := by
  intro k hk a ha
  unfold counter
  split
  · exact one_pos
  · rename_i z
    exact inv_pos.mpr ((t.valid _ hi).pos (Bool.eq_false_iff.mpr z) k hk a ha)

theorem counter_node (t : P.Task C f) (hi : i ∈ P.tape.set) :
    NodeLifts (P.counter C i) := by
  unfold NodeLifts counter
  cases z : P.sat i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    zread [t.joint.rate]
    · zside [hi]
    · exact fun _ h => ((t.valid _ hi).pos z _ h.1 _ h.2).ne'
  · simp only [↓reduceIte]; exact LiftsOn.const _

end Task

theorem center_sub (C : K → Channel) (i : K) (f g : KS2 → K) :
    P.center C i (f - g) = P.center C i f - P.center C i g := by
  unfold center nodeAvg
  zmerge pitchZ; intro _ _; zmerge spinZ; intro _ _; rw [Pi.sub_apply]; karith

variable [GenericTheory] [IntegrationTheory]

namespace Task

theorem club_pos (t : P.Task C f) (hi : i ∈ P.tape.set) : 0 < P.club C i := by
  have d := t.counter_node hi
  unfold NodeLifts at d
  obtain ⟨p, a, b⟩ := (pitchZ.compact_set.prod spinZ.compact_set).exists_isMinOn
    ⟨(0, 0), zero_pitchZ, zero_spinZ⟩ d
  refine (t.counter_pos hi _ a.1 _ a.2).trans_le ?_
  unfold club nodeAvg
  zmerge pitchZ with pitchZ_mass
  · intro k hk; zmerge spinZ with spinZ_mass
    · exact fun z hz => @b (k, z) ⟨hk, hz⟩
    · zread
    · zread [d]; zside [hk]
  · zread
  · zread [d]; zside

theorem center_bound (t : P.Task C f) (hi : i ∈ P.tape.set)
    {g : KS2 → K} (l : Lifts g) {r : K} (v : ∀ x, |g x| ≤ r) :
    |P.center C i g| ≤ r := by
  have d := t.counter_node hi
  have c := t.club_pos hi
  rw [center, abs_div, abs_of_pos c, div_le_iff₀ c, club]
  refine node_bound ?_ d ?_
  · unfold NodeLifts at *; zread [l, lifts_normal, d]
  · intro k hk a ha
    have p := t.counter_pos hi k hk a ha
    rw [abs_mul, abs_of_pos p]
    exact mul_le_mul_of_nonneg_right (v _) p.le

theorem tuned (t : P.Task C f) (hi : i ∈ P.tape.set) (h : Tape) :
    P.center C i (P.tune C f h i) = P.tone i := by
  have g (r : K) (g : KS2 → K) : P.center C i (fun x => g x + r) =
      P.center C i g + r := by
    unfold center
    conv => rhs; rhs; rw [← mul_div_cancel_right₀ r (t.club_pos hi).ne']
    rw [← add_div]
    congr 1
    unfold club nodeAvg; zmerge pitchZ; intro _ _; zmerge spinZ; intro _ _; karith
  unfold tune bias
  rw [g]; karith

end Task

abbrev Scored (P : Plan) (h : Tape) := LiftsOn (fun p => h p.1 p.2) P.fieldSet

theorem lifts_sum (l : P.Scored h) : Lifts (P.sumVol h) := by
  unfold Scored at l
  unfold sumVol; zread [l, P.lifts_loud]; zside

variable [KS2.Peter] [KBridgeTheory]

theorem proj_volume (l : P.Scored h) (b : K) (x : KS2) :
    KS2.project b (P.sumVol h) x =
      ∫ᶻ i, P.loud i * KS2.project b (h i) x ∂P.tape := by
  unfold sumVol
  rw [proj_sum]
  · exact integralZ_congr fun i _ => congrFun (proj_mul b (P.loud i) (h i)) x
  unfold Scored at l
  zread [P.lifts_loud, l] <;> zside

theorem thin_volume (l : P.Scored h) {R : K → Prop}
    (g : ∀ i ∈ P.tape.set, Thin R (h i)) : Thin R (P.sumVol h) := by
  unfold Scored at l; unfold sumVol
  exact thin_sum (by zread [l, P.lifts_loud] <;> zside) fun _ hi => (g _ hi).smul _

theorem filter_volume (l : P.Scored h) {a : K → K}
    (m : LiftsOn a rack.set) (x : KS2) :
    filterBy a (P.sumVol h) x = P.sumVol (fun i => filterBy a (h i)) x := by
  unfold Scored at l; unfold sumVol
  rw [filter_sum m]
  · exact integralZ_congr fun i _ => congrFun (filter_mul a (h i) (P.loud i)) x
  zread [l, P.lifts_loud] <;> zside

omit [KS2.Peter] [KBridgeTheory] [GenericTheory] [IntegrationTheory] in
theorem filter_sub (a : K → K) (f g : KS2 → K) :
    filterBy a (f-g) = filterBy a f - filterBy a g :=
  (eq_sub_iff_add_eq.mpr (by rw [← filter_add, sub_add_cancel]))

variable [Orientation]
namespace Task
open scoped ZoomCalc.KTropic

omit [KS2.Peter] [KBridgeTheory] in
theorem play_lifts (t : P.Task C f) (s : P.Score h) : P.Scored (play C h) :=
  joint_send t.joint (x := fun i => i) (by zread) (fun _ hx => hx)
    (y := fun i => wire (h i))
    (by unfold wire; zread [s.lifts, lifts_normal]; zside)
    (fun _ hi _ _ _ _ => s.wire_price P hi _ _)

omit [KS2.Peter] [KBridgeTheory] in
theorem balance_lifts (t : P.Task C f) (s : P.Score h) :
    Lifts (P.balance C f h) :=
  t.aim.thin.lifts.sub (lifts_sum (t.play_lifts s))

theorem read_thin (t : P.Task C f) (s : P.Score h) (hi : i ∈ P.tape.set) :
    Thin (P.narrow i) (P.readout C f h i) :=
  ((thin_filter (P.lifts_slice hi) (t.balance_lifts s) (P := P.narrow i)
    (fun _ _ d _ => P.slice_supp hi d)).add
    (thin_filter (P.lifts_tooth hi) (lifts_sum s.lifts)
      (fun _ _ d _ => P.tooth_supp hi d))).smul _

theorem tune_thin (t : P.Task C f) (s : P.Score h) (hi : i ∈ P.tape.set) :
    Thin (P.narrow i) (P.tune C f h i) := by
  have z : P.narrow i 0 :=
    ⟨by rw [Leg, zero_div]; exact .zero, by karith [P.np hi]⟩
  exact (t.read_thin s hi).add (thin_const z (P.bias C f h i))

/-- Weighted sum of interaction errors. -/
def lossSum (P : Plan) (C : K → Channel) (h : Tape) (i : K) :=
  P.sumVol (fun j x => P.gap i (C j) (h j) x)

theorem read_loss (t : P.Task C f) (s : P.Score h) (hi : i ∈ P.tape.set) (x : KS2) :
    P.readout C f h i x =
      (filterBy (P.slice i) f x - lossSum P C h i x) / P.loud i := by
  rw [readout, balance, filter_sub, Pi.smul_apply, smul_eq_mul,
    Pi.add_apply, Pi.sub_apply, filter_volume (t.play_lifts s) (P.lifts_slice hi),
    filter_volume s.lifts (P.lifts_tooth hi), div_eq_inv_mul, sub_add]
  refine congrArg _ (congrArg _ ?_)
  unfold lossSum sumVol; zmerge P.tape; intro j hj
  rw [gap, mul_sub]; rfl

omit [KBridgeTheory] in
theorem lifts_loss (t : P.Task C f) (s : P.Score h) (hi : i ∈ P.tape.set) (x : KS2) :
    LiftsOn (fun j => P.gap i (C j) (h j) x) P.tape.set := by
  have g := lifts_filter_arg (a := fun _ => P.slice i)
    (by zread [P.lifts_slice hi]; zside) (t.play_lifts s)
  have k := lifts_filter_arg (a := fun _ => P.tooth i)
    (by zread [P.lifts_tooth hi]; zside) s.lifts
  unfold play at g
  unfold gap; zread [g, k] <;> zside

omit [KBridgeTheory] [KS2.Peter] [Orientation] [IntegrationTheory] [GenericTheory] in
theorem loss_add (t : P.Task C f) (s : P.Score h) {z : Tape} (u : P.Score z)
    (r : K) (i : K) (x : KS2) :
    lossSum P C (r • h+z) i x = r * lossSum P C h i x + lossSum P C z i x := by
  unfold lossSum sumVol
  zmerge P.tape; intro j hj
  rw [Pi.add_apply, Pi.smul_apply]
  have d : wire (r • h j + z j) = r • wire (h j) + wire (z j) := rfl
  unfold gap; rw [d, (t.live hj).send_add r (wire_lifts (s.note _ hj).plays.lifts)
    (wire_lifts (u.note _ hj).plays.lifts)]
  simp only [filter_add, filter_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  karith

variable [S2.Peter] [ElemTheory] [Threshold] [KmanTheory]

theorem loss_bound (t : P.Task C f) (s : P.Score h) (hi : i ∈ P.tape.set) (x : KS2) :
    |lossSum P C h i x| ≤ P.loud i / 64 := by
  calc |lossSum P C h i x|
    _ ≤ P.loud i / 256 * integralZ P.tape (P.decay i) := by
      unfold lossSum sumVol
      zmerge P.tape
      · intro j hj
        rw [abs_mul, abs_of_pos (P.loud_pos hj)]
        have g := P.gap_bound hi hj (t.live hj) (s.note j hj) x
        unfold due at g
        unfold loud
        ktropic [g, P.wp hi, P.wp hj, P.decay_pos hi hj]
      · exact P.lifts_loud.mul (t.lifts_loss s hi x)
      · exact (LiftsOn.const _).mul (P.lifts_decay hi)
    _ ≤ P.loud i / 64 := by
      karith [P.loud_pos hi * P.decay_sum hi, P.loud_pos hi]

theorem read_small (t : P.Task C f) (s : P.Score h) (hi : i ∈ P.tape.set) (x : KS2) :
    |P.readout C f h i x| ≤ 1/16 := by
  rw [t.read_loss s hi, abs_div, abs_of_pos (P.loud_pos hi), div_le_iff₀ (P.loud_pos hi)]
  refine (abs_sub ..).trans ((add_le_add (P.aim_bound hi t.aim x)
    (t.loss_bound s hi x)).trans ?_)
  unfold loud; ktropic [P.wp hi]

theorem tune_near (t : P.Task C f) (s : P.Score h) (hi : i ∈ P.tape.set) (x : KS2) :
    |P.tune C f h i x - P.tone i| ≤ 1/8 := by
  have v := t.center_bound hi (t.read_thin s hi).lifts (t.read_small s hi)
  rw [tune, bias, ← add_sub_assoc, sub_right_comm, add_sub_cancel_right]
  exact (abs_sub ..).trans ((add_le_add (t.read_small s hi x) v).trans (by norm_num))

theorem tune_tight (t : P.Task C f) (s : P.Score h) (l : P.Scored (P.tune C f h)) :
    P.TightScore (P.tune C f h) := by
  refine ⟨⟨l, fun i hi => ⟨?_, fun x => ?_⟩⟩, fun i hi => t.tune_thin s hi⟩
  · exact (t.tune_thin s hi).mono fun _ _ d => ⟨d.1, by karith [d.2, P.np hi]⟩
  rw [← sub_add_cancel (P.tune C f h i x) (P.tone i)]
  exact (abs_add_le ..).trans
    ((add_le_add (t.tune_near s hi x) (P.tone_small i)).trans (by norm_num))

theorem contraction (t : P.Task C f) {z : Tape} (s : P.Score h) (u : P.Score z)
    {r : K} (p : 0 < r) (v : ∀ i ∈ P.tape.set, ∀ x, |h i x - z i x| ≤ r)
    (hi : i ∈ P.tape.set) (x : KS2) :
    |P.tune C f h i x - P.tune C f z i x| ≤ r/2 := by
  let d := r⁻¹ • (h-z)
  have g : P.Score d := by
    refine ⟨?_, fun j hj =>
      ⟨((s.note j hj).plays.sub (u.note j hj).plays).smul _, fun y => ?_⟩⟩
    · exact (LiftsOn.const r⁻¹).mul (s.lifts.sub u.lifts)
    · change |r⁻¹ * _| ≤ 1
      rw [← div_eq_inv_mul, abs_div, abs_of_pos p]
      exact (div_le_one p).mpr (v j hj y)
  have eq : r • d + z = h := by rw [show d = _ from rfl, smul_inv_smul₀ p.ne', sub_add_cancel]
  have w (y : KS2) : |P.readout C f h i y - P.readout C f z i y| ≤ r/4 := by
    have a := t.loss_add g u r i y
    rw [eq] at a
    rw [t.read_loss s hi, t.read_loss u hi, ← sub_div, a, sub_add_eq_sub_sub_swap,
      sub_right_comm, sub_self, zero_sub, abs_div, abs_of_pos (P.loud_pos hi), abs_neg, abs_mul,
      abs_of_pos p]
    ktropic [t.loss_bound g hi y, p, P.loud_pos hi]
  have e := t.center_bound hi ((t.read_thin s hi).sub (t.read_thin u hi)).lifts w
  rw [center_sub] at e
  unfold tune bias
  rw [add_sub_add_comm, sub_sub_sub_cancel_left, ← neg_sub (P.center C i (P.readout C f h i)),
    ← sub_eq_add_neg]
  exact (abs_sub ..).trans ((add_le_add (w x) e).trans (by karith))

end Task

end Plan

section
variable [Request] [Design] [Block]
variable {X R Y S : Type} [Reps X R] [Reps Y S] {U : Set X} {V : Set Y}

theorem pull_joint {C : X → Channel} (j : Channel.Joint C U) {x : Y → X}
    (l : LiftsOn x V) (m : Set.MapsTo x V U) : Channel.Joint (fun y => C (x y)) V where
  core := by zread [j.core, l] <;> zside [m]
  rate := by zread [j.rate, l] <;> zside [m]
  aux _ _ _ g n := j.aux _ _ _ (l.comp g n) (m.comp n)

namespace Plan
attribute [local zread] ZMerge.reads_sum

variable (P : Plan)

structure Batch (U : Set X) (C : X → K → Channel) (f : X → KS2 → K) : Prop where
  joint : Channel.Joint (fun p => C p.1 p.2) (U ×ˢ P.tape.set)
  lifts : LiftsOn (fun p => f p.1 p.2) (U ×ˢ Set.univ)
  valid (x) : x ∈ U → ∀ i ∈ P.tape.set, (C x i).Valid (P.sat i) (width i)
  aim (x) : x ∈ U → P.Aim (f x)

namespace Batch
variable {P} {C : X → K → Channel} {f : X → KS2 → K} {h : X → Tape}

theorem task (t : P.Batch U C f) {x} (hx : x ∈ U) : P.Task (C x) (f x) :=
  ⟨pull_joint (x := fun i => (x, i)) t.joint (by zread) (by zside [hx]),
    t.valid x hx, t.aim x hx⟩

theorem pull (t : P.Batch U C f) {x : Y → X} (l : LiftsOn x V) (m : Set.MapsTo x V U) :
    P.Batch V (fun y => C (x y)) (fun y => f (x y)) :=
  ⟨pull_joint (x := fun p : Y × K => (x p.1, p.2)) t.joint (by zread [l]; zside) (by zside [m]),
    by zread [t.lifts, l] <;> zside [m],
    fun _ hy => t.valid _ (m hy), fun _ hy => t.aim _ (m hy)⟩

theorem lifts_counter (t : P.Batch U C f) :
    LiftsOn (fun p => P.counter (C p.1) p.2.1 p.2.2.1 p.2.2.2)
      (U ×ˢ P.tape.set ×ˢ pitchZ.set ×ˢ spinZ.set) := by
  unfold counter
  refine (P.sat_patch.comp (t := fun p : X × K × K × K => p.2.1) (by zread) (by zside)).ite (.const _) ?_
  zread [t.joint.rate]
  · exact fun _ h => ⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2⟩
  · exact fun _ h => ((t.valid _ h.1.1 _ h.1.2.1).pos (Bool.eq_false_iff.mpr h.2)
      _ h.1.2.2.1 _ h.1.2.2.2).ne'

variable [GenericTheory] [IntegrationTheory] [KS2.Peter] [Orientation]

theorem step (t : P.Batch U C f) (s : ∀ x ∈ U, P.Score (h x))
    (l : LiftsOn (fun p => h p.1 p.2.1 p.2.2) (U ×ˢ P.fieldSet)) :
    LiftsOn (fun p => P.tune (C p.1) (f p.1) (h p.1) p.2.1 p.2.2) (U ×ˢ P.fieldSet) := by
  have g : LiftsOn (fun p => play (C p.1.1) (h p.1.1) p.1.2 p.2)
      ((U ×ˢ P.tape.set) ×ˢ Set.univ) := by
    unfold play
    have g := joint_send (V := U ×ˢ P.tape.set) (C := fun p : X × K => C p.1 p.2) t.joint
      (x := fun p => p) (by zread) (fun _ hp => hp)
      (y := fun p => wire (h p.1 p.2))
      (by unfold wire; zread [l, lifts_normal]; zside)
      (fun _ hp _ _ _ _ => (s _ hp.1).wire_price P hp.2 _ _)
    exact g
  have sl := lifts_filter_arg (s := U ×ˢ P.tape.set)
    (a := fun p => P.slice p.2) (f := fun p => P.balance (C p.1) (f p.1) (h p.1))
    (by zread [P.lifts_slices]; zside)
    (by
      simp only [balance, sumVol, Pi.sub_apply]
      zread [t.lifts, P.lifts_loud, g] <;> zside)
  have to' := lifts_filter_arg (s := U ×ˢ P.tape.set)
    (a := fun p => P.tooth p.2) (f := fun p => P.sumVol (h p.1))
    (by zread [P.lifts_teeth]; zside)
    (by unfold sumVol; zread [l, P.lifts_loud]; zside)
  have r : LiftsOn (fun p => P.readout (C p.1) (f p.1) (h p.1) p.2.1 p.2.2)
      (U ×ˢ P.fieldSet) := by
    simp only [readout, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    zread [P.lifts_loud, sl, to']
    · zside
    · exact fun _ hp => (P.loud_pos hp.2.1).ne'
    all_goals zside
  have cl : LiftsOn (fun p => P.club (C p.1) p.2) (U ×ˢ P.tape.set) := by
    unfold club nodeAvg; zread [t.lifts_counter]; zside
  unfold tune bias center nodeAvg
  zread [r, P.lifts_tone, lifts_normal, t.lifts_counter, cl]
  all_goals try zside
  exact fun _ hp => ((t.task hp.1).club_pos hp.2.1).ne'

variable [KBridgeTheory] [S2.Peter] [ElemTheory] [Threshold] [KmanTheory]

theorem solve (t : P.Batch U C f) :
    ∃ h : X → Tape,
      LiftsOn (fun p => h p.1 p.2.1 p.2.2) (U ×ˢ P.fieldSet) ∧
      ∀ x ∈ U, P.Score (h x) ∧
        ∀ i ∈ P.tape.set, h x i = P.tune (C x) (f x) (h x) i := by
  obtain ⟨G, l, s, r⟩ := P.cabinet
  have b := t.pull (V := U ×ˢ (Set.univ : Set Pen)) (x := fun p => p.1)
    (by zread) (by zside)
  have m := b.step (h := fun p => G p.2) (fun _ _ => s _) (by zread [l]; zside)
  obtain ⟨index, _, e, d⟩ := tighten (V := U)
    P.compact_field P.inhabited_field Ink.full
    ⟨Ink.of (fun _ => 0), Set.mem_univ _⟩
    (fun a p => G a p.1 p.2)
    (fun x a p => P.tune (C x) (f x) (G a) p.1 p.2)
    l (by zread [m]; zside)
    (fun x hx a _ => by
      obtain ⟨u, v⟩ := r _ ((t.task hx).tune_tight (s a)
        (by unfold Scored; zread [m]; zside [hx]))
      exact ⟨u, Set.mem_univ _, fun p hp => congrFun (v p.1 hp.1) _⟩)
    (fun x hx a _ u _ _ pos v _ hp =>
      (t.task hx).contraction (s a) (s u) pos
        (fun i hi y => v (i, y) ⟨hi, Set.mem_univ _⟩) hp.1 _)
  exact ⟨fun x => G (index x), d, fun x hx => ⟨s _, fun i hi =>
    funext fun y => e x hx (i, y) ⟨hi, Set.mem_univ _⟩⟩⟩

end Batch
end Plan
end

namespace Plan

/-! ## Reading a fixed score

For nonzero modes within reach of the slice partition, project the fixed
point equation and sum over the tape to get exact cancellation of the
balance. Higher projectors need only a crude bound using the very cheap
loudness at widths whose radiation might actually reach them.
-/

variable [Request] [Design] [Block] (P : Plan)

structure Solution (C : K → Channel) (f : KS2 → K) (h : Tape) : Prop where
  task : P.Task C f
  score : P.Score h
  eq (i) : i ∈ P.tape.set → h i = P.tune C f h i

def keys (q : K) (h : Tape) (i : K) :=
  (q * P.loud i) • wire (h i)

variable {P} {C : K → Channel} {f : KS2 → K} {h : Tape} {i b : K}

theorem lifts_keys (s : P.Score h) (q : K) :
    LiftsOn (fun p => P.keys q h p.1 p.2.1 p.2.2) (P.tape.set ×ˢ pitchZ.set ×ˢ spinZ.set) := by
  simp only [keys, Pi.smul_apply, wire, smul_eq_mul]
  zread [s.lifts, lifts_normal, P.lifts_loud] <;> zside

theorem play_vol (u : P.Solution C f h) (q : K) (x : KS2) :
    emit P.e C (P.keys q h) x = q * P.sumVol (play C h) x := by
  unfold emit keys sumVol play
  rw [← integralZ_const_mul]
  exact integralZ_congr fun i hi => by
    rw [(u.task.live hi).send_mul _ (wire_lifts (u.score.note i hi).plays.lifts),
      Pi.smul_apply, smul_eq_mul, mul_assoc]

variable [GenericTheory] [IntegrationTheory]

theorem Solution.tone (u : P.Solution C f h) (hi : i ∈ P.tape.set) :
    P.center C i (h i) = P.tone i :=
  (congrArg _ (u.eq i hi)).trans (u.task.tuned hi _)

theorem Solution.lock (u : P.Solution C f h) (hi : i ∈ P.tape.set) (o : P.sat i = false)
    (q : K) :
    (C i).tally (P.keys q h i) = (C i).tally (fun _ _ => q * P.loud i * P.tone i) := by
  have t := u.tone hi
  rw [center, div_eq_iff (u.task.club_pos hi).ne'] at t
  calc (C i).tally (P.keys q h i)
    _ = q * P.loud i * nodeAvg (fun k a => h i (normal k a) * P.counter C i k a) := by
      simp only [Channel.tally, keys, Pi.smul_apply, smul_eq_mul, wire, nodeAvg]
      zmerge pitchZ; intro _ _; zmerge spinZ; intro _ _
      rw [counter, o, ite_eq_right (by decide), div_eq_mul_inv, mul_assoc (q*_)]
    _ = _ := by
      rw [t, ← mul_assoc, club, Channel.tally]; unfold nodeAvg
      zmerge pitchZ; intro _ _; zmerge spinZ; intro _ _
      rw [counter, o, ite_eq_right (by decide), div_eq_mul_inv]

variable [KS2.Peter] [KBridgeTheory] [Orientation]
open KS2

namespace Solution

theorem read_proj (u : P.Solution C f h) (hi : i ∈ P.tape.set) (hb : b ∈ rack.set)
    (p : b ≠ 0) (x : KS2) :
    P.loud i * project b (h i) x =
      P.slice i b * project b (P.balance C f h) x +
      P.tooth i b * project b (P.sumVol h) x := by
  have e : h i = P.readout C f h i + (fun _ => P.bias C f h i) := u.eq i hi
  have z := thin_const (P := (·=0)) rfl (P.bias C f h i)
  rw [e, proj_add, z.off (label hb) p, add_zero, readout, proj_mul,
    proj_add, proj_filter (P.lifts_slice hi) (u.task.balance_lifts u.score) hb,
    proj_filter (P.lifts_tooth hi) (lifts_sum u.score.lifts) hb]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [mul_inv_cancel_left₀ (P.loud_pos hi).ne']

theorem low_proj (u : P.Solution C f h) (hb : b ∈ rack.set)
    (p : b ≠ 0) (leg : Leg b) (low : b ≤ P.n (last P.e)) (x : KS2) :
    project b (P.balance C f h) x = 0 := by
  let r := legendre b 0 * project b (P.sumVol h) x
  let v := project b (P.balance C f h) x
  have h' : r = v + r :=
    calc r
      _ = (∫ᶻ i, P.tooth i b ∂P.tape) * (v + r) := by
        change legendre b 0 * project b (P.sumVol h) x = _
        rw [proj_volume u.score.lifts]
        zmerge P.tape; intro i hi
        rw [u.read_proj hi hb p, tooth]; unfold v r; karith
      _ = v + r := by rw [P.tooth_sum hb leg p low, one_mul]
  change v = 0
  karith [h']

theorem play_thin (u : P.Solution C f h) (hi : i ∈ P.tape.set) :
    Thin (reach (width i)) (play C h i) :=
  (u.task.live hi).send_thin (wire_lifts (u.score.note i hi).plays.lifts)
    (u.score.note i hi).bright

theorem play_leg (u : P.Solution C f h) (hi : i ∈ P.tape.set) :
    Thin Leg (play C h i) :=
  (u.task.live hi).send_leg (wire_lifts (u.score.note i hi).plays.lifts)
    (u.score.note i hi).bright

theorem stock (u : P.Solution C f h) : Stock (P.balance C f h) :=
  (u.task.aim.thin.mono fun _ hb v => mem_ticks.mpr
    ⟨hb.2, hb.1, cutoff_big v (by price [P.r_light])⟩).sub
    (thin_volume (u.task.play_lifts u.score)
      (fun _ hi => (u.play_thin hi).to_stock (P.low_width hi)))

theorem leg (u : P.Solution C f h) : Thin Leg (P.balance C f h) :=
  u.task.aim.leg.sub
    (thin_volume (u.task.play_lifts u.score) (fun _ hi => u.play_leg hi))

theorem high_play (u : P.Solution C f h) (hb : b ∈ rack.set)
    (high : P.n (last P.e) < b) (hi : i ∈ P.tape.set) (x : KS2) :
    Price (P.endpoint + loss-2) (P.loud i * project b (play C h i) x) := by
  by_cases z : project b (play C h i) = 0
  · rw [z, Pi.zero_apply, mul_zero]; exact .zero
  have t := u.play_thin hi
  have r := t.support (label hb) z
  unfold reach at r
  have w := P.W_top hi (by zprice +sign [high, r, P.np P.top])
  have v : Price loss (play C h i) :=
    (u.task.live hi).send_price (wire_lifts (u.score.note i hi).plays.lifts)
      (u.score.note i hi).bright
  unfold loud
  zprice [w, (proj_price hb t.lifts v).apply x]

theorem proj_cost (u : P.Solution C f h) (hb : b ∈ rack.set) (p : b ≠ 0) (x : KS2) :
    Price (P.endpoint + loss-2) (project b (P.balance C f h) x) := by
  by_cases d : ¬ Leg b
  · rw [u.leg.off (label hb) d, Pi.zero_apply]; exact .zero
  rcases le_or_gt b (P.n (last P.e)) with lo|high
  · rw [u.low_proj hb p (not_not.mp d) lo]; exact .zero
  have l := u.task.play_lifts u.score
  have big : ¬ Price (-P.r) b := by
    zprice +sign [high, P.n_top_exact, P.np P.top, P.re]
  rw [balance, proj_sub, u.task.aim.thin.off (label hb) big, zero_sub, Pi.neg_apply,
    proj_volume l]
  rw [← zero_add (P.endpoint + loss-2)]
  exact (price_integralZ_finite (chanZ_mass_exact P.e_pos.le).price
    (by zread [P.lifts_loud, lifts_project_arg l] <;> zside [hb])
    (fun i hi => u.high_play hb high hi x)).neg

theorem spread (u : P.Solution C f h) (x y : KS2) :
    Price (P.endpoint + loss-4) (P.balance C f h x - P.balance C f h y) := by
  rw [u.stock.resum x, u.stock.resum y]
  zmerge rack
  refine price_rack (p := P.endpoint + loss-2) (by price [])
    (by zread [lifts_project u.stock.lifts]; all_goals zside) fun b hb => ?_
  by_cases z : b = 0
  · let d := Peter.forTarget K
    obtain ⟨_, g⟩ := d.deg_zero.mp (d.project_deg u.stock.lifts 0)
    rw [z, g, sub_self]
    exact .zero
  exact (u.proj_cost hb z x).sub (u.proj_cost hb z y)

theorem error (u : P.Solution C f h) (q : K) {target : KS2 → K}
    (eq : ∀ x, target x = q * f x)
    {a p : ℝ} (v : Price p q) (le : a ≤ p + (P.endpoint + loss-4)) :
    ∃ c, ∀ x, Price a (emit P.e C (P.keys q h) x - target x - c) := by
  refine ⟨-(q * P.balance C f h north), fun x => ?_⟩
  rw [play_vol u, eq]
  have d :
      q * P.sumVol (play C h) x - q * f x - -(q * P.balance C f h north) =
      q * (P.balance C f h north - P.balance C f h x) := by
    simp only [balance, Pi.sub_apply]
    karith
  rw [d]
  zprice [u.spread north x, v, le]

end Solution
end Plan

/-! ## The two schedules -/

open Plan

variable [Request] [Design]

theorem base_endpoint : Jj/200 ≤ 0 + (basePlan.endpoint + loss-4) := by
  simp only [Plan.endpoint, basePlan]
  price []

theorem repair_endpoint {r e : ℝ} (h : baseTier ≤ r) (g : r < 1+e) (e_le : e ≤ a₁) :
    c 61.5 ≤ -(c 59.9 : ℝ) + ((repairPlan h g e_le).endpoint + loss-4) := by
  have z : e-(r-1) ≠ 0 := by price [g]
  simp only [Plan.endpoint, repairPlan, div_mul_cancel₀ _ z]
  price [g, h]

variable [Block] [GenericTheory] [IntegrationTheory] [KS2.Peter]
variable [Orientation] [KBridgeTheory] [S2.Peter] [ElemTheory] [Threshold] [KmanTheory]

theorem base_result {C : K → Channel} {f : KS2 → K} {h : Tape}
    (u : basePlan.Solution C f h) :
    Foundation C f (basePlan.keys 1 h) := by
  have tone (i : K) : basePlan.tone i = 1/2 := by simp [basePlan, Plan.tone, Plan.sat]
  have loud (i : K) : basePlan.loud i = 2 * weightBase i := by
    simp [basePlan, Plan.loud, Plan.W, weightBase]
  refine ⟨basePlan.lifts_keys u.score _, fun i k a hi _ _ => ?_,
    fun i hi => ?_, u.error 1 (fun _ => (one_mul _).symm) (by zprice []) base_endpoint⟩
  · have v := (u.score.note i hi).vol (normal k a)
    have d := u.task.tune_near u.score hi (normal k a)
    have p := basePlan.loud_pos hi
    rw [tone, ← u.eq _ hi] at d
    rw [keys, one_mul, loud, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, wire]
    rw [loud] at p
    constructor
    · karith [p * (abs_le.mp d).1, p]
    · karith [p * (abs_le.mp v).2]
  · rw [u.lock hi (by simp [Plan.sat, basePlan]), one_mul, loud, tone,
      show 2 * weightBase i * (1/2) = weightBase i by karith]

theorem repair_result {P : Plan} (repair : P.repair = true) (size : P.pin ≤ c 60)
    (le : c 61.5 ≤ -P.pin + (P.endpoint + loss-4))
    {C : K → Channel} {f : KS2 → K} {h : Tape} (u : P.Solution C (mon P.pin • f) h) :
    Repaired P.e C f (P.keys (mon P.pin)⁻¹ h) := by
  have sat : P.sat = satellite := by funext i; simp [Plan.sat, repair]
  refine ⟨fun i k a hi _ _ => ?_, fun i k a hi _ _ s => ?_, fun i hi s => ?_,
    u.error _ (fun x => (inv_mul_cancel_left₀ (mon_pos _).ne' (f x)).symm)
    (by zprice []) le⟩
  · rw [keys, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
    zprice [P.loud_price hi, u.score.wire_price P hi k a, size]
  · have d := u.task.tune_near u.score hi (normal k a)
    rw [tone, sat, ite_eq_left s, ← u.eq _ hi] at d
    rw [keys, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, wire]
    exact mul_nonneg (mul_pos (inv_pos.mpr (mon_pos _)) (P.loud_pos hi)).le
      (by karith [(abs_le.mp d).1])
  · rw [u.lock hi (by rwa [sat]), tone, sat]
    simp [s, repair, Channel.tally, nodeAvg]

theorem synthesis : Synthesis where
  foundation C f joint valid reg even price := by
    have g := thin_reg (by price []) reg
    have t : basePlan.Batch (Set.univ : Set K) (fun _ => C) (fun _ => f) :=
      ⟨pull_joint (x := Prod.snd) joint (by zread) (fun _ h => h.2),
       by zread [g.lifts],
       fun _ _ i hi => by simpa [Plan.sat, basePlan] using valid i hi,
       fun _ _ => ⟨g, thin_even g.lifts even, price⟩⟩
    obtain ⟨h, _, d⟩ := t.solve
    have z := Set.mem_univ (0:K)
    exact ⟨_, base_result ⟨t.task z, (d 0 z).1, (d 0 z).2⟩⟩
  repair U r e C f hr hre he joint valid l reg even vol := by
    let P := repairPlan hr hre he
    have t : P.Batch U C (fun x => mon P.pin • f x) := by
      refine ⟨joint, (LiftsOn.const _).mul l, ?_, ?_⟩
      · simpa [Plan.sat, P, repairPlan] using valid
      intro x hx
      have g := thin_reg (by price [hr]) (reg x hx)
      exact ⟨g.smul _, (thin_even g.lifts (even x hx)).smul _,
        by zprice [vol x hx]⟩
    obtain ⟨h, m, d⟩ := t.solve
    refine ⟨fun x => P.keys (mon P.pin)⁻¹ (h x), ?_, fun x hx =>
      repair_result rfl (show (c 59.9 : ℝ) ≤ c 60 by price [])
        (repair_endpoint hr hre he) ⟨t.task hx, (d x hx).1, (d x hx).2⟩⟩
    simp only [keys, Pi.smul_apply, smul_eq_mul, wire]
    zread [P.lifts_loud, lifts_normal, m]
    · exact fun _ g => g.2.1
    · exact fun _ g => ⟨g.1, g.2.1, Set.mem_univ _⟩

end

section
open ZoomCalc

/-! ## Verifying the rotation geometry -/

section
variable [Zoom]

theorem dp_rot (q : KS3) (x y : KS2) :
    dp (KS2.rotate q x) (KS2.rotate q y) = dp x y :=
  KS3.rotate_dot ..

theorem chainTurn (p q : KS3) (x : KS2) :
    KS2.rotate (p*q) x = KS2.rotate p (KS2.rotate q x) :=
  let h := Reads.rep p
  let k := Reads.rep q
  let l := Reads.rep x
  ((h.mul k).ks2_rotate l).eq (h.ks2_rotate (k.ks2_rotate l))
    (.of_forall (S2.rotate_mul ..))

theorem cancel (q : KS3) (x : KS2) : KS2.rotate q (KS2.rotate q⁻¹ x) = x := by
  rw [← chainTurn, mul_inv_cancel]
  have l := Reads.rep x
  exact (Reads.one.ks2_rotate l).eq l (.of_forall (S2.rotate_one ..))

theorem turn (q : KS3) (x y : KS2) : dp (KS2.rotate q⁻¹ x) y = dp x (KS2.rotate q y) := by
  rw [← dp_rot q, cancel]

end

variable [Request] [Design] [Block]

theorem tilt_north {k} (hk : k ∈ pitchZ.set) :
    KS2.rotate (Mem.frame (K.sqrt (1-pitch k^2)) (pitch k)) north = face (pitch k) 0 := by
  have p := ((mon_pos _).trans_le (pitch_lb hk)).le
  have q := (pitch_lt hk).le
  have u : 0 ≤ 1 - pitch k ^ 2 := by karith [q, q * p]
  apply Subtype.ext
  rw [face_eq ⟨p, q⟩, KS2.longitude_val _ _ (by rwa [abs_of_nonneg p]),
    zero_add, K.sin_pi, K.cos_pi, mul_neg_one, mul_zero]
  exact Mem.frame_direction (by rw [K.sq_sqrt u, sub_add_cancel]) (by karith [p])

theorem rot_north {k} (hk : k ∈ pitchZ.set) (a : K) :
    KS2.rotate (rot k a) north = normal k a := by
  rw [rot, chainTurn, tilt_north hk, normal_yaw]
  rfl

theorem lifts_back :
    LiftsOn (fun p => back p.1 p.2.1 p.2.2) (Set.univ ×ˢ pitchZ.set ×ˢ Set.univ) := by
  unfold back rot
  zread [@Reads.ks2_rotate, @Reads.ks3_inv, @Reads.ks3_az, lifts_spin, liftsOn_pitch_frame]
  zside

theorem orientation : Orientation where
  lifts_back := lifts_back
  round_back x {k} hk := {
    pitchOK := hk
    lifts := by zread [lifts_back]; zside [hk]
    axis a := by rw [← dp_north, back, turn, rot_north hk]
    sweep v := by
      refine ⟨KS2.rotate (Mem.frame (K.sqrt (1-pitch k^2)) (pitch k)) v, fun a => ?_⟩
      rw [yaw, ← chainTurn, ← rot, back, turn, ← rot_north hk, dp_rot,
        dp_comm north, dp_north]
      exact ⟨rfl, rfl⟩
  }

public theorem synthesis_solver [GenericTheory] [IntegrationTheory] [KS2.Peter]
    [KBridgeTheory] [S2.Peter] [ElemTheory] [Threshold] [KmanTheory] :
    Synthesis :=
  letI := orientation
  synthesis

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Angle.Forge.synthesis_solver

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Forge
