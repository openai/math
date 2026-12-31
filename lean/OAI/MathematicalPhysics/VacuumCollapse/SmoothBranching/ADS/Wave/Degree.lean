module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreeSensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineMainAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Division for gradients and sensors

Reflecting proof, ADS iprice. Proofs of `DivisionTheory`, `SensorTheory`.
-/

/-!
## Dividing and continuing, by Taylor expansion

Proof of the analytic descent principle needed for degree counting,
ADS iprice. Think of `F` on the amplitude pool as given, and
`desc i q F` as the desired divided quantity on the occupation pool.
The main theorem is `Good.fits`:
from sign symmetries, low-order vanishing, analyticity, liftability and
a bound on `F`, we get the exact reinflation identity, with the descended
quantity analytic. See also `liftsOn_desc`, `arc_desc` for the parametric
versions.

In traditional language we produce a Taylor expansion with terms of the
right multidegrees, then evaluate it in brand new variables, the occupations (in
place of the squares of the amplitudes).
But the sites are a hyperfinite family; and the property of the Taylor
series should be proved from symmetries modulo flat error,
not from exact identities on representatives. Here's the implementation:

1. `strip`: Pay off the low-order charge by dividing analytically in
   a single site's variable. After this, `F` is even in each variable separately.
2. Telescope across the sites. The change in `F` at each site permits
   division by the square, by the same technique. Recursively we get the expansion.
   We need liftability here, for both the telescoping and controlling integrals.
3. Each homogeneous term does not lose the cost of summing absolute values:
   on the amplitude side use Schwarz on a single radial line. Then interpolate:
   the bound transfers from squares to arbitrary occupations.
4. Pass to the limit. Thus this technique effective to arbitrary finite order
   gives the actual analytic descent in our calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Degree

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Expansion
open ZoomCalc Set

variable [Request] [Design] [Block] [Loom]
variable {X R Y S : Type} [Reps X R] [Reps Y S] {U : Set X} {V : Set Y}

section

/-- Families in the pool. -/
structure Profile (a : ℝ) (U : Set X) (z : X → Dose) : Prop where
  mem : MapsTo z U (Pool a)
  lifts : LiftsOn (Function.uncurry z) (Prod.fst ⁻¹' U)

/-- Compatibility of a family with arbitrary joint profiles, including on
pullback (e.g. to products). -/
structure Joint {A B : Type} [Reps A B] (a : ℝ) (U : Set X) (F : X → Dose → A) : Prop where
  pulls : ∀ {Y S : Type} [Reps Y S] {V : Set Y} {x : Y → X} {z : Y → Dose},
    LiftsOn x V → MapsTo x V U → Profile a V z →
      LiftsOn (fun t => F (x t) (z t)) V

def sign (j i : Site) : K := if i = j then -1 else 1

def flip (j : Site) (z : Dose) : Dose :=
  fun i => sign j i * z i

section
variable {A B : Type} [Prices A] [Arcs A] [Reps A B]

structure Regular (a p : ℝ) (F : Dose → A) : Prop where
  hol : Hol F (Pool a)
  price : ∀ z ∈ Pool a, Price p (F z)
  lifts {X R : Type} [Reps X R] {U : Set X} {z : X → Dose} :
    Profile a U z → LiftsOn (fun t => F (z t)) U

/-- Hypotheses to divide with charge q at site i. -/
structure Good [Zero A] [SMul K A] (a p : ℝ) (i : Site) (q : ℕ) (F : Dose → A) : Prop
    extends Regular a p F where
  low : q ≤ 2
  parity (j) : ∀ z ∈ Pool a, F (flip j z) = (sign j i ^ q) • F z
  van (hq : q ≠ 0) : ∀ z ∈ Pool a, z i = 0 → F z = 0

end

end

variable {a p : ℝ}

section

variable {A B : Type} [Reps A B] {F : X → Dose → A}

theorem Profile.const {z : Dose} (hz : z ∈ Pool a) : Profile a U (fun _ => z) :=
  ⟨fun _ _ => hz, hz.lifts.comp (.snd .id) (fun _ _ => trivial)⟩

theorem Profile.comp {z : X → Dose} (hz : Profile a U z)
    {x : Y → X} (hx : LiftsOn x V) (hm : MapsTo x V U) :
    Profile a V (fun t => z (x t)) :=
  ⟨fun _ ht => hz.mem (hm ht),
    hz.lifts.comp (.pair (hx.comp (.fst .id) (fun _ h => h)) (.snd .id)) (fun _ h => hm h)⟩

theorem Profile.eval {z : X → Dose} (hz : Profile a U z) {i} (hi : LiftsOn i U) :
    LiftsOn (fun t => z t (i t)) U :=
  hz.lifts.comp (.pair .id hi) (fun _ h => h)

theorem Joint.val (h : Joint a U F) {z : X → Dose} (hz : Profile a U z) :
    LiftsOn (fun t => F t (z t)) U :=
  h.pulls .id (fun _ h => h) hz

theorem Joint.comp (h : Joint a U F) {x : Y → X} (hx : LiftsOn x V) (hm : MapsTo x V U) :
    Joint a V (fun t => F (x t)) :=
  ⟨fun hy hn hp => h.pulls (hx.comp hy hn) (fun _ h => hm (hn h)) hp⟩

theorem Regular.joint [Prices A] [Arcs A] {F : Dose → A} (h : Regular a p F) :
    Joint a U (fun _ => F) :=
  ⟨fun _ _ hp => h.lifts hp⟩

end

/-! ## Site selections -/

inductive Cut where
  | here
  | before
  | through

namespace Cut

def atSite : Cut → Site → Site → Prop
  | here => (· = ·)
  | before => (· < ·)
  | through => (· ≤ ·)

instance : ∀ c : Cut, DecidableRel c.atSite
  | here => decEq
  | before => fun _ _ => inferInstanceAs (Decidable (_ < _))
  | through => fun _ _ => inferInstanceAs (Decidable (_ ≤ _))

variable (c : Cut)

def patch (i : Site) (x y : Dose) : Dose :=
  fun j => if c.atSite j i then x j else y j

def raw : Cut → ℤ → ℤ → Prop
  | here => (· = ·)
  | before => (· < ·)
  | through => (· ≤ ·)

theorem read {j i : Site} {x y : Ultra.Hy ℝ} (hx : Reads j x) (hy : Reads i y) :
    c.atSite j i ↔ Ultra.Ev (c.raw (round x) (round y)) := by
  cases c
  · exact Site.eq_ev hx hy
  · exact Site.lt_ev hx hy
  · exact Site.le_ev hx hy

theorem lifts {j i : X → Site} {v w : X → K}
    (hj : LiftsOn j U) (hi : LiftsOn i U) (hv : LiftsOn v U) (hw : LiftsOn w U) :
    LiftsOn (fun t => if c.atSite (j t) (i t) then v t else w t) U := by
  classical
  obtain ⟨p,hp⟩ := hj
  obtain ⟨q,hq⟩ := hi
  obtain ⟨f,hf⟩ := hv
  obtain ⟨g,hg⟩ := hw
  exact ⟨fun x => if c.raw (round (p x)) (round (q x)) then f x else g x,
    fun _ ht _ hx => reads_ite (read _ (hp ht hx) (hq ht hx)) (hf ht hx) (hg ht hx)⟩

theorem mem (i) {x y} (hx : x ∈ Pool a) (hy : y ∈ Pool a) :
    c.patch i x y ∈ Pool a := by
  obtain ⟨r,hr,h⟩ := hx.high
  obtain ⟨s,hs,k⟩ := hy.high
  refine ⟨lifts c .id (.const i) hx.lifts hy.lifts, min r s, lt_min hr hs, fun j => ?_⟩
  rw [patch]
  split
  · exact (h j).mono (min_le_left ..)
  · exact (k j).mono (min_le_right ..)

theorem profile {i} {x y : X → Dose} (hi : LiftsOn i U)
    (hx : Profile a U x) (hy : Profile a U y) :
    Profile a U (fun t => c.patch (i t) (x t) (y t)) :=
  ⟨fun _ ht => mem _ _ (hx.mem ht) (hy.mem ht),
    lifts c (.snd .id) (hi.comp (.fst .id) (fun _ h => h)) hx.lifts hy.lifts⟩

theorem arc (i) {x y : K → Dose} (hx : Arc x) (hy : Arc y) :
    Arc (fun t => c.patch i (x t) (y t)) := by
  intro j
  unfold patch
  by_cases h : c.atSite j i
  · simp only [ite_eq_left h]; exact hx j
  · simp only [ite_eq_right h]; exact hy j

end Cut

theorem flip_eq (i x) : flip i x = Cut.here.patch i (-x) x :=
  funext fun j => by
    change (if j = i then (-1:K) else 1) * x j = if j = i then -x j else x j
    split
    · rw [neg_one_mul]
    · rw [one_mul]

theorem flip_mem (i) {x} (hx : x ∈ Pool a) : flip i x ∈ Pool a := by
  rw [flip_eq]
  exact Cut.mem _ _ hx.neg hx

theorem arc_flip (j) {x : K → Dose} (hx : Arc x) :
    Arc (fun t => flip j (x t)) :=
  fun i => (Arc.const (sign j i)).mul (hx i)

/-! ## Stripping one charge -/

def changeAt (a : ℝ) (i : Site) (z : Dose) (t : K) : Dose :=
  Cut.here.patch i (fun _ => mon a * t) z

theorem mem_change (i) {z t} (hz : z ∈ Pool a) (ht : t ∈ delta) :
    changeAt a i z t ∈ Pool a :=
  Cut.mem _ _ (const_mem_pool (by
    simpa only [add_zero] using (Price.mon a).mul_high (mem_delta.mp ht))) hz

theorem delta_weight {z} (hz : z ∈ Pool a) (i) : mon (-a) * z i ∈ delta := by
  rw [mem_delta]
  simpa only [neg_add_cancel] using (Price.mon (-a)).mul_high (hz.high.apply i)

theorem change_weight (a i z) : changeAt a i z (mon (-a) * z i) = z :=
  funext fun j => by
    change (if j = i then mon a * (mon (-a) * z i) else z j) = z j
    split
    · subst j; rw [mon_neg, mul_inv_cancel_left₀ (mon_pos a).ne']
    · rfl

def Along {A : Type} [Arcs A] (a : ℝ) (F : K → Dose → A) : Prop :=
  ∀ z ∈ Pool a, Arc (fun t => F t z)

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def strip (a : ℝ) (i : Site) (F : Dose → A) (z : Dose) : A :=
  shiftZ (fun t => F (changeAt a i z t)) (mon (-a) * z i)

omit [Loom] in
theorem arc_shift [ArcTheory] {g : K → K → A}
    (h : ∀ t ∈ delta, Arc (g t)) (h' : ∀ u ∈ delta, Arc (fun t => g t u))
    {s : K → K} (hs : Arc s) (d : MapsTo s delta delta) :
    Arc (fun t => shiftZ (g t) (s t)) :=
  arc_slopeZ (x := fun _ => (0 : K)) (v := fun _ => 1)
    (fun t ht => by simpa only [smul_eq_mul, mul_one, zero_add] using h t ht)
    (fun u hu => by simpa only [smul_eq_mul, mul_one, zero_add] using h' u hu)
    hs d

variable {B : Type} [Reps A B]

section
variable {F : Dose → A} {i : Site} {q : ℕ}

omit [AddCommGroup A] [Module K A] [Cart A] in
theorem Regular.arc_change (h : Regular a p F) (i) {z} (hz : z ∈ Pool a) :
    Arc (fun t => F (changeAt a i z t)) :=
  h.hol (Cut.here.arc i (fun _ => (Arc.const _).mul .id) (.const z))
    (fun _ => mem_change i hz)

omit [Cart A] in
theorem Good.strip_eq (h : Good a p i (q+1) F) {z} (hz : z ∈ Pool a) :
    (mon (-a) * z i) • strip a i F z = F z := by
  rw [strip, smul_shiftZ, change_weight,
    h.van (Nat.succ_ne_zero _) _ (mem_change i hz zero_mem_delta), sub_zero]
  change (if i = i then mon a * 0 else z i) = 0
  rw [ite_eq_left rfl, mul_zero]

theorem Regular.hol_strip [ArcTheory] (h : Regular a p F) (i) :
    Hol (strip a i F) (Pool a) :=
  fun _ az hz => arc_shift
    (fun _ ht => h.arc_change i (hz ht))
    (fun _ hu => h.hol (Cut.here.arc i (.const _) az) (fun _ ht => mem_change i (hz ht) hu))
    ((Arc.const _).mul (az i)) (fun _ ht => delta_weight (hz ht) i)

end

theorem Along.strip [ArcTheory] {F : K → Dose → A} (h : Along a F)
    (r : ∀ t ∈ delta, Regular a p (F t)) (i) :
    Along a (fun t => strip a i (F t)) :=
  fun _ hz => arc_shift
    (fun t ht => (r t ht).arc_change i hz)
    (fun _ hu => h _ (mem_change i hz hu))
    (.const _) (fun _ _ => delta_weight hz i)

variable [AddCommGroup B] [Module ℝ B] [RepsCart A B]

omit [Loom] in
theorem liftsOn_shift [ArcTheory] {g : X → K → A}
    (ha : ∀ x ∈ U, Arc (g x)) (hp : ∀ x ∈ U, ∀ t ∈ delta, Price p (g x t))
    (hl : ∀ t ∈ delta, LiftsOn (fun x => g x t) U)
    {s : X → K} (hs : LiftsOn s U) (d : MapsTo s U delta) :
    LiftsOn (fun x => shiftZ (g x) (s x)) U := by
  refine (liftsOn_delta_prod
    (fun x hx => (ha x hx).shift)
    (fun _ ht => ⟨p, fun x hx => (ha x hx).price_shift (hp x hx) _ ht⟩)
    ?_).comp (.pair hs .id) (fun _ hx => ⟨d hx,hx⟩)
  have aux (t) (ht : t ∈ delta) (hn : t ≠ 0) :
      LiftsOn (fun x => shiftZ (g x) t) U :=
    ((LiftsOn.const t⁻¹).smul ((hl t ht).sub (hl 0 zero_mem_delta))).congr fun _ _ => by
      dsimp only
      rw [← smul_shiftZ, inv_smul_smul₀ hn]
  intro t ht
  rcases eq_or_ne t 0 with rfl | hn
  · refine LiftsOn.limit fun b => ?_
    obtain ⟨r,hr,hb⟩ : ∃ r, 0 < r ∧ b ≤ p+r := by
      exact ⟨max 1 (b-p), zero_lt_one.trans_le (le_max_left ..),
        sub_le_iff_le_add'.mp (le_max_right ..)⟩
    have hd : mon r ∈ delta := (Price.mon r).high hr
    exact ⟨_, aux _ hd (mon_pos r).ne', fun x hx =>
      ((ha x hx).shift.price_sub ((ha x hx).price_shift (hp x hx))
        hd ht (by rw [sub_zero]; exact Price.mon _)).mono hb⟩
  · exact aux _ ht hn

theorem Joint.strip [ArcTheory] {F : X → Dose → A} (h : Joint a U F)
    (r : ∀ t ∈ U, Regular a p (F t)) {i} (hi : LiftsOn i U) :
    Joint a U (fun x => strip a (i x) (F x)) := by
  constructor
  intro Y S _ V x z lx hx hz
  refine liftsOn_shift
    (fun t ht => (r _ (hx ht)).arc_change _ (hz.mem ht))
    (fun _ ht _ hu => (r _ (hx ht)).price _ (mem_change _ (hz.mem ht) hu))
    ?_ ((LiftsOn.const _).mul (hz.eval (hi.comp lx hx))) (fun _ ht => delta_weight (hz.mem ht) _)
  intro u hu
  exact h.pulls lx hx (Cut.here.profile (hi.comp lx hx)
    (.const (const_mem_pool (by
      simpa only [add_zero] using (Price.mon a).mul_high (mem_delta.mp hu)))) hz)

variable [ArcTheory]

theorem Regular.strip {F : Dose → A} (h : Regular a p F) (i) :
    Regular a p (strip a i F) where
  hol := h.hol_strip i
  price _ hz := (h.arc_change i hz).price_shift
    (fun _ ht => h.price _ (mem_change i hz ht)) _ (delta_weight hz i)
  lifts hz := (h.joint.strip (fun _ _ => h) (.const i)).val hz

theorem Good.strip {F : Dose → A} {i q} (h : Good a p i (q+1) F) :
    Good a p i q (strip a i F) := by
  let G := Expansion.strip a i F
  have r := h.toRegular.strip i
  have par (j) : EqOn (fun z => G (flip j z)) (fun z => (sign j i ^ q) • G z) (Pool a) := by
    refine eqOn_of_pos (fun _ az hz => r.hol (arc_flip j az) (fun _ ht => flip_mem _ (hz ht)))
      (fun _ az hz => (Arc.const _).smul (r.hol az hz)) ?_
    intro z hz pos
    have ne : mon (-a) * flip j z i ≠ 0 := by
      rw [flip]; exact mul_ne_zero (mon_pos _).ne'
        (mul_ne_zero (by rw [sign]; split <;> simp) (pos i).ne')
    apply smul_right_injective A ne
    dsimp only [G]
    rw [h.strip_eq (flip_mem j hz), h.parity j z hz, ← h.strip_eq hz, smul_smul, smul_smul]
    congr 1
    rw [flip, pow_succ]; ac_rfl
  have low := h.low
  refine ⟨r, by omega, fun j _ hz => par j hz, ?_⟩
  intro hn z hz he
  have e : flip i z = z := by
    funext j
    by_cases hji : j = i
    · subst j; rw [flip, he, mul_zero]
    · rw [flip, sign, ite_eq_right hji, one_mul]
  have pe := par i hz
  dsimp only at pe
  rw [e, show q = 1 by omega, pow_one] at pe
  exact (smul_eq_zero.mp (show ((1:K) - sign i i) • G z = 0 from by
    rw [sub_smul, one_smul, ← pe, sub_self])).resolve_left (by rw [sign, ite_eq_left rfl]; norm_num)

def peel (a : ℝ) (i : Site) : ℕ → (Dose → A) → Dose → A
  | 0, F => F
  | q+1, F => peel a i q (strip a i F)

structure Pure (a p : ℝ) (F : Dose → A) : Prop extends Regular a p F where
  parity (j) : ∀ z ∈ Pool a, F (flip j z) = F z

section
variable {i : Site} {q : ℕ} {F : Dose → A}

theorem Good.pure (h : Good a p i q F) :
    Pure a p (peel a i q F) := by
  induction q generalizing F with
  | zero =>
    rw [peel]
    exact ⟨h.toRegular, fun j z hz => by rw [h.parity j z hz, pow_zero, one_smul]⟩
  | succ q ih => rw [peel]; exact ih h.strip

theorem Good.peel_eq (h : Good a p i q F) {z} (hz : z ∈ Pool a) :
    ((mon (-a) * z i)^q) • peel a i q F z = F z := by
  induction q generalizing F with
  | zero => rw [pow_zero, one_smul, peel]
  | succ q ih => rw [peel, pow_succ', mul_smul, ih h.strip, h.strip_eq hz]

end

theorem Along.peeled {F : K → Dose → A} (h : Along a F)
    (r : ∀ t ∈ delta, Regular a p (F t)) (i q) :
    Along a (fun t => peel a i q (F t)) := by
  induction q generalizing F with
  | zero => simp only [peel]; exact h
  | succ q ih =>
    simp only [peel]
    exact ih (h.strip r i) (fun _ ht => (r _ ht).strip i)

theorem Joint.peeled {F : X → Dose → A} (h : Joint a U F)
    (r : ∀ t ∈ U, Regular a p (F t)) {i} (hi : LiftsOn i U) (q) :
    Joint a U (fun t => peel a (i t) q (F t)) := by
  induction q generalizing F with
  | zero => simp only [peel]; exact h
  | succ q ih =>
    simp only [peel]
    exact ih (h.strip r hi) (fun _ ht => (r _ ht).strip _)

/-! ## One step of telescoping -/

def cut (c : Cut) (i : Site) (z : Dose) : Dose :=
  c.patch i z 0

def jump (i : Site) (F : Dose → A) (z : Dose) : A :=
  F (cut .through i z) - F (cut .before i z)

/-- Residual after going to the next degree; depends on the site. -/
def step (a : ℝ) (i : Site) (F : Dose → A) : Dose → A :=
  peel a i 2 (jump i F)

section
omit [ArcTheory]

theorem cut_mem (c i) {z} (hz : z ∈ Pool a) : cut c i z ∈ Pool a :=
  c.mem i hz zero_mem_pool

theorem cut_flip (c i j z) : cut c i (flip j z) = flip j (cut c i z) :=
  funext fun k => by
    rw [flip, cut, Cut.patch, cut, Cut.patch]
    split
    · rfl
    · rw [Pi.zero_apply, mul_zero]

theorem cut_eq {i} {z : Dose} (he : z i = 0) : cut .through i z = cut .before i z :=
  funext fun j => by
    change (if j ≤ i then z j else 0) = if j < i then z j else 0
    by_cases h : j = i
    · subst j; rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl _), he]
    · simp only [lt_iff_le_and_ne, h, ne_eq, not_false_eq_true, and_true]

theorem Regular.jumps {F : Dose → A} (h : Regular a p F) (i) :
    Regular a p (jump i F) where
  hol := fun _ az hz =>
    (h.hol (Cut.through.arc i az (.const 0)) (fun _ ht => cut_mem _ _ (hz ht))).sub
      (h.hol (Cut.before.arc i az (.const 0)) (fun _ ht => cut_mem _ _ (hz ht)))
  price _ hz :=
    (h.price _ (cut_mem _ _ hz)).sub (h.price _ (cut_mem _ _ hz))
  lifts hz :=
    (h.lifts (Cut.through.profile (.const i) hz (.const zero_mem_pool))).sub
      (h.lifts (Cut.before.profile (.const i) hz (.const zero_mem_pool)))

theorem Pure.jumps {F : Dose → A} (h : Pure a p F) (i) :
    Good a p i 2 (jump i F) where
  toRegular := h.toRegular.jumps i
  low := le_rfl
  parity j z hz := by
    have e : sign j i ^ 2 = 1 := by rw [sign]; split <;> simp
    rw [e, one_smul]
    unfold jump
    rw [cut_flip, cut_flip, h.parity j _ (cut_mem _ _ hz), h.parity j _ (cut_mem _ _ hz)]
  van _ _ _ he := by rw [jump, cut_eq he, sub_self]

end

theorem Pure.next {F : Dose → A} (h : Pure a p F) (i) :
    Pure a p (step a i F) :=
  (h.jumps i).pure

theorem Along.next {F : K → Dose → A} (h : Along a F)
    (r : ∀ t ∈ delta, Regular a p (F t)) (i) :
    Along a (fun t => step a i (F t)) :=
  Along.peeled
    (fun _ hz => (h _ (cut_mem _ _ hz)).sub (h _ (cut_mem _ _ hz)))
    (fun _ ht => (r _ ht).jumps i) i 2

theorem Joint.next {F : X → Dose → A} (h : Joint a U F)
    (r : ∀ t ∈ U, Regular a p (F t)) {i} (hi : LiftsOn i U) :
    Joint a U (fun t => step a (i t) (F t)) :=
  Joint.peeled
    ⟨fun lx hx hz =>
      (h.pulls lx hx (Cut.through.profile (hi.comp lx hx) hz (.const zero_mem_pool))).sub
        (h.pulls lx hx (Cut.before.profile (hi.comp lx hx) hz (.const zero_mem_pool)))⟩
    (fun _ ht => (r _ ht).jumps _) hi 2

variable [SiteTheory]

-- As in the phase telescoping lemma

theorem Pure.telescope {F : Dose → A} (h : Pure a p F) {z} (hz : z ∈ Pool a) :
    ∫ᶻ i, ((mon (-a) * z i)^2) • step a i F z ∂siteZ = F z - F 0 := by
  have z₀ : cut .before 0 z = 0 :=
    funext fun k => ite_eq_right (not_lt_of_ge (Site.coe_le_coe.mp k.nonneg))
  have z₁ : cut .through Site.last z = z :=
    funext fun k => ite_eq_left k.le_last
  calc
    _ = ∫ᶻ i, jump i F z ∂siteZ :=
      integralZ_congr fun i _ => (h.jumps i).peel_eq hz
    _ = F (cut .through Site.last z) - F (cut .before 0 z) := by
      refine siteZ_tel
        (a := fun i => F (cut .before i z)) (b := fun i => F (cut .through i z))
        (h.lifts (Cut.before.profile .id (.const hz) (.const zero_mem_pool))) ?_
      intro i j hj
      refine congrArg F (funext fun k => ?_)
      have e : k ≤ i ↔ k < j := by
        rw [← Site.coe_le_coe, ← Site.coe_lt_coe, ← hj]
        exact ⟨fun h => h.trans_lt (lt_add_one _), fun h =>
          le_of_not_gt fun h' => h.not_ge (i.int.add_one_le k.int h')⟩
      exact if_congr e rfl rfl
    _ = _ := by rw [z₀, z₁]

/-! ## The Taylor recursion

`rem n lam z` has two uses:

* `rem n lam 0` is a homogeneous term of the expansion, of degree n.
* `rem n (z^2) z` is the Taylor remainder after terms 0 to n−1.
-/

def rem (a : ℝ) : ℕ → (Dose → A) → Dose → Dose → A
  | 0, F, _, z => F z
  | n+1, F, lam, z =>
    ∫ᶻ i, (mon (-a)^2 * lam i) • rem a n (step a i F) lam z ∂siteZ

omit [SiteTheory] in
theorem Pure.next_joint {F : Dose → A} (h : Pure a p F) :
    Joint a univ (fun i => step a i F) :=
  h.toRegular.joint.next (fun _ _ => h.toRegular) .id

theorem lift_rem (n : ℕ) {F : X → Dose → A}
    (h : ∀ t ∈ U, Pure a p (F t)) (hl : Joint a U F)
    {lam z : X → Dose} (hy : Profile (2*a) U lam) (hz : Profile a U z) :
    LiftsOn (fun t => rem a n (F t) (lam t) (z t)) U := by
  induction n generalizing X R with
  | zero => simp only [rem]; exact hl.val hz
  | succ n ih =>
    have hx : LiftsOn (Prod.fst : X × Site → X) (Prod.fst ⁻¹' U) := .fst .id
    have hm : MapsTo (Prod.fst : X × Site → X) (Prod.fst ⁻¹' U) U := fun _ u => u
    simp only [rem]
    exact liftsOn_siteZ <| ((LiftsOn.const _).mul hy.lifts).smul
      (ih (U := Prod.fst ⁻¹' U) (fun t ht => (h _ ht).next t.2)
        ((hl.comp hx hm).next (fun _ ht => (h _ ht).toRegular) (.snd .id))
        (hy.comp hx hm) (hz.comp hx hm))

variable [IntegrationTheory]

theorem arc_rem (n : ℕ) {F : K → Dose → A}
    (h : ∀ t ∈ delta, Pure a p (F t)) (hl : Along a F)
    {lam z : K → Dose} (ay : Arc lam) (az : Arc z)
    (hy : MapsTo lam delta (Pool (2*a))) (hz : MapsTo z delta (Pool a)) :
    Arc (fun t => rem a n (F t) (lam t) (z t)) := by
  induction n generalizing F with
  | zero =>
    simp only [rem]
    exact arc_diag (fun t s => F t (z s)) (fun _ ht => (h _ ht).hol az hz)
      (fun _ hs => hl _ (hz hs))
  | succ n ih =>
    simp only [rem]
    refine arc_integralZ_finite ?_ ?_
    · intro i _
      exact ((Arc.const _).mul (ay i)).smul
        (ih (fun _ ht => (h _ ht).next i)
          (hl.next (fun _ ht => (h _ ht).toRegular) i))
    · intro t ht
      exact ((LiftsOn.const _).mul (hy ht).lifts).smul
        (lift_rem n (fun i _ => (h t ht).next i) (h t ht).next_joint
          (.const (hy ht)) (.const (hz ht)))

section
omit [IntegrationTheory] [SiteTheory] [ArcTheory] [Reps A B]
  [AddCommGroup B] [Module ℝ B] [RepsCart A B]

theorem rem_smul (n) (F : Dose → A) (lam z) (s : K) :
    rem a n F (s • lam) z = s ^ n • rem a n F lam z := by
  induction n generalizing F with
  | zero => rw [rem, rem, pow_zero, one_smul]
  | succ n ih =>
    rw [rem, rem, ← integralZ_smul]
    exact integralZ_congr fun _ _ => by
      rw [ih, Pi.smul_apply, smul_eq_mul, smul_smul, smul_smul, pow_succ s]
      congr 1
      ac_rfl

end

/-! ## Taylor identity on a radius -/

omit [IntegrationTheory] in
theorem Pure.radial {F : Dose → A} (h : Pure a p F) (n z) (t : K)
    (ht : t • z ∈ Pool a) :
    rem a n F (z ^ 2) (t • z) - rem a n F (z ^ 2) 0 =
      t ^ 2 • rem a (n+1) F (z ^ 2) (t • z) := by
  induction n generalizing F with
  | zero =>
    rw [rem, rem, ← h.telescope ht, rem, ← integralZ_smul]
    exact integralZ_congr fun _ _ => by
      rw [rem, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, smul_smul, mul_pow, mul_pow,
        mul_left_comm]
  | succ n ih =>
    rw [rem, rem, rem, ← integralZ_sub, ← integralZ_smul]
    exact integralZ_congr fun i _ => by
      rw [← smul_sub, ih (h.next i), smul_comm]

/-! ## Sharp bounds

Relying on crude bounds from repeated integration could lose arbitrarily
many powers. Instead exploit divisibility on the radius.
-/

omit [IntegrationTheory] [SiteTheory] [Loom] [Reps A B]
  [AddCommGroup B] [Module ℝ B] [RepsCart A B] in
theorem price_unweight {g : K → A} (h : Arc g)
    (b : ∀ t ∈ delta, Price p (t • g t)) : ∀ t ∈ delta, Price p (g t) := by
  have aux (t) (ht : t ∈ delta) (hn : t ≠ 0) : Price p (g t) := by
    have e : g t = shiftZ (fun u => u • g u) t :=
      smul_right_injective A hn (by
        dsimp only
        rw [smul_shiftZ, zero_smul, sub_zero])
    rw [e]
    exact (Arc.id.smul h).price_shift b t ht
  intro t ht
  rcases eq_or_ne t 0 with rfl | hn
  · exact price_zero_of_pos h zero_lt_one
      (fun _ he hp => aux _ (he.price.high zero_lt_one) hp.ne')
  · exact aux _ ht hn

section

variable {F : Dose → A} (h : Pure a p F)
include h

theorem price_rem (n) {z} (hz : z ∈ Pool a) :
    ∀ t ∈ delta, Price p (rem a n F (z ^ 2) (t • z)) := by
  have mm : MapsTo (fun t : K => t • z) delta (Pool a) := fun t ht => by
    simpa only [zero_add] using hz.smul (mem_delta.mp ht).price
  induction n with
  | zero => intro t ht; rw [rem]; exact h.price _ (mm ht)
  | succ n ih =>
    have ag := arc_rem (n+1) (fun _ _ => h) (fun _ _ => Arc.const _)
      (.const (z^2)) (fun _ => Arc.id.mul (.const _)) (fun _ _ => hz.sq) mm
    refine price_unweight ag (price_unweight (Arc.id.smul ag) ?_)
    intro t ht
    rw [smul_smul, ← sq, ← h.radial n z t (mm ht)]
    exact (ih _ ht).sub (by simpa only [zero_smul] using ih _ zero_mem_delta)

theorem hol_term (n) :
    Hol (fun lam => rem a n F lam 0) (Pool (2*a)) :=
  fun _ ay hy => arc_rem n (fun _ _ => h) (fun _ _ => Arc.const _)
    ay (.const _) hy (fun _ _ => zero_mem_pool)

theorem price_term (n) {lam} (hl : lam ∈ Pool (2*a)) :
    Price p (rem a n F lam 0) :=
  price_of_sq (f := fun lam => rem a n F lam 0) (hol_term h n)
    (fun _ hz _ => by simpa only [zero_smul] using price_rem h n hz _ zero_mem_delta) hl

end

/-! ## Summation -/

open Filter

variable {r : ℝ} {lam : Dose}

omit [IntegrationTheory] [SiteTheory] [ArcTheory] in
theorem extract {z} (hz : z ∈ Pool (r+a)) :
    ∃ u ∈ Pool a, z = mon r • u :=
  ⟨_, by simpa only [neg_add_cancel_left] using hz.smul (Price.mon (-r)),
    by rw [mon_neg, smul_inv_smul₀ (mon_pos _).ne']⟩

omit [IntegrationTheory] [SiteTheory] [ArcTheory] in
theorem extract_gap {z} (hz : z ∈ Pool a) :
    ∃ r > 0, z ∈ Pool (r+a) :=
  let ⟨_,hr,_,h⟩ := exists_gap hz.high zero_lt_one
  ⟨_,hr,hz.lifts,h⟩

omit [Request] [Design] [Block] [Loom] [IntegrationTheory] [SiteTheory] [ArcTheory] in
theorem rate (hr : 0 < r) (p q : ℝ) : ∀ᶠ n : ℕ in atTop, q ≤ n*r+p :=
  (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((q-p)/r))).mono fun _ h =>
    sub_le_iff_le_add.mp ((div_le_iff₀ hr).mp h)

def through (a : ℝ) (F : Dose → A) (lam : Dose) (n : ℕ) : A :=
  ∑ k ∈ Finset.range n, rem a k F lam 0

def total (a : ℝ) (F : Dose → A) (lam : Dose) : A :=
  Classical.epsilon (Convs (through a F lam))

namespace Pure
variable {F : Dose → A} (h : Pure a p F)
include h

theorem through_sub (hr : 0 < r) (hl : lam ∈ Pool (r+2*a))
    {m n : ℕ} (hm : n ≤ m) :
    Price (n*r+p) (through a F lam m - through a F lam n) := by
  induction m, hm using Nat.le_induction with
  | base => rw [sub_self]; exact .zero
  | succ m hm ih =>
    refine Price.sub_trans ?_ ih
    obtain ⟨u,hu,rfl⟩ := extract hl
    unfold through
    rw [Finset.sum_range_succ, add_sub_cancel_left, rem_smul]
    exact (((Price.mon r).pow m).smul (price_term h m hu)).mono
      (add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hr.le) _)

theorem convs (hl : lam ∈ Pool (2*a)) :
    Convs (through a F lam) (total a F lam) := by
  obtain ⟨r,hr,hu⟩ := extract_gap hl
  refine Classical.epsilon_spec (PriceCauchy.complete ?_)
  intro q
  obtain ⟨n,hn⟩ := (rate hr p q).exists
  exact ⟨n, fun _ hi _ hj =>
    ((h.through_sub hr hu hi).sub_trans (h.through_sub hr hu hj).sub_symm).mono hn⟩

theorem tail (hr : 0 < r) (hl : lam ∈ Pool (r+2*a)) (n : ℕ) :
    Price (n*r+p) (through a F lam n - total a F lam) :=
  ((h.convs (hl.mono (le_add_of_nonneg_left hr.le))).sub_price
    ((eventually_ge_atTop n).mono fun _ hn => h.through_sub hr hl hn)).sub_symm

omit [IntegrationTheory] in
theorem residual {z} (hz : z ∈ Pool a) (n) :
    F z - through a F (z ^ 2) n = rem a n F (z ^ 2) z := by
  induction n with
  | zero => simp only [through, Finset.range_zero, Finset.sum_empty, sub_zero, rem]
  | succ n ih =>
    unfold through
    rw [Finset.sum_range_succ, ← sub_sub, ← through, ih]
    simpa only [one_smul, one_pow] using h.radial n z 1 (by rw [one_smul]; exact hz)

theorem reinflate {z} (hz : z ∈ Pool a) :
    total a F (z ^ 2) = F z := by
  obtain ⟨r,hr,g⟩ := extract_gap hz
  obtain ⟨u,hu,rfl⟩ := extract g
  have et : (mon r • u)^2 = mon r^2 • u^2 :=
    funext fun i => mul_pow _ _ _
  refine (h.convs hz.sq).uniq fun q => (rate (mul_pos zero_lt_two hr) p q).mono fun n hn => ?_
  refine Price.sub_symm (Price.mono ?_ hn)
  rw [h.residual hz, et, rem_smul]
  exact (((Price.mon r).pow 2).pow n).smul (price_rem h n hu _ ((Price.mon r).high hr))

end Pure

theorem arc_total {F : K → Dose → A}
    (h : ∀ t ∈ delta, Pure a p (F t)) (hl : Along a F)
    {lam : K → Dose} (ay : Arc lam) (hy : MapsTo lam delta (Pool (2*a))) :
    Arc (fun t => total a (F t) (lam t)) :=
  arc_of_convs
    (fun _ => .sum fun k _ => arc_rem k h hl ay (.const _) hy (fun _ _ => zero_mem_pool))
    (fun _ ht => (h _ ht).convs (hy ht))

theorem liftsOn_total {F : X → Dose → A}
    (h : ∀ t ∈ U, Pure a p (F t)) (hl : Joint a U F)
    {lam : X → Dose} (hy : Profile (2*a) U lam) :
    LiftsOn (fun t => total a (F t) (lam t)) U := by
  let J := {r : ℚ // 2*a < r}
  have : Nonempty J := let ⟨_,hr⟩ := exists_rat_gt (2*a); ⟨_,hr⟩
  refine LiftsOn.glue (fun r : J => fun t => ∀ i ∈ univ, High r.val (lam t i)) ?_ ?_ ?_
  · obtain ⟨_,hs,hc⟩ := Site.compact
    intro r
    exact (DetectOn.highK (hy.lifts.mono (fun _ g => g.1)) _).forall_compact _
      (fun _ => hs) (fun _ hi => let ⟨_,h₁,h₂⟩ := hc hi; ⟨_,h₂,h₁⟩)
  · intro t ht
    obtain ⟨_,hb,hp⟩ := (hy.mem ht).high
    obtain ⟨r,hr,g⟩ := exists_rat_btwn hb
    exact ⟨⟨r,hr⟩,fun i _ => (hp i).high g⟩
  · intro j
    obtain ⟨r,hr,hj⟩ := exists_between (sub_pos.mpr j.property)
    apply LiftsOn.limit
    intro q
    obtain ⟨n,hn⟩ := (rate hr p q).exists
    refine ⟨fun t => through a (F t) (lam t) n,
      (LiftsOn.sum fun k _ => lift_rem k h hl hy (.const zero_mem_pool)).mono (fun _ g => g.1),
      fun _ ht => ((h _ ht.1).tail hr ?_ n).mono hn⟩
    exact ⟨(hy.mem ht.1).lifts,_,lt_sub_iff_add_lt.mp hj,fun i => (ht.2 i trivial).price⟩

/-! ## Conclusion -/

variable {i : Site} {q : ℕ}

theorem Good.construction {F : Dose → A} (h : Good a p i q F) :
    Fits i q F a (fun lam => mon (-a)^q • total a (peel a i q F) lam) where
  hol := fun _ ay hy => (Arc.const _).smul
    (arc_total (fun _ _ => h.pure) (fun _ _ => Arc.const _) ay hy)
  inflate z hz := by
    rw [h.pure.reinflate hz, smul_smul, mul_comm, ← mul_pow, h.peel_eq hz]

theorem Good.fits {F : Dose → A} (h : Good a p i q F) :
    Fits i q F a (desc i q F) :=
  h.construction.desc

theorem arc_desc {F : K → Dose → A}
    (h : ∀ t ∈ delta, Good a p i q (F t))
    (hl : ∀ z ∈ Pool a, Arc (fun t => F t z))
    {lam : K → Dose} (ay : Arc lam) (hy : MapsTo lam delta (Pool (2*a))) :
    Arc (fun t => desc i q (F t) (lam t)) :=
  ((Arc.const _).smul (arc_total (fun _ ht => (h _ ht).pure)
    (Along.peeled hl (fun _ ht => (h _ ht).toRegular) _ _) ay hy)).congr
    (fun _ ht => ((h _ ht).construction.desc_eq (hy ht)).symm)

theorem liftsOn_desc {F : X → Dose → A} {i : X → Site}
    (h : ∀ t ∈ U, Good a p (i t) q (F t)) (hl : Joint a U F) (hi : LiftsOn i U)
    {lam : X → Dose} (hy : Profile (2*a) U lam) :
    LiftsOn (fun t => desc (i t) q (F t) (lam t)) U :=
  ((LiftsOn.const _).smul (liftsOn_total (fun _ ht => (h _ ht).pure)
    (hl.peeled (fun _ ht => (h _ ht).toRegular) hi _) hy)).congr
    (fun _ ht => ((h _ ht).construction.desc_eq (hy.mem ht)).symm)

end Expansion
end

/-! ## Application to the station -/

namespace Proof
open ZoomCalc Expansion Set

variable [Request] [Design] [Block] [Loom]

/-! ## Phase selection

At each site the half-turn phase at color zero supplies exactly the even/odd
parity for satellite sign. A missing color propagates through G by full phase
invariance. -/

variable {v w : Boat} {plate plate' : Tray} {e : Bool} {p p' q : ℝ}
variable {z lam lam' : Dose}

theorem color_shift (x : Bank) (i : Site) (j : Clr) (r : K) (k : Site) (u : Word) :
    x.phase (.single i (Pi.single j r)) k u =
      if k = i then KC.phase (r * u j) • x k u else x k u := by
  rw [Bank.phase]
  by_cases h : k = i
  · subst k; rw [ite_eq_left rfl, Phase.single_same, single_dotProduct]
  · rw [ite_eq_right h, Phase.single_ne h, zero_dotProduct, KC.phase_zero, one_smul]

def half (i : Site) : Phase := .single i (Pi.single 0 K.pi)

theorem half_parity {u : Word} (hu : IntWord u) :
    KC.phase (K.pi * u 0) = KC.ofK ((-1)^satDeg u) := by
  rcases half_int_or (hu 0) with h|h
  · rw [(even_satDeg.mpr h).neg_one_pow, KC.ofK_one]
    convert KC.phase_int_mul_two_pi h using 2; ring
  · rw [satDeg_eq_one.mpr ((half_int_sub_one (hu 0)).mp h), pow_one,
      KC.ofK_neg, KC.ofK_one,
      show K.pi * u 0 = K.pi + (u 0 - 1)/2 * (2*K.pi) by ring,
      KC.phase_add, KC.phase_pi, KC.phase_int_mul_two_pi h, mul_one]

theorem half_phase {x : Bank} (hx : Bank.Tight plate e p x) (i k : Site) (u : Word) :
    x.phase (half i) k u = (sign i k ^ satDeg u) • x k u := by
  rw [half, color_shift, sign]
  split
  · by_cases hz : x k u = 0
    · rw [hz, smul_zero, smul_zero]
    rw [half_parity ((hx.site k).shot hz).1.1.int]
    exact IsScalarTower.algebraMap_smul KC _ _
  · rw [one_pow, one_smul]

theorem inflate_flip (h : v.Deck plate e p) (i : Site) (z : Dose) :
    v.inflate (flip i z) = (v.inflate z).phase (half i) := by
  refine Boat.ext rfl rfl (funext fun k => funext fun u => ?_)
  have ep := half_phase h.matchGrid.tight i k u
  dsimp only [Boat.phase, Boat.inflate, Bank.phase, Bank.inflate, Sheaf.inflate,
    Expansion.flip] at *
  rw [mul_pow, mul_comm (_ ^ _), mul_smul, ← ep, smul_comm]

variable {X R : Type} [Reps X R] {U : Set X}

theorem joint_const (h : v.Deck plate e p) : Boat.Joint (fun _ => v) U where
  grid := ⟨h.reg.lifts_q.comp (.snd .id) (fun _ _ => trivial),
           h.reg.lifts_u.comp (.snd .id) (fun _ _ => trivial)⟩
  speed := .const _
  x := h.fits.lifts.joint

theorem move_const (v : Boat) : Boat.Move (fun _ => v) :=
  ⟨.const _,.const _,.const _⟩

theorem joint_comp {V} (h : Boat.Joint V U)
    {Y S : Type} [Reps Y S] {D : Set Y} {x}
    (lx : LiftsOn x D) (hx : MapsTo x D U) :
    Boat.Joint (fun t => V (x t)) D where
  grid :=
    let l : LiftsOn (fun t : Y × Site => (x t.1,t.2)) (Prod.fst ⁻¹' D) :=
      .pair (lx.comp (.fst .id) (fun _ h => h)) (.snd .id)
    ⟨h.grid.q.comp l (fun _ ht => hx ht), h.grid.u.comp l (fun _ ht => hx ht)⟩
  speed := h.speed.comp lx hx
  x := h.x.compJ lx hx

variable [OptNorm] [Screen.Tidy]

/-! ## Sensors -/

section
variable [FitTheory] [LensTheory]

attribute [local irreducible] Boat.sensor Boat.inflate

theorem sensor_good (h : v.Deck plate false p) (n) :
    Good (c 40) (-Screen.lumen) 0 0 (fun z => (v.inflate z).sensor n) where
  hol := fun _ az dz =>
    ((move_const v).inflate az).sensor (fun _ ht => h.port_full (dz ht)) n
  price _ hz := (h.port_full hz).sensor_price n
  lifts hz :=
    (((joint_const h).inflate hz.lifts).sensor (fun _ ht => ⟨_,_,h.port_full (hz.mem ht)⟩)).comp
      (.pair .id (.const n)) (fun _ ht => ⟨ht,trivial⟩)
  low := Nat.zero_le _
  parity i z hz := by rw [pow_zero, one_smul, inflate_flip h, (h.port_full hz).sensor_phase]
  van hh := (hh rfl).elim

variable [ArcTheory] [SiteTheory] [IntegrationTheory]

theorem sensor_lifts {V} (h : Boat.Joint V U)
    (hw : ∀ t ∈ U, ∃ plate p, (V t).Deck plate false p)
    {lam} (hl : Profile (2 * (c 40 : ℝ)) U lam) {n} (hn : LiftsOn n U) :
    LiftsOn (fun t => (V t).divSensor (lam t) (n t)) U := by
  refine liftsOn_desc (fun t ht => let ⟨_,_,hv⟩ := hw t ht; sensor_good hv (n t)) ?_ (.const 0) hl
  constructor
  intro Y S _ D x z lx hx hz
  exact (((joint_comp h lx hx).inflate hz.lifts).sensor (fun _ ht =>
    let ⟨_,_,hv⟩ := hw _ (hx ht); ⟨_,_,hv.port_full (hz.mem ht)⟩)).comp
      (.pair .id (hn.comp lx hx)) (fun _ ht => ⟨ht,trivial⟩)

public theorem sensorTheory : SensorTheory where
  divSensor_hol h := hol_pi_iff.mpr fun n => (sensor_good h n).fits.hol
  sensor_eq h hz := funext fun n => by
    rw [Boat.divSensor]
    simpa only [pow_zero, one_smul] using (sensor_good h n).fits.inflate _ hz
  arc h hv al dl := fun n =>
    arc_desc (fun _ ht => sensor_good (hv _ ht) n)
      (fun z hz => (h.inflate (.const z)).sensor (fun _ ht => (hv _ ht).port_full hz) n) al dl
  joint h hv ll dl :=
    sensor_lifts (joint_comp h (.fst .id) (fun _ ht => ht.1)) (fun _ ht => hv _ ht.1)
      (Profile.comp ⟨fun _ ht => dl _ ht, ll⟩ (.fst .id) (fun _ ht => ht.1)) (.snd .id)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Degree.Proof.sensorTheory

end

/-! ## Gradient: phase and vacancy tests -/

variable [SecNorm] [Screen.Portal] [HubTheory] {d : Helm}

theorem G_flip (h : v.Divide d plate e p) (hz : z ∈ ampPool) (k i u) :
    (v.inflate (Expansion.flip k z)).G d i u = (sign k i ^ satDeg u) • (v.inflate z).G d i u := by
  have had := h.admit_full (flip_mem k hz)
  rw [inflate_flip h.toDeck] at had ⊢
  rw [(h.admit_full hz).G_phase had, half_phase (h.admit_full hz).tight_G]

-- No component can excite a missing color: phase invariance.

theorem G_absence {i : Site} {j : Clr} (h : v.Admit d plate e p)
    (h0 : ∀ u : Word, u j ≠ 0 → v.x i u = 0)
    {u : Word} (hu : u j ≠ 0) :
    v.G d i u = 0 := by
  let r := K.pi / u j
  let φ := Phase.single i (Pi.single j r)
  have fixed : v.phase φ = v := by
    refine Boat.ext rfl rfl (funext fun k => funext fun y => ?_)
    change Bank.phase (Phase.single i (Pi.single j r)) v.x k y = _
    rw [color_shift]
    split
    · subst k
      by_cases hy : y j = 0
      · rw [hy, mul_zero, KC.phase_zero, one_smul]
      · rw [h0 y hy, smul_zero]
    · rfl
  have h' : (v.phase φ).Admit d plate e p := fixed.symm ▸ h
  have eq := h.G_phase h'
  rw [fixed] at eq
  have eq' := congrFun (congrFun eq.symm i) u
  rw [color_shift, ite_eq_left rfl, show r * u j = K.pi from div_mul_cancel₀ _ hu,
    KC.phase_pi, neg_one_smul] at eq'
  exact neg_eq_self.mp eq'

theorem G_site_zero (h : v.Admit d plate e p) {i : Site} (hz : v.x i = 0) :
    v.G d i = 0 := by
  funext u
  change v.G d i u = 0
  by_contra hn
  obtain ⟨_,hu,_⟩ := ((h.tight_G.site i).shot hn).1.2
  exact hn (G_absence h (fun y _ => congrFun hz y) hu)

theorem G_van {i : Site} (h : v.Divide d plate e p)
    (hz : z ∈ ampPool) (he : z i = 0) {u : Word} (hu : satDeg u ≠ 0) :
    (v.inflate z).G d i u = 0 := by
  refine G_absence (h.admit_full hz) (fun y hy => ?_) (satDeg_eq_zero.not.mp hu)
  rw [Boat.inflate]
  dsimp only
  rw [Bank.inflate_apply, he]
  exact Sheaf.zero_inflate _ hy

attribute [local irreducible] Boat.G Boat.divG

/-! ## Descent -/

section
attribute [local irreducible] Boat.inflate

-- Even with a fixed word outside the regular joint domain.

theorem row_lift {V : X → Boat} {D : X → Helm}
    (hl : Bank.Joint (fun t => (V t).G (D t)) U)
    (ha : ∀ t ∈ U, (V t).Admit (D t) plate e p)
    (i u s) :
    LiftsOn (fun t => (V t).G (D t) i u s) U := by
  by_cases hu : IntWord u
  · exact hl.comp (.pair .id (.const (i,u,s))) (fun _ ht => ⟨ht,hu⟩)
  · refine (LiftsOn.const 0).congr fun t ht => ?_
    have h0 : (V t).G (D t) i u = 0 :=
      by_contra fun hn => hu (((ha t ht).tight_G.site i).shot hn).1.1.int
    exact congrFun h0.symm s

variable [Echo.Box.MotionTheory]

theorem G_good (h : v.Divide d plate e p) (i u s) :
    Good (c 40) (-(c 124 : ℝ)) i (satDeg u) (fun z => (v.inflate z).G d i u s) where
  hol := fun _ az dz =>
    (((move_const v).inflate az).G_const (fun _ ht => h.admit_full (dz ht))
      (fun _ _ _ => by simp only [Boat.inflate, sub_self]; exact .zero)) i u s
  price _ hz := (h.admit_full hz).price_G i u s
  lifts hz :=
    row_lift (((joint_const h.toDeck).inflate hz.lifts).G_const
      (fun _ ht => ⟨_,_,_,h.admit_full (hz.mem ht)⟩))
      (fun _ ht => h.admit_full (hz.mem ht)) i u s
  low := satDeg_le u
  parity k _ hz := congrFun (G_flip h hz k i u) s
  van hu _ hz he := congrFun (G_van h hz he hu) s

variable [ArcTheory] [SiteTheory] [IntegrationTheory]

omit [OptNorm] [SecNorm] [Screen.Tidy] [Screen.Portal] [HubTheory]
  [Echo.Box.MotionTheory] [ArcTheory] [SiteTheory] [IntegrationTheory] in
theorem detect_degree {u : X → Word} (lu : LiftsOn u U)
    (hu : ∀ t ∈ U, IntWord (u t)) (q : ℕ) :
    DetectOn U (fun t => satDeg (u t) = q) := by
  obtain ⟨g,hg⟩ := lu
  refine ⟨fun _ x => satDegRaw (g x) = q, ?_⟩
  intro t ht x hx
  have he := satDeg_ev (hu t ht) (hg ht hx)
  rw [exists_const]
  exact ⟨fun h => he.mono fun e => e.trans h, fun h =>
    Ultra.ev_const.mp ((he.and h).mono (fun e => e.1.symm.trans e.2))⟩

theorem G_lifts {pilot marks} {χ : X → Screen.Signal} {V}
    (h : Boat.Joint V U)
    (hv : ∀ t ∈ U, ∃ plate e p, (V t).Divide ⟨pilot,marks,χ t⟩ plate e p)
    (hc : LiftsOn (Function.uncurry χ) (Prod.fst ⁻¹' U))
    {lam} (hl : Profile (2 * (c 40 : ℝ)) U lam)
    {i u s} (li : LiftsOn i U) (lu : LiftsOn u U) (ls : LiftsOn s U)
    (hu : ∀ t ∈ U, IntWord (u t)) :
    LiftsOn (fun t => (V t).divG ⟨pilot,marks,χ t⟩ (lam t) (i t) (u t) (s t)) U := by
  let F t (z : Dose) := ((V t).inflate z).G ⟨pilot,marks,χ t⟩ (i t) (u t) (s t)
  have fj : Joint (c 40) U F := by
    constructor
    intro Y S _ D x z lx hx hz
    exact (((joint_comp h lx hx).inflate hz.lifts).G
      (hc.comp (.pair (lx.comp (.fst .id) (fun _ h => h.1)) (.snd .id))
        (fun _ ht => hx ht.1))
      (fun _ ht => let ⟨_,_,_,hw⟩ := hv _ (hx ht); ⟨_,_,_,hw.admit_full (hz.mem ht)⟩)).comp
        (.pair .id ((li.pair (lu.pair ls)).comp lx hx)) (fun _ ht => ⟨ht,hu _ (hx ht)⟩)
  refine LiftsOn.glue _ (detect_degree lu hu) (fun _ _ => ⟨_,rfl⟩) fun q => ?_
  have sub : {t ∈ U | satDeg (u t) = q} ⊆ U := fun _ ht => ht.1
  refine (liftsOn_desc (p := -(c 124 : ℝ)) (q := q) ?_
    (fj.comp .id sub) (li.mono sub) (hl.comp .id sub)).congr ?_
  · intro t ht
    obtain ⟨_,_,_,hw⟩ := hv t ht.1
    rw [← ht.2]
    exact G_good hw _ _ _
  · intro t ht
    dsimp only
    rw [Boat.divG, bank, ht.2]

theorem core : DivisionCore where
  bankFits h := by
    unfold Boat.divG
    exact bankFits_iff.mpr fun i u s => (G_good h i u s).fits
  arc h hv slow ac al dl := by
    unfold Boat.divG
    exact fun i u s =>
      arc_desc (fun _ ht => G_good (hv _ ht) i u s)
        (fun z hz =>
          (h.inflate (.const z)).G ac (fun _ ht => (hv _ ht).admit_full hz)
            (fun hm t ht => by dsimp only; unfold Boat.inflate; exact slow hm t ht) i u s)
        al dl
  joint h hv hc ll dl :=
    G_lifts (joint_comp h (.fst .id) (fun _ ht => ht.1)) (fun _ ht => hv _ ht.1)
      (hc.comp (.pair (.fst (.fst .id)) (.snd .id)) (fun _ ht => ht.1))
      (Profile.comp ⟨fun _ ht => dl _ ht,ll⟩ (.fst .id) (fun _ ht => ht.1))
      (.fst (.snd .id)) (.fst (.snd (.snd .id))) (.snd (.snd (.snd .id))) (fun _ ht => ht.2)
  lifts_signal h := (h.admit_full zero_mem_pool).lifts

end

variable [ArcTheory]

section
variable [DivisionCore]

theorem price_div (h : v.Divide d plate e p) (hl : lam ∈ occPool) :
    Price (-(c 124 : ℝ) - 2 * (c 40 : ℝ)) (v.divG d lam) :=
  h.bankFits.price (fun _ hz => (h.admit_full hz).price_G) hl

theorem absent_div (h : v.Divide d plate e p) (hl : lam ∈ occPool) {i}
    (he : v.x i = 0) : v.divG d lam i = 0 := by
  funext u s
  refine eqOn_of_sq (((h.hol.apply i).apply u).apply s) (.const 0) ?_ hl
  intro z hz hp
  have e := G_site_zero (h.admit_full hz) (i := i) (by
    simp only [Boat.inflate, Bank.inflate_apply, he, Sheaf.inflate_zero])
  rw [h.inflate hz, Bank.inflate_apply] at e
  rw [Sheaf.inflate_injective (hp i).ne' (e.trans (Sheaf.inflate_zero _).symm)]
  rfl

variable [FitTheory]

/-! ## Width

Use sparse continuation varying the occupations only where allowed at a
given width. For a charged row, test once the *site* can become active,
marking that site to ensure its charge factor can be divided out. For
neutral rows we always get a test. The width can itself be varied: this
gives exactly what's needed for the `Fits` criterion.
-/

omit [ArcTheory] in
theorem test_site (h : v.Divide d plate e p) (hz : z ∈ ampPool) (hs : plate.Stays p z) (i) :
    Sheaf.Tight (plate i) (e && decide (i = 0)) p
      (Sheaf.inflate (z i) (v.divG d (z^2) i)) := by
  rw [← Bank.inflate_apply, ← h.inflate hz]
  exact ((h.admit hz le_rfl h.tier.2 hs).tight_G.site i).untrim

theorem tight_active (h : v.Divide d plate e p) (hl : lam ∈ occPool) (hs : plate.Stays p lam)
    {i} (hi : v.grid.u i ≠ 0) (hf : (plate i).Fits p) :
    Sheaf.Tight (plate i) (e && decide (i = 0)) p (v.divG d lam i) := by
  have a := Sheaf.solid_tight ((h.buffered i hi).wide h.tier hf)
  refine closed_stays_of_sq a.zero (fun _ _ => a.add) (fun _ _ g => a.smul g _) a.closed
    (h.hol.apply i) (fun _ hd => ⟨_,price_div h hd i⟩) {i}
    (fun _ hm => (Finset.mem_singleton.mp hm).symm ▸ hf) ?_ hl hs
  intro z hz hs hp
  have g := (test_site h hz hs i).inflate (z i)⁻¹
  rwa [← Sheaf.inflate_mul, inv_mul_cancel₀ (hp i (Finset.mem_singleton_self _)),
    Sheaf.inflate_one] at g

theorem tight_neutral (h : v.Divide d plate e p) (hl : lam ∈ occPool) (hs : plate.Stays p lam)
    {i} (hi : v.grid.u i ≠ 0) :
    Sheaf.Tight (plate i).drop (e && decide (i = 0)) p (v.divG d lam i).unsat := by
  have a := Sheaf.solid_tight (h.buffered i hi).drop
  rw [← Sheaf.inflate_at_zero]
  refine closed_stays_of_sq a.zero (fun _ _ => a.add) (fun _ _ g => a.smul g _) a.closed
    (Sheaf.hol_inflate (.const 0) (h.hol.apply i))
    (fun _ hd => ⟨_,Sheaf.price_inflate .zero (price_div h hd i)⟩)
    ∅ (by simp) ?_ hl hs
  intro z hz hs _
  have g := (test_site h hz hs i).fits.unsat
  rwa [← Sheaf.inflate_at_zero, ← Sheaf.inflate_mul, zero_mul] at g

theorem fits_div (h : v.Divide d plate e p) (hl : lam ∈ occPool) (hs : plate.Stays p lam) :
    Bank.Fits plate e p (v.divG d lam) where
  site i := by
    by_cases hi : v.grid.u i = 0
    · rw [absent_div h hl (h.absent i hi)]
      exact .zero
    exact (Sheaf.fits_iff (h.buffered i hi)).mpr
      ⟨tight_neutral h hl hs hi,
        fun _ hq ht => tight_active (h.mono hq ht.2) hl (hs.mono hq) hi⟩
  lifts :=
    ((joint_const h.toDeck).divG (fun _ _ => ⟨_,_,_,h⟩)
      (Profile.const hl).lifts (fun _ _ => hl)).liftsVal (mem_univ (0:K))

theorem profile : DivisionProfile where
  price := price_div
  price_sub_natural h hl :=
    (h.bankFits.sub h.natural.bankFits).price (fun _ hz => (h.admit_full hz).sub_reg) hl
  price_sub_pair h h' hl :=
    ((h.bankFits.sub h.natural.bankFits).sub ((h'.bankFits.sub h.natural.bankFits).smul _)).price
      (fun _ hz => (h.admit_full hz).sub_pair (h'.admit_full hz)) hl
  divG_plain h hq he hl :=
    bank_eqOn_of_inflate h.hol (h.divide_plain hq).hol (fun z hz _ => by
      rw [← h.inflate hz, ← (h.divide_plain hq).inflate hz,
        (h.admit_full hz).G_plain hq he]) hl
  divG_site_zero h hl := absent_div h hl
  fits_divG := fits_div

end

variable [FitTheory]

section
variable [DivisionProfile]

/-! ## Covariance -/

theorem phase (h : v.Divide d plate e p)
    {φ} (hs : (v.phase φ).Divide d plate' e p') (hl : lam ∈ occPool) :
    (v.phase φ).divG d lam = Bank.phase φ (v.divG d lam) := by
  rw [← Bank.act_one]
  refine bank_eqOn_of_inflate (g := fun lam => Bank.act 1 φ (v.divG d lam))
    hs.hol (fun _ al dl => Bank.arc_act (h.hol al dl) 1 φ) ?_ hl
  intro z hz _
  have g := hs.admit_full hz
  rw [← Boat.phase_inflate] at g
  rw [← hs.inflate hz, ← Boat.phase_inflate, (h.admit_full hz).G_phase g, h.inflate hz,
    ← Bank.act_one, Bank.act_inflate]

theorem rotate (h : v.Divide d plate e p)
    (ha : v.Axial) (hs : ∀ θ, ∃ plate' p', (v.rotate θ).Divide d plate' e p')
    (hl : lam ∈ occPool) (θ) :
    (v.rotate θ).divG d lam = Bank.rotate θ (v.divG d lam) := by
  obtain ⟨_,_,ht⟩ := hs θ
  refine bank_eqOn_of_inflate (g := fun lam => Bank.act (KS3.az θ) 0 (v.divG d lam))
    ht.hol (fun _ al dl => Bank.arc_act (h.hol al dl) (KS3.az θ) 0) ?_ hl
  intro z hz _
  rw [← ht.inflate hz, ← Boat.rotate_inflate, (h.admit_full hz).G_rotate (ha.inflate z),
    h.inflate hz, Bank.rotate, Bank.act_inflate]
  intro θ'
  obtain ⟨_,_,hw⟩ := hs θ'
  rw [Boat.rotate_inflate]
  exact ⟨_,_,hw.admit_full hz⟩

omit [FitTheory] in
theorem reindex (h : v.Divide d plate e p) (hw : w.Divide d plate' e p')
    {σ} (hs : Boat.Reindex σ v w) (hl : lam ∈ occPool) (i) :
    w.divG d (lam ∘ σ) i = v.divG d lam (σ i) := by
  funext u s
  have ha : Hol (fun lam => w.divG d (lam ∘ σ) i u s) occPool :=
    fun _ al dl => hw.hol (fun i => al (σ i)) (fun _ ht => (dl ht).comp hs.lifts) i u s
  refine eqOn_of_sq ha (((h.hol.apply _).apply _).apply _) ?_ hl
  intro z hz hp
  have hz' := hz.comp hs.lifts
  have he := (h.admit_full hz).G_reindex (hw.admit_full hz') (hs.inflate z) i
  rw [h.inflate hz, hw.inflate hz', Bank.inflate_apply, Bank.inflate_apply] at he
  exact congrFun (congrFun (Sheaf.inflate_injective (hp (σ i)).ne' he) u) s

omit [FitTheory] in
theorem ghost (h : v.Divide d plate e p) (hw : w.Divide d plate' e p')
    (hf : Boat.Flux v w) (hl : lam ∈ occPool) (hl' : lam' ∈ occPool)
    (he : ∀ i, v.x i ≠ 0 → lam' i = lam i) :
    w.divG d lam' = v.divG d lam := by
  funext i
  by_cases hi : v.x i = 0
  · rw [h.divG_site_zero hl hi, hw.divG_site_zero hl' (by rw [hf.x]; exact hi)]
  funext u s
  refine agree_of_sq (((hw.hol.apply i).apply u).apply s) (((h.hol.apply i).apply u).apply s)
    ?_ hl' hl he
  intro z' hz' z hz _ hp he'
  have g := congrFun ((h.admit_full hz).G_flux (hw.admit_full hz') (hf.inflate he')) i
  rw [h.inflate hz, hw.inflate hz', Bank.inflate_apply, Bank.inflate_apply, he' i hi] at g
  rw [Sheaf.inflate_injective (hp i).ne' g]

/-! ## Ward identities -/

omit [ArcTheory] in
theorem covers_square [SiteTheory] (h : v.Divide d plate e p)
    (hz : z ∈ ampPool) (hp : ∀ i, 0 < z i) :
    Bank.Covers v.grid v.speed.Ω (z^2) (v.divG d (z^2)) v.x where
  phaseTap i j := by
    have w := (h.admit_full hz).ward_phase (.single i (Pi.single j 1))
    rw [h.inflate hz] at w
    dsimp only [Boat.inflate] at w
    rw [Bank.rPhase_inflate, Bank.pair_inflate, Bank.costPair_rPhase_site,
      budPair_rPhase_single] at w
    exact (mul_eq_zero.mp w).resolve_left (by split
                                              · exact pow_ne_zero _ (hp i).ne'
                                              · exact one_ne_zero)
  time := by
    rw [← Bank.pair_inflate, ← h.inflate hz, ← h.plain.rTime_inflate]
    exact (h.admit_full hz).ward_time
  turn a ha := by
    rw [← Bank.pair_inflate, ← h.inflate hz, ← h.plain.rTurn_inflate]
    exact (h.admit_full hz).ward_turn ha

variable [PairTheory]

omit [ArcTheory] [HubTheory] in
theorem hol_ward (h : v.Divide d plate e p) {x : Bank} (hx : x.Plain) :
    Hol (fun lam => Bank.costPair lam (v.divG d lam) x) occPool :=
  fun _ al dl =>
    Bank.arc_costPair (fun _ ht => h.plain_divG (dl ht)) (fun _ _ => hx)
      (h.hol al dl) (.const x) (fun _ ht => (dl ht).lifts) al

theorem covers [SiteTheory] (h : v.Divide d plate e p) (hl : lam ∈ occPool) :
    Bank.Covers v.grid v.speed.Ω lam (v.divG d lam) v.x where
  phaseTap i j :=
    eqOn_of_sq (f := fun lam => phaseTap (lam i) (v.divG d lam i) (v.x i) j)
      (fun _ al dl => arc_phaseTap (fun _ ht => (h.plain_divG (dl ht)).site i)
        (fun _ _ => h.plain.site i) (h.hol al dl i) (.const _) (al i) j)
      (.const 0) (fun _ hz hp => (covers_square h hz hp).phaseTap i j) hl
  time :=
    eqOn_of_sq (hol_ward h (h.plain.retain.time h.reg)) (.const 0)
      (fun _ hz hp => (covers_square h hz hp).time) hl
  turn a ha :=
    eqOn_of_sq (hol_ward h (h.plain.retain.spin a)) (.const 0)
      (fun _ hz hp => (covers_square h hz hp).turn a ha) hl

/-! ## Green reciprocity -/

def bil (v : Boat) (d : Helm) (x y : K → Bank) (lam : Dose) : K :=
  Bank.costPair lam (difZ (fun t => (v.carry (x t)).divG d lam) 0 1) (difZ y 0 1)

omit [HubTheory] in
theorem leg {x y} (ax : Arc x) (ay : Arc y)
    (hx : ∀ t ∈ delta, (v.carry (x t)).Divide d plate e p)
    (hy : ∀ t ∈ delta, (v.carry (y t)).Divide d plate e p) :
    Hol (bil v d x y) occPool ∧
      ∀ z ∈ ampPool, bil v d x y (z^2) =
        Bank.pair
          (difZ (fun t => ((v.carry (x t)).inflate z).G d) 0 1)
          (difZ (fun t => Bank.inflate z (y t)) 0 1) := by
  have m : Boat.Move (fun t => v.carry (x t)) := ⟨.const _,.const _,ax⟩
  have s := m.stream hx (fun _ _ _ => by simp [Boat.carry])
  have py : ∀ t ∈ delta, Bank.Plain (y t) := fun _ ht => (hy _ ht).plain
  constructor
  · exact fun _ al dl =>
      Bank.arc_costPair (fun _ ht => s.dif.plain _ (dl ht) 0 zero_mem_delta)
        (fun _ _ => Bank.solid_plain.dif ay py zero_mem_delta)
        ((s.dif_fits zero_mem_delta).hol al dl) (.const _) (fun _ ht => (dl ht).lifts) al
  · intro z hz
    rw [bil, ← Bank.pair_inflate, s.dif_inflate zero_mem_delta hz]
    exact congrArg _ (Bank.solid_plain.eye_dif ay py zero_mem_delta
      (Bank.eyeInflate (hz.price.mono (Nat.cast_nonneg _))))

theorem green {x y} (ax : Arc x) (ay : Arc y) (hxy : x 0 = y 0)
    (hx : ∀ t ∈ delta, (v.carry (x t)).Divide d plate e p)
    (hy : ∀ t ∈ delta, (v.carry (y t)).Divide d plate e p)
    (hl : lam ∈ occPool) :
    bil v d x y lam = bil v d y x lam := by
  obtain ⟨l,le⟩ := leg ax ay hx hy
  obtain ⟨r,re⟩ := leg ay ax hy hx
  refine eqOn_of_sq l r ?_ hl
  intro z hz _
  rw [le z hz, re z hz]
  exact Boat.green v
    (Bank.arc_inflate (.const z) ax) (Bank.arc_inflate (.const z) ay)
    (congrArg _ hxy)
    (fun _ ht => (hx _ ht).admit_full hz) (fun _ ht => (hy _ ht).admit_full hz)

theorem finish [SiteTheory] : DivisionTheory where
  covers := covers
  green := green
  divG_phase h := phase h
  divG_rotate := rotate
  divG_reindex h hw := reindex h hw
  divG_ghost := ghost

end

public theorem divisionTheory [SiteTheory] [IntegrationTheory] [Echo.Box.MotionTheory]
    [PairTheory] : DivisionTheory :=
  haveI := core
  haveI := profile
  finish

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Degree.Proof.divisionTheory

end Proof

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Degree
