module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysPrimCounter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysPanel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysNeutralTill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.SysWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysRawWarm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Spectral toolkit for tuning

ADS janchor, jbelt. General tools for passing expected measurements
of the time-modulated junction system from those of the *steady*
one, and for introducing script impulses and quarter turns. Also
foundations on the reduced equations and the loaded remainder.

* `Ice`: relation between beat coefficients and frozen samples.
  Closed under the sums we use (Fubini).
* `Ice.thaw`: Fourier extraction, lossless in price.
* Connection to the pointwise raw system: `ice_tally`.
* `veil`: activating probes; quarter turns.
* `Script.Pair.tally`: at a specified radius of the variables,
  in the cold solve we needn't worry about through terms, shifted
  terms or activated probes; also a script impulse only shows up
  in the corresponding high jump, to very good accuracy.
* `lowDegree_cold`, `step`: for Lipschitz gains by interpolation.
* `Nudge`: rough bounds for preserving runs.
* `Deep.static`, `Deep.lip`: wallet bounds on the loaded remainder.
* `finish`: final application of quarter turns.
* `Meter`, `Booth`: the reduced readings, their prices and their
  freezing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace Ext.J.Tune
open scoped Stamp StampCalc

open Pod ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

section

/-! ## Classical coefficient bound -/

section
open intervalIntegral

private def expi (j : ℤ) (t : ℝ) : ℂ := Complex.exp (((j:ℝ)*t:ℝ) * Complex.I)

private theorem norm_expi (j t) : ‖expi j t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem expi_orth {j : ℤ} (hj : j ≠ 0) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), expi j t) = 0 := by
  have e t : expi j t = Complex.exp (j * Complex.I * t) := by
    unfold expi
    rw [Complex.ofReal_mul, Complex.ofReal_intCast, mul_right_comm]
  simp_rw [e]
  rw [integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hj) Complex.I_ne_zero)]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero]
  rw [mul_right_comm, mul_assoc, Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

private theorem loudness (I : Finset ℤ) (c : ℤ → ℂ) {j} (hj : j ∈ I) :
    ∃ t : ℝ, |t| ≤ 2 * Real.pi ∧
      ‖c j‖ ≤ ‖∑ k ∈ I, expi k t * c k‖ := by
  let d := 2 * Real.pi
  have pos : 0 < d := mul_pos two_pos Real.pi_pos
  let P (t : ℝ) := ∑ k ∈ I, expi (k-j) t * c k
  have h (k : ℤ) : Continuous (fun t => expi (k-j) t * c k) := by
    unfold expi
    fun_prop
  have hp : Continuous P := continuous_finsetSum _ (fun k _ => h k)
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr pos.le) hp.norm.continuousOn
  refine ⟨t, (abs_of_nonneg ht.1).le.trans ht.2, ?_⟩
  have hp' : (∫ t in (0 : ℝ)..d, P t) = d • c j := by
    unfold P
    rw [integral_finsetSum (s := I) (fun k _ => (h k).intervalIntegrable _ _),
      Finset.sum_eq_single_of_mem j hj]
    · simp only [sub_self, expi, Int.cast_zero, zero_mul, Complex.ofReal_zero,
        Complex.exp_zero, one_mul, integral_const, sub_zero]
    intro k _ hne
    rw [integral_mul_const, expi_orth (sub_ne_zero.mpr hne), zero_mul]
  have hu : ∀ u ∈ Set.uIoc 0 d, ‖P u‖ ≤ ‖P t‖ := by
    rw [Set.uIoc_of_le pos.le]
    exact fun u h => hm ⟨h.1.le, h.2⟩
  have k := norm_integral_le_of_norm_le_const hu
  rw [hp', sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos pos,
    mul_comm _ d, mul_le_mul_iff_right₀ pos] at k
  refine k.trans_eq ?_
  have e i : expi (i-j) t = expi (-j) t * expi i t := by
    unfold expi
    rw [sub_eq_add_neg, add_comm i, Int.cast_add, add_mul,
      Complex.ofReal_add, add_mul, Complex.exp_add]
  simp only [P, e, mul_assoc, ← Finset.mul_sum, norm_mul, norm_expi, one_mul]

end

section
open Ultra
variable [Zoom] [Request] [Design] [Forecast]

omit [Request] [Design] [Forecast] in
private theorem extract [GenericTheory] {n : Zed} {f : n.set → KC} (hf : Lifts f) (i : n.set) :
    ∃ t : K, (f i).abs ≤
      (∫ᶻ k, KC.phase (k.val.val * t) * f k ∂tabZ n.set).abs := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨j,hj⟩ := exists_reads i
  have hu : Ev (∃ t, |t| ≤ 2 * Real.pi ∧
      ‖c j‖ ≤ ‖∑ k ∈ tableZ n.set, expi k t * c k‖) :=
    hj.mem_tableZ.mono fun h => loudness _ _ h
  obtain ⟨u,hu⟩ := ev_exists.mp hu
  have mod : Moderate u :=
    (Moderate.const (2 * Real.pi)).of_bound (.of_abs_le
      (hu.mono fun h => h.1.trans (le_abs_self _)))
  have model : Models (fun k => KC.phase (k.val.val * K.of u) * f k)
      (fun k => expi k u * c k) :=
    fun {k} h {_} hr => (((Zed.reads.mp hr.val).mul mod.reads).phase).mul (hc h hr)
  exact ⟨_, (hc (Set.mem_univ _) hj).norm.le model.reads_tabInt.norm (hu.mono And.right)⟩

/-! ## Frozen data -/

omit [Zoom] [Request] [Design] [Forecast] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.LiftsOn.runAt
    {A R B S C T : Type} [Reps A R] [Reps B S] [Reps C T]
    {U : Set A} {f : B → C} {g : A → B} (hf : Lifts f) (hg : LiftsOn g U) :
    LiftsOn (fun a => f (g a)) U :=
  hg.post hf

variable (s : Stage)

def sample (f : Beat → KC) (t : K) : KC :=
  ∫ᶻ j : s.topBeat.set, KC.phase (j.val.val * t) * f (0,j.val) ∂tabZ _

theorem sample_hold (f : Beat → KC) (t : K) :
    hold s t f 0 = sample s f t :=
  ite_eq_right (not_not_intro rfl)

/-- Tracks frozen values `g` of coefficients `f`. -/
structure Ice (f : Beat → KC) (g : K → KC) : Prop where
  lifts : Lifts f
  off (i : Beat) : ¬ (i.1 = 0 ∧ i.2 ∈ s.topBeat.set) → f i = 0
  sample_eq (t) : sample s f t = g t

namespace Ice

variable {s} {f f' : Beat → KC} {g g' : K → KC}

theorem thaw [GenericTheory] {p : ℝ} (h : Ice s f g) (hp : ∀ t, Price p (g t)) (i : Beat) :
    Price p (f i) := by
  by_cases hi : i.1 = 0 ∧ i.2 ∈ s.topBeat.set
  swap
  · rw [h.off i hi]
    exact Price.zero
  have lf : Lifts (fun j : s.topBeat.set => f (0,j.val)) :=
    h.lifts.runAt (.pair (.const _) (.val .id))
  obtain ⟨t, ht⟩ := extract lf ⟨_, hi.2⟩
  change (f (0, i.2)).abs ≤ (sample s f t).abs at ht
  rw [h.sample_eq, show ((0, i.2) : Beat) = i from Prod.ext hi.1.symm rfl] at ht
  exact price_norm_iff.mp ((price_norm_iff.mpr (hp t)).of_le (KC.abs_nonneg _) ht)

theorem congr (h : Ice s f g) (e : ∀ i, f i = f' i) (e' : ∀ t, g t = g' t) :
    Ice s f' g' :=
  (funext e) ▸ (funext e') ▸ h

theorem zero : Ice s (fun _ => 0) (fun _ => 0) where
  lifts := .const _
  off _ _ := rfl
  sample_eq _ := by simp only [sample, mul_zero, integralZ_zero]

theorem add (h : Ice s f g) (h' : Ice s f' g') :
    Ice s (fun i => f i + f' i) (fun t => g t + g' t) where
  lifts := h.lifts.add h'.lifts
  off i hi := by rw [h.off i hi, h'.off i hi, add_zero]
  sample_eq t := by
    rw [← h.sample_eq, ← h'.sample_eq]
    simp only [sample, mul_add, integralZ_add]

theorem sub (h : Ice s f g) (h' : Ice s f' g') :
    Ice s (fun i => f i - f' i) (fun t => g t - g' t) where
  lifts := h.lifts.sub h'.lifts
  off i hi := by rw [h.off i hi, h'.off i hi, sub_zero]
  sample_eq t := by
    rw [← h.sample_eq, ← h'.sample_eq]
    simp only [sample, mul_sub, integralZ_sub]

theorem mul_const (h : Ice s f g) (z : KC) :
    Ice s (fun i => f i * z) (fun t => g t * z) where
  lifts := h.lifts.mul (.const _)
  off i hi := by rw [h.off i hi, zero_mul]
  sample_eq t := by
    rw [← h.sample_eq]
    simp only [sample, ← mul_assoc, integralZ_mul_const_c]

theorem const_mul (h : Ice s f g) (z : KC) :
    Ice s (fun i => z * f i) (fun t => z * g t) :=
  (h.mul_const z).congr (fun _ => mul_comm ..) (fun _ => mul_comm ..)

theorem const_smul (h : Ice s f g) (z : K) :
    Ice s (fun i => z • f i) (fun t => z • g t) := by
  simp only [KC.smul_def]
  exact h.const_mul z

theorem div_const (h : Ice s f g) (z : KC) :
    Ice s (fun i => f i / z) (fun t => g t / z) := by
  simp only [div_eq_mul_inv]
  exact h.mul_const _

theorem sum {ι : Type} {u : Finset ι} {f : Beat → ι → KC} {g : K → ι → KC}
    (h : ∀ a ∈ u, Ice s (fun i => f i a) (fun t => g t a)) :
    Ice s (fun i => ∑ a ∈ u, f i a) (fun t => ∑ a ∈ u, g t a) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert a u ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem integral [GenericTheory] {A R : Type} [Reps A R] {μ : MeasureZ A} [μ.Finite]
    {f : Beat → A → KC} {g : K → A → KC}
    (hl : LiftsOn (Function.uncurry f) (Set.univ ×ˢ μ.set))
    (h : ∀ x ∈ μ.set, Ice s (fun i => f i x) (fun t => g t x)) :
    Ice s (fun i => ∫ᶻ x, f i x ∂μ) (fun t => ∫ᶻ x, g t x ∂μ) where
  lifts := hl.integralZ_finite
  off i hi := by
    refine Eq.trans ?_ (integralZ_zero μ)
    exact integralZ_congr (fun x hx => (h x hx).off _ hi)
  sample_eq t := by
    simp only [sample, ← integralZ_const_mul_c]
    rw [integralZ_swap_finite]
    · exact integralZ_congr fun x hx => (h x hx).sample_eq _
    · exact .mul
        (.phase (.mul (Zed.lifts_val_iff.mpr (.val (.fst .id))) (.const _)))
        (hl.comp (.pair (.pair (.const _) (.val (.fst .id))) (.snd .id))
          (fun _ h => ⟨trivial,h.2⟩))

theorem tab [GenericTheory] {A R : Type} [Reps A R] [Tabular A]
    {f : Beat → A → KC} {g : K → A → KC} (hl : Lifts (Function.uncurry f))
    (h : ∀ x, Ice s (fun i => f i x) (fun t => g t x)) :
    Ice s (fun i => ∫ᶻ x, f i x ∂tabZ A) (fun t => ∫ᶻ x, g t x ∂tabZ A) :=
  integral (hl.restrict _) fun x _ => h x

end Ice

/-! ## Sampling legal inputs -/

variable {s} {f : Beat → KC} {w : ℝ}

theorem inside (hw : Width s w) {i} (h : s.Allows w i) : i.2 ∈ s.topBeat.set :=
  (h.mem_beats (hw.2.trans (by stamp_price s.weight_pos))).2

theorem ice_of (hw : Width s w) (hf : Lifts f) {g}
    (h : ∀ i, f i ≠ 0 → s.Allows w i ∧ i.1 = 0)
    (e : ∀ t, hold s t f 0 = g t) :
    Ice s f g where
  lifts := hf
  off i hi := by_contra fun hn => hi ⟨(h i hn).2, inside hw (h i hn).1⟩
  sample_eq t := (sample_hold ..).symm.trans (e t)

theorem ice_sample (hw : Width s w) (hf : Lifts f)
    (h : ∀ i, f i ≠ 0 → s.Allows w i ∧ i.1 = 0) :
    Ice s f (sample s f) :=
  ice_of hw hf h (sample_hold _ _)

theorem center (s : Stage) : 0 ∈ s.topBeat.set :=
  (Stage.Allows.zero.mem_beats le_rfl).2

theorem hold_off (h : ∀ i, f i ≠ 0 → i.1 = 0) (t : K) {i} (hn : i ≠ 0) :
    hold s t f i = 0 := by
  by_cases hi : i.2 = 0
  · rw [hold, ite_eq_right (not_not_intro hi)]
    exact tabInt_zero fun j => by
      have : f (i.1,j.val) = 0 := by_contra fun ne => hn (Prod.ext (h (i.1,j.val) ne) hi)
      rw [this, mul_zero]
  exact ite_eq_left hi

variable [GenericTheory]

theorem sample_dc (h : ∀ i, f i ≠ 0 → i = 0) (t : K) :
    sample s f t = f 0 := by
  rw [sample, tabInt_single ⟨0,center s⟩]
  · rw [Zed.val_zero, zero_mul, KC.phase_zero, one_mul]
    rfl
  · intro j hj
    have : f (0,j.val) = 0 := by_contra fun hn => hj (Subtype.ext (congrArg Prod.snd (h _ hn)))
    rw [this, mul_zero]

theorem hold_dc (h : ∀ i, f i ≠ 0 → i = 0) (t : K) (i) :
    hold s t f i = f i := by
  by_cases hi : i = 0
  · rw [hi, sample_hold, sample_dc h]
  rw [hold_off (fun j hj => congrArg Prod.fst (h j hj)) t hi]
  exact (not_ne_iff.mp (fun hn => hi (h _ hn))).symm

theorem lifts_sample {A R : Type} [Reps A R] {f : Beat → A → KC}
    (h : Lifts (Function.uncurry f)) (t : K) :
    Lifts (fun x => sample s (fun i => f i x) t) :=
  .tabInt (.mul (.phase (.mul (Zed.lifts_val_iff.mpr (.val (.snd .id))) (.const _)))
    (h.runAt (.pair (.pair (.const _) (.val (.snd .id))) (.fst .id))))

omit [GenericTheory] in
private theorem lifts_node (hf : Lifts f) (t : K) :
    Lifts (fun j : s.topBeat.set => KC.phase (j.val.val * t) * f (0,j.val)) :=
  .mul (.phase (.mul (Zed.lifts_val_iff.mpr (.val .id)) (.const _)))
    (hf.runAt (.pair (.const _) (.val .id)))

theorem price_sample {p : ℝ} (hf : Lifts f) (hp : ∀ i, Price p (f i)) (t : K) :
    Price (s.fy (-35 * s.b') + p) (sample s f t) :=
  price_tabInt (Zed.count_floor_price (by stamp_price s.weight_pos)) (lifts_node hf _)
    fun _ => ((Price.phase _).mul (hp _)).mono (zero_add _).ge

theorem conj_sample (hf : Lifts f) (t : K) :
    conj (sample s f t) = sample s (fun i => conj (f (-i))) t := by
  let e (j : s.topBeat.set) : s.topBeat.set := ⟨-j.val, (abs_neg j.val).le.trans j.2⟩
  have hi : Function.Involutive e := fun j => Subtype.ext (neg_neg _)
  have he : Lifts e := .subtype_mk (.neg (.val .id)) _
  unfold sample
  rw [← tabInt_comp he hi.bijective (lifts_node hf _), conj_integralZ]
  simp only [map_mul, KC.conj_phase, e, Zed.val_neg, neg_mul, neg_neg, Prod.neg_mk, neg_zero]

theorem real_sample (hf : Lifts f) (h : ∀ i, conj (f (-i)) = f i) (t : K) :
    conj (sample s f t) = sample s f t := by
  rw [conj_sample hf, funext h]

theorem anti_sample (hf : Lifts f) (h : ∀ i, conj (f (-i)) = -f i) (t : K) :
    conj (sample s f t) = -sample s f t := by
  rw [conj_sample hf]
  simp only [h, sample, mul_neg, integralZ_neg]

/-! ## Connection with the raw equations -/

variable {b : Book} {r : Pod.Row b} {π : Prism s b}

theorem freeze_needle (fr : Cold.Freezable r) (t : K) :
    (r.freeze s t).needle = r.needle :=
  funext fun i => funext fun a => hold_dc (fun _ hn =>
    fr.2 _ (fun h => hn (congrFun h a))) t i

theorem freeze_dc (v : r.Valid s w) (fr : Cold.Freezable r) (t : K) :
    (r.freeze s t).DC where
  strike a i h := by_contra fun hn => h
    (hold_off (fun _ e => (v.strike a _ e).2) t hn)
  pace k i h := by_contra fun hn => h
    (hold_off (fun _ e => (v.pace k _ e).2) t hn)
  thru _ _ h := (h rfl).elim
  needle i := by rw [freeze_needle fr]; exact fr.2 _

theorem freeze_id (dc : r.DC) (thru : r.thru = 0) (t : K) :
    r.freeze s t = r :=
  Pod.Row.ext
    (funext fun a => funext (hold_dc (dc.strike a) t))
    (funext fun k => funext (hold_dc (dc.pace k) t))
    rfl thru.symm (freeze_needle ⟨thru,dc.needle⟩ t)

end

/-! ## Quarter turns -/

variable [Zoom]

def rot (d : Fin 4) : KC := KC.I ^ d.val

theorem rot_zero : rot 0 = 1 := pow_zero _

theorem rot_price (d) : ExactPrice 0 (rot d) := by
  simpa only [rot, mul_zero] using ExactPrice.I.pow d.val

theorem rot_add (d g) : rot (d + g) = rot d * rot g := by
  have h : KC.I ^ 4 = 1 := by rw [show 4=2+2 from rfl, pow_add, KC.I_sq, neg_mul_neg, mul_one]
  unfold rot
  rw [Fin.val_add, ← pow_eq_pow_mod _ h, pow_add]

theorem rot_neg (d) : rot (-d) = conj (rot d) := by
  apply mul_right_cancel₀ (rot_price d).low.ne_zero
  rw [← rot_add, neg_add_cancel, rot_zero, rot, map_pow, ← mul_pow, KC.conj_I, neg_mul,
    KC.I_mul_I, neg_neg, one_pow]

variable {b : Book}

/-- Phase of an atom under quarter turns of its wave. -/
def turn (g : b.Wave → Fin 4) (a : Atom b) : KC :=
  rot ((a.1 : ℤ) • g a.2)

theorem turn_flip (g : b.Wave → Fin 4) (a : Atom b) :
    turn g (-a.1, a.2) = conj (turn g a) := by
  simp only [turn, Units.val_neg, neg_smul, rot_neg]

theorem lifts_turn {g : b.Wave → Fin 4} (h : Lifts g) : Lifts (turn g) :=
  LiftsOn.standard (.pair (.fst .id) (h.runAt (.snd .id)))
    (fun z : ℤˣ × Fin 4 => rot ((z.1 : ℤ) • z.2))

theorem prod_turn (g : b.Wave → Fin 4) (m : Ink b.Wave) :
    (m.map (turn g)).prod = rot (m.word.dot g) := by
  rw [Word.dot_word]
  induction m using Multiset.induction with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, rot_zero]
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.sum_cons, rot_add, ih]
    rfl

abbrev Choices (b : Book) := b.Probe → Fin 4

def color (c : Choices b) (m : Ink b.Wave) : KC :=
  rot ((b.narrator m).dot (Sum.elim (fun _ => 0) c))

theorem color_turn (q : b.Quarters) {c : Choices b} (lc : Lifts c) :
    ∃ g : b.Wave → Fin 4, Lifts g ∧
      ∀ m, b.Clear m → color c m = (m.map (turn g)).prod := by
  obtain ⟨g,lg,h,j⟩ := q c lc
  refine ⟨g,lg,fun m hm => ?_⟩
  rw [prod_turn, (b.clearVia_narrator hm).1, Book.read, Word.dot_dot]
  exact congrArg rot ((b.narrator m).dot_congr fun
    | .inl i, _ => (h i).symm
    | .inr p, _ => (j p).symm)

def Released (b : Book) (j : ℕ) (m : Ink b.Wave) : Prop :=
  b.Clear m ∧ ∀ p, b.narrator m (.inr p) ≠ 0 → b.layer p < j

open Classical in
def veil (j : ℕ) (c : Choices b) (m : Ink b.Wave) : KC :=
  if Released b j m then color c m else 0

namespace Veil

variable {j : ℕ} {c : Choices b} {m : Ink b.Wave}

theorem release (h : veil j c m ≠ 0) : Released b j m :=
  by_contra fun hn => h (ite_eq_right hn)

theorem price : Price 0 (veil j c m) := by
  unfold veil
  split
  · exact (rot_price _).price
  · exact .zero

theorem pure (hm : b.Pure m) : veil j c m = 1 := by
  have rel : Released b j m := ⟨hm.1, fun p h => (h (hm.2 p)).elim⟩
  have col : (b.narrator m).dot (Sum.elim (fun _ => 0) c) = 0 :=
    Eq.trans ((b.narrator m).dot_congr (g := 0) fun
      | .inl _, _ => rfl
      | .inr p, hp => (Finsupp.mem_support_iff.mp hp (hm.2 p)).elim)
      (b.narrator m).dot_zero
  rw [veil, ite_eq_left rel, color, col, rot_zero]

theorem start (h : veil 0 c m ≠ 0) : b.Pure m :=
  ⟨(release h).1, fun p => by_contra fun hn =>
    Nat.not_lt_zero _ ((release h).2 p hn)⟩

theorem change {c' : Choices b} (agree : ∀ p, b.layer p < j → c' p = c p)
    (h : veil (j+1) c' m ≠ veil j c m) :
    ∃ p, b.layer p = j ∧ b.narrator m (.inr p) ≠ 0 := by
  by_cases hm : Released b j m
  · have hm' : Released b (j+1) m :=
      ⟨hm.1, fun p hp => Nat.lt_succ_of_lt (hm.2 p hp)⟩
    exfalso
    apply h
    rw [veil, veil, ite_eq_left hm', ite_eq_left hm]
    exact congrArg rot ((b.narrator m).dot_congr fun
      | .inl _, _ => rfl
      | .inr p, hp => agree p (hm.2 p (Finsupp.mem_support_iff.mp hp)))
  rw [show veil j c m = 0 from ite_eq_right hm] at h
  have hk := release h
  by_contra hn
  exact hm ⟨hk.1, fun p hp => (Nat.le_of_lt_succ (hk.2 p hp)).lt_of_ne
    (fun e => hn ⟨p,e,hp⟩)⟩

variable [Request] [Design] [Forecast] {s : Stage}

theorem flip (d : b.Decoding s) (hm : m.card ≤ s.storeCap) :
    veil j c m.flip = conj (veil j c m) := by
  have e : Released b j m.flip ↔ Released b j m := by
    simp only [Released, Book.clear_flip, d.narrator_flip hm,
      Finsupp.coe_neg, Pi.neg_apply, ne_eq, neg_eq_zero]
  by_cases h : Released b j m
  · rw [veil, ite_eq_left (e.mpr h), veil, ite_eq_left h, color, color, d.narrator_flip hm,
      Word.neg_dot, rot_neg]
  rw [veil, ite_eq_right (e.not.mpr h), veil, ite_eq_right h, map_zero]

theorem path (d : b.Decoding s) {p : b.Probe} (hp : b.layer p = j) (u)
    (c' : Choices b) :
    veil (j+1) c' (b.path p u) - veil j c (b.path p u) = rot ((u : ℤ) • c' p) := by
  classical
  have rel : Released b (j+1) (b.path p u) := by
    refine ⟨d.clear_path ..,fun p' h => ?_⟩
    have he : p = p' := by_contra fun hn =>
      h (by rw [d.narrator_path, Finsupp.single_eq_of_ne (fun e => hn (Sum.inr.inj e.symm))])
    rw [← he, hp]
    exact Nat.lt_succ_self _
  have no : ¬ Released b j (b.path p u) :=
    fun h => (h.2 p (by rw [d.narrator_path, Finsupp.single_eq_same]; exact u.ne_zero)).ne hp
  rw [veil, ite_eq_left rel, veil, ite_eq_right no, sub_zero, color, d.narrator_path, Word.single_dot]
  rfl

theorem width (hs : b.Structural s) (h : veil j c m ≠ 0) :
    s.Allows (s.width j) (b.cue m) := by
  let G : AddSubgroup Beat := {
    carrier := {i | s.Allows (s.width j) i}
    add_mem' := fun ha hb => Stage.Allows.add ha hb
    neg_mem' := fun ha => Stage.Allows.neg ha
    zero_mem' := s.allows_zero }
  rw [Book.cue, Word.dot_def]
  apply G.sum_mem
  rintro (u|p) hp
  · exact G.zsmul_mem G.zero_mem _
  · have h' := (release h).2 p (Finsupp.mem_support_iff.mp hp)
    apply G.zsmul_mem
    exact (hs.need p).allows.mono (s.width_strictMono.monotone h')

theorem finish (hs : b.Structural s) (q : b.Quarters) (lc : Lifts c) :
    ∃ g : b.Wave → Fin 4, Lifts g ∧
      ∀ m, b.Clear m → veil (s.finale+1) c m = (m.map (turn g)).prod := by
  obtain ⟨g,lg,hg⟩ := color_turn q lc
  refine ⟨g,lg,fun m hm => ?_⟩
  have rel : Released b (s.finale+1) m :=
    ⟨hm, fun p _ => Nat.lt_succ_of_le (hs.need p).1⟩
  rw [veil, ite_eq_left rel, hg m hm]

theorem lifts (hs : b.Structural s) (d : b.Decoding s) (q : b.Quarters) (lc : Lifts c) :
    LiftsOn (veil j c) {m | m.card ≤ s.storeCap} := by
  classical
  have rel : LiftsOn (Released b j) {m | m.card ≤ s.storeCap} := by
    refine .and (hs.lifts_clear.restrict _) ?_
    refine LiftsOn.all_tab (P := fun z => b.narrator z.1 (.inr z.2) ≠ 0 → b.layer z.2 < j) ?_
    exact .imp
      (((d.lifts_narrator.comp (.fst .id) (fun _ h => h.1)).word_apply
        (.inr (.snd .id))).ne (.const _))
      ((hs.lifts_layer.runAt (.snd .id)).standard (· < j))
  obtain ⟨g,lg,hg⟩ := color_turn q lc
  have co : Lifts (fun m : Ink b.Wave => (m.map (turn g)).prod) :=
    .ms_prod (f := fun _ => turn g) .id ((lifts_turn lg).runAt (.snd .id))
  refine (rel.if_then_else (co.restrict _) (.const 0)).congr fun m _ => ?_
  unfold veil
  beta_reduce
  split
  · rename_i h; exact (hg _ h.1).symm
  · rfl

end Veil

/-! ## Script economics -/

variable [Request] [Design] [Forecast]

/-- Radius for estimating changes of smaller size via interpolation. -/
abbrev bench (s : Stage) := s.fy (s.v 230.20)

abbrev extra (s : Stage) := (2 * (s.L : ℝ) - 2) * s.rCost

/-- Price surcharge, to afford division by a wave power in a particular row. -/
def bonus (s : Stage) : Path b → ℝ
  | .pay a => if b.weight a.2 = .resHi then extra s else 0
  | _ => 0

theorem extra_nonneg (s : Stage) : 0 ≤ extra s := by stamp_price s.weight_pos

theorem bonus_range (s : Stage) (x : Path b) : 0 ≤ bonus s x ∧ bonus s x ≤ extra s := by
  have h := extra_nonneg s
  cases x with
  | pay a =>
    rw [bonus]
    split
    · exact ⟨h,le_rfl⟩
    · exact ⟨le_rfl,h⟩
  | _ => exact ⟨le_rfl,h⟩

/-!
Strategy for script impulses: isolate degree-one needle, estimate
other terms. Terms above a threshold are tiny in absolute price
(including terms with through, shifts, or earlier probes when we use
the lemma at the bench radius). Remaining terms:

* with zero needle-degree: don't see the change, exactly (scaling);
* positive needle-degree: apply wallet Lipschitz, paying needle
  and at least one more token (`needleFee`).

For a payment at high Reserve weight there is an extra surcharge for
later division by the tiny power of that wave; there must be a second
high wave and the two together cover that surcharge.
-/

namespace Script

open Pod.Duty hiding D
variable {s : Stage} {d : Degree Empty}

/-- Change in a script can be estimated using this relative price. -/
abbrev gain (s : Stage) (p : ℝ) := p - signal s - s.fy (s.v 221)

/-- Reading on script impulse alone, for one beat. -/
def impulse (n : Soft.Ribbon) : Path b → KC
  | .jump a => n a
  | _ => 0

abbrev needle : Degree Empty := Degree.ofToken .needle

open Classical in
/-- Cell of any tally separating the script impulse. -/
def isolate {A : Type} (d : Degree Empty) (m : Ink A) (v : KC) : KC :=
  if d = needle ∧ m = 0 then v else 0

variable {m : Ink b.Wave}

private theorem highSalary (s : Stage) {w : Weight} (hw : w.high) :
    (s.L - 0.1 : ℝ) * s.rCost ≤ salary s (.wave w) := by
  have h : s.L * s.rCost ≤ s.tCost := by stamp_price s.weight_pos
  rw [salary]
  have hg : s.L * s.rCost ≤ gross s w := by
    cases w <;> first | exact h | exact le_rfl | cases hw
  show _ ≤ _
  stamp_calc s.weight_pos [hg]

/-- In any payment at a high wave, the multiset must give us a
second high letter. -/
private theorem secondHigh (dcd : b.Decoding s)
    (hm : m.card ≤ s.storeCap) (cl : b.Clear m)
    {i : b.Wave} {u : ℤˣ} (hw : (b.weight i).high) (hi : (u,i) ∈ m) :
    2 ≤ (m.filter (fun a => (b.weight a.2).high)).card := by
  classical
  by_contra! h
  let n := m.filter (fun a => (b.weight a.2).high)
  have mem (v) : (v,i) ∈ m → (v,i) ∈ n := fun hi => Multiset.mem_filter.mpr ⟨hi,hw⟩
  have h1 : n.card = 1 := le_antisymm (Nat.le_of_lt_succ h)
    (Multiset.card_pos_iff_exists_mem.mpr ⟨_,mem _ hi⟩)
  have hz := dcd.no_clear hm cl
    ((Multiset.countP_eq_card_filter ..).le.trans (h1.le.trans (by decide)))
  have he : m.count (1,i) = m.count (-1,i) := by
    have : m.word i = 0 := by rw [hz]; rfl
    rw [Ink.word_apply] at this
    exact_mod_cast sub_eq_zero.mp this
  have he' : (1,i) ∈ m ↔ (-1,i) ∈ m := by rw [← Multiset.count_pos, he, Multiset.count_pos]
  have hp : (1,i) ∈ m := by
    rcases Int.units_eq_one_or u with rfl|rfl
    · exact hi
    · exact he'.mpr hi
  have a := mem _ hp
  have b := mem _ (he'.mp hp)
  obtain ⟨_,eq⟩ := Multiset.card_eq_one.mp h1
  rw [eq, Multiset.mem_singleton] at a b
  exact absurd (congrArg Prod.fst (a.trans b.symm)) (show (1 : ℤˣ) ≠ -1 by decide)

private theorem highWafer (dcd : b.Decoding s)
    (hm : m.card ≤ s.storeCap) (cl : b.Clear m)
    {i : b.Wave} {u : ℤˣ} (hw : (b.weight i).high) (hi : (u,i) ∈ m) :
    2 * ((s.L - 0.1 : ℝ) * s.rCost) ≤ score s (waves b m) := by
  have h := secondHigh dcd hm cl hw hi
  apply le_trans _ (score_mono s (waves_mono (Multiset.filter_le (fun a => (b.weight a.2).high) m)))
  have hh : (2:ℝ) ≤ (m.filter fun a => (b.weight a.2).high).card := by exact_mod_cast h
  refine le_trans (mul_le_mul_of_nonneg_right hh (by stamp_price s.weight_pos)) ?_
  apply score_card_of
  intro a ha
  exact highSalary _ (Multiset.mem_filter.mp ha).2

private theorem needleFee (dcd : b.Decoding s)
    (hm : m.card ≤ s.storeCap) (hc : Count b d m) (cl : b.Clear m)
    (hn : 0 < d.grade .needle) (h : ¬(d = needle ∧ m = 0))
    (x : Path b) (pay : ∀ a, x = .pay a → a ∈ m) (p : ℝ) :
    p + 0.5 * s.rCost + bonus s x ≤ gain s p + score s d := by
  have hd : needle < d := by
    refine lt_of_le_of_ne (MI.basis_le_iff.mpr hn) ?_
    rintro rfl
    have hzero : Count b (0 : Degree Empty) m := by
      intro w
      rw [← hc w]
      simp [needle, MI.basis]
    exact h ⟨rfl,hzero.empty⟩
  have hbasic : p + 0.5 * s.rCost + 0 ≤ gain s p + score s d := by
    have hs := score_surplus s hd
    rw [needle, score_one, salary] at hs
    show _ ≤ _
    stamp_calc s.weight_pos [hs]
  cases x with
  | pay a =>
    rw [bonus]
    split
    · rename_i he
      have hw : (b.weight a.2).high := by rw [he]; rfl
      have hs := score_nonwave s hc hn (by simp)
      rw [salary] at hs
      show _ ≤ _
      stamp_calc s.weight_pos [hs, highWafer dcd hm cl hw (pay _ rfl)]
    · exact hbasic
  | _ => exact hbasic

private theorem subthreshold (dcd : b.Decoding s)
    (hm : m.card ≤ s.storeCap) (hc : Count b d m) {j : ℕ} {p : ℝ}
    (hcap : p ≤ 2 * s.downbeat) (hp : j = 0 ∨ p ≤ bench s)
    (x : Path b) (small : score s d < p + 0.5 * s.rCost + bonus s x) (c : Choices b) :
    d.grade .shift = 0 ∧ d.grade .thru = 0 ∧ (veil j c m ≠ 0 → b.Pure m) := by
  have be := (bonus_range s x).2
  constructor
  · by_contra hn
    have h := score_letter s (Nat.pos_of_ne_zero hn)
    rw [salary] at h
    apply small.not_ge
    stamp_calc s.weight_pos [h,hcap,be]
  constructor
  · by_contra hn
    have h := score_letter s (Nat.pos_of_ne_zero hn)
    rw [salary] at h
    apply small.not_ge
    stamp_calc s.weight_pos [h,hcap,be]
  intro hv
  rcases hp with rfl | hp
  · exact Veil.start hv
  refine ⟨(Veil.release hv).1, fun q => ?_⟩
  by_contra hq
  have h := score_of_size s
    ((dcd.probe_len_bounds q).1.le.trans ((dcd.probe_cost hm hq).trans hc.card_le))
  apply small.not_ge
  stamp_calc s.weight_pos [h,hp,be]

private def mute (b : Book) : Scale b where
  strike _ := 1
  pace _ := 1
  reset := 1
  thru := 0
  needle := 0

omit [Request] [Design] [Forecast] in
private theorem mute_prod (ht : d.grade .thru = 0) (hn : d.grade .needle = 0) :
    (mute b).prod d m = 1 := by
  rw [Scale.prod, Finset.prod_eq_one]
  · simp [mute]
  · intro t _
    cases t with
    | needle => rw [hn, pow_zero]
    | thru => rw [ht, pow_zero]
    | _ => exact one_pow _

variable {r r' : Pod.Row b}

omit [Request] [Design] [Forecast] in
private theorem mute_act
    (a : r.strike = r'.strike) (b' : r.pace = r'.pace) (c : r.reset = r'.reset) :
    (mute b).act r = (mute b).act r' := by
  simp only [mute, Scale.act, a,b',c, zero_smul]

variable {π : Prism s b} {w : ℝ} {x : Path b}

private theorem muted (h : Cold.Sound π r w)
    (hd : d.size ≤ s.shelves) (ht : d.grade .thru = 0) (hn : d.grade .needle = 0)
    (i : Beat) (ok : x.Allowed s) :
    (π.brew ((mute b).act r)).read d m i x = (π.brew r).read d m i x := by
  rw [((h.natural d m i hd).scale (mute b) (.const _)).read x ok,
    mute_prod ht hn, one_mul]

private theorem initial (h : Cold.Sound π r w)
    (hd : needle.size ≤ s.shelves) (i : Beat) (ok : x.Allowed s) :
    (π.brew r).read needle 0 i x = impulse (r.needle i) x := by
  cases x with
  | jump a =>
    rw [needle, Degree.ofToken, MI.size_basis] at hd
    exact congrFun (h.needle i hd) a
  | pay a => exact by_contra fun hn =>
      Multiset.notMem_zero _ ((h.harvest hd).pay _ _ _ hn).1
  | ww l =>
    exact h.silent _ _ _ _ ok hd (Degree.dry_empty _)
      (fun a ha => (Multiset.notMem_zero _ ha).elim)

private theorem here (z) : Cold.Near π π d z where
  pilot := ⟨by rw [sub_self]; exact Price.zero, by rw [sub_self]; exact Price.zero⟩
  rho := by rw [sub_self]; exact Price.zero
  delta := by rw [sub_self]; exact Price.zero
  shift _ := by rw [sub_self]; exact Price.zero

/-- Two implementations differing only by the through-inputs and
high scripts. The second one will have stationary scripts and zero
through. -/
structure Pair (s : Stage) (j : ℕ) (p w : ℝ) (r r' : Pod.Row b) : Prop where
  cap : p ≤ 2 * s.downbeat
  size : j = 0 ∨ p ≤ bench s
  valid : r.Valid s w
  valid' : r'.Valid s w
  earns : (wage s b).Pays r
  earns' : (wage s b).Pays r'
  lip : (wage s b).Pays (r - r') Set.univ (gain s p)
  strike : r.strike = r'.strike
  pace : r.pace = r'.pace
  reset : r.reset = r'.reset

/-- Common support when comparing two cells. -/
private structure Common (d : Degree Empty) (m : Ink b.Wave) (x : Path b) : Prop where
  count : Count b d m
  clear : b.Clear m
  venue : d.grade .venue = 0
  pay (a) : x = .pay a → a ∈ m

private theorem common (h : Cold.Sound π r w)
    (hd : d.size ≤ s.shelves) {i} (ok : x.Allowed s)
    (ne : (π.brew r).read d m i x ≠ 0) : Common d m x :=
  let k := h.harvest hd
  let f := k.support _ _ _ ok ne
  ⟨f.count, f.clear, f.venue (Degree.dry_empty _), by
    rintro a rfl
    exact (k.pay _ _ _ ne).1⟩

private theorem static (h : Cold.Sound π r w)
    (hd : d.size ≤ s.shelves) (i) (ok : x.Allowed s) (hc : Common d m x)
    (earn : (wage s b).Pays r) {z : KC} (hz : Price 0 z) :
    Price (score s d + m.card * s.volume) (z * (π.brew r).read d m i x) := by
  rw [bill s hc.count hc.venue]
  exact (hz.mul ((h.paid d m hd .all _ earn).read i x ok)).mono (zero_add _).ge

open Classical in
/-- Requirement on the scalar mask used at the second cell. -/
def Mask (d : Degree Empty) (m : Ink b.Wave) (z : KC) : Prop :=
  Price 0 z ∧ (d.grade .shift = 0 → d.grade .thru = 0 →
    z = if b.Pure m then 1 else 0)

variable [ColdTheory] {j : ℕ} {p : ℝ} {z : KC}

private theorem other (dcd : b.Decoding s) (v : π.Valid)
    (P : Pair s j p w r r')
    (hd : d.size ≤ s.shelves) (hm : m.card ≤ s.storeCap)
    (c : Choices b) (hz : Mask d m z) (i : Beat) (ok : x.Allowed s)
    (off : ¬(d = needle ∧ m = 0)) :
    Price (p + 0.5 * s.rCost + bonus s x + m.card * s.volume)
      (veil j c m * (π.brew r).read d m i x - z * (π.brew r').read d m i x) := by
  have h := v.sound P.valid
  have h' := v.sound P.valid'
  by_cases hc : Common d m x
  swap
  · rw [not_ne_iff.mp (mt (common h hd (i := i) ok) hc),
      not_ne_iff.mp (mt (common h' hd (i := i) ok) hc), mul_zero, mul_zero, sub_self]
    exact Price.zero
  rcases le_or_gt (p + 0.5 * s.rCost + bonus s x) (score s d) with big | small
  · exact ((static h hd i ok hc P.earns Veil.price).sub
      (static h' hd i ok hc P.earns' hz.1)).mono (add_le_add big le_rfl)
  obtain ⟨hs,ht,he⟩ := subthreshold dcd hm hc.count P.cap P.size x small c
  rw [hz.2 hs ht]
  split
  swap
  · rename_i hn
    rw [not_ne_iff.mp (mt he hn), zero_mul, zero_mul, sub_self]
    exact Price.zero
  rename_i pure
  rw [Veil.pure pure, one_mul, one_mul]
  rcases Nat.eq_zero_or_pos (d.grade .needle) with hn|hn
  · rw [← muted h hd ht hn i ok, ← muted h' hd ht hn i ok,
      mute_act P.strike P.pace P.reset, sub_self]
    exact Price.zero
  refine ((h.lip _ _ hd .all _ _ v P.valid' P.earns P.earns' (here _) P.lip).read i x ok).mono ?_
  rw [← bill s hc.count hc.venue, add_comm _ (gain s p), ← add_assoc]
  exact add_le_add (needleFee dcd hm hc.count hc.clear hn off _ hc.pay _) le_rfl

/-- Price estimate recovering the bare script response (before tally).
The first row may have through-inputs and earlier masked probes;
the second term can restrict to locks alone without shifts. -/
theorem Pair.cell (P : Pair s j p w r r') (dcd : b.Decoding s) (v : π.Valid)
    (c : Choices b) (i : Beat) (ok : x.Allowed s)
    (hd : d.size ≤ s.shelves) (hm : m.card ≤ s.storeCap) (hz : Mask d m z) :
    Price (p + 0.5 * s.rCost + bonus s x + m.card * s.volume)
      (veil j c m * (π.brew r).read d m (i - b.cue m) x -
       z * (π.brew r').read d m (i - b.cue m) x -
       isolate d m (impulse (r.needle i - r'.needle i) x)) := by
  unfold isolate
  split
  swap
  · rename_i off
    rw [sub_zero]
    exact other dcd v P hd hm c hz _ ok off
  rename_i bare
  rcases bare with ⟨rfl,rfl⟩
  have pure := dcd.pure_of_word_zero hm (by simp)
  have he := hz.2 (by simp [needle, MI.basis]) (by simp [needle, MI.basis])
  have imp : impulse (r.needle i - r'.needle i) x =
      impulse (r.needle i) x - impulse (r'.needle i) x := by
    cases x
    · rfl
    · exact (sub_self _).symm
    · exact (sub_self _).symm
  rw [he, ite_eq_left pure, Veil.pure pure, dcd.cue_pure pure, sub_zero, one_mul, one_mul,
    initial (v.sound P.valid) hd i ok, initial (v.sound P.valid') hd i ok, imp, sub_self]
  exact Price.zero

end Script

/-! ## Passing to tally -/

variable {s : Stage} {π : Prism s b} {r : Pod.Row b} {w : ℝ}
variable {cap : ℕ} {j : ℕ} {c : Choices b} {x : Path b}

def Margin (s : Stage) (p : ℝ) (P : Bill b) : Prop :=
  ∀ i x, x.Allowed s → Price (p + bonus s x) (P i x)

abbrev Layer (b : Book) := Degree Empty → Ink b.Wave → KC

structure Filtered (s : Stage) (cap : ℕ) (f : Layer b) : Prop where
  cap_lo : 1 ≤ cap
  cap_hi : cap ≤ s.shelves
  cellwise : Cellwise b cap f
  mask (d m) : Script.Mask d m (f d m)
  pure (d m) : f d m ≠ 0 → d.grade .shift = 0 ∧ b.Pure m

theorem shelves_store (s : Stage) : s.shelves ≤ s.storeCap := by
  exact_mod_cast (show (s.shelves : ℝ) ≤ s.storeCap by stamp_price s.weight_pos)

variable {f : Layer b}

theorem veil_cellwise [BookTheory] (hb : b.Valid s) (q : b.Quarters)
    (lc : Lifts c) (hc : cap ≤ s.shelves) (j : ℕ) {σ : Type} [Finite σ] :
    Cellwise (σ := σ) b cap (fun _ => veil j c) :=
  fun _ _ => (Veil.lifts hb.toStructural hb.decoding q lc).mono
    (fun _ h => (le_trans h hc).trans (shelves_store s))

theorem lifts_read {σ : Type} {T : Pod.Tree σ b} {d}
    (h : T.Harvest s r w d) (ok : x.Allowed s) :
    Lifts (fun j : Ink b.Wave × Beat => T.read d j.1 j.2 x) := by
  cases x
  · exact h.lifts_jump.runAt (.pair (.fst .id) (.pair (.snd .id) (.const _)))
  · exact h.lifts_pay.runAt (.pair (.fst .id) (.pair (.snd .id) (.const _)))
  · exact h.lifts_ww _ ok

theorem cellwise_cold [ColdTheory] (v : π.Valid) (vr : r.Valid s w)
    (hc : cap ≤ s.shelves) (lf : Cellwise b cap f) (i) (ok : x.Allowed s) :
    Cellwise b cap (fun d m => f d m * (π.brew r).read d m (i - b.cue m) x) :=
  Tree.cellwise_tally v.book v.stage lf i fun _ hd =>
    (lifts_read ((v.sound vr).harvest (hd.trans hc)) ok).restrict _

variable [ColdTheory] [GenericTheory] [BookTheory]

theorem ice_tally (hf : Filtered s cap f) (v : π.Valid) (vr : r.Valid s w)
    (fr : Cold.Freezable r) (ok : x.Allowed s) :
    Ice s (fun i => (π.brew r).tally cap f i x)
      (fun t => (π.brew (r.freeze s t)).tally cap f 0 x) := by
  have slow : r.Slow :=
    ⟨by rw [fr.1]; exact fun _ _ hn => (hn rfl).elim,
      fun _ hn => congrArg Prod.fst (fr.2 _ hn)⟩
  apply Ice.sum
  intro d hd
  rw [MI.mem_cap] at hd
  have hds := hd.trans hf.cap_hi
  have k := (v.sound vr).harvest hds
  have l := lifts_read k ok
  apply Ice.integral
  · exact .mul ((hf.cellwise d hd).comp (.snd .id) (fun _ h => h.2))
      (l.runAt (.pair (.snd .id) (.sub (.fst .id) ((v.book.lifts_cue v.stage).runAt (.snd .id)))))
  intro m _
  by_cases hm : f d m = 0
  · simp only [hm, zero_mul]
    exact .zero
  obtain ⟨hs,hp⟩ := hf.pure d m hm
  simp only [v.book.decoding.cue_pure hp, sub_zero]
  apply Ice.const_mul
  apply ice_of vr.width (l.runAt (.pair (.const _) .id))
  · intro i hn
    have kk := k.support m i x ok hn
    exact ⟨kk.allows,kk.slow (Degree.dry_empty _) (.inr slow)⟩
  exact fun t => ((v.sound vr).natural _ _ _ hds |>.freeze fr hs t x ok).symm

namespace Script

omit [Request] [Design] [Forecast] [ColdTheory] [GenericTheory] [BookTheory] in
open Classical in
private theorem cellwise_isolate (z : KC) :
    Cellwise b cap (fun d m => isolate d m z) :=
  fun _ _ => ((LiftsOn.const _).and (.eq .id (.const _))).if_then_else (.const _) (.const _)

omit [Request] [Design] [Forecast] [ColdTheory] [BookTheory] in
private theorem settle_isolate (z : KC) (hc : 1 ≤ cap) :
    settle b cap (fun d m => isolate d m z) = z := by
  have hd : needle.size ≤ cap := by
    rw [needle, Degree.ofToken, MI.size_basis]; exact hc
  rw [settle_single hd (m := 0) (by simp)]
  · exact ite_eq_left ⟨rfl,rfl⟩
  · exact fun _ _ _ _ h => ite_eq_right h

/-- Script recovery, summed. -/
theorem Pair.tally {p : ℝ} {r' : Pod.Row b} (P : Pair s j p w r r')
    (v : π.Valid) (q : b.Quarters) (lc : Lifts c) (hf : Filtered s cap f) :
    Margin s (p + 0.5 * s.rCost)
      ((π.brew r).tally cap (fun _ => veil j c) - (π.brew r').tally cap f -
        fun i => impulse (r.needle i - r'.needle i)) := by
  intro i x ok
  simp only [Pi.sub_apply, Tree.tally]
  rw [← settle_isolate (b := b) (impulse _ x) hf.cap_lo, ← settle_sub, ← settle_sub]
  have l := cellwise_cold v P.valid hf.cap_hi (veil_cellwise v.book q lc hf.cap_hi j) i ok
  have l' := cellwise_cold v P.valid' hf.cap_hi hf.cellwise i ok
  apply price_settle v.book.toStructural
  · exact fun d hd => ((l d hd).sub (l' d hd)).sub (cellwise_isolate _ d hd)
  · exact fun d hd m hm => P.cell v.book.decoding v _ _ ok (hd.trans hf.cap_hi)
      (hm.trans (hf.cap_hi.trans (shelves_store _))) (hf.mask ..)

end Script

open Det

omit [Request] [Design] [Forecast] [ColdTheory] [GenericTheory] [BookTheory] in
theorem lowDegree_integral {A R : Type} [Reps A R] {μ : MeasureZ A}
    {d : ℕ} {f : K → A → KC} (h : ∀ a, LowDegree d (fun x => f x a)) :
    LowDegree d (fun x => ∫ᶻ a, f x a ∂μ) :=
  (LowDegree.pi h).map' _ (fun _ _ => integralZ_add ..) (fun _ _ => integralZ_smul ..)

omit [GenericTheory] [BookTheory] in
theorem lowDegree_cold {r' : Pod.Row b} (v : π.Valid) (vr : r.Valid s w)
    (vr' : r'.Valid s w) (hc : cap ≤ s.shelves) (f : Layer b) (i)
    (ok : x.Allowed s) :
    LowDegree cap (fun t : K => (π.brew (r + t • r')).tally cap f i x) := by
  apply LowDegree.sum
  intro d hd
  rw [MI.mem_cap] at hd
  exact lowDegree_integral fun m =>
    (((v.sound vr).natural d m _ (hd.trans hc)).polynomial vr' x ok).mono hd |>.const_mul _

omit [Request] [Design] [Forecast] [ColdTheory] [GenericTheory] [BookTheory] in
/-- If the whole response on a long line is small then a unit
step has the extra gain corresponding to the length ratio. -/
theorem step {F : K → KC} {gain p : ℝ} (h : LowDegree cap F) (hg : 0 ≤ gain)
    (big : ∀ t, Price (-gain) t → Price p (F t)) :
    Price (gain + p) (F 1 - F 0) := by
  have v := ExactPrice.mon gain
  have k := h.affine (mon gain)⁻¹ 0
  simp only [add_zero] at k
  have q := k.lip (fun _ ht => big _ ((v.inv.price.mul ht).mono (add_zero _).ge))
    (v.price.mono hg) Price.zero (by rw [sub_zero]; exact v.price)
  simpa only [inv_mul_cancel₀ v.ne_zero, mul_zero] using q

end

/-! ## Perturbing inputs at a junction -/

variable [Zoom] [Request] [Design] [Forecast]
section
variable {s : Stage} {b : Book} {r : Pod.Row b} {c : Chamber}

abbrev Earns (s : Stage) (r : Pod.Row b) := (Duty.wage s b).Pays r

abbrev pocket (s : Stage) := 0.9 * s.rCost

open Pod.Duty hiding D

/-- Rough control on a perturbation, with fixed reset and through terms. -/
structure Nudge (s : Stage) (p : ℝ) (r r' : Pod.Row b) : Prop where
  reset : r.reset = r'.reset
  thru : r.thru = r'.thru
  mean (i) : r.pace i 0 = r'.pace i 0
  strike : Price (p - 0.1 * bench s) (r.strike - r'.strike)
  pace : Price (p - 0.1 * bench s) (r.pace - r'.pace)
  needle : Price (p - 0.1 * bench s) (r.needle - r'.needle)

namespace Earns
variable (s) (b)

private theorem salary_pocket (t : Token) : pocket s ≤ salary s t :=
  le_trans (by stamp_price s.weight_pos) (salary_ge s t)

theorem strike_bounds (a) :
    pocket s ≤ (wage s b).strike a ∧ (wage s b).strike a ≤ 0.1 * bench s := by
  constructor
  · change _ ≤ salary s (.wave (b.weight a.2)) + _ + _
    stamp_calc s.weight_pos [salary_pocket s (.wave (b.weight a.2))]
  · apply (wage_strike s a).trans
    have h : gross s (b.weight a.2) ≤ s.tCost := by
      have : s.L * s.rCost ≤ s.tCost := by stamp_price s.weight_pos
      have hh : s.rCost ≤ s.tCost := by stamp_price s.weight_pos
      cases b.weight a.2 <;> first | exact hh | exact this | exact le_rfl
    show _ ≤ _
    stamp_calc s.weight_pos [h]

private theorem token_pocket (t : Token) : pocket s ≤ salary s t + overhead s :=
  (salary_pocket s t).trans (le_add_of_nonneg_right (by stamp_price s.weight_pos))

theorem pace_bounds (e : ℤˣ) :
    pocket s ≤ (wage s b).pace e ∧ (wage s b).pace e ≤ 0.1 * bench s := by
  refine ⟨token_pocket s (.pace e), (wage_pace s e).trans ?_⟩
  rcases Int.units_eq_one_or e with rfl|rfl
  · rw [sidePower_pos_side]
    stamp_price s.weight_pos
  · rw [sidePower_neg_side]
    stamp_price s.weight_pos

theorem reset_lo : pocket s ≤ (wage s b).reset := token_pocket s .reset
theorem thru_lo : pocket s ≤ (wage s b).thru := token_pocket s .thru
theorem needle_bounds :
    pocket s ≤ (wage s b).needle ∧ (wage s b).needle ≤ 0.1 * bench s :=
  ⟨token_pocket s .needle, (wage_needle s).trans (by stamp_price s.weight_pos)⟩

variable {s b} (h : Earns s r)
include h

theorem pocket_pace : Price (pocket s) r.pace :=
  fun _ => (h.pace _).mono (by rw [add_zero]; exact (pace_bounds ..).1)

theorem pocket_reset : Price (pocket s) r.reset :=
  fun _ => (h.reset _ trivial).mono (by rw [add_zero]; exact reset_lo ..)

theorem pocket_thru : Price (pocket s) r.thru :=
  h.thru.mono (by rw [add_zero]; exact thru_lo ..)

theorem pocket_needle : Price (pocket s) r.needle :=
  h.needle.mono (by rw [add_zero]; exact (needle_bounds ..).1)

omit h in
private theorem pocket_basic : s.fy (0.9 * s.cost) + 0 ≤ pocket s := by
  stamp_price s.weight_pos

theorem basic : (Recovery.basicWage s b).Pays r where
  strike _ := (h.strike _).mono (pocket_basic.trans (by rw [add_zero]; exact (strike_bounds ..).1))
  pace _ := (h.pocket_pace _).mono pocket_basic
  reset _ _ := (h.pocket_reset _).mono pocket_basic
  thru := h.thru.mono (by
    change s.fy (s.v 231.4) + 0 ≤ s.fy (s.v 231.65) + overhead s + 0
    stamp_price s.weight_pos)
  needle := h.pocket_needle.mono pocket_basic

end Earns

variable {r' : Pod.Row b} {p w : ℝ}

omit [Zoom] [Request] [Design] [Forecast] in
private theorem add_back {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A] {x y : A}
    (h : Price p y) (h' : Price p (x-y)) : Price p x :=
  sub_add_cancel x y ▸ h'.add h

namespace Nudge

open Earns
variable (h : Nudge s p r r')
include h

theorem lip {q} (hq : q ≤ p - bench s) :
    (wage s b).Pays (r - r') Set.univ q := by
  have fee {u} (hu : u ≤ 0.1 * bench s) : u + q ≤ p - 0.1 * bench s := by
    stamp_calc s.weight_pos [hq,hu]
  refine
    { strike := fun _ => (h.strike _).mono (fee (strike_bounds ..).2)
      pace := fun _ => (h.pace _).mono (fee (pace_bounds ..).2)
      needle := h.needle.mono (fee (needle_bounds ..).2)
      reset := ?_, thru := ?_ }
  · intro X _
    change Price _ (r.reset X - _)
    rw [h.reset, sub_self]; exact Price.zero
  · change Price _ (r.thru - _)
    rw [h.thru, sub_self]; exact Price.zero
theorem earns (hp : bench s ≤ p) (e : Earns s r') : Earns s r :=
  let d := h.lip (sub_nonneg.mpr hp)
  { strike := fun _ => add_back (e.strike _) (d.strike _)
    pace := fun _ => add_back (e.pace _) (d.pace _)
    reset := fun _ ht => add_back (e.reset _ ht) (d.reset _ ht)
    thru := add_back e.thru d.thru
    needle := add_back e.needle d.needle }

end Nudge

/-- Full warm inputs are used within this ball. -/
abbrev run (s : Stage) := s.downbeat / 2

theorem bench_run (s : Stage) : bench s ≤ run s := by stamp_price s.weight_pos

theorem Nudge.report (h : Nudge s (run s) r r') (e : Earns s r')
    (hr : Recovery.Report s r') : Recovery.Report s r := by
  have g : s.fy (s.v 231.4) ≤ run s - 0.1 * bench s := by stamp_price s.weight_pos
  refine
    { low := fun a => ?_
      strike := fun _ _ hi => add_back (hr.strike _ _ hi) ((h.strike _ _).mono g)
      pace := fun _ _ hi => add_back (hr.pace _ _ hi) ((h.pace _ _).mono g)
      needle := fun _ hi => add_back (hr.needle _ hi) ((h.needle _).mono g)
      basic := (h.earns (bench_run _) e).basic }
  rw [← add_sub_cancel (r'.strike a 0) (r.strike a 0)]
  exact (hr.low a).add ((h.strike _ _).high (by stamp_price s.weight_pos))

/-! ## Preserving runs -/

variable {R : Drive s b}

abbrev update (R : Drive s b) (r : Pod.Row b) : Drive s b := { R with row := r }

theorem Nudge.warm (h : Nudge s (run s) r R.row)
    {w'} (w0 : R.Warm c w') (v : r.Valid s w) (real : r.Real)
    (ann : ∀ i, Annihilates b (fun k => r.pace k i - R.row.pace k i)) :
    (update R r).Warm c w := by
  refine
    { valid := ⟨w0.valid.toValid,v⟩
      ticket := w0.ticket, loader := w0.loader, speed := ?_ }
  have dc k : (update R r).speed.entry k 0 = R.speed.entry k 0 :=
    add_left_inj _ |>.mpr (h.mean k)
  have nd k {i} (hi : i ≠ 0) : (update R r).speed.entry k i = r.pace k i := by
    simp only [Drive.speed, ite_eq_right hi, add_zero]
  have diff k i :
      (update R r).speed.entry k i =
        (r.pace k i - R.row.pace k i) + R.speed.entry k i :=
    by simp only [Drive.speed, ← add_assoc, sub_add_cancel]
  have bands k i (hn : (update R r).speed.entry k i ≠ 0) :
      s.Allows w i ∧ i.1 = 0 := by
    by_cases hi : i = 0
    · exact hi ▸ ⟨s.allows_zero,rfl⟩
    rw [nd k hi] at hn; exact v.pace k i hn
  constructor
  · exact (((v.lifts_pace.sub w0.row.lifts_pace).add w0.speed.lifts)).congr
      fun z _ => (diff z.1 z.2).symm
  · intro k i
    by_cases hi : i = 0
    · rw [hi, neg_zero, dc]
      simpa only [neg_zero] using w0.speed.sym k 0
    rw [nd k (neg_ne_zero.mpr hi), nd k hi]
    have : conj (r.pace k (-i)) = r.pace k i :=
      congrArg (fun t : Pod.Row b => t.pace k i) real
    rw [← this, starRingEnd_self_apply]
  · exact fun _ _ hn => (bands _ _ hn).1
  · exact fun _ _ hn => (bands _ _ hn).2
  · intro m hm
    funext i
    have : m.word.dot (fun k => R.speed.entry k i) = 0 :=
      congrFun (w0.speed.clean m hm) i
    simp only [Speed.part, diff, Pi.zero_apply]
    change m.word.dot ((fun k => r.pace k i - R.row.pace k i) + (fun k => R.speed.entry k i)) = 0
    rw [Word.dot_add, ann i m hm, this, add_zero]
  · intro k; rw [dc]; exact w0.speed.mesh k
  · intro k; rw [dc]; exact w0.speed.mean k
  · intro k i hi
    rw [diff]
    exact ((h.pace k i).mono (by stamp_price s.weight_pos)).add (w0.speed.weak k i hi)

variable {z : ℝ} {g : Metric}

/-- At the final width one can inherit all the other conditions. -/
theorem inherit_run (b0 : R.Running c z g)
    (thru : r.thru = R.row.thru) (reset : r.reset = R.row.reset) (real : r.Real)
    (v : (update R r).Warm c s.lastBand) :
    (update R r).Running c z g where
  warm := v
  grant := b0.grant
  thru := thru.symm ▸ b0.thru
  reset_eq := reset.symm ▸ b0.reset_eq
  real := real
  pin := by unfold Drive.Unpinned; exact reset.symm ▸ b0.pin

section
/-! ## Settlement of the wet part

Subtract the cold tally. Everything left has positive stamp degree
and the stamp prices more than cover the large loss used to afford
nonconstant speed variations in the loaded solver (`Warm.Near`).
This estimate also works with arbitrary quarter masks, and will reduce
the forecast problem for a unit step in the walk to:

* the cold forecast;
* a separate activation estimate on newly released sensor words (for
  this one we need the price involving the probe length too).
-/

/-- Far more than a fixed number of downbeats, but also more than
the losses allowed for modulating the speed (which must take account
of division by the slow unit frequency). -/
abbrev flood (s : Stage) := s.fy (s.v 236)

structure Deep (s : Stage) (c : Chamber) : Prop where
  hot : s.fy (s.v 220) ≤ D.Studio.hot c.z
  stamp (i) : 3 * flood s ≤ stamp c i

namespace Deep

private theorem token_lo (hc : Deep s c) (t) (ht : ∀ w, t ≠ .wave w) :
    s.fy (s.v 220) ≤ (wage s b).bill s c t := by
  by_cases hv : t = .venue
  · subst t
    simpa only [Wage.bill, Wage.token, ↓reduceIte, zero_add] using hc.hot
  rw [Wage.bill, ite_eq_right hv, add_zero]
  apply le_trans (show _ ≤ pocket s from by stamp_price s.weight_pos)
  cases t with
  | venue => exact (hv rfl).elim
  | wave w => exact (ht w rfl).elim
  | reset => exact Earns.reset_lo ..
  | needle => exact (Earns.needle_bounds ..).1
  | pace e => exact (Earns.pace_bounds ..).1
  | thru => exact Earns.thru_lo ..
  | shift => rw [Wage.token]; stamp_price s.weight_pos

private theorem wetOnly (hc : Deep s c)
    {d : Degree (Stamp c)} {m : Ink b.Wave} (cnt : Count b d m) (wet : ¬ d.Dry) :
    2 * flood s + m.card * s.volume ≤ (wage s b).net s c d m := by
  let fee (d : Degree (Stamp c)) := d.stamps.size * (2 * flood s)
  apply le_trans _ ((wage s b).net_ge s c 0 s.volume fee ?_ ?_ ?_ ?_ d m cnt)
  · have hz : d.stamps ≠ 0 := fun e => wet (fun i => congrFun e i)
    have : (1 : ℝ) ≤ d.stamps.size := by exact_mod_cast MI.size_pos.mpr hz
    rw [zero_mul, zero_add, mul_comm s.volume, add_comm _ (fee d)]
    exact add_le_add (le_mul_of_one_le_left (by stamp_price s.weight_pos) this) le_rfl
  · intros; simp [fee, add_mul]
  · intro t ht; simp [fee]
    show _ ≤ _
    stamp_calc s.weight_pos [hc.token_lo (b := b) t ht]
  · intro i; simp [fee]
    show _ ≤ _
    stamp_calc s.weight_pos [hc.stamp i]
  · intro a; simp [fee, toll]
    show _ ≤ _
    stamp_calc s.weight_pos [(Earns.strike_bounds s b a).1]

end Deep

/-- The tally including loaded grades. -/
abbrev full (R : Drive s b) (c : Chamber) (mask : Ink b.Wave → KC) : Bill b :=
  (R.tree c).tally (cap c) (fun _ => mask)

abbrev dry (R : Drive s b) (c : Chamber) (mask : Ink b.Wave → KC) : Bill b :=
  (R.brew R.row).tally (cap c) (fun _ => mask)

open Classical in
def spray (mask : Ink b.Wave → KC) {σ : Type} (d : Degree σ) (m : Ink b.Wave) :=
  if d.Dry then 0 else mask m

abbrev wet (R : Drive s b) (c : Chamber) (mask : Ink b.Wave → KC) : Bill b :=
  (R.tree c).tally (cap c) (spray mask)

section

variable {σ : Type} [Finite σ]

omit [Request] [Design] [Forecast] in
private theorem only_dry {n : ℕ}
    {f : Degree σ → Ink b.Wave → KC} {g : Layer b}
    (h : ∀ d : Degree Empty, d.size ≤ n → f d.inject = g d)
    (hz : ∀ d, d.size ≤ n → ¬d.Dry → f d = 0) :
    settle b n f = settle b n g := by
  classical
  unfold settle
  let e := (Degree.inject (σ := σ))
  have eq (d : Degree Empty) : e d ∈ MI.cap n ↔ d ∈ MI.cap n := by
    simp only [e, MI.mem_cap, Degree.size_inject]
  rw [← Finset.sum_subset (s₁ := (MI.cap n).image e), Finset.sum_image]
  · exact Finset.sum_congr rfl fun d hd => by
      rw [show e d = d.inject from rfl, h d (MI.mem_cap.mp hd)]
  · exact Degree.inject_injective.injOn
  · intro _ hj
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hj
    exact (eq d).mpr hd
  · intro d hd hn
    have k : ¬ Degree.Dry d := fun hy => hn <| Finset.mem_image.mpr
      ⟨_, (eq d.purePart).mp (hy.inject_purePart.symm ▸ hd), hy.inject_purePart⟩
    rw [hz d (MI.mem_cap.mp hd) k]; exact integralZ_zero _

end
variable [PodTheory] {x : Path b}

theorem full_sub_dry (v : R.Warm c w) (mask) (i) (ok : x.Allowed s) :
    full R c mask i x - dry R c mask i x = wet R c mask i x := by
  rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add]
  simp only [full, dry, wet, Tree.tally, ← settle_sub]
  apply only_dry
  · intro d hd
    let e : Degree (Stamp c) := d.inject
    have he : e.Dry := Degree.dry_inject d
    have hs : e.size ≤ cap c := (Degree.size_inject d).le.trans hd
    funext m
    rw [spray, ite_eq_left he, zero_mul, sub_zero, (v.warrant.dry e _ _ hs he).read _ ok,
      show e.purePart = d from Degree.purePart_inject d]
  · intro d _ hd
    funext m
    rw [spray, ite_eq_right hd, sub_self]; rfl

omit [PodTheory] in
theorem full_sub (R : Drive s b) (c : Chamber) (f g) :
    full R c f - full R c g = full R c (f - g) :=
  (Tree.tally_sub ..).symm

variable [GenericTheory] {mask : Ink b.Wave → KC}

omit [Request] [Design] [Forecast] [PodTheory] [GenericTheory] in
theorem cellwise_spray {σ : Type} [Finite σ] {n}
    (lf : Cellwise (σ := σ) b n (fun _ => mask)) :
    Cellwise (σ := σ) b n (spray mask) := by
  intro d hd
  classical
  exact (LiftsOn.const d.Dry).if_then_else (.const _) (lf d hd)

namespace Deep

variable (hc : Deep s c) (lf : Cellwise (σ := Stamp c) b (cap c) (fun _ => mask))
variable (hf : ∀ m, Price 0 (mask m))
include hc lf hf

omit [PodTheory] in
private theorem margin {T : Pod.Tree (Stamp c) b} {B}
    (hb : b.Valid s) (hs : s.Valid)
    (paid : Warm.Paid s c (wage s b) T B z)
    {i} (ok : x.Allowed s)
    (l : ∀ d, d.size ≤ cap c → Lifts (fun y : Ink b.Wave × Beat => T.read d y.1 y.2 x))
    (cnt : ∀ d, d.size ≤ cap c → ∀ m j, ¬ Count b d m → T.read d m j x = 0)
    (hp : p ≤ z + 1.9 * flood s) :
    Price (p + bonus s x) (T.tally (cap c) (spray mask) i x) := by
  apply Tree.price_tally hb hs (cellwise_spray lf) i (fun d hd => (l d hd).restrict _)
  intro d hd m _
  by_cases hm : Count b d m
  swap
  · rw [cnt d hd m _ hm, mul_zero]; exact Price.zero
  unfold spray
  split
  · rw [zero_mul]; exact Price.zero
  rename_i wet
  refine ((hf _).mul ((paid.tree d m hd).read _ x ok)).mono ?_
  rw [zero_add, add_comm _ z]
  apply le_trans _ (add_le_add le_rfl (hc.wetOnly hm wet))
  rw [← add_assoc]
  refine add_le_add ?_ le_rfl
  stamp_calc s.weight_pos [hp, (bonus_range s x).2]

omit hc lf hf [GenericTheory] in
private theorem unc (v : R.Warm c w) (ok : x.Allowed s)
    (d) (hd : d.size ≤ cap c) (m i) (hn : ¬ Count b d m) :
    (R.tree c).read d m i x = 0 :=
  by_contra fun ne => hn ((v.warrant.harvest hd).support m i x ok ne).count

theorem static (v : R.Warm c w) (earns : Earns s R.row) :
    Margin s (flood s) (full R c mask - dry R c mask) := by
  intro i x ok
  rw [Pi.sub_apply, Pi.sub_apply, full_sub_dry v _ i ok]
  exact hc.margin lf hf v.book v.stage (v.warrant.paid earns) ok
    (fun _ hd => lifts_read (v.warrant.harvest hd) ok)
    (unc v ok) (by stamp_price s.weight_pos)

omit hc lf hf [Request] [Design] [Forecast] [PodTheory] [GenericTheory] in
private theorem sub_tally {σ : Type} [Finite σ] (T S : Pod.Tree σ b) (n mask i x) :
    T.tally n mask i x - S.tally n mask i x = (T - S).tally n mask i x := by
  simp only [Tree.tally, ← settle_sub, ← mul_sub]
  rfl
theorem lip {R' : Drive s b} (v : R.Warm c w) (v' : R'.Warm c w)
    (earn : Earns s R.row) (earn' : Earns s R'.row)
    (fixed : R.toPrism = R'.toPrism) (h : Nudge s p R.row R'.row) :
    Margin s (p + flood s)
      ((full R c mask - dry R c mask) - (full R' c mask - dry R' c mask)) := by
  have near : Warm.Near R R' (p - s.fy (s.v 235.6)) :=
    ⟨fixed,h.mean,h.pace.mono (by stamp_price s.weight_pos)⟩
  have plip := v.warrant.lip v' earn earn' near (h.lip (by stamp_price s.weight_pos))
  intro i x ok
  simp only [Pi.sub_apply, full_sub_dry v _ i ok, full_sub_dry v' _ i ok]
  rw [wet, wet, sub_tally]
  apply hc.margin lf hf v.book v.stage plip ok
  · exact fun _ hd => (lifts_read (v.warrant.harvest hd) ok).sub
      (lifts_read (v'.warrant.harvest hd) ok)
  · exact fun _ hd _ _ hn =>
      sub_eq_zero.mpr ((unc v ok _ hd _ _ hn).trans (unc v' ok _ hd _ _ hn).symm)
  · stamp_price s.weight_pos

end Deep
end

/-! ## Finishing by turning the strikes -/

omit [Request] [Design] [Forecast] in
private theorem dye_real (hr : r.Real) (u : b.Wave → Fin 4) :
    (r.dye (turn u)).Real := by
  have comm : (r.dye (turn u)).conjugate = r.conjugate.dye (turn u) := by
    refine Pod.Row.ext ?_ rfl rfl rfl rfl
    funext a i
    simp only [Pod.Row.dye, Pod.Row.conjugate, turn_flip,
      Pi.smul_apply, smul_eq_mul, map_mul, starRingEnd_self_apply]
  exact comm.trans (congrArg (fun p => Pod.Row.dye p (turn u)) hr)

private theorem dye_report (hr : Recovery.Report s r) (u : b.Wave → Fin 4) :
    Recovery.Report s (r.dye (turn u)) where
  pace := hr.pace
  needle := hr.needle
  strike _ _ hi := ((rot_price _).price.mul (hr.strike _ _ hi)).mono (zero_add _).ge
  low _ := ((rot_price _).low.mul (hr.low _)).mono (zero_add _).le
  basic := {
    strike := fun _ => ((rot_price _).price.smul (hr.basic.strike _)).mono (zero_add _).ge
    pace := hr.basic.pace, reset := hr.basic.reset, thru := hr.basic.thru,
    needle := hr.basic.needle }

variable {k : b.Net}

private theorem gear_congr (rotN : ∀ j, Rot s b (k.N j))
    {P P' : Bill b} (hp : Gear k P p)
    (e : ∀ i x, x.Allowed s → P' i x = P i x) :
    Gear k P' p := by
  have pay i a : P'.pay i a = P.pay i a := e i (.pay a) trivial
  have ww i j : P'.ww i (k.N j) = P.ww i (k.N j) := e i _ (rotN j)
  have jump i : P'.jump i = P.jump i := funext fun a => e i (.jump a) trivial
  exact
    { jump := by simp only [jump]; exact hp.jump
      even := by simp only [pay]; exact hp.even
      lock := by simp only [pay]; exact hp.lock
      ward := by simp only [ww]; exact hp.ward }

theorem finish [PodTheory] (h : R.Running c z g) (hr : Recovery.Report s R.row)
    (q : b.Quarters) (rotN : ∀ j, Rot s b (k.N j)) {f : Choices b} (lf : Lifts f)
    (gear : Gear k (full R c (veil (s.finale+1) f)) p) :
    ∃ R' : Drive s b, R'.toPrism = R.toPrism ∧ R'.Running c z g ∧
      Recovery.Report s R'.row ∧ Gear k (full R' c (fun _ => 1)) p := by
  obtain ⟨u, lu, turn_all⟩ := Veil.finish h.book.toStructural q lf
  have l := lifts_turn lu
  have k := h.warm.warrant
  refine ⟨R.dye (turn u),rfl,
    inherit_run h (r := R.row.dye _) rfl rfl (dye_real h.real u) (k.dye_valid l),
    dye_report hr _,gear_congr rotN gear ?_⟩
  intro i x ok
  apply settle_congr
  intro d hd m _
  rw [one_mul,(k.dye _ l d m _ hd).read _ ok]
  by_cases clear : b.Clear m
  · rw [← turn_all m clear]
  rw [not_ne_iff.mp (fun hn => clear ((k.harvest hd).support m _ x ok hn).clear),
    mul_zero, mul_zero]

end

/-! ## The reduced readings

Here we introduce a small language of linear measurements when tuning
the system. They simultaneously:
* read the reduced equations (even before projecting Ward),
* go through spectral thawing and polynomial extrapolation, and
* monitor exactly the low tests that need to be controlled when applying
  Tanner discrepancy; we go on testing including the counterterm before
  using the other residuals to show the counterterm is negligible.

Scalar, complex, and linear on any input (padded or not). Their
prices, when shifted down from the price of the current digit, naturally
encode the different requirements. A particularly important one is
the positive surcharge that allows dividing by the high reserve power.
-/

open Det Soft

/-- A reading. Ward only carries a liftable cheap rotation;
we will extract the projected rotations at the end. -/
inductive Meter (b : Book)
  | even (i : b.Wave)
  | ward (l : b.Wave → K)
  | lock (h : b.Lock)
  | high (a : Soft.Mark)
  | low (v : Ribbon)

abbrev evenFee (s : Stage) (w : Weight) :=
  Cabin.payout s w - s.volume - s.reward w.side

abbrev tolerance (s : Stage) := s.ny (s.v 230.49)

abbrev cushion (s : Stage) := 0.1 * s.rCost

/-- Single-beat column, input for one reading. -/
abbrev Column (b : Book) := Path b → KC

namespace Meter

variable {b : Book}
section
variable (s : Stage) (G : Rest) (k : b.Net)

def fee : Meter b → ℝ
  | .even i => evenFee s (b.weight i)
  | .ward _ => -s.fy (s.v 219)
  | .lock _ => 0
  | .high _ => -s.fy (s.v 220)
  | .low _ => 0

/-- We won't test DC Ward, since there's no reason for it to be
small in our solution even at the initial state. -/
def keep (i : Beat) : Meter b → Prop
  | .ward _ => i ≠ 0
  | _ => True

structure UnitLow [Temper] (i : Beat) (v : Ribbon) : Prop where
  eligible : Eligible s i v
  low (a) : a ∉ LowMark s → v a = 0
  sized : Sized s G i v

def On [Temper] (i : Beat) : Meter b → Prop
  | .ward l => Rot s b l
  | .high a => a ∉ LowMark s
  | .low v => UnitLow s G (ear i) v
  | _ => True

def read (i : Beat) (P : Column b) : Meter b → KC
  | .even a => (P (.pay (1,a)) + P (.pay (-1,a))) / 2
  | .ward l => P (.ww l)
  | .lock h =>
    ∫ᶻ a, k.dual (.inl h) a • ((P (.pay (1,a)) - P (.pay (-1,a))) / 2) ∂tabZ b.Wave
  | .high a => P (.jump a)
  | .low v =>
    (∫ᶻ a, P (.jump a.val) * spin v a ∂tabZ (LowMark s)) +
    (if i.1 = 0 then b.counter s G (fun a => P (.pay a)) v else 0)

variable (i : Beat) (P Q : Column b) (t : Meter b)

theorem read_add :
    t.read s G k i (P + Q) = t.read s G k i P + t.read s G k i Q := by
  cases t with
  | even =>
    rw [read, read, read, Pi.add_apply, Pi.add_apply, add_add_add_comm, add_div]
  | ward | high => rfl
  | lock =>
    simp only [read, Pi.add_apply, add_sub_add_comm, add_div, smul_add, integralZ_add]
  | low v =>
    have ct : b.counter s G (fun a => P (.pay a) + Q (.pay a)) v =
        b.counter s G (fun a => P (.pay a)) v + b.counter s G (fun a => Q (.pay a)) v :=
      b.counter_add ..
    simp only [read, Pi.add_apply, add_mul, integralZ_add, ct]
    rw [add_add_add_comm, ite_add_ite, add_zero]

theorem read_sub :
    t.read s G k i (P - Q) = t.read s G k i P - t.read s G k i Q := by
  rw [eq_sub_iff_add_eq, ← read_add, sub_add_cancel]

theorem read_zero : t.read s G k i 0 = 0 := by
  simpa only [sub_self] using t.read_sub s G k i 0 0
end
variable {s : Stage} {G : Rest} {k : b.Net} {t : Meter b}
variable [Temper] {i : Beat}

theorem lowDegree_read (k : b.Net) (ht : t.On s G i) {n} {P : K → Column b}
    (hp : ∀ x, x.Allowed s → LowDegree n (fun z => P z x)) :
    LowDegree n (fun z => t.read s G k i (P z)) := by
  have j (a) := hp (.jump a) trivial
  have p (a) := hp (.pay a) trivial
  cases t with
  | even => simp only [read, div_eq_mul_inv]; exact ((p _).add (p _)).mul_const _
  | ward => exact hp (.ww _) ht
  | lock =>
    simp only [read, div_eq_mul_inv]
    exact lowDegree_integral fun _ => (((p _).sub (p _)).mul_const _).const_smul _
  | high => exact j _
  | low =>
    simp only [read, Book.counter]
    refine .add (lowDegree_integral fun a => (j a).mul_const _) ?_
    split
    · exact lowDegree_integral fun _ => ((p _).add (p _)).const_mul _
    · exact .const _

theorem ofPanel {v} (hv : Panel s G i v) : UnitLow s G (ear i) v :=
  ⟨hv.eligible,hv.low,hv.sized⟩

variable {v : Ribbon}

theorem UnitLow.test (hv : UnitLow s G i v) : TestIn s i v :=
  ⟨hv.eligible.pad.mono (by stamp_price s.weight_pos),
    hv.eligible.free,hv.eligible.tick,hv.eligible.pure⟩

theorem UnitLow.price [TemperLaw] (hv : UnitLow s G i v)
    (hs : s.Valid) (calm : Calm s G) :
    Price (s.ny (-0.000005)) v :=
  (TemperLaw.size hs calm hv.eligible hv.sized).price

theorem UnitLow.tested [Fourier] (k : b.Net) (hv : UnitLow s G (ear i) v) {P : Bill b}
    (hp : Padded (P.jump i)) :
    (Meter.low v).read s G k i (P i) = b.tested s G i (P.jump i) (P.pay i) v := by
  rw [Book.tested, omega, Fourier.ribbon.sum (spool s) hp ⟨_,hv.eligible.pad.spin⟩]
  · rfl
  · intro a ha
    rw [spin, hv.low a.flip ha, neg_zero, ite_self, mul_zero]

theorem dc (ht : t.On s G i) (hi : i.1 = 0) :
    t.On s G 0 := by
  cases t <;> try exact ht
  simpa only [On, (ear_zero_iff i).mpr hi, ear_zero] using ht

omit [Temper] in
theorem read_dc (hi : i.1 = 0) (P : Column b) :
    t.read s G k i P = t.read s G k 0 P := by
  cases t <;> try rfl
  rw [read, read, ite_eq_left hi, ite_eq_left (show (0:Beat).1=0 from rfl)]

theorem silence {P : Column b} (ht : t.On s G i)
    (hp : ∀ x, x.Allowed s → P x = 0) :
    t.read s G k i P = 0 := by
  refine Eq.trans ?_ (t.read_zero s G k i)
  have pk (a) := hp (.pay a) trivial
  have jk (a) := hp (.jump a) trivial
  cases t with
  | ward => exact hp _ ht
  | _ => simp only [read, pk, jk, Pi.zero_apply]

omit [Temper] in
/-- Reading an impulse supported above the low marks. -/
theorem read_impulse (note : Ribbon) (high : ∀ a ∈ LowMark s, note a = 0) :
    t.read s G k i (Script.impulse note) = match t with
      | .high a => note a
      | _ => 0 := by
  cases t with
  | even => simp only [read, Script.impulse, add_zero, zero_div]
  | lock =>
    simp only [read, Script.impulse, sub_self, zero_div, smul_zero, integralZ_zero]
  | low =>
    have z (a : LowMark s) := high a a.property
    simp only [read, Book.counter, Script.impulse, z, zero_mul, add_zero,
      mul_zero, integralZ_zero, ite_self]
  | _ => rfl
end Meter

variable {b : Book}

/-- Joint liftability needed by the meters (when commuting with
freezing or estimating the result). -/
structure Prints (P : Bill b) : Prop where
  jump : Lifts (Function.uncurry P.jump)
  pay : Lifts (Function.uncurry P.pay)

omit [Request] [Design] [Forecast] in
theorem Prints.sub {P Q : Bill b} (hp : Prints P) (hq : Prints Q) :
    Prints (P - Q) := ⟨hp.jump.sub hq.jump,hp.pay.sub hq.pay⟩

omit [Request] [Design] [Forecast] in
theorem Prints.impulse {n : Beat → Ribbon} (hn : Lifts (Function.uncurry n)) :
    Prints (b := b) (fun i => Script.impulse (n i)) := ⟨hn,.const _⟩

/-- Context available when estimating reduced equations and low test
readings. -/
structure Booth (s : Stage) (G : Rest) (k : b.Net) : Prop where
  rules : b.Rules s
  calm : Calm s G
  frame : k.FrameOK s

section

variable [GenericTheory] [Temper]
variable {s : Stage} {G : Rest} {k : b.Net} {t : Meter b}

theorem Booth.ice (B : Booth s G k) (ht : t.On s G 0)
    {P : Bill b} {Q : K → Column b} (lp : Prints P)
    (ice : ∀ x, x.Allowed s → Ice s (fun i => P i x) (fun z => Q z x)) :
    Ice s (fun i => t.read s G k 0 (P i)) (fun z => t.read s G k 0 (Q z)) := by
  have pay a := ice (.pay a) trivial
  have j a := ice (.jump a) trivial
  have l (u) : Lifts (fun z : Beat × b.Wave => P z.1 (.pay (u, z.2))) :=
    lp.pay.runAt (.pair (.fst .id) (.pair (.const _) (.snd .id)))
  cases t with
  | even => exact ((pay _).add (pay _)).div_const _
  | ward => exact ice _ ht
  | high => exact j _
  | lock =>
    simp only [Meter.read, div_eq_mul_inv]
    apply Ice.tab
    · exact .smul
        (B.frame.lifts_dual.runAt (.pair (.const _) (.snd .id)))
        (((l _).sub (l _)).mul (.const _))
    · exact fun a => (((pay _).sub (pay _)).mul_const _).const_smul _
  | low v =>
    have hv : Meter.UnitLow s G 0 v := by simpa only [Meter.On, ear_zero] using ht
    simp only [Meter.read, Book.counter, Prod.fst_zero, ↓reduceIte]
    apply Ice.add
    · apply Ice.tab
      · exact (lp.jump.runAt (.pair (.fst .id) (.val (.snd .id)))).mul
          (hv.test.pad.spin.lifts.runAt (.val (.snd .id)))
      · exact fun a => (j _).mul_const _
    · apply Ice.tab
      · exact .mul ((B.rules.raise_lifts B.calm hv.test).runAt (.snd .id))
          ((l _).add (l _))
      · exact fun a => ((pay _).add (pay _)).const_mul _

namespace Booth

variable [TemperLaw] [Fourier]
variable (B : Booth s G k)
include B

variable {v : Ribbon} {P : Bill b} {p : ℝ} {i : Beat}

omit [Fourier] in
private theorem correction' (hv : Meter.UnitLow s G (ear i) v)
    (lp : Prints P) (he : ∀ a, Price p (P.pay i (1,a) + P.pay i (-1,a))) :
    Price (p - s.ny (s.v 230.46))
      (if i.1 = 0 then b.counter s G (P.pay i) v else 0) := by
  split
  swap
  · exact Price.zero
  rename_i hi
  rw [(ear_zero_iff _).mpr hi] at hv
  exact (B.rules.counter_price_even B.calm hv.test (hv.price B.rules.stage B.calm)
    (lp.pay.runAt (.pair (.const _) .id)) he).mono (by stamp_price s.weight_pos)

/-- Pass from low test reading to actual jump pairing if the
even equation is estimated finely. -/
theorem correction (hv : Meter.UnitLow s G (ear i) v)
    (lp : Prints P) (pad : Padded (P.jump i))
    (he : ∀ a, Price p (P.pay i (1,a) + P.pay i (-1,a))) :
    Price (p - s.ny (s.v 230.46))
      ((Meter.low v).read s G k i (P i) - omega (P.jump i) v) := by
  rw [hv.tested _ pad, Book.tested, add_sub_cancel_left]
  exact B.correction' hv lp he

private theorem lowFee (hv : Meter.UnitLow s G (ear i) v) (lp : Prints P)
    (pj : ∀ a, Price (p + cushion s) (P.jump i a))
    (pe : ∀ a, Price (p + cushion s) (P.pay i a)) :
    Price p ((Meter.low v).read s G k i (P i)) := by
  have freq := (Fourier.spool_spec B.rules.stage).2.price
  have card := Fourier.ribbon.price_card _ (by stamp_price s.weight_pos) freq
  have ps := hv.price B.rules.stage B.calm
  have spinP a : Price (s.ny (-0.000005)) (spin v a) := by
    rw [spin]
    split
    · exact (ps _).neg
    · exact ps _
  apply Price.add
  · exact (price_tabInt card
      ((lp.jump.runAt (.pair (.const _) (.val .id))).mul
        (hv.test.pad.spin.lifts.runAt (.val .id)))
      (fun _ => (pj _).mul (spinP _))).mono (by stamp_price s.weight_pos)
  · exact (B.correction' hv lp (fun _ => (pe _).add (pe _))).mono (by stamp_price s.weight_pos)
end Booth
end

omit [Request] [Design] [Forecast] in
theorem exact_two : ExactPrice 0 (2 : KC) := by
  simpa only [map_ofNat] using ExactPrice.complex two_ne_zero

omit [Request] [Design] [Forecast] in
theorem price_half {p : ℝ} {x : KC} (h : Price p x) : Price p (x / 2) :=
  (h.div exact_two.low).mono (sub_zero _).ge

theorem evenFee_bonus (s : Stage) (a : Atom b) :
    evenFee s (b.weight a.2) ≤ cushion s + bonus s (.pay a) := by
  rw [bonus]
  generalize b.weight a.2 = w
  have he : 2 * Duty.gross s w =
      s.reward w.side + (if w = .resHi then extra s else 0) := by
    cases w with
    | resHi =>
      change 2 * (_ * _) = 2*s.rCost + extra s
      unfold extra
      rw [sub_mul, mul_assoc, add_sub_cancel]
    | _ => rw [ite_eq_right (by decide), add_zero]; rfl
  have hg := (Cabin.gross_near s w).2
  apply le_trans (sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left hg zero_le_two) le_rfl) le_rfl)
  rw [mul_add, he]
  stamp_price s.weight_pos

variable [GenericTheory] [Temper] [TemperLaw] [Fourier]
variable {s : Stage} {G : Rest} {k : b.Net} {t : Meter b}
variable {P : Bill b} {i : Beat} {p : ℝ}

/-- Core fee estimate, without a condition on Ward. -/
theorem Booth.read (B : Booth s G k) (ht : t.On s G i) (lp : Prints P)
    (pj : ∀ a, Price (p + cushion s) (P.jump i a))
    (pp : ∀ a, Price (p + cushion s + bonus s (.pay a)) (P.pay i a))
    (pw : ∀ l, t = .ward l → Rot s b l → Price (p + cushion s) (P.ww i l)) :
    Price (p + t.fee s) (t.read s G k i (P i)) := by
  have pe a : Price (p + cushion s) (P.pay i a) :=
    (pp a).mono (le_add_of_nonneg_right (bonus_range _ _).1)
  cases t with
  | even a =>
    rw [Meter.fee]
    refine (price_half ((pp (1,a)).add (pp (-1,a)))).mono ?_
    rw [add_assoc]
    exact add_le_add le_rfl (evenFee_bonus s (1,a))
  | ward l => rw [Meter.fee]; exact (pw l rfl ht).mono (by stamp_price s.weight_pos)
  | high a => rw [Meter.fee]; exact (pj a).mono (by stamp_price s.weight_pos)
  | low => rw [Meter.fee, add_zero]; exact B.lowFee ht lp pj pe
  | lock h =>
    rw [Meter.fee]
    have l (u) : Lifts (fun a => P.pay i (u,a)) :=
      lp.pay.runAt (.pair (.const _) (.pair (.const _) .id))
    refine (price_tabInt B.rules.book.wave_card ?_ (fun a =>
      (B.frame.price_dual (.inl h) a).smul (price_half ((pe (1,a)).sub (pe (-1,a)))))).mono
        (by stamp_price s.weight_pos)
    apply LiftsOn.smul (B.frame.lifts_dual.runAt (.pair (.const _) .id))
    simp only [div_eq_mul_inv]
    exact ((l _).sub (l _)).mul (.const _)

/-- Margin implies readings in budget. -/
theorem Booth.margin (B : Booth s G k) (ht : t.On s G i) (lp : Prints P)
    {q} (h : Margin s q P) (hq : p + cushion s ≤ q) :
    Price (p + t.fee s) (t.read s G k i (P i)) :=
  B.read ht lp
    (fun a => (h i (.jump a) trivial).mono (hq.trans (add_zero _).ge))
    (fun a => (h i (.pay a) trivial).mono (add_le_add hq le_rfl))
    (fun _ _ hl => (h i (.ww _) hl).mono (hq.trans (add_zero _).ge))

end Ext.J.Tune

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
