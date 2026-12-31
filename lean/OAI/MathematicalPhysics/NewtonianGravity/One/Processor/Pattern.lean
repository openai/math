module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Processor.Device
import OAI.MathematicalPhysics.NewtonianGravity.One.Late
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateArith
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Reversible pattern calculus

Numerical half of the discrete match (Paper I §O), basic operations.
-/

noncomputable section

/-!
## Fixed-point registers and their calibration

Access and estimates for tape fields in chosen units of measurement.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Processor

open NC (Late Free Cheap)
open Filter
open scoped Topology

/-- Field equipped with a unit of measurement, varying over instances. -/
structure Register (α : Type) where
  slot : α → Slot
  unit : α → ℝ

variable {κ α : Type}

namespace Register

variable (r : Register α)

/-- Full range, in the chosen scale. -/
def span (x : α) : ℝ := r.unit x * 2 ^ (r.slot x).len

def gain : α → ℝ := r.span⁻¹

/-- Scale an integer field. -/
def scale (J : α → ℤ) (x : α) := r.unit x * J x

def read (t : α → ℕ) (x : α) := (r.slot x).read (t x)

def value (t : α → ℕ) := r.scale (r.read t)

/-- Full range has low-cost calibration. There is good resolution (tiny unit),
and span isn't too small (won't make absolute tiny errors into a significant
fraction of full range). -/
structure Valid (S : Late κ α) (w : α → ℕ) (a : α → ℝ) : Prop where
  slot : Slot.Valid S w r.slot
  pos : ∀ᶠ x in S.l, 0 < r.unit x
  cheap_span : Cheap S r.span
  tiny_unit : Tiny S.l a r.unit
  moderate_gain : Moderate S.l a r.gain

/-- Fits in register with room to spare. -/
def Room (l : Filter α) (x : α → ℝ) : Prop :=
  Tendsto (r.gain * x) l (𝓝 0)

variable {r} {S : Late κ α} {w : α → ℕ} {a : α → ℝ}

lemma Room.fits {x} (hx : r.Room S.l x) (hr : r.Valid S w a) {J}
    (he : Tiny S.l a (r.scale J - x)) :
    ∀ᶠ i in S.l, Fits (r.slot i).len (J i) := by
  have he := (hr.moderate_gain.mul_tiny he).tendsto
  have h : Tendsto (r.gain * r.scale J) S.l (𝓝 0) := by
    rw [← sub_add_cancel (r.scale J) x, mul_add]
    simpa only [add_zero] using! he.add hx
  have h' := h.eventually (Ioo_mem_nhds (show -(1/2:ℝ) < 0 by est)
    (show (0:ℝ) < 1/2 by est))
  filter_upwards [h', hr.pos] with i hi hp
  have id : (r.gain * r.scale J) i = J i / (2:ℝ) ^ (r.slot i).len := by
    simp only [Pi.mul_apply, scale, gain, Pi.inv_apply, span]
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hp.ne', mul_comm, div_eq_mul_inv]
  rw [id] at hi
  have hp : (0:ℝ) < 2 ^ (r.slot i).len := by positivity
  constructor
  · rw [← Int.cast_le (R := ℝ)]
    push_cast
    est [(lt_div_iff₀ hp).mp hi.1]
  · rw [← Int.cast_lt (R := ℝ)]
    push_cast
    est [(div_lt_iff₀ hp).mp hi.2]

end Register

/-! ### Calibration -/

variable {S : Late κ α} {w : α → ℕ} {a : α → ℝ}

/-- Super-accurate rational quote in explicit numerator/denominator form
(`RunsQ`). -/
private lemma cheap_quote {x : α → ℝ} (hx : Cheap S x) :
    ∃ q : α → ℝ, Tiny S.l S.L (q - x) ∧
      ∀ r : ℝ, 0 < r → ∀ᶠ k in S.outer,
        NC.RunsQ (.rate (r * S.rate k)) (S.ctx k) q := by
  obtain ⟨w, hw, he⟩ := hx.word
  refine ⟨_, (late_near_iff.mp he).symm, fun r hr => (hw r hr).mono fun k hw => ?_⟩
  have hb : NC.Runs (.rate (r * S.rate k)) (S.ctx k)
      (fun i => ((w i)[0]?.getD (0, 0) : ℤ × ℕ)) := by nc
  exact (NC.RunsQ.intCast hb.fst).div (NC.RunsQ.natCast hb.snd)

lemma cheap_inv_pos {x : α → ℝ} (hx : Cheap S x) (hp : ∀ᶠ i in S.l, 0 < x i)
    (hm : Moderate S.l S.L x⁻¹) : Cheap S x⁻¹ :=
  hx.inv ((late_safe_iff.mpr ⟨hp, hm⟩).mono (Eventually.of_forall fun _ => le_abs_self _))

namespace Register.Valid
variable {r : Register α}

private lemma free_pow (hr : r.Valid S w a) (hw : ∀ᶠ x in S.l, w x ≤ S.n x ^ 2) :
    Free S (fun x => (2:ℕ) ^ (r.slot x).len) := by
  have hp : S.Poly (fun x => (r.slot x).len) :=
    (Late.Poly.n.pow 2).mono ((hr.slot.fits.and hw).mono fun _ h =>
      (Nat.le_add_left ..).trans (h.1.trans h.2))
  nc [hr.slot.len]

private lemma read_bound (r : Register α) (t i) :
    ‖(r.read t i : ℝ) / 2 ^ (r.slot i).len‖ ≤ 1 := by
  have h : Fits (r.slot i).len (r.read t i) := (r.slot i).fits_read _
  have h₁ := Int.cast_le (R := ℝ) |>.mpr h.1
  have h₂ := Int.cast_lt (R := ℝ) |>.mpr h.2
  push_cast at h₁ h₂
  est [h₁, h₂]

/-- Reading a register in a computation with access to the relevant bits. -/
lemma cheap_value (hr : r.Valid S w a) (hw : ∀ᶠ x in S.l, w x ≤ S.n x ^ 2) {z t}
    (ht : Free (tell S z) t) :
    Cheap (tell S z) (r.value t) := by
  have q : Cheap (tell S z) (fun i => (r.read t i : ℝ) / 2 ^ (r.slot i).len) := by
    apply NC.FreeR.cheap
    · intro d hd
      have hn : Free (tell S z) (r.read t) := hr.slot.free_read hw ht
      filter_upwards [hn d hd, ((hr.free_pow hw).lift (ext_tell S z)) d hd] with k hn hp
      apply NC.RunsQ.runsR
      apply NC.RunsQ.div (NC.RunsQ.intCast hn)
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using NC.RunsQ.natCast hp
    · exact ⟨0, Eventually.of_forall fun i => by rw [Real.rpow_zero]; exact read_bound ..⟩
  refine ((hr.cheap_span.lift (ext_tell S z)).mul q).congr (Eventually.of_forall fun i => ?_)
  dsimp only [span, value, scale]
  rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)]

lemma span_pos (hr : r.Valid S w a) : ∀ᶠ i in S.l, 0 < r.span i :=
  hr.pos.mono fun _ hp => mul_pos hp (pow_pos zero_lt_two _)

/-- Preparing an offset for the register to tiny error, even with very high
resolution. Does not require the offset itself to fit. -/
lemma round (hr : r.Valid S w a) (hw : ∀ᶠ x in S.l, w x ≤ S.n x ^ 2)
    (ha : Subscale S.l a S.L)
    {z x} (hx : Cheap (tell S z) x) :
    ∃ J, Free (tell S z) J ∧ Tiny S.l a (r.scale J - x) := by
  have hg := cheap_inv_pos hr.cheap_span hr.span_pos (hr.moderate_gain.scale ha)
  obtain ⟨q, he, hq⟩ := cheap_quote (hx.mul (hg.lift (ext_tell S z)))
  let J i := ⌊q i * 2 ^ (r.slot i).len⌋
  refine ⟨J, ?_, ?_⟩
  · intro d hd
    filter_upwards [hq d hd, ((hr.free_pow hw).lift (ext_tell S z)) d hd] with k hq hp
    apply NC.RunsQ.floor
    apply hq.mul
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using NC.RunsQ.natCast hp
  · refine Tiny.trans (f' := q * r.span) ?_ ?_
    · refine hr.tiny_unit.of_le (hr.pos.mono fun i hp => ?_)
      dsimp only [scale, Pi.mul_apply, span]
      rw [mul_left_comm (q i), ← mul_sub, norm_mul, Real.norm_of_nonneg hp.le]
      apply mul_le_of_le_one_right hp.le
      rw [norm_sub_rev, Real.norm_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      exact (Int.fract_lt_one _).le
    · refine ((he.mul (late_moderate_iff.mp hr.cheap_span.moderate)).scale ha).congr ?_
      refine hr.span_pos.mono fun i hp => ?_
      dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.inv_apply]
      rw [sub_mul, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]

end Register.Valid
end OAI.MathematicalPhysics.NewtonianGravity.One.Processor

/-!
## Reachable patterns

The core calculus for our reversible computations. We work with
approximations to ideal data. Show equivalences:

"some pattern interpreting x is reachable" iff
"some pattern interpreting y is reachable",

where reachability is in the sense of `Device`. In particular no literal
reversal of steps on ideal data or even exact tape data is needed.

Throughout, precision is to tiny absolute error w.r.t. a scale a,
possibly a = L (super-power precision). We will want different choices
in different parts of the computation.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Processor

open NC (Late Free Cheap)
open Filter

/-- A layout of registers, with an auxiliary field expected to hold a
particular tag. -/
structure Layout (α ι : Type) where
  reg : ι → Register α
  spare : α → Slot
  tag : α → ℤ

variable {κ α ι : Type}

structure Layout.Valid (l : Layout α ι) (S : Late κ α) (w : α → ℕ) (a : α → ℝ) : Prop where
  reg (i) : (l.reg i).Valid S w a
  spare : Slot.Valid S w l.spare
  apart {i j} : i ≠ j →
    ∀ᶠ x in S.l, Disjoint ((l.reg i).slot x).range ((l.reg j).slot x).range
  apart_spare (i) : ∀ᶠ x in S.l, Disjoint ((l.reg i).slot x).range (l.spare x).range
  scale : Subscale S.l a S.L

variable {S : Late κ α} {w : α → ℕ}

/-- Reading matches on the registers, no condition on tag. -/
def Layout.Match (l : Layout α ι) (S : Late κ α) (a : α → ℝ)
    (x : ι → α → ℝ) (t : α → ℕ) : Prop :=
  ∀ i, Tiny S.l a ((l.reg i).value t - x i)

/-- Pattern of data `x` has been reached. -/
def Pattern (d : Device S w) (a : α → ℝ) (l : Layout α ι) (x : ι → α → ℝ) : Prop :=
  ∃ t, d.reaches t ∧
    (∀ᶠ p in S.l, (l.spare p).read (t p) = l.tag p) ∧
    l.Match S a x t

/-- Access to a quantity within tiny error. -/
def Known (S : Late κ α) (a : α → ℝ) (x : α → ℝ) : Prop :=
  ∃ y, Cheap S y ∧ Tiny S.l a (y - x)

variable {a : α → ℝ}

namespace Known

variable {x y : α → ℝ}

lemma of_cheap (h : Cheap S x) : Known S a x :=
  ⟨_, h, by rw [sub_self]; exact Tiny.zero⟩

lemma of_tiny (h : Tiny S.l a x) : Known S a x :=
  ⟨0, Cheap.zero, by rw [zero_sub]; exact h.neg⟩

lemma neg (h : Known S a x) : Known S a (-x) := by
  obtain ⟨z, hc, he⟩ := h
  refine ⟨-z, hc.neg, ?_⟩
  rw [neg_sub_neg]
  exact he.symm

lemma mul (hx : Cheap S x) (hm : Moderate S.l a x) (hy : Known S a y) :
    Known S a (x * y) := by
  obtain ⟨z, hc, he⟩ := hy
  exact ⟨x * z, hx.mul hc, by rw [← mul_sub]; exact hm.mul_tiny he⟩

end Known

/-! ### From actual tape to ideal data -/

/-- Tape with a field omitted. -/
private def blind (f : α → Slot) (t : α → ℕ) (p : α) :=
  (f p).put (t p) 0

private lemma Device.blind_free {d : Device S w} {t} (ht : d.reaches t)
    {f} (hf : Slot.Valid S w f) :
    Free (tell S (blind f t)) (blind f t) := by
  apply tell_free
  filter_upwards [d.size ht, hf.fits, d.width] with p ht hf hw
  exact (Slot.size_put _ ht hf _).trans hw

private lemma Slot.Valid.free_blind {f} (hf : Slot.Valid S w f)
    {d : Device S w} {t} (ht : d.reaches t) {g} (hg : Slot.Valid S w g)
    (h : ∀ᶠ p in S.l, Disjoint (f p).range (g p).range) :
    Free (tell S (blind g t)) (fun p => (f p).read (t p)) :=
  (hf.free_read d.width (d.blind_free ht hg)).congr
    (h.mono fun _ h => Slot.read_put_disjoint _ h _ _)

private lemma Register.value_congr (r : Register α) {t t' : α → ℕ}
    (h : ∀ᶠ p in S.l, (r.slot p).read (t p) = (r.slot p).read (t' p)) :
    r.value t =ᶠ[S.l] r.value t' :=
  h.mono fun _ hp => by rw [value, value, scale, scale, read, read, hp]

private lemma Register.Valid.known {r : Register α} (hr : r.Valid S w a)
    {d : Device S w} {t} (ht : d.reaches t) {x} (he : Tiny S.l a (r.value t - x))
    {f} (hf : Slot.Valid S w f)
    (h : ∀ᶠ p in S.l, Disjoint (r.slot p).range (f p).range) :
    Known (tell S (blind f t)) a x := by
  refine ⟨_, hr.cheap_value d.width (d.blind_free ht hf), he.congr (h.mono fun p h => ?_)⟩
  simp only [Pi.sub_apply, value, scale, read, blind, Slot.read_put_disjoint _ h]

/-! ### Single-register move -/

def sign (b : α → Bool) (p : α) : ℝ := bif b p then -1 else 1

lemma abs_sign (b : α → Bool) (p) : |sign b p| = 1 := by
  unfold sign
  cases b p <;> simp

lemma moderate_sign (b : α → Bool) {l : Filter α} : Moderate l a (sign b) := by
  refine (Moderate.const (1:ℝ)).of_bound (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_sign, norm_one]

namespace Pattern

variable {l : Layout α ι} {d : Device S w} {x y : ι → α → ℝ}

/-- Signed shift, with requisite data approximately known given tag
and approximate values at other registers. -/
lemma move (hl : l.Valid S w a) (i) (b : α → Bool)
    (same : ∀ j ≠ i, x j = y j)
    (hy : (l.reg i).Room S.l (y i))
    (access : ∀ z, Free (tell S z) l.tag →
      (∀ j ≠ i, Known (tell S z) a (x j)) →
      Free (tell S z) b ∧ Known (tell S z) a (y i - sign b * x i)) :
    Pattern d a l x → Pattern d a l y := by
  rintro ⟨t, ht, hg, hx⟩
  let r := l.reg i
  have hr := hl.reg i
  let z := blind r.slot t
  have hf : Free (tell S z) l.tag :=
    (hl.spare.free_blind ht hr.slot ((hl.apart_spare i).mono fun _ h => h.symm)).congr hg
  obtain ⟨hb, _, hc, he⟩ := access z hf fun j hj =>
    (hl.reg j).known ht (hx j) hr.slot (hl.apart hj)
  obtain ⟨v, hv, he'⟩ := hr.round d.width hl.scale hc

  let J := fun p => bif b p then v p - r.read t p else v p + r.read t p
  have hJ : Tiny S.l a (r.scale J - y i) := by
    refine ((he'.trans he).add ((moderate_sign b).mul_tiny (hx i))).congr
      (Eventually.of_forall fun p => ?_)
    simp only [J, Pi.sub_apply, Pi.mul_apply, sign, Register.value, Register.scale, r]
    cases b p <;> simp only [Bool.cond_false, Bool.cond_true, Int.cast_add, Int.cast_sub] <;> ring
  refine ⟨fun p => (r.slot p).put (t p) (J p), d.shift ht hr.slot hb hv, ?_, ?_⟩
  · filter_upwards [hl.apart_spare i, hg] with p h he
    exact (Slot.read_put_disjoint _ h.symm ..).trans he
  · intro j
    by_cases h : j = i
    · subst j
      refine hJ.congr ((hy.fits hr hJ).mono fun p hp => ?_)
      simp only [Pi.sub_apply, Register.value, Register.scale, Register.read,
        r, Slot.read_put ((l.reg i).slot p) hp]
    · rw [← same _ h]
      refine (hx j).congr (EventuallyEq.sub ?_ .rfl)
      exact ((l.reg j).value_congr
        ((hl.apart h).mono fun _ h => Slot.read_put_disjoint _ h ..)).symm

lemma translate_one (hl : l.Valid S w a) (i)
    (same : ∀ j ≠ i, x j = y j)
    (hx : (l.reg i).Room S.l (x i))
    (hy : (l.reg i).Room S.l (y i))
    (access : ∀ z, Free (tell S z) l.tag →
      (∀ j ≠ i, Known (tell S z) a (x j)) →
      Known (tell S z) a (y i - x i)) :
    Pattern d a l x ↔ Pattern d a l y := by
  have e : sign (α := α) (fun _ => false) = 1 := rfl
  constructor
  · refine move hl i _ same hy fun z hz hj => ⟨Free.const false, ?_⟩
    rw [e, one_mul]
    exact access z hz hj
  · refine move hl i _ (fun j h => (same j h).symm) hx fun z hz hj =>
      ⟨Free.const false, ?_⟩
    rw [e, one_mul, ← neg_sub]
    exact (access z hz fun j h => (same j h) ▸ hj j h).neg

lemma flip (hl : l.Valid S w a) (i) (b : α → Bool)
    (same : ∀ j ≠ i, x j = y j)
    (he : Tiny S.l a (y i - sign b * x i))
    (hx : (l.reg i).Room S.l (x i))
    (hy : (l.reg i).Room S.l (y i))
    (access : ∀ z, Free (tell S z) l.tag → Free (tell S z) b) :
    Pattern d a l x ↔ Pattern d a l y := by
  have sq : sign b * sign b = 1 := by
    ext p
    rw [Pi.mul_apply, Pi.one_apply, ← pow_two, ← sq_abs, abs_sign, one_pow]
  constructor
  · refine move hl i b same hy fun z hz _ => ⟨access _ hz, ?_⟩
    exact Known.of_tiny he
  · refine move hl i b (fun j h => (same j h).symm) hx fun z hz _ => ⟨access _ hz, ?_⟩
    have h : Tiny S.l a (sign b * (y i - sign b * x i)) := (moderate_sign b).mul_tiny he
    rw [mul_sub, ← mul_assoc, sq, one_mul] at h
    exact Known.of_tiny h.symm

/-! ### Simultaneous translation -/

/-- Translate a collection of registers, using data known given readings
at the complementary registers. -/
lemma translate [Finite ι] (hl : l.Valid S w a) (s : Set ι)
    (same : ∀ j ∉ s, x j = y j)
    (hx : ∀ i ∈ s, (l.reg i).Room S.l (x i))
    (hy : ∀ i ∈ s, (l.reg i).Room S.l (y i))
    (access : ∀ z, Free (tell S z) l.tag →
      (∀ j ∉ s, Known (tell S z) a (x j)) →
      ∀ i ∈ s, Known (tell S z) a (y i - x i)) :
    Pattern d a l x ↔ Pattern d a l y := by
  classical
  let f (t : Set ι) (j) := if j ∈ t then y j else x j
  have e : f s = y := funext fun j => by
    dsimp [f]
    split
    · rfl
    · exact same _ ‹_›
  suffices ∀ t ⊆ s, Pattern d a l x ↔ Pattern d a l (f t) by rw [← e]; exact this _ le_rfl
  intro t
  induction t, t.toFinite using Set.Finite.induction_on with
  | empty => simp only [f, Set.mem_empty_iff_false, ↓reduceIte, iff_self, implies_true]
  | @insert i t hi _ ih =>
    intro h
    obtain ⟨his, ht⟩ := Set.insert_subset_iff.mp h
    refine (ih ht).trans (translate_one hl i ?_ ?_ ?_ ?_)
    · intro j hj; simp only [f, Set.mem_insert_iff, hj, false_or]
    all_goals simp only [f, ite_eq_right hi, ite_eq_left (Set.mem_insert i t)]
    · exact hx _ his
    · exact hy _ his
    · intro z hz hj
      refine access z hz (fun j h => ?_) _ his
      simpa only [ite_eq_right (mt (@ht j) h)] using hj j (ne_of_mem_of_not_mem his h).symm

/-! ### Changing units, absorbing errors -/

lemma rescale {l' : Layout α ι}
    (slot : ∀ i, (l.reg i).slot = (l'.reg i).slot)
    (spare : l.spare = l'.spare) (tag : l.tag = l'.tag)
    {u : ι → α → ℝ}
    (hm : ∀ i, Moderate S.l a (u i))
    (hm' : ∀ i, Moderate S.l a (u i)⁻¹)
    (eqs : ∀ i, ∀ᶠ p in S.l, u i p ≠ 0 ∧
      (l'.reg i).unit p = u i p * (l.reg i).unit p ∧
      y i p = u i p * x i p) :
    Pattern d a l x ↔ Pattern d a l' y := by
  unfold Pattern
  rw [spare, tag]
  refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => ?_
  constructor
  · intro h
    refine ((hm i).mul_tiny h).congr ((eqs i).mono fun p ⟨_, hu, hy⟩ => ?_)
    simp only [Pi.sub_apply, Register.value, Register.scale, Register.read, slot, hu, hy]
    rw [mul_sub, mul_assoc]
  · intro h
    refine ((hm' i).mul_tiny h).congr ((eqs i).mono fun p ⟨h, hu, hy⟩ => ?_)
    simp only [Pi.inv_apply, Pi.sub_apply, Register.value, Register.scale, Register.read,
      slot, hu, hy]
    rw [mul_assoc, ← mul_sub, inv_mul_cancel_left₀ h]

lemma adjust (h : ∀ i, Tiny S.l a (x i - y i)) :
    Pattern d a l x ↔ Pattern d a l y := by
  unfold Pattern
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => ⟨fun hi => hi.trans (h i), fun hi => hi.trans (h i).symm⟩

end Pattern

/-! ### Splitting off high bits

If a value fits a shortened register, this frees high bits (all sign
copies). We can switch to a layout using this space for a tag, as
long as we can recover it from the other fields.
-/

namespace Layout

variable (l : Layout α ι)

private def pad (i : ι) (t : α → ℕ) (p) :=
  fill (l.spare p).len ((l.reg i).read t p)

variable {l} {d : Device S w} {x : ι → α → ℝ}

/-- Swap sign copies and tag. -/
private lemma swap (hl : l.Valid S w a) (i : ι)
    (recover : ∀ z, (∀ j, Known (tell S z) a (x j)) → Free (tell S z) l.tag)
    {t} (ht : d.reaches t) (he : l.Match S a x t) :
    ∃ u, d.reaches u ∧ l.Match S a x u ∧
      l.pad i u =ᶠ[S.l] l.pad i t ∧
      ∀ᶠ p in S.l,
        u p = (l.spare p).put (t p)
          (l.tag p + l.pad i t p - (l.spare p).read (t p)) := by
  let z := blind l.spare t
  have hf : Free (tell S z) l.tag :=
    recover z fun j => (hl.reg j).known ht (he j) hl.spare (hl.apart_spare j)
  have hp : Free (tell S z) (l.pad i t) := by
    have hr : Free (tell S z) ((l.reg i).read t) :=
      (hl.reg i).slot.free_blind ht hl.spare (hl.apart_spare i)
    unfold pad
    simp only [fill_eq]
    nc [hl.spare.len.lift (ext_tell S z)]
  let u p := (l.spare p).put (t p) (l.tag p + l.pad i t p - (l.spare p).read (t p))
  have eq (j) : (l.reg j).read u =ᶠ[S.l] (l.reg j).read t :=
    (hl.apart_spare j).mono fun _ h => Slot.read_put_disjoint _ h ..
  have hu := d.shift ht hl.spare (Free.const true) (hf.intAdd hp)
  refine ⟨u, hu, ?_, ?_, Eventually.of_forall fun _ => rfl⟩
  · intro j
    exact (he j).congr (((l.reg j).value_congr (eq j).symm).sub .rfl)
  · exact (eq i).mono fun _ h => congrArg (fill _) h

private lemma pattern_iff_pad (hl : l.Valid S w a) (i : ι)
    (recover : ∀ z, (∀ j, Known (tell S z) a (x j)) → Free (tell S z) l.tag)
    (ht : ∀ᶠ p in S.l, Fits (l.spare p).len (l.tag p)) :
    Pattern d a l x ↔
    ∃ t, d.reaches t ∧ l.Match S a x t ∧
      ∀ᶠ p in S.l, (l.spare p).read (t p) = l.pad i t p := by
  constructor
  · rintro ⟨_, h, hp, he⟩
    obtain ⟨_, hu, hm, hf, hpu⟩ := swap hl i recover h he
    refine ⟨_, hu, hm, ?_⟩
    filter_upwards [hp, hf, hpu] with p hp hf e
    rw [hf, e, hp, add_sub_cancel_left]
    exact Slot.read_put _ (fits_fill ..) _
  · rintro ⟨_, h, he, hp⟩
    obtain ⟨_, hu, hm, _, hpu⟩ := swap hl i recover h he
    refine ⟨_, hu, ?_, hm⟩
    filter_upwards [hp, ht, hpu] with p hp ht e
    rw [e, hp, add_sub_cancel_right]
    exact Slot.read_put _ ht _

end Layout

/-- Larger slot split into a lower and higher field. -/
def Slot.Parts (f lo hi : Slot) : Prop :=
  f = ⟨lo.start, lo.len + hi.len⟩ ∧ hi.start = lo.stop

lemma Slot.Parts.read {f lo hi} (h : Slot.Parts f lo hi)
    {v} (hv : Fits lo.len v) (t) :
    f.read t = v ↔ lo.read t = v ∧ hi.read t = fill hi.len v := by
  rcases lo; rcases hi
  rcases h with ⟨rfl, h⟩
  cases h
  exact Slot.read_split _ _ _ _ hv

lemma Pattern.split {l l' : Layout α ι} {x} {d : Device S w} (hl : l.Valid S w a) (i : ι)
    (parts : ∀ᶠ p in S.l,
      ((l'.reg i).slot p).Parts ((l.reg i).slot p) (l.spare p))
    (unit : (l'.reg i).unit = (l.reg i).unit)
    (others : ∀ j ≠ i, l'.reg j = l.reg j)
    (blank : ∀ p t, (l'.spare p).read t = l'.tag p)
    (room : (l.reg i).Room S.l (x i))
    (fits : ∀ᶠ p in S.l, Fits (l.spare p).len (l.tag p))
    (recover : ∀ z, (∀ j, Known (tell S z) a (x j)) → Free (tell S z) l.tag) :
    Pattern d a l' x ↔ Pattern d a l x := by
  rw [Layout.pattern_iff_pad hl i recover fits]
  unfold Pattern
  refine exists_congr fun t => and_congr_right fun _ => ?_
  have same (eq : (l.reg i).read t =ᶠ[S.l] (l'.reg i).read t) :
      l'.Match S a x t ↔ l.Match S a x t := by
    refine forall_congr' fun j => ?_
    by_cases h : j = i
    · subst j
      have e : (l.reg i).value t - x i =ᶠ[S.l] (l'.reg i).value t - x i :=
        eq.mono fun p h => by
          simp only [Register.value, Register.scale, Pi.sub_apply, unit, h]
      exact ⟨fun h => h.congr e.symm, fun h => h.congr e⟩
    · rw [others j h]
  constructor
  · rintro ⟨_, h⟩
    have hi : Tiny S.l a ((l.reg i).scale ((l'.reg i).read t) - x i) :=
      (h i).congr (Eventually.of_forall fun _ => by
        simp only [Register.value, Register.scale, Pi.sub_apply, unit])
    have hf := room.fits (hl.reg i) hi
    have eq : (l.reg i).read t =ᶠ[S.l] (l'.reg i).read t :=
      (parts.and hf).mono fun _ ⟨hp, hf⟩ => ((hp.read hf _).mp rfl).1
    refine ⟨(same eq).mp h, ?_⟩
    filter_upwards [parts, hf, eq] with p hp hf e
    rw [Layout.pad, e]
    exact ((hp.read hf _).mp rfl).2
  · rintro ⟨h, hpad⟩
    refine ⟨Eventually.of_forall fun _ => blank _ _, (same ?_).mpr h⟩
    exact ((parts.and hpad).mono fun _ ⟨hp, hpad⟩ =>
      ((hp.read (Slot.fits_read _ _) _).mpr ⟨rfl, hpad⟩).symm)

end OAI.MathematicalPhysics.NewtonianGravity.One.Processor

end

/-!
## Elementary matrix elimination for the processor permutation (Paper I §O)

Here is the algebra used to obtain a fixed list of shears in the encoder/decoder.
Rather than make a branching choice of axes and elimination pivots at run time,
we can argue over the ring of scalar families satisfying the relevant estimates
and cost bounds. The key property for obtaining an invertible pivot is stable
range one.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Processor

open Matrix Finset

variable {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R]

section Reduction

-- Q will be the predicate “is a counterexample”.
variable {Q : Matrix ι ι R → Prop}
  (step : ∀ {A}, Q A → ∀ {i j}, i ≠ j → ∀ c, Q (transvection i j c * A))

include step in
private lemma addRows {A} (hA : Q A) (i : ι) (w : ι → R) (s : Finset ι) (hi : i ∉ s) :
    ∃ B, Q B ∧
      (∀ k, B i k = A i k + ∑ j ∈ s, w j * A j k) ∧
      ∀ l k, l ≠ i → B l k = A l k := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨A, hA, fun _ => by rw [sum_empty, add_zero], fun _ _ _ => rfl⟩
  | @insert j s hj ih =>
    obtain ⟨hne, hi⟩ := not_or.mp (mt mem_insert.mpr hi)
    obtain ⟨B, hB, row, other⟩ := ih hi
    refine ⟨_, step hB hne (w j), ?_, ?_⟩
    · intro k
      rw [transvection_mul_apply_same, row, other _ _ (Ne.symm hne), sum_insert hj]
      exact (add_assoc ..).trans (congrArg _ (add_comm ..))
    · intro l k hl
      rw [transvection_mul_apply_of_ne _ _ _ _ hl, other _ _ hl]

private def Standard (s : Finset ι) (A : Matrix ι ι R) :=
  ∀ k ∈ s, ∀ j, A j k = (1 : Matrix ι ι R) j k

omit [Fintype ι] in
private lemma standard_zero {s : Finset ι} {A : Matrix ι ι R}
    (hs : Standard s A) {k} (hk : k ∈ s) {j} (hj : j ∉ s) : A j k = 0 := by
  have hjk : j ≠ k := (ne_of_mem_of_not_mem hk hj).symm
  rw [hs k hk, Matrix.one_apply, ite_eq_right hjk]

private lemma standard_step {s : Finset ι} {A : Matrix ι ι R}
    (hs : Standard s A) {j} (hj : j ∉ s) (i : ι) (c : R) :
    Standard s (transvection i j c * A) := by
  intro k hk l
  by_cases h : l = i
  · rw [h, transvection_mul_apply_same, standard_zero hs hk hj, mul_zero, add_zero, hs k hk]
  · rw [transvection_mul_apply_of_ne _ _ _ _ h, hs k hk]

variable (stable : ∀ a r : R, ∃ t, IsUnit (a + t * (1 - r * a)))

-- Make a 1 in column i by means of a spare row j. Choose the
-- multiples added to row j using the adjugate identity.
include step stable in
private lemma pivot_spare {s : Finset ι} {i j} (hi : i ∉ s) (hj : j ∉ s) (hij : i ≠ j)
    {A} (hA : Q A) (hs : Standard s A) (hd : A.det = 1) :
    ∃ B, Q B ∧ Standard s B ∧ B i i = 1 := by
  let r := A.adjugate i
  obtain ⟨t, ht⟩ := stable (A j i) (r j)
  obtain ⟨B, hB, row, other⟩ :=
    addRows step hA j (fun l => t * r l) (univ.erase j) (notMem_erase _ _)
  have formula (k) :
      B j k = A j k + t * ((1 : Matrix ι ι R) i k - r j * A j k) := by
    have h : (∑ l, r l * A l k) = (1 : Matrix ι ι R) i k := by
      change (A.adjugate * A) i k = _
      rw [adjugate_mul, hd, one_smul]
    rw [← sum_erase_add _ _ (mem_univ j)] at h
    rw [row, ← h, add_sub_cancel_right, Finset.mul_sum]
    simp only [mul_assoc]
  have hu : IsUnit (B j i) := by rw [formula, Matrix.one_apply_eq]; exact ht
  have bs : Standard s B := by
    intro k hk l
    by_cases h : l = j
    · rw [h, formula, ← hs k hk j, ← hs k hk i, standard_zero hs hk hj,
        standard_zero hs hk hi, mul_zero, sub_self, mul_zero, add_zero]
    · rw [other _ _ h, hs k hk]
  obtain ⟨c, hc⟩ : B j i ∣ 1 - B i i := hu.dvd
  refine ⟨_, step hB hij c, standard_step bs hj _ _, ?_⟩
  rw [transvection_mul_apply_same, mul_comm, ← hc, add_sub_cancel]

-- Last column: determinant forces the pivot.
private lemma pivot_last {i : ι} (A : Matrix ι ι R)
    (h : ∀ j, j ≠ i → ∀ l, A l j = (1 : Matrix ι ι R) l j) :
    A.det = A i i := by
  let E : Matrix ι ι R := 1
  let c k := A k i
  have hA : E.updateCol i (fun l => ∑ k, c k • E l k) = A := by
    ext l j
    by_cases hj : j = i
    · subst j
      simp [E, c, Matrix.one_apply]
    · rw [Matrix.updateCol_ne hj, h _ hj]
  have d := E.det_updateCol_sum i c
  rw [hA, show E.det = 1 from Matrix.det_one, smul_eq_mul, mul_one] at d
  exact d

include step in
private lemma clearCol {s : Finset ι} {i} (hi : i ∉ s)
    {A} (hA : Q A) (hs : Standard s A) (hp : A i i = 1)
    (t : Finset ι) (ht : i ∉ t) :
    ∃ B, Q B ∧ Standard s B ∧ B i i = 1 ∧ ∀ j ∈ t, B j i = 0 := by
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨A, hA, hs, hp, fun _ hj => (notMem_empty _ hj).elim⟩
  | @insert j t _ ih =>
    obtain ⟨hne, ht'⟩ := not_or.mp (mt mem_insert.mpr ht)
    obtain ⟨B, hB, bs, bp, bz⟩ := ih ht'
    refine ⟨_, step hB (Ne.symm hne) (-B j i), standard_step bs hi _ _, ?_, ?_⟩
    · rw [transvection_mul_apply_of_ne _ _ _ _ hne, bp]
    · intro l hl
      by_cases h : l = j
      · rw [h, transvection_mul_apply_same, bp, mul_one, add_neg_cancel]
      · rw [transvection_mul_apply_of_ne _ _ _ _ h, bz _ ((mem_insert.mp hl).resolve_left h)]

include step stable in
private lemma reduce (hq : ∀ {A}, Q A → A.det = 1) (seed : ∃ A, Q A) : Q 1 := by
  have go (s : Finset ι) : ∃ A, Q A ∧ Standard s A := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨A, hA⟩ := seed
      exact ⟨A, hA, fun _ h => (notMem_empty _ h).elim⟩
    | @insert i s hi ih =>
      obtain ⟨A, hA, hs⟩ := ih
      obtain ⟨B, hB, bs, bp⟩ : ∃ B, Q B ∧ Standard s B ∧ B i i = 1 := by
        by_cases h : ∃ j, j ∉ s ∧ j ≠ i
        · obtain ⟨j, hj, hji⟩ := h
          exact pivot_spare step stable hi hj hji.symm hA hs (hq hA)
        refine ⟨A, hA, hs, (pivot_last A ?_).symm.trans (hq hA)⟩
        intro j hji
        exact hs j (by_contra fun hj => h ⟨j, hj, hji⟩)
      obtain ⟨C, hC, cs, cp, cz⟩ := clearCol step hi hB bs bp (univ.erase i) (notMem_erase _ _)
      refine ⟨C, hC, ?_⟩
      intro k hk l
      rcases mem_insert.mp hk with h|hk
      · rw [h, Matrix.one_apply]
        split
        · next h => rw [h]; exact cp
        · next h => exact cz l (mem_erase.mpr ⟨h, mem_univ l⟩)
      · exact cs k hk l
  obtain ⟨A, hA, hs⟩ := go univ
  have : A = 1 := Matrix.ext fun j k => hs k (mem_univ k) j
  exact this ▸ hA

end Reduction

/-- Induction constructing a determinant-one matrix from identity via shears.
Use over a ring of function families to get a fixed list of shears. -/
theorem shear_induction (stable : ∀ a r : R, ∃ t, IsUnit (a + t * (1 - r * a)))
    (P : Matrix ι ι R → Prop) (base : P 1)
    (step : ∀ A, P A → ∀ i j, i ≠ j → ∀ c, P (transvection i j c * A))
    (A : Matrix ι ι R) (hd : A.det = 1) : P A := by
  by_contra h
  let Q B := Matrix.det B = 1 ∧ ¬ P B
  suffices Q 1 from this.2 base
  refine reduce ?_ stable (fun h => h.1) ⟨A, hd, h⟩
  intro B hB i j hij c
  constructor
  · rw [Matrix.det_mul, hB.1, det_transvection_of_ne _ _ hij, one_mul]
  · intro h
    have this := step _ h i j hij (-c)
    rw [← mul_assoc, transvection_mul_transvection_same _ _ hij, neg_add_cancel,
      transvection_zero, one_mul] at this
    exact hB.2 this

end OAI.MathematicalPhysics.NewtonianGravity.One.Processor

/-!
## Reversible matrix changes

Change of coordinates among a finite number of registers by a matrix
of determinant ±1 (up to tiny error). We work with a *ring of
coefficients* that makes all ingredients of an elementary matrix
factorization well behaved w.r.t. cost and estimates. In particular
there is no need to list or bound the number of factors.

We will sometimes use a smaller scale for estimates than for errors,
e.g. moderate bounds w.r.t. a slack scale but super-power precision.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Processor

open NC (Late Free Cheap)
open Matrix Filter

variable {κ α ι : Type}

/-- Coefficient data uses access to the spare tag. -/
@[expose] public def Layout.reader (l : Layout α ι) (S : Late κ α) :=
  tell S (fun p => NC.code (l.tag p))

variable {S : Late κ α} {b : α → ℝ}

/-! ### Coefficient ring -/

def scalars (S : Late κ α) (b : α → ℝ) : Subring (α → ℝ) where
  carrier := {f | Moderate S.l b f ∧ Cheap S f}
  zero_mem' := ⟨.const 0, .zero⟩
  one_mem' := ⟨.const 1, .one⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  neg_mem' hf := ⟨hf.1.neg, hf.2.neg⟩
  mul_mem' hf hg := ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩

lemma inv_mem {f} (hf : f ∈ scalars S b) (h : ∀ p, 1/4 ≤ |f p|) :
    f⁻¹ ∈ scalars S b := by
  refine ⟨(Moderate.const 4).of_le (Eventually.of_forall fun p => ?_),
    hf.2.inv ((Late.Safe.const (by est : (0:ℝ) < 1/4)).mono (Eventually.of_forall h))⟩
  rw [Pi.inv_apply, norm_inv]
  est [h p]

/-- Cheap cutoff, patched on exceptions. -/
lemma cutoff {f} (hf : f ∈ scalars S b) :
    ∃ c : α → Bool, Free S c ∧ (fun p => bif c p then 1 else 0) ∈ scalars S b ∧
      (∀ p, c p → 1/4 ≤ f p) ∧ (∀ p, c p = false → f p ≤ 3/4) := by
  obtain ⟨q, he, hq⟩ := cheap_quote hf.2
  let g p := if |q p - f p| < 1/4 then q p else f p
  have hg (p) : |g p - f p| < 1/4 := by unfold g; split; assumption; est
  let c p := decide (1/2 < g p)
  have h : Free S c := by
    have he := he.norm.tendsto.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by est))
    intro r hr
    filter_upwards [S.eventually_l.mp he, hq r hr] with k he hq
    have hg := hq.congr (y := g) (he.mono fun p h => (ite_eq_left h).symm)
    unfold c
    nc
  refine ⟨c, h, ⟨(Moderate.const 1).of_le ?_, ?_⟩, ?_, ?_⟩
  · exact Eventually.of_forall fun p => by cases c p <;> simp
  · simp only [Bool.cond_eq_ite]; nc
  · intro p h; est [of_decide_eq_true h, hg p]
  · intro p h; est [of_decide_eq_false h, hg p]

/-- The coefficient ring has stable range one. -/
lemma stable (a r : scalars S b) :
    ∃ t, IsUnit (a + t * (1 - r * a)) := by
  let v := 1 - r * a
  obtain ⟨c, _, h, hc, hc'⟩ := cutoff v.property
  let e : scalars S b := ⟨_, h⟩
  -- d = v on the first piece, 1-v on the second. This has safe inverse.
  let d := e * v + (1 - e) * (r * a)
  have cases_d (p) :
      (e.val p = 1 ∧ d.val p = v.val p ∧ 1/4 ≤ d.val p) ∨
      (e.val p = 0 ∧ d.val p = r.val p * a.val p ∧ 1/4 ≤ d.val p) := by
    rw [show d.val p = e.val p * v.val p + (1 - e.val p) * (r.val p * a.val p) from rfl,
      show e.val p = (bif c p then 1 else 0) from rfl]
    cases h : c p
    · rw [Bool.cond_false, zero_mul, sub_zero, one_mul, zero_add]
      have : 1 - r.val p * a.val p ≤ 3/4 := hc' p h
      exact .inr ⟨rfl, rfl, by est [this]⟩
    · rw [Bool.cond_true, one_mul, sub_self, zero_mul, add_zero]
      exact .inl ⟨rfl, rfl, hc p h⟩
  have hd (p) : 1/4 ≤ d.val p := (cases_d p).elim (·.2.2) (·.2.2)
  -- Make the result 1 on the first piece; on the second, a was a unit (inverse r/d).
  let u : scalars S b := ⟨_, inv_mem d.property fun p => (hd p).trans (le_abs_self _)⟩
  refine ⟨e * (1 - a) * u, isUnit_iff_exists_inv.mpr ⟨e + (1 - e) * r * u, ?_⟩⟩
  ext p
  change (a.val p + e.val p * (1 - a.val p) * (d.val p)⁻¹ * v.val p) *
    (e.val p + (1 - e.val p) * r.val p * (d.val p)⁻¹) = 1
  have hn : d.val p ≠ 0 := ((by est : (0 : ℝ) < 1/4).trans_le (hd p)).ne'
  rcases cases_d p with ⟨h, hd, _⟩ | ⟨h, hd, _⟩
  · rw [h, one_mul, sub_self, zero_mul, zero_mul, add_zero, mul_one, mul_assoc,
      ← hd, inv_mul_cancel₀ hn, mul_one, add_sub_cancel]
  · rw [h, zero_mul, zero_mul, zero_mul, sub_zero, one_mul, add_zero, zero_add, ← mul_assoc,
      mul_comm (a.val p), ← hd, mul_inv_cancel₀ hn]

/-! ### Shears -/

variable {l : Layout α ι} {a : α → ℝ} {w} {d : Device S w}

lemma reader_cheap {f : α → ℝ} (hf : Cheap (l.reader S) f)
    {z} (hz : Free (tell S z) l.tag) :
    Cheap (tell S z) f :=
  hf.lift (of_tell (ext_tell _ _) hz.encode)

lemma reader_free {f : α → Bool} (hf : Free (l.reader S) f)
    {z} (hz : Free (tell S z) l.tag) :
    Free (tell S z) f :=
  hf.lift (of_tell (ext_tell _ _) hz.encode)

variable [Fintype ι] {x : ι → α → ℝ}

local notation "R" => scalars (l.reader S) b

/-- Matrix action across instances. -/
def act (M : Matrix ι ι R) (x : ι → α → ℝ) (i : ι) (p : α) :=
  ∑ j, (M i j).val p * x j p

lemma room_act (M : Matrix ι ι R)
    (hx : ∀ i j, Tiny S.l b ((l.reg i).gain * x j)) (i) :
    (l.reg i).Room S.l (act M x i) := by
  apply Tiny.tendsto (a := b)
  change Tiny _ _ (fun p => (l.reg i).gain p * _)
  simp only [act, Finset.mul_sum]
  refine Tiny.sum fun j _ => ?_
  simp only [mul_left_comm ((l.reg i).gain _)]
  exact (M i j).property.1.mul_tiny (hx i j)

variable [DecidableEq ι]

lemma act_one : act (1 : Matrix ι ι R) x = x := by
  funext i p
  simp [act, Matrix.one_apply, apply_ite, ite_apply, ite_mul]

lemma act_shear (M : Matrix ι ι R) (i j : ι) (c : R) :
    act (transvection i j c * M) x i = act M x i + c.val * act M x j := by
  funext p
  simp only [act, Pi.add_apply, Pi.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    transvection_mul_apply_same]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← add_mul]
  rfl

lemma exact_det (hl : l.Valid S w a)
    (hb : Subscale S.l b a)
    (hx : ∀ i j, Tiny S.l b ((l.reg i).gain * x j)) :
    ∀ M : Matrix ι ι R, M.det = 1 → (Pattern d a l x ↔ Pattern d a l (act M x)) := by
  refine shear_induction stable (fun M => Pattern d a l x ↔ Pattern d a l (act M x)) ?_ ?_
  · rw [act_one]
  intro M ih i j hij c
  refine ih.trans (Pattern.translate_one hl i ?_ (room_act M hx i) (room_act _ hx i) ?_)
  · intro k hk
    funext p
    simp only [act, transvection_mul_apply_of_ne _ _ _ _ hk]
  intro z hz hj
  rw [act_shear, add_sub_cancel_left]
  exact Known.mul (reader_cheap c.property.2 hz) (c.property.1.scale hb) (hj j hij.symm)

/-! ### Determinant correction -/

omit [Fintype ι] [DecidableEq ι] in
lemma orientation {f : R} (hs : ∀ p, 3/4 < |f.val p|)
    (h : Tiny S.l a (fun p => |f.val p| - 1)) :
    ∃ c : α → Bool, Free (l.reader S) c ∧ Tiny S.l a (f.val - sign c) := by
  obtain ⟨c, hc, _, hn, hp⟩ := cutoff (-f).property
  refine ⟨c, hc, ((moderate_sign c).mul_tiny h).congr (Eventually.of_forall fun p => ?_)⟩
  simp only [Pi.sub_apply, sign]
  cases e : c p
  · have hp : -f.val p ≤ 3/4 := hp p e
    have hn : 0 ≤ f.val p := by
      by_contra! hh
      exact (hs p).not_ge ((abs_of_neg hh).trans_le hp)
    rw [Bool.cond_false, one_mul, abs_of_nonneg hn]
  · have hn : 1/4 ≤ -f.val p := hn p e
    rw [Bool.cond_true, neg_one_mul, abs_of_neg (by est [hn])]
    est

lemma safe_det (hl : l.Valid S w a) (hb : Subscale S.l b a)
    (hx : ∀ i j, Tiny S.l b ((l.reg i).gain * x j))
    (hm : ∀ i, Moderate S.l b (x i)) (M : Matrix ι ι R)
    (hs : ∀ p, 3/4 < |M.det.val p|)
    (hd : Tiny S.l a (fun p => |M.det.val p| - 1)) (i : ι) :
    Pattern d a l x ↔ Pattern d a l (act M x) := by
  let u : R := ⟨_, inv_mem M.det.property fun p => (hs p).le.trans' (by est)⟩
  have hmul (p) : M.det.val p * u.val p = 1 :=
    mul_inv_cancel₀ (abs_pos.mp <| lt_trans (by est) (hs p))
  let N := M.updateRow i (u • M i)
  have nd : N.det = 1 := by
    unfold N
    rw [det_updateRow_smul, updateRow_eq_self, mul_comm]
    ext p
    exact hmul p
  obtain ⟨c, hc, he⟩ := orientation hs hd
  refine (exact_det hl hb hx N nd).trans (Pattern.flip hl i c ?_ ?_
    (room_act N hx i) (room_act M hx i) (fun _ hz => reader_free hc hz))
  · intro j hj
    funext p
    simp only [act, N, updateRow_ne hj]
  · have e : act M x i = M.det.val * act N x i := by
      funext p
      simp only [Pi.mul_apply, act, Finset.mul_sum, N, updateRow_self]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = M.det.val p * (u.val p * _ * _)
      rw [← mul_assoc, ← mul_assoc, hmul, one_mul]
    rw [e, ← sub_mul]
    apply he.mul
    apply Moderate.scale _ hb
    exact Moderate.sum fun j _ => (N i j).property.1.mul (hm j)

/-- Changing coordinates by a matrix of determinant approximately ±1.
The cross condition `hx` keeps intermediate field values in bounds
even if coordinates have different spans. -/
public theorem Pattern.matrix [Nonempty ι]
    (hl : l.Valid S w a) (hb : Subscale S.l b a)
    (hx : ∀ i j, Tiny S.l b ((l.reg i).gain * x j))
    (hm : ∀ i, Moderate S.l b (x i))
    {M : α → Matrix ι ι ℝ}
    (hD : Tiny S.l a (fun p => |(M p).det| - 1))
    (hM : ∀ i j, Moderate S.l b (fun p => M p i j))
    (hC : ∀ i j, Cheap (l.reader S) (fun p => M p i j))
    {y : ι → α → ℝ}
    (hy : ∀ i, ∀ᶠ p in S.l, y i p = ((M p) *ᵥ (fun j => x j p)) i) :
    Pattern d a l x ↔ Pattern d a l y := by
  -- Modify on exceptions for safety everywhere.
  let B (p) := if 3/4 < |(M p).det| then M p else 1
  have eq : M =ᶠ[S.l] B := by
    filter_upwards [hD.tendsto.eventually (lt_mem_nhds (show (-(1/4):ℝ) < 0 by est))]
      with p hp
    exact (ite_eq_left (by est [hp])).symm
  let A : Matrix ι ι R := of fun i j => ⟨fun p => B p i j,
    (hM i j).congr (eq.mono fun _ h => by simp only [h]),
    (hC i j).congr (eq.mono fun _ h => by simp only [h])⟩
  have det (p) : A.det.val p = (B p).det :=
    ((Pi.evalRingHom _ p).comp (R).subtype).map_det A
  have hs (p) : 3/4 < |A.det.val p| := by
    rw [det]
    unfold B
    split
    · assumption
    · rw [det_one]; est
  have hd : Tiny S.l a (fun p => |A.det.val p| - 1) :=
    hD.congr (eq.mono fun _ h => by simp only [h, det])
  refine (safe_det hl hb hx hm A hs hd (Classical.ofNonempty)).trans (adjust fun i => ?_)
  refine Tiny.zero.congr ((eq.and (hy i)).mono fun p ⟨h, e⟩ => ?_)
  rw [Pi.sub_apply, e, h]
  exact (sub_self _).symm

end OAI.MathematicalPhysics.NewtonianGravity.One.Processor
