module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Streams.Priority
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Operands
public import OAI.MathematicalPhysics.NewtonianGravity.One.Echo
import OAI.MathematicalPhysics.NewtonianGravity.Four.Tape
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ

set_option backward.isDefEq.respectTransparency false

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Scheduler

open OAI.MathematicalPhysics.NewtonianGravity.One NC Filter Set
noncomputable section

attribute [local effective] comp_row

/-!
## Readings on a large set (for signals)

Use the even bits of the conserved input `z` as auxiliary bits. Read
the masses *translated* by that same `z`: specifically read binary
digits of `(c+z)/2` for `c = 0` and for
each mass `c`. We want all these digits up to depth `k` to be available
robustly from precision `4k + O(1)`, simultaneously at all depths. The
translation avoids problems even for masses with poor dyadic separation.

We exclude tiny neighborhoods of the grid boundaries for all these readings
at once. An excluded interval of length `2^(-2l-1)` projects to at most two
prefixes of length `l` in the *odd* bits. Thus we need lose at most half the
measure in that projection, leaving the even bits fair. On the
ensuing good set we can later work with exact discrete commands instead of
the continuously varying schedules of the manuscript.
-/

/-! ## Splitting the binary expansion -/

open MeasureTheory in
/-- The conserved input supplies an auxiliary fraction. Even restricting to
the good set `G`, every interval in (0,1) is represented with measure ≥ half
its length. -/
@[expose] public def Represents (G : Set ℝ) (aux : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, Ioo x y ⊆ Ioo 0 1 →
    MeasurableSet (G ∩ aux ⁻¹' Ioo x y) ∧
    (y - x) / 2 ≤ volume.real (G ∩ aux ⁻¹' Ioo x y)

namespace Reading

open MeasureTheory

/-- Even bits. -/
def aux (z : ℝ) (i : ℕ) : Bool := binary z (i * 2)

def oddBits (z : ℝ) (i : ℕ) : Bool := binary z (i * 2 + 1)

lemma preserves :
    MeasurePreserving (fun z => (aux z, oddBits z))
      (volume.restrict (Ico 0 1)) (fair.prod fair) := by
  -- Split indices by parity.
  let coin := (PMF.uniformOfFintype Bool).toMeasure
  let e := (Equiv.prodComm (Fin 2) ℕ).trans (Nat.divModEquiv 2).symm
  let grid := Measure.infinitePi (fun _ : Fin 2 × ℕ => coin)
  have split : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ => Bool) e).symm fair grid :=
    MeasurePreserving.symm _
      ⟨MeasurableEquiv.measurable _, Measure.infinitePi_map_piCongrLeft (fun _ => coin) e⟩
  have curry : MeasurePreserving (MeasurableEquiv.curry (Fin 2) ℕ Bool) grid
      (Measure.infinitePi (fun _ => fair)) :=
    ⟨MeasurableEquiv.measurable _, Measure.infinitePi_map_curry (fun _ _ => coin)⟩
  rw [Measure.infinitePi_eq_pi] at curry
  exact (measurePreserving_piFinTwo _).comp (curry.comp (split.comp binary_preserving))

lemma represents {Y : Set Ghost} (hY : MeasurableSet Y) (h : 2⁻¹ ≤ fair.real Y) :
    Represents (Ico 0 1 ∩ oddBits ⁻¹' Y) (fraction ∘ aux) := by
  intro x y hsub
  have hB := (measurableSet_Ioo (a := x) (b := y)).preimage fraction_preserving.measurable
  have he : (Ico 0 1 ∩ oddBits ⁻¹' Y) ∩ (fraction ∘ aux) ⁻¹' Ioo x y =
      (fun z => (aux z, oddBits z)) ⁻¹' ((fraction ⁻¹' Ioo x y) ×ˢ Y) ∩ Ico 0 1 := by
    rw [inter_comm, inter_comm (Ico _ _), ← inter_assoc]
    rfl
  rw [he]
  refine ⟨((hB.prod hY).preimage preserves.measurable).inter measurableSet_Ico, ?_⟩
  have haux : y - x ≤ fair.real (fraction ⁻¹' Ioo x y) := by
    rw [fraction_preserving.measureReal_preimage measurableSet_Ioo.nullMeasurableSet,
      measureReal_restrict_apply' measurableSet_Ico,
      inter_eq_left.mpr (hsub.trans Ioo_subset_Ico_self), Real.volume_real_Ioo]
    exact le_max_left _ _
  rw [← measureReal_restrict_apply' measurableSet_Ico,
    preserves.measureReal_preimage (hB.prod hY).nullMeasurableSet,
    measureReal_prod_prod, div_eq_mul_inv]
  exact mul_le_mul haux h (inv_nonneg.mpr zero_le_two) measureReal_nonneg

/-! ## Excluding small intervals -/

lemma floor_eq {x y : ℝ} (h : |x - y| ≤ 1) (hp : (⌊x⌋ % 2 = 1 ↔ ⌊y⌋ % 2 = 1)) :
    ⌊x⌋ = ⌊y⌋ := by
  obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp h
  have a : ⌊x⌋ ≤ ⌊y⌋ + 1 := (Int.floor_mono (sub_le_iff_le_add'.mp h₁)).trans_eq
    (Int.floor_add_one y)
  have b : ⌊y⌋ ≤ ⌊x⌋ + 1 := (Int.floor_mono (sub_le_iff_le_add'.mp h₂)).trans_eq
    (Int.floor_add_one x)
  omega

/-- On a small enough interval, the parity bit already decides the binary prefix. -/
lemma thin {l : ℕ} {A : Set ℝ}
    (hd : ∀ x ∈ A, ∀ y ∈ A, |x - y| ≤ (2 ^ (2 * l + 1))⁻¹)
    (hp : ∀ x ∈ A, ∀ y ∈ A, binary x (2 * l) = binary y (2 * l)) :
    fair (oddBits '' A) ≤ 2⁻¹ ^ l := by
  rcases A.eq_empty_or_nonempty with he | ⟨y, hy⟩
  · rw [he, image_empty, measure_empty]
    exact zero_le
  rw [← fair_prefix (oddBits y)]
  refine measure_mono ?_
  rintro _ ⟨x, hx, rfl⟩ i hi
  have h : ⌊x * 2 ^ (2 * l + 1)⌋ = ⌊y * 2 ^ (2 * l + 1)⌋ := by
    refine floor_eq ?_ (decide_eq_decide.mp (hp x hx y hy))
    have p : 0 < (2 : ℝ) ^ (2 * l + 1) := pow_pos zero_lt_two _
    rw [← sub_mul, abs_mul, abs_of_pos p, ← le_div_iff₀ p, one_div]
    exact hd x hx y hy
  exact ((binary_floor_iff ..).mp h).2 (i * 2 + 1) (by omega)

def neighborhood (a t : ℝ) (l : ℕ) (b : Bool) : Set ℝ :=
  {z | |(a + z) / 2 - t| ≤ (2 ^ (2 * l + 3))⁻¹ ∧ binary z (2 * l) = b}

lemma thin_neighborhood (a t : ℝ) (l : ℕ) (b : Bool) :
    fair (oddBits '' neighborhood a t l b) ≤ 2⁻¹ ^ l := by
  refine thin ?_ (fun _ hx _ hy => hx.2.trans hy.2.symm)
  intro x hx y hy
  have h : |(a + x) / 2 - (a + y) / 2| ≤ (2 ^ (2 * l + 3))⁻¹ + (2 ^ (2 * l + 3))⁻¹ :=
    (abs_sub_le _ t _).trans (add_le_add hx.1 ((abs_sub_comm ..).trans_le hy.1))
  rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos (zero_lt_two (α := ℝ)),
    div_le_iff₀ zero_lt_two, ← mul_two] at h
  rw [pow_succ, mul_inv, inv_mul_cancel_right₀ two_ne_zero, pow_succ, mul_inv,
    inv_mul_cancel_right₀ two_ne_zero] at h
  exact h

variable {r : ℕ} (c : Fin r → ℝ)

/-- Chosen so that even after paying for the index count on grid `k`, we
retain an exponent `k+2` for the geometric sum. -/
def length (r k : ℕ) := (r + (k + 1) + 1) + (k + 2)

abbrev Index (r k : ℕ) := (Fin r × Fin (2 ^ k + 1)) × Bool

lemma cardinal (k : ℕ) : Fintype.card (Index r k) ≤ 2 ^ (r + (k + 1) + 1) := by
  have a : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
  have b : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
    rw [pow_succ, mul_two]
    exact Nat.add_le_add le_rfl (Nat.two_pow_pos k)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_bool, pow_succ, pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul a b)

def exclusions : Set Ghost :=
  ⋃ k : ℕ, ⋃ i : Index r k,
    oddBits '' neighborhood (c i.1.1) (i.1.2.val / 2 ^ k) (length r k) i.2

open scoped ENNReal

lemma small_exclusions : fair (exclusions c) ≤ 2⁻¹ := by
  have cancel : ∀ n : ℕ, (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ n = 1 := by
    intro n
    rw [← mul_pow, ENNReal.mul_inv_cancel (NeZero.ne _) ENNReal.ofNat_ne_top, one_pow]
  have geom : (2 : ℝ≥0∞)⁻¹ = ∑' k : ℕ, 2⁻¹ ^ (k + 2) := by
    simp_rw [pow_add]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two, pow_two, ← mul_assoc,
      ENNReal.mul_inv_cancel (NeZero.ne _) ENNReal.ofNat_ne_top, one_mul]
  rw [geom]
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (fun k =>
    (measure_iUnion_fintype_le ..).trans ?_))
  calc
    _ ≤ ∑ _ : Index r k, (2 : ℝ≥0∞)⁻¹ ^ length r k :=
      Finset.sum_le_sum (fun _ _ => thin_neighborhood ..)
    _ ≤ (2 : ℝ≥0∞) ^ (r + (k + 1) + 1) * 2⁻¹ ^ length r k := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h := (Nat.cast_le (α := ℝ≥0∞)).mpr (cardinal (r := r) k)
      rw [Nat.cast_pow, Nat.cast_ofNat] at h
      exact mul_le_mul_left h _
    _ = _ := by rw [length, pow_add (2⁻¹ : ℝ≥0∞), ← mul_assoc, cancel, one_mul]

lemma mem {a z : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hz : z ∈ Ico (0 : ℝ) 1) :
    (a + z) / 2 ∈ Ico (0 : ℝ) 1 := by
  refine ⟨div_nonneg (add_nonneg ha.1 hz.1) zero_le_two, ?_⟩
  rw [div_lt_iff₀ zero_lt_two, mul_two]
  exact add_lt_add_of_le_of_lt ha.2 hz.2

/-- Resulting good set. The precision bound is linear in the digit index. -/
theorem margins (hc : ∀ i, c i ∈ Icc (0 : ℝ) 1) :
    ∃ G ⊆ Ico (0 : ℝ) 1, Represents G (fraction ∘ aux) ∧
      ∀ z ∈ G, ∀ i k, (2 ^ (4 * k + 2 * r + 11))⁻¹ < Grid.margin ((c i + z) / 2) k := by
  let bad := toMeasurable fair (exclusions c)
  have hm : MeasurableSet bad := measurableSet_toMeasurable ..
  have h : fair.real bad ≤ 2⁻¹ := by
    rw [measureReal_def, measure_toMeasurable]
    refine (ENNReal.toReal_mono ?_ (small_exclusions c)).trans_eq ?_
    · exact ENNReal.inv_ne_top.mpr (NeZero.ne _)
    · rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hY : 2⁻¹ ≤ fair.real badᶜ := by
    rw [measureReal_compl hm, probReal_univ]
    exact le_sub_comm.mp (h.trans_eq (by norm_num))
  refine ⟨_, inter_subset_left, represents hm.compl hY, fun z hz i k => ?_⟩
  obtain ⟨j, hj⟩ := Grid.vertex (mem (hc i) hz.1) k
  rw [hj, show 4 * k + 2 * r + 11 = 2 * length r k + 3 by unfold length; omega]
  refine lt_of_not_ge (fun hn => hz.2 (subset_toMeasurable _ _ ?_))
  exact mem_iUnion.mpr ⟨k,
    mem_iUnion.mpr ⟨((i, j), binary z _), mem_image_of_mem _ ⟨hn, rfl⟩⟩⟩

/-- The reading with `c = 0` supplies the auxiliary bits. -/
lemma aux_read (z : ℝ) (i : ℕ) :
    binary ((0 + z) / 2) (i * 2 + 1) = aux z i := by
  unfold aux binary
  rw [zero_add, pow_succ, mul_comm _ (2 : ℝ), ← mul_assoc, div_mul_cancel₀ _ two_ne_zero]

end Reading

/-! ## Robustly reading the trials -/

namespace MovingInput

variable {N d : ℕ} {α : Type} {C : Ctx α}

theorem sample_midpoint {x y : α → ℝ} (hx : HasSample C x) (hy : HasSample C y) :
    HasSample C (fun a => (x a + y a) / 2) := by
  obtain ⟨p, hp, hp'⟩ := hx
  obtain ⟨q, hq, hq'⟩ := hy
  refine ⟨fun a => (p a + q a) / 2, by nc, ?_⟩
  filter_upwards [hp', hq'] with a hx hy
  rw [← sub_div, add_sub_add_comm, abs_div, abs_of_pos (zero_lt_two (α := ℝ)),
    div_le_iff₀ zero_lt_two, mul_two]
  exact (abs_add_le ..).trans (add_le_add hx hy)

variable (m : Mass (Fin N))

def shifts : Input N := Fin.cons 0 m

def data (z : ℝ) : Input N := fun i => (shifts m i + z) / 2

def auxDecode (N : ℕ) (t : Ghost) : Ghost :=
  fun j => row (0 : Fin (N+1)) t (j*2+1)

def massDecode (i : Fin N) (t : Ghost) : ℝ :=
  (fraction (row i.succ t) - fraction (row (0 : Fin (N+1)) t)) * 2

theorem read_aux (z : ℝ) : auxDecode N (tape (data m z)) = Reading.aux z := by
  funext i
  rw [auxDecode, row_tape, data, shifts, Fin.cons_zero, Reading.aux_read]

variable {m}

theorem shifts_range (hm : Setup m d) (i) : shifts m i ∈ Icc 0 1 := by
  cases i using Fin.cases with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ j =>
    rw [shifts, Fin.cons_succ]
    refine ⟨(hm.pos j).le, LE.le.trans ?_ hm.total.le⟩
    exact Finset.single_le_sum (f := m) (fun i _ => (hm.pos i).le) (Finset.mem_univ j)

theorem read_mass (hm : Setup m d) {z : ℝ} (hz : z ∈ Ico 0 1) (i : Fin N) :
    massDecode i (tape (data m z)) = m i := by
  have h (j) : fraction (row j (tape (data m z))) = data m z j := by
    rw [row_tape, fraction_binary]
    exact Int.fract_eq_self.mpr (Reading.mem (shifts_range hm j) hz)
  rw [massDecode, h, h]
  unfold data shifts
  rw [Fin.cons_succ, Fin.cons_zero, ← sub_div,
    add_sub_add_right_eq_sub, sub_zero, div_mul_cancel₀ _ two_ne_zero]

theorem sample_data {z : α → ℝ} {G : Set ℝ} (h : Sample C m G z) (i) :
    HasSample C (fun a => data m (z a) i) := by
  refine sample_midpoint ?_ h.invariant
  cases i using Fin.cases with
  | zero => rw [shifts, Fin.cons_zero, ← Rat.cast_zero]; exact sample_rational _
  | succ i => rw [shifts, Fin.cons_succ]; exact h.mass i

theorem moving_trial (hm : Setup m d) {p : ℝ → ℕ → Prop}
    (hp : Comp (massOracle m) p) :
    ∃ T : Trial, ∀ z ∈ Ico (0 : ℝ) 1, ∀ n,
      p (fraction (Reading.aux z)) n ↔ ∃ s, T.accepts (tape (data m z)) n s := by
  -- Compute the oracle on the promised tapes, then discharge it.
  let D : Set Ghost := {t | ∀ i, massDecode i t = m i}
  have ho : Comp 0 (fun _ : D => massOracle m) := const_massOracle fun i =>
    (show Comp 0 (fun t : D => massDecode i t.val) from by
      unfold massDecode; effective).congr (fun t => t.property i)
  have hc : Comp 0 (fun t : D => p (fraction (auxDecode N t.val))) :=
    (discharge hp ho).apply (by unfold auxDecode; effective)
  obtain ⟨T, hT⟩ := trial hc
  refine ⟨T, fun z hz n => ?_⟩
  rw [← read_aux m z]
  exact hT ⟨_, read_mass hm hz⟩ n

end MovingInput

open MovingInput in
/-- Obtain a large set and auxiliary input. For any c.e. test on that input
and a tag (oracle: masses), obtain flags readable with robustness. Flags only
fire on successful tests of the tag at an active slot; they fire infinitely
often if any test is successful. -/
public theorem schedule {N d : ℕ} {m : Mass (Fin N)} (hm : Setup m d) :
    ∃ G ⊆ Icc (0 : ℝ) 1, ∃ aux, Represents G aux ∧
      ∀ (t : Tempo) (p : ℝ → ℕ → Prop), Comp (massOracle m) p →
      ∃ flag : ℝ → ℕ → Prop, Robust m G flag ∧ ∀ z ∈ G,
        (∀ s, flag z s → 0 < t.band s ∧ p (aux z) (t.tag s)) ∧
        ((∃ w, p (aux z) w) → ∃ᶠ s in atTop, flag z s) := by
  obtain ⟨G, hg, hr, hmarg⟩ := Reading.margins _ (shifts_range hm)
  refine ⟨G, hg.trans Ico_subset_Icc_self, _, hr, ?_⟩
  intro t p hp
  obtain ⟨T, hT⟩ := moving_trial hm hp
  refine ⟨fun z s => 0 < t.band s ∧ T.accepts (tape (data m z)) (t.tag s) s.size,
    ?_, fun z hz => ⟨fun s h => ⟨h.1, (hT z (hg hz) _).mpr ⟨_, h.2⟩⟩, ?_⟩⟩
  · -- Polylog prefixes are available by sample accuracy and digit margins.
    intro α C z s hs hj
    let k a := (s a).size
    have hk : Polylog C.l C.n k := hj.poly.size_polylog
    refine ((Runs.const 0).lt (t.runs_band hj.runs)).and
      (T.runs (t.runs_tag hj.runs) hj.runs.size hj.poly.size ?_)
    obtain ⟨y, hy, he⟩ := sample_all (sample_data hs)
    apply Each.congr (f := fun a => tape (y a))
    · exact tape_each hy hk.poly
    have hb : Polylog C.l C.n (fun a => 4 * k a + 2 * (N+1) + 11) := by nc
    filter_upwards [polylog_le_sqrt hb hs.tendsto, hs.good, he] with a hb hg he
    have hmargin (i) : |data m (z a) i - y a i| < Grid.margin (data m (z a) i) (k a) :=
      (he i).trans_lt ((inv_anti₀ (pow_pos zero_lt_two _)
        (pow_le_pow_right₀ one_le_two hb)).trans_lt (hmarg _ hg i _))
    exact fun _ hi => (tape_agree hmargin _ hi).symm
  · rintro ⟨w, hw⟩
    obtain ⟨k, hk⟩ := (hT z (hg hz) w).mp hw
    refine ((t.frequently_tag w).and_eventually (eventually_ge_atTop (2^k))).mono ?_
    rintro s ⟨⟨hb, rfl⟩, hs⟩
    exact ⟨hb, T.mono _ _ (Nat.lt_size.mpr hs).le hk⟩

/-! ## The release rule (for powers/lifetimes) -/

@[expose] public section

variable {r : ℕ}

/-- Output: release count and current (most recently released) command fields. -/
structure Wheel (r : ℕ) where
  count : ℕ → ℕ
  msg : Fin r → ℕ → ℕ

/-- The output releases the right commands (eventually each of them). -/
structure RunsCmd (w : Wheel r) (cmd : Fin r → ℕ → ℕ) : Prop where
  pace : Streams.Clock w.count
  msg (f : Fin r) (s : ℕ) :
    w.msg f s = if w.count s = 0 then 0 else cmd f (w.count s - 1)

/-- Read the output at slot `s` exactly using just `s.size` ghost bits. -/
def Driven (A : Ghost → Wheel r) : Prop :=
  ∀ {α : Type} {C : Ctx α} {s : α → ℕ} {τ : α → Ghost},
    Slot C s → Runs .nc C (fun a => (τ a).take (s a).size) →
    Runs .nc C (fun a => (A (τ a)).count (s a)) ∧
    ∀ f, Runs .nc C (fun a => (A (τ a)).msg f (s a))

end

namespace Release

variable {r : ℕ}

variable (T : Fin r → Trial)

def hit (t : Ghost) (s i : ℕ) :=
  ∀ f, ∃ v ≤ s, (T f).accepts t (Nat.pair i v) s

def ready (t : Ghost) (s i : ℕ) :=
  i < s ∧ ∀ j ≤ i, hit T t (s-i) j

theorem exists_bad (t : Ghost) (s : ℕ) : ∃ i, ¬ ready T t s i :=
  ⟨s, fun h => lt_irrefl _ h.1⟩

open Classical in
def count (t : Ghost) (s : ℕ) := Nat.find (exists_bad T t s)

open Classical in
theorem fail (t : Ghost) (s : ℕ) : ¬ ready T t s (count T t s) :=
  Nat.find_spec (exists_bad T t s)

theorem hit_mono (t : Ghost) {s u i : ℕ} (hs : s ≤ u)
    (h : hit T t s i) : hit T t u i := by
  intro f
  obtain ⟨v, hv, he⟩ := h f
  exact ⟨v, hv.trans hs, (T f).mono _ _ hs he⟩

open Classical in
theorem count_min (t : Ghost) {s i : ℕ} (h : ¬ ready T t s i) : count T t s ≤ i :=
  Nat.find_min' _ h

theorem count_le (t : Ghost) (s : ℕ) : count T t s ≤ s :=
  count_min _ _ (fun h => lt_irrefl _ h.1)

theorem hit_count (t : Ghost) {s i : ℕ} (h : i < count T t s) : hit T t s i := by
  have hr : ready T t s i := not_not.mp fun hn => h.not_ge (count_min _ _ hn)
  exact hit_mono _ _ (Nat.sub_le ..) (hr.2 i le_rfl)

theorem count_mono (t : Ghost) : Monotone (count T t) :=
  fun _ _ le => count_min _ _ fun hr => fail _ _ _
    ⟨hr.1.trans_le le, fun j hj =>
      hit_mono _ _ (Nat.sub_le_sub_right le _) (hr.2 j hj)⟩

/-- The budget `s-i` means failure at `(s,i)` forces failure at `(s+1,i+1)`.
So the count can only go up by one; we don't need to simulate a queue of commands. -/
theorem count_step (t : Ghost) (s : ℕ) : count T t (s+1) ≤ count T t s + 1 := by
  apply count_min
  rintro ⟨hlt, hh⟩
  rw [Nat.succ_sub_succ_eq_sub] at hh
  exact fail T t s ⟨Nat.lt_of_succ_lt_succ hlt, fun j hj => hh j (Nat.le_succ_of_le hj)⟩

/-- The trials correctly check claimed command outputs. -/
def Correct (t : Ghost) (c : Fin r → ℕ → ℕ) :=
  ∀ f i v, c f i = v ↔ ∃ s, (T f).accepts t (Nat.pair i v) s

variable {T} {t : Ghost} {c : Fin r → ℕ → ℕ}

theorem Correct.hit_final (h : Correct T t c) (i : ℕ) :
    ∀ᶠ s in atTop, hit T t s i := by
  apply eventually_all.mpr
  intro f
  obtain ⟨s, hs⟩ := (h f i _).mp rfl
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c f i)] with u hsu hu
  exact ⟨_, hu, (T f).mono _ _ hsu hs⟩

theorem Correct.ready_final (h : Correct T t c) (i : ℕ) :
    ∀ᶠ s in atTop, ready T t s i := by
  have he : ∀ᶠ s in atTop, ∀ j : Fin (i+1), hit T t s j :=
    eventually_all.mpr (fun j => h.hit_final _)
  filter_upwards [eventually_gt_atTop i, (tendsto_sub_atTop_nat i).eventually he] with s hs he
  exact ⟨hs, fun j hj => he ⟨j, Nat.lt_succ_of_le hj⟩⟩

theorem Correct.count_unbounded (h : Correct T t c) :
    Tendsto (count T t) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  have he : ∀ᶠ s in atTop, ∀ i : Fin k, ready T t s i :=
    eventually_all.mpr (fun i => h.ready_final _)
  exact he.mono fun s he => le_of_not_gt fun hlt => fail T t s (he ⟨_, hlt⟩)

/-- Pace the release on a logarithmic inner clock. -/
theorem Correct.pace (h : Correct T t c) : Streams.Clock (fun s => count T t s.size) where
  start := Nat.eq_zero_of_le_zero (count_le T t 0)
  mono _ _ le := count_mono _ _ (Nat.size_le_size le)
  step s := by
    have hs : (s+1).size ≤ s.size + 1 := by
      rw [Nat.size_le, pow_succ, mul_two]
      exact lt_of_le_of_lt (Nat.lt_size_self s) (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))
    exact (count_mono T t hs).trans (count_step ..)
  tendsto := h.count_unbounded.comp (tendsto_atTop.mpr fun i =>
    (eventually_ge_atTop (2^i)).mono fun _ hi => (Nat.lt_size.mpr hi).le)

theorem Correct.certified (h : Correct T t c) {s i : ℕ} (hi : i < count T t s) (f) :
    c f i ≤ s ∧ (T f).accepts t (Nat.pair i (c f i)) s := by
  obtain ⟨v, hv, he⟩ := hit_count _ _ hi f
  rw [(h f i v).mpr ⟨_, he⟩]
  exact ⟨hv, he⟩

/-! ## Computing the schedule -/

attribute [local nc] runs_pair Trial.runs

variable (T)
variable {α : Type} {C : Ctx α} {t : α → Ghost} {s i : α → ℕ}

@[local nc] theorem hit_runs (hs : Runs .nc C s) (bs : C.Poly s)
    (hi : Runs .nc C i) (ht : Each .nc C s t) :
    Runs .nc C (fun a => hit T (t a) (s a) (i a)) := by
  unfold hit
  simp only [← not_exists_not]
  exact (Runs.finite_exists (fun f => by nc)).not

theorem ready_runs (hs : Runs .nc C s) (bs : C.Poly s)
    (hi : Runs .nc C i) (bi : C.Poly i) (ht : Each .nc C s t) :
    Runs .nc C (fun a => ready T (t a) (s a) (i a)) := by
  have bt : C.Poly (fun a => s a - i a) := bs.sub _
  have ht' : Each .nc C (fun a => s a - i a) t := by
    intro _ _ _ e _ hj hb
    exact ht e hj (hb.mono fun _ h => h.trans_le (Nat.sub_le ..))
  unfold ready
  nc only [hs, hi, bi, bt, ht']

theorem count_runs (hs : Runs .nc C s) (bs : C.Poly s) (ht : Each .nc C s t) :
    Runs .nc C (fun a => count T (t a) (s a)) := by
  apply hs.succ.of_least bs.succ (p := fun a i => ¬ ready T (t a) (s a) i)
  · intro _ _ _ e _ hi hb
    exact (ready_runs _ (hs.lift e) (e.poly bs) hi
      ((e.poly bs).mono (hb.mono fun _ => Nat.le_of_lt_succ)) (ht.lift e)).not
  · exact Eventually.of_forall fun _ =>
      ⟨Nat.lt_succ_of_le (count_le ..), fail _ _ _, fun _ _ => count_min _ _⟩

/-! ## Playing back messages -/

open Classical in
def latest (t : Ghost) (f : Fin r) (s : ℕ) : ℕ :=
  if count T t s = 0 then 0 else
    ∑ v ∈ Finset.range (s+1),
      if (T f).accepts t (Nat.pair (count T t s - 1) v) s then v else 0

def player (t : Ghost) : Wheel r where
  count s := count T t s.size
  msg f s := latest T t f s.size

theorem latest_runs (hs : Runs .nc C s) (bs : C.Poly s) (ht : Each .nc C s t) (f : Fin r) :
    Runs .nc C (fun a => latest T (t a) f (s a)) := by
  have := count_runs T hs bs ht
  unfold latest
  nc

theorem driven : Driven (player T) := by
  intro α C s t hs h
  have he : Each .nc C (fun a => (s a).size) t := by
    intro _ _ _ e _ hi hb
    exact Echo.runs_index (h.lift e) hi hb
  exact ⟨count_runs T hs.runs.size hs.poly.size he,
    latest_runs T hs.runs.size hs.poly.size he⟩

theorem Correct.runsCmd {T : Fin r → Trial} {t : Ghost} (h : Correct T t c) :
    RunsCmd (player T t) c := by
  refine ⟨h.pace, fun f s => ?_⟩
  simp only [player, latest]
  refine if_ctx_congr Iff.rfl (fun _ => rfl) (fun h0 => ?_)
  obtain ⟨le, he⟩ := h.certified (Nat.sub_one_lt h0) f
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le le)), ite_eq_left he]
  intro v _ hv
  exact ite_eq_right (fun ha => hv ((h f _ v).mpr ⟨_, ha⟩).symm)

theorem comp_count : Comp 0 (fun t => (player T t).count) := by
  have : Comp 0 Nat.size := by
    apply Comp.of_graph
    have eq (n k) : n.size = k ↔ n < 2^k ∧ ∀ j < k, 2^j ≤ n := by
      simp only [← Nat.size_le, ← Nat.lt_size]
      exact ⟨fun h => ⟨h.le, fun j hj => hj.trans_eq h.symm⟩,
        fun ⟨h, h'⟩ => le_antisymm h (le_of_not_gt fun g => lt_irrefl _ (h' _ g))⟩
    simp only [eq]; effective
  have : Comp 0 (fun f (t : Ghost) v s => ans ((T f).accepts t v s)) :=
    Comp.pi_iff.mpr fun f => (T f).comp
  simp only [player, count, ready, hit]
  effective

/-- Treat the trials as semidecisions on ghost tapes satisfying a promise. -/
theorem schedule {D : Set Ghost} {cmd : D → Fin r → ℕ → ℕ} (hc : Comp 0 cmd) :
    ∃ A, Driven A ∧ Comp 0 (fun t => (A t).count) ∧
      ∀ t : D, RunsCmd (A t.val) (cmd t) := by
  have hp (f : Fin r) : Comp 0 (fun (t : D) (n : ℕ) =>
      cmd t f n.unpair.1 = n.unpair.2) := by effective
  choose T hT using fun f => trial (hp f)
  refine ⟨_, driven T, comp_count T, fun t => Correct.runsCmd ?_⟩
  intro f i v
  simpa only [Nat.unpair_pair] using hT f t (Nat.pair i v)

end Release

/-! ## Supply commands through faithful ghosts -/

namespace ViaEcho
open Echo

variable {N : ℕ} {m : Mass (Fin N)}

def error (k : ℕ) : ℝ := 8 / 2^k

@[local effective] theorem comp_error : Comp 0 error := by
  unfold error
  effective
  intro; positivity

theorem small {ε : ℝ} (h : 0 < ε) : ∃ k, error k < ε := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (8 / ε) one_lt_two
  exact ⟨k, (div_lt_comm₀ (pow_pos zero_lt_two _) h).mpr hk⟩

theorem unique {x y : ℝ} {t : Ghost}
    (hx : Faithful m x t) (hy : Faithful m y t) : x = y := by
  rw [← thaw x, ← thaw y]
  suffices snow x = snow y by rw [this]
  by_contra he
  obtain ⟨k, hk⟩ := small (half_pos (abs_pos.mpr (sub_ne_zero.mpr he)))
  exact (abs_sub_le (snow x) (estZ t k) (snow y)).not_gt
    ((add_lt_add ((abs_sub_comm ..).trans_lt ((hx k).1.trans_lt hk))
      ((hy k).1.trans_lt hk)).trans_eq (add_halves _))

@[local effective] theorem comp_lane : Comp 0 readLane := by
  unfold readLane
  effective
  intro; positivity

@[local effective] theorem comp_estZ : Comp 0 estZ := by unfold estZ; effective

@[local effective] theorem comp_estMass : Comp 0 (estMass (N := N)) := by
  unfold estMass; effective

@[local effective] theorem comp_snow : Comp 0 snow := by
  unfold snow
  effective
  intro; positivity

/-- Decode the conserved input and mass oracle on a promise of faithfulness. -/
theorem decode {D : Set Ghost} {z : D → ℝ}
    (h : ∀ t : D, Faithful m (z t) t.val) :
    Comp 0 z ∧ Comp 0 (fun _ : D => massOracle m) := by
  have recover (x : D → ℝ) (est : D → ℕ → ℝ) (hc : Comp 0 est)
      (hx : ∀ t k, |est t k - snow (x t)| ≤ error k) : Comp 0 x := by
    have : Comp 0 (fun t => snow (x t)) :=
      Comp.of_error hc comp_error.const (fun _ _ => (abs_sub_comm ..).trans_le (hx ..))
        (fun _ _ => small)
    refine Comp.congr ?_ (fun t => thaw (x t))
    effective
    exact fun _ => (sub_pos.mpr (abs_snow_lt _)).ne'
  exact ⟨recover z (fun t => estZ t.val) (by effective) (fun t k => (h t k).1),
    const_massOracle (fun i =>
      recover _ (fun t => estMass t.val i) (by effective) (fun t k => (h t k).2 i))⟩

/-- In the fixed case, the faithful-ghost set is effectively closed. -/
theorem closed {z : ℝ} {o : Oracle} (hm : Comp o m) (hz : Comp o z) :
    Comp o (fun t => ¬Faithful m z t) := by
  unfold Faithful
  change Comp o (fun t => ¬∀ k, _ ≤ error k ∧ ∀ j, _ ≤ error k)
  simp only [not_forall, not_and_or, not_le]
  effective

/-- Uniform bound buying the first `i` commands. -/
theorem compact_bound {o : Oracle} {P : Ghost → Prop} {k : Ghost → ℕ → ℕ}
    (hp : Comp o (fun t => ¬P t)) (hk : Comp o k) (h : ∀ t, P t → Streams.Clock (k t)) :
    ∃ g : ℕ → ℕ, Comp o g ∧ ∀ t, P t → ∀ i, i ≤ k t (g i) := by
  let test i s t := ¬P t ∨ i ≤ k t s
  have hc : Comp o test := by unfold test; effective
  have ok (i : ℕ) : ∃ s, ∀ t, test i s t := by
    let U s := {t | test i s t}
    have ho (s) : IsOpen (U s) := ((hc.app (Disc.comp i)).app (Disc.comp s)).isOpen_pred
    have hm : Monotone U := by
      intro a b hab t ht
      by_cases p : P t
      · exact Or.inr ((ht.resolve_left (not_not.mpr p)).trans ((h t p).mono hab))
      · exact Or.inl p
    have cover : univ ⊆ ⋃ s, U s := by
      intro t _
      by_cases p : P t
      · obtain ⟨s, hs⟩ := ((h t p).tendsto.eventually (eventually_ge_atTop i)).exists
        exact mem_iUnion.mpr ⟨s, Or.inr hs⟩
      · exact mem_iUnion.mpr ⟨0, Or.inl p⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_directed_cover U ho cover hm.directed_le
    exact ⟨s, fun _ => hs trivial⟩
  obtain ⟨g, cg, hg⟩ := Comp.search (o := o) (by effective) ok
  exact ⟨g, cg, fun t p i => (hg i t).resolve_left (not_not.mpr p)⟩

end ViaEcho

open ViaEcho Echo

/-- Scheduling commands: feed in a ghost (`One.Echo`) echoing the masses
and a conserved input. -/
public theorem wheelVariable {N r : ℕ} (m : Mass (Fin N))
    {cmd : ℝ → Fin r → ℕ → ℕ} {P : Set ℝ} (hc : CompOn (massOracle m) cmd P) :
    ∃ A, Driven A ∧ ∀ z ∈ P, ∀ τ, Faithful m z τ → RunsCmd (A τ) (cmd z) := by
  let D := {t | ∃ z ∈ P, Faithful m z t}
  choose z hz hf using fun t : D => t.property
  obtain ⟨cz, co⟩ := decode hf
  have : Comp 0 (fun t => cmd (z t)) :=
    (discharge hc co).apply (show Comp 0 (fun t => (⟨z t, hz t⟩ : P)) from cz.sub_mk)
  obtain ⟨A, dr, -, run⟩ := Release.schedule this
  refine ⟨A, dr, fun x hx t ht => ?_⟩
  let u : D := ⟨t, x, hx, ht⟩
  rw [unique ht (hf u)]
  exact run u

/-- For *fixed* input we additionally bound the release
times computably in the given oracle, uniformly over faithful ghosts. -/
public theorem wheelFixed {N r : ℕ} (m : Mass (Fin N)) (z : ℝ) {cmd : Fin r → ℕ → ℕ}
    (hc : Comp (ojoin (massOracle m) (realCode z)) cmd) :
    ∃ A, Driven A ∧
      (∀ τ, Faithful m z τ → RunsCmd (A τ) cmd) ∧
      ∃ g : ℕ → ℕ, Comp (ojoin (massOracle m) (realCode z)) g ∧
        ∀ τ, Faithful m z τ → ∀ i, i ≤ (A τ).count (g i) := by
  let D := {t | Faithful m z t}
  obtain ⟨cz, co⟩ := decode (fun t : D => t.property)
  obtain ⟨A, dr, cc, run⟩ := Release.schedule
    (discharge hc ((Comp.ojoin_op.comp co).apply (const_code cz)))
  exact ⟨A, dr, fun t ht => run ⟨t, ht⟩, compact_bound
    (closed (Comp.massOracle_iff.mp Comp.ojoin_left)
      (Comp.realCode_iff'.mp Comp.ojoin_right))
    cc.lift (fun t ht => (run ⟨t, ht⟩).pace)⟩

end
end OAI.MathematicalPhysics.NewtonianGravity.Four.Scheduler
