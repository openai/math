module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point.Apex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point.Score

/-!
# Lowest states of the point trap

The score trials and the upper bound of four in the counting
estimate locate all the low states. We identify the selections
of `ground` and `cart`, give gap estimates, and discuss the
alternation, origin value and squeeze parameter of `ground`.
Also a band estimate (the saving inequality for the difference
mode test), completing the proof of `Spectral`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped KArith
open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

open scoped Stage

/-! ## Locating the first four eigenstates -/

variable {u v : Orbital} {e : K} {o : Bool}

theorem finite_dec (n b d) :
    Limited (OfScientific.ofScientific n b d : K) := by
  rw [← map_ofScientific]
  exact (Shadows.real _).limited

structure Tag (o : Bool) (s : Spoke) : Prop where
  m : s.m = o.toNat
  odd : s.odd = o

section
variable [Stage]

theorem norm_sob (h : SoftZ u) (j) : knorm2 u ≤ sob j u := by
  rw [← sob_zero h]
  exact sob_mono h (Nat.zero_le _)

theorem Sample.locate (h : Sample o e u) (l : Limited e) :
    ∃ s : Spoke, Tag o s ∧ |s.E - e| ≤ 2e-16 := by
  have r := (norm_sob (soft_residual e h.soft) 4).trans h.error
  have t : knorm2 (residual e u) < 2e-16 * knorm2 u := by karith [r, h.norm.1]
  obtain ⟨s, k, i⟩ := detect h.soft (l.add (finite_dec ..)) t
  exact ⟨s, ⟨s.sector.eq h.sector s.soft h.soft k, s.parity.eq h.parity s.soft h.soft k⟩, i.le⟩

structure Crown (o : Bool) (s : Spoke) : Prop extends Tag o s where
  lo : (if o then 0.3852 else -0.1162) ≤ s.E
  hi : s.E ≤ if o then 0.3853 else -0.1161
  near : ∃ e u w t h, Trial o e u w t h ∧ |s.E - e| ≤ 2e-16

theorem crown_exists (o) : ∃ s, Crown o s := by
  obtain ⟨e, u, w, t, h, c⟩ := Score.trial o
  obtain ⟨left, right⟩ := abs_le.mp c.approx
  rw [show (start o : K) = if o then 0.38526 else -0.11613 by
    cases o <;> simp [start, Rat.cast_ofScientific]] at left right
  have ae : |e| ≤ 1.0 := by
    cases o <;> simp only [↓reduceIte, Bool.false_eq_true] at left right <;>
      exact abs_le.mpr ⟨by karith [left], by karith [right]⟩
  obtain ⟨s, a, i⟩ := c.sample.locate ((finite_dec ..).of_abs_le (ae.trans (le_abs_self _)))
  refine ⟨s, a, ?_, ?_, e, u, w, t, h, c, i⟩
  · cases o <;> simp at left ⊢ <;> karith [left, (abs_le.mp i).1]
  · cases o <;> simp at right ⊢ <;> karith [right, (abs_le.mp i).2]

def pick (o : Bool) : Spoke := (crown_exists o).choose

theorem crown (o) : Crown o (pick o) := (crown_exists o).choose_spec

structure Second (s : Spoke) : Prop extends Tag false s where
  lo : 0.3815 ≤ s.E
  hi : s.E ≤ 0.3816

theorem exists_second : ∃ s, Second s := by
  obtain ⟨e, u, c, r⟩ := Score.second
  obtain ⟨l, h⟩ := abs_le.mp c
  have a : 0 ≤ e := by karith [l]
  have b : e ≤ 0.4 := by karith [h]
  obtain ⟨s, t, i⟩ := r.locate ((finite_dec ..).of_le a b)
  exact ⟨s, t, by karith [l, (abs_le.mp i).1], by karith [h, (abs_le.mp i).2]⟩

def runner : Spoke := exists_second.choose
def twin : Spoke := (pick true).toPoem.plus

theorem runner_spec : Second runner := exists_second.choose_spec

theorem pick_m (o) : (pick o).m = o.toNat := (crown o).m
theorem pick_odd (o) : (pick o).odd = o := (crown o).odd

theorem g_lo : -0.1162 ≤ (pick false).E := (crown false).lo
theorem g_hi : (pick false).E ≤ -0.1161 := (crown false).hi
theorem c_lo : 0.3852 ≤ (pick true).E := (crown true).lo
theorem c_hi : (pick true).E ≤ 0.3853 := (crown true).hi

theorem twin_E : twin.E = (pick true).E := rfl
theorem twin_m : twin.m = 1 := pick_m true
theorem twin_odd : twin.odd = false := rfl

theorem c_twin : pick true ≠ twin := fun k => by
  have h := pick_odd true; rw [k, twin_odd] at h; contradiction

/-- Through energy 0.49 the deck has just these four cards. -/
theorem lowest (s : Spoke) :
    s = pick false ∨ s = runner ∨ s = pick true ∨ s = twin ∨ 0.49 < s.E := by
  classical
  have ne (x y : Spoke) (lt : x.E < y.E) : x ≠ y := by rintro rfl; exact lt.false
  have a : (pick false).E < runner.E := by karith [g_hi, runner_spec.lo]
  have b : runner.E < (pick true).E := by karith [runner_spec.hi, c_lo]
  have c := a.trans b
  have d : (pick true).E ≤ 0.49 := by karith [c_hi]
  by_contra! bad
  obtain ⟨i, j, k, l, r⟩ := bad
  let f : Deck := {s, pick false, runner, pick true, twin}
  have p : f.card = 5 := by
    simp [f, i, j, k, l, ne _ _ a, ne _ _ b, ne _ _ c, ne runner twin b, ne _ twin c, c_twin]
  have q : f.card ≤ 2^2 := range_half.count fun t m => by
    simp [f] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    · exact r
    · exact c.le.trans d
    · exact b.le.trans d
    · exact d
    · exact d
  rw [p] at q
  contradiction

theorem gap_g (s : Spoke) (ne : s ≠ pick false) :
    (pick false).E + 0.495 ≤ s.E := by
  rcases (lowest s).resolve_left ne with rfl|rfl|rfl|hi
  · karith [runner_spec.lo, g_hi]
  · karith [c_lo, g_hi]
  · rw [twin_E]; karith [c_lo, g_hi]
  · karith [hi, g_hi]

theorem gap_c (s : Spoke) (ne : s ≠ pick true) (o : s.odd = true) :
    (pick true).E + 0.1 ≤ s.E := by
  rcases lowest s with rfl|rfl|rfl|rfl|hi
  · rw [pick_odd] at o; contradiction
  · rw [runner_spec.odd] at o; contradiction
  · exact (ne rfl).elim
  · rw [twin_odd] at o; contradiction
  · karith [hi, c_hi]

theorem gap_cart (s : Spoke) (a : s ≠ pick true) (b : s ≠ twin) :
    0.003 ≤ |s.E - (pick true).E| := by
  rcases lowest s with rfl|rfl|rfl|rfl|hi
  · refine le_trans ?_ (neg_le_abs _); karith [c_lo, g_hi]
  · refine le_trans ?_ (neg_le_abs _); karith [c_lo, runner_spec.hi]
  · exact (a rfl).elim
  · exact (b rfl).elim
  · refine le_trans ?_ (le_abs_self _); karith [c_hi, hi]

end

/-! ## Radial real recurrence -/

section
omit [Zoom]

theorem link_zero (n) : link 0 n = 1/4 := by
  rw [link, Nat.cast_zero, zero_add, div_self]
  positivity

namespace Song

variable {r : ℝ} {v : ℕ → ℝ}

theorem first (h : Song 0 r v) : v 1 = 4 * r * v 0 := by
  have t := h.zero
  rw [rdiag_zero, link_zero] at t
  karith [t]

theorem shape (h : Song 0 r v) (n) :
    v n + 4*(rdiag (n+1)-r)*v (n+1) + v (n+1+1) = 0 := by
  have t := h.step n
  rw [zero_add, link_zero, link_zero] at t
  karith [t]

variable (h : Song 0 r v) (l : -0.1162 ≤ r) (b : r ≤ -0.1161)

theorem rise : Monotone rdiag :=
  monotone_nat_of_le_succ fun n => by rw [rdiag_succ]; exact le_add_of_nonneg_right (by positivity)

/- The recurrence has one growing and one decreasing branch.
At sufficiently negative energies we get an unambiguous local
criterion to distinguish these, already at radial index 1. -/

include b
theorem large {n : ℕ} (k : 1 ≤ n) : 3.46 ≤ 4*(rdiag (n+1)-r) := by
  have w : rdiag 2 ≤ rdiag (n+1) := rise (Nat.succ_le_succ k)
  rw [show rdiag 2 = 0.75 by rw [rdiag_succ, rdiag_succ, rdiag_zero]; norm_num] at w
  karith [b, w]

include h

theorem grow {n : ℕ} (k : 1 ≤ n)
    (a : 0.47*|v n| < |v (n+1)|) : |v (n+1)| < |v (n+1+1)| := by
  have e : 4*(rdiag (n+1)-r)*v (n+1) = -(v n + v (n+1+1)) := by karith [h.shape n]
  have w := large b k
  have t := mul_le_mul_of_nonneg_right w (abs_nonneg (v (n+1)))
  rw [← abs_of_nonneg (show 0 ≤ 4*(rdiag (n+1)-r) by karith [w]),
    ← abs_mul, e, abs_neg] at t
  karith [a, t.trans (abs_add_le ..), abs_nonneg (v n)]

include l

theorem decline (n) : |v (n+1)| ≤ 0.47*|v n| := by
  rcases Nat.eq_zero_or_pos n with rfl|k
  · rw [h.first, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by karith [l], by karith [b]⟩) (abs_nonneg _)
  by_contra! bad
  have step (j : ℕ) (hj : n ≤ j) :
      0.47 * |v j| < |v (j+1)| ∧ |v (n+1)| ≤ |v (j+1)| := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨bad, le_refl _⟩
    | succ j hj ih =>
      have g := grow h b (k.trans_le hj) ih.1
      exact ⟨by karith [g, abs_nonneg (v (j+1))], ih.2.trans g.le⟩
  have p : 0 < |v (n+1)| := by karith [bad, abs_nonneg (v n)]
  obtain ⟨j, hj, w⟩ := ((Filter.eventually_ge_atTop n).and
    (h.decay.shift.summable.abs.tendsto_atTop_zero.eventually (gt_mem_nhds p))).exists
  exact (step j hj).2.not_gt w

theorem opposite (n) (ne : v n ≠ 0) : v n * v (n+1) < 0 := by
  cases n with
  | zero =>
    rw [h.first, mul_left_comm, ← sq]
    exact mul_neg_of_neg_of_pos (by karith [b]) (sq_pos_of_ne_zero ne)
  | succ n =>
    let j := n+1
    have d := h.decline l b (j+1)
    have w := large b (n := j) (Nat.succ_pos n)
    change v j ≠ 0 at ne
    change v j * v (j+1) < 0
    have z : v (j+1) ≠ 0 := by
      intro e
      have t := h.shape j
      rw [e] at d t
      rw [abs_zero, mul_zero, abs_nonpos_iff] at d
      exact ne (by karith [t, d])
    have t := mul_le_mul_of_nonneg_right d (abs_nonneg (v (j+1)))
    rw [← abs_mul, mul_assoc, ← sq, sq_abs] at t
    karith [congrArg (· * v (j+1)) (h.shape j),
      mul_le_mul_of_nonneg_right w (sq_nonneg (v (j+1))),
      (abs_le.mp t).1, sq_pos_of_ne_zero z]

theorem alternate (p : 0 < v 0) (n) : 0 < (-1)^n * v n := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have a := h.opposite l b n (right_ne_zero_of_mul ih.ne')
    apply pos_of_mul_pos_right _ ih.le
    rw [mul_mul_mul_comm, pow_succ, ← mul_assoc _ _ (-1), ← mul_pow]
    simpa using a

theorem tail_bound : ∑' n, |v (n+1)| ≤ 0.9 * |v 0| := by
  have s := h.decay.summable.abs
  have t := h.decay.shift.summable.abs.tsum_le_tsum (h.decline l b) (s.mul_left _)
  rw [tsum_mul_left, s.tsum_eq_zero_add] at t
  karith [t, abs_nonneg (v 0)]

end Song
end

variable [Stage]

theorem song_root : Song 0 (pick false).e (pick false).v := by
  have h := (pick false).song
  rw [pick_m] at h; exact h

theorem root_lower : -0.1162 ≤ (pick false).e :=
  K.real_strictMono.le_iff_le.mp (by rw [map_neg, map_ofScientific]; exact g_lo)

theorem root_upper : (pick false).e ≤ -0.1161 :=
  K.real_strictMono.le_iff_le.mp (by rw [map_neg, map_ofScientific]; exact g_hi)

theorem eigen_squeeze : Squeeze.Eigen (pick false).v := by
  refine ⟨(pick false).norm, song_root.alternate root_lower root_upper (pick false).pos,
    (pick false).e, ?_⟩
  rintro (_|n)
  · simp only [Finset.range_zero, Finset.sum_empty, ↓reduceIte]
    karith [song_root.first]
  · have h := song_root.shape n
    simp only [rdiag, one_div] at h
    rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    karith [h]

/-- No ambiguity in the sequence chosen for defining `squeeze`:
the first edge and alternation force negative energy; the
test sequence specifying `Squeeze.Eigen` is itself a `Poem`,
so we may use the deck result in `K`. -/
theorem squeeze_unique {v} (h : Squeeze.Eigen v) : v = (pick false).v := by
  obtain ⟨un, w, r, k⟩ := h
  have p : 0 < v 0 := by simpa using w 0
  have s : Summable (fun n => v n ^ 2) := by
    by_contra ne
    exact zero_ne_one ((tsum_eq_zero_of_not_summable ne).symm.trans un)
  have z := k 0
  simp at z
  have neg : r < 0 := by
    apply neg_of_mul_neg_left _ p.le
    have i := w 1
    norm_num at i
    karith [z, i]
  have song : Song 0 r v := by
    refine ⟨⟨1, fun n => ?_⟩, ?_, fun n => ?_⟩
    · apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs, one_pow, ← un]
      exact s.le_tsum _ (fun _ _ => sq_nonneg _)
    · rw [link_zero, rdiag_zero]; karith [z]
    · simp only [link_zero, zero_add, rdiag, one_div]
      have i := k (n+1)
      rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel] at i
      karith [i]
  let a : Poem := ⟨0, r, v, song, un, p⟩
  have e : a.plus = pick false := by
    by_contra ne
    have l : a.plus.E < 0 := by simpa using! K.real_strictMono neg
    karith [gap_g _ ne, l, g_lo]
  exact congrArg (fun s : Spoke => s.v) e

def edge : ℝ := ∑' n, (pick false).v n * (pick false).v (n+1)

theorem adjacent (n) : (pick false).v n * (pick false).v (n+1) < 0 :=
  song_root.opposite root_lower root_upper n
    (right_ne_zero_of_mul (eigen_squeeze.2.1 n).ne')

theorem decay_edge : Decay (fun n => (pick false).v n * (pick false).v (n+1)) :=
  song_root.decay.mul song_root.decay.shift

theorem edge_neg : edge < 0 :=
  (decay_edge.summable.tsum_lt_tsum (fun n => (adjacent n).le) (adjacent 0)
    (summable_zero)).trans_eq tsum_zero

theorem edge_lower : -0.47 ≤ edge := by
  have h (n) : -0.47 * (pick false).v n ^ 2 ≤ (pick false).v n * (pick false).v (n+1) := by
    have t := mul_le_mul_of_nonneg_left (song_root.decline root_lower root_upper n)
      (abs_nonneg ((pick false).v n))
    rw [← abs_mul, mul_left_comm, ← sq, sq_abs] at t
    karith [(abs_le.mp t).1]
  have r := (song_root.decay.sq.summable.mul_left _).tsum_le_tsum h decay_edge.summable
  rwa [tsum_mul_left, (pick false).norm, mul_one] at r

theorem squeeze_sq : squeeze ^ 2 = -edge / (2-edge) := by
  have i : Squeeze.candidate = Real.sqrt (-edge / (2-edge)) := by
    rw [Squeeze.candidate,
      squeeze_unique (Classical.epsilon_spec ⟨_, eigen_squeeze⟩)]
    rfl
  have a : 0 < 2-edge := by karith [edge_neg]
  have b : 0 < -edge / (2-edge) := div_pos (neg_pos.mpr edge_neg) a
  have c : -edge / (2-edge) < 1 := (div_lt_one a).mpr (by karith)
  have j : Squeeze.candidate ∈ Set.Ioo (0:ℝ) 1 := by
    rw [i]
    exact ⟨Real.sqrt_pos.mpr b, (Real.sqrt_lt_sqrt b.le c).trans_eq Real.sqrt_one⟩
  rw [squeeze, ite_eq_left j, i, Real.sq_sqrt b.le]

/-! ## Origin value -/

theorem ground_state_wave : (pick false).state = (pick false).wave := by
  rw [Spoke.state, pick_m, Bool.toNat_false, ite_eq_left rfl]

theorem g_note {n} (h : Occ n) :
    cf (pick false).state n n = axis (pick false).v n := by
  have w := (pick false).toPoem.notes h
  rw [pick_m, Bool.toNat_false, Nat.cast_zero, zero_add] at w
  rwa [ground_state_wave]

theorem fit_spire (h : Band 0 u) : Fits spire u :=
  fun p q ne =>
    let ⟨a, b⟩ := valid_cf ne
    have t := (gal_cf h.softZ).mp ((roof_gal h).mono roof_spire) _ _ ne
    ⟨by karith [t, b.nn], by karith [t, a.nn]⟩

omit [Zoom] [Stage] in
theorem Decay.abs {v} (h : Decay v) : Decay (fun n => |v n|) := by
  simpa only [Decay, abs_abs]

theorem origin_lower (θ) :
    amp * (0.1 * K.real ((pick false).v 0)) ≤ (qRot θ (pick false).state 0).re := by
  have s := (pick false).soft
  have b : Band 0 (qRot θ (pick false).state) := band_qRot (pick false).regular.band le_rfl θ
  let f (n) := cf (qRot θ (pick false).state) n n
  have d := song_root.decay
  have h (n) (l : Occ n) :
      f n = KC.phase (-θ*(n+n)) * ↑(axis (pick false).v n) := by
    rw [← g_note l, ← cf_rot s]
  have z : f 0 = (K.real ((pick false).v 0)) := by
    rw [h _ .zero, add_zero, mul_zero, KC.phase_zero, one_mul, axis_zero d.grows]
  have a : (∫ᶻ n, (f n).abs ∂row spire) = K.real (∑' i, |(pick false).v i|) := by
    rw [← axis_sum d.abs]
    refine integralZ_congr fun n hn => ?_
    have t := (mem_row.mp hn).1
    obtain ⟨N, r⟩ := t.read
    rw [h _ t, KC.abs_mul, KC.abs_phase, one_mul, KC.abs_ofK]
    exact (axis_read d.grows r).abs.uniq (axis_read d.abs.grows r)
  have l : LiftsOn f (row spire).set := lifts_diag b.softZ _
  have j := le_gridBoxZ (l.re.add l.norm)
    (fun n _ => by karith [(abs_le.mp (KC.abs_re_le_abs (f n))).1])
    (mem_row.mpr ⟨.zero, occ_spire.nn⟩)
  have p := (pick false).pos
  have p' : 0 < K.real ((pick false).v 0) := by simpa using K.real_strictMono p
  rw [integralZ_add, a, d.summable.abs.tsum_eq_zero_add, abs_of_pos p, map_add, z, KC.ofK_re,
    KC.abs_ofK, abs_of_pos p'] at j
  rw [eval_zero b.softZ (fit_spire b), ← KC.smul_def, KC.smul_re, re_integralZ]
  have t := K.real_strictMono.monotone (song_root.tail_bound root_lower root_upper)
  rw [abs_of_pos p, map_mul, map_ofScientific] at t
  apply mul_le_mul_of_nonneg_left _ amp_pos.le
  change _ ≤ ∫ᶻ n, (f n).re ∂row spire
  karith [j, t]

/-! ## Mirror symmetries -/

def Reverse (o : Bool) (u : Orbital) := oPull (turn K.pi) u = sign o • u

section
omit [Stage]

theorem turn_pi (y) : turn K.pi y = -y := by
  apply z_inj
  rw [z_turn, KC.phase_pi, neg_one_mul, z, z, neg_add]
  simp

theorem Reverse.apply (h : Reverse o u) (y) :
    u (-y) = sign o • u y := by rw [← turn_pi]; exact congrFun h y

theorem parity_apply (h : Parity o u) (y) : u (mirror y) = sign o • u y := congrFun h y

theorem vertical_iff : Vertical u ↔ Parity true u :=
  ⟨fun h => funext fun y => (h y).trans (neg_one_smul K _).symm,
    fun h y => (parity_apply h y).trans (neg_one_smul K _)⟩

theorem Mirror.parity (h : Mirror o u) : Parity o u :=
  funext fun y => (h.vert y).trans (show _ = sign o • u y by cases o <;> simp)

theorem Mirror.reverse (h : Mirror o u) : Reverse o u := by
  funext y
  have e : -y = reflect (mirror y) := by rw [reflect_eq, mirror_mirror]
  change u (turn K.pi y) = _
  rw [turn_pi, e]
  exact (h.horiz _).trans (parity_apply h.parity _)

theorem phase_spin {t : K} (h : |t| = o.toNat) : KC.phase (K.pi*t) = sign o := by
  cases o
  · rw [Bool.toNat_false, Nat.cast_zero, abs_eq_zero] at h
    rw [h, mul_zero, KC.phase_zero, sign_false, KC.ofK_one]
  · rw [Bool.toNat_true, Nat.cast_one, abs_eq (by positivity)] at h
    rcases h with rfl|rfl <;> simp [KC.phase_neg]
end

theorem reverse_iff (s : SoftZ u) : Reverse o u ↔
    ∀ p q, cf u p q ≠ 0 → KC.phase (K.pi*(p-q)) = sign o := by
  refine ⟨fun h p q ne => mul_right_cancel₀ ne ?_, fun h =>
    cf_ext (soft_pull (orth_turn _) s) (soft_real _ s) (fun p q _ _ => ?_)⟩
  · rw [←cf_turn s, h, cf_real, KC.smul_def]
  · rw [cf_turn s, cf_real, KC.smul_def]
    rcases eq_or_ne (cf u p q) 0 with z|z
    · simp [z]
    · rw [h p q z]

theorem Sector.reverse (h : Sector o.toNat u) (s : SoftZ u) : Reverse o u :=
  (reverse_iff s).mpr fun p q ne => phase_spin (h p q ne)

theorem Reverse.avoid (h : Reverse (!o) u) (s : SoftZ u) : Avoid o.toNat u :=
  fun p q ne eq =>
    let k := sign_inj (KC.ofK_injective ((phase_spin eq).symm.trans ((reverse_iff s).mp h p q ne)))
    by cases o <;> contradiction

theorem mirror_of_light (s : SoftZ u) (l : Light u) (p : Parity o u) (r : Reverse o u) :
    Mirror o u := by
  have f (y) : u (reflect y) = u y := by
    rw [reflect_eq, r.apply, parity_apply p]
    cases o <;> simp
  refine ⟨f, fun y => (parity_apply p y).trans (by cases o <;> simp), fun y => ?_⟩
  exact neg_eq_self.mp (by rw [←KC.conj_im, ← l.reflect s y, f y])

theorem pick_parity (o) : Parity o (pick o).state := by
  simpa only [pick_odd] using (pick o).parity
theorem pick_sector (o) : Sector o.toNat (pick o).state := by
  simpa only [pick_m] using (pick o).sector

theorem pick_mirror (o) : Mirror o (pick o).state :=
  mirror_of_light (pick o).soft (pick o).light (pick_parity o)
    ((pick_sector o).reverse (pick o).soft)

/-! ## Identifying selections -/

def Street (o : Bool) (u : Orbital) := o = true → Vertical u
def depth (o : Bool) : K := if o then 0.1 else 0.495

theorem street_pick (o) : Street o (pick o).state := by
  rintro rfl
  exact vertical_iff.mpr (pick_parity _)

theorem street_gap (s : SoftZ u) (h : Street o u) (a : Spoke) (l : cue u a ≠ 0)
    (ne : a ≠ pick o) :
    (pick o).E + depth o ≤ a.E := by
  cases o
  · exact gap_g a ne
  · exact gap_c a ne (a.parity.eq (vertical_iff.mp (h rfl)) a.soft s l)

omit [Stage] in
theorem depth_ok (o) : 0 < depth o ∧ Limited (depth o) := by
  cases o <;> exact ⟨by norm_num [depth], finite_dec ..⟩

theorem street_coercive (s : SoftZ u) (h : Street o u) (p : cue u (pick o) = 0) :
    ((pick o).E + depth o) * knorm2 u ^ 2 ≤ bill u :=
  deck_gap ((pick o).limited.add (depth_ok o).2) s fun a l =>
    street_gap s h a l fun e => l (e.symm ▸ p)

theorem energy_formula (s : SoftZ u) :
    energy u = bill u + offset * knorm2 u^2 := by
  rw [bill, J, kip2_sub_right, kip2_real_right, KC.sub_re, KC.smul_re, kip_re s,
    sub_add_cancel, energy]

theorem street_floor (s : SoftZ u) (h : Street o u) :
    ((pick o).E + offset)*knorm2 u^2 ≤ energy u := by
  rw [energy_formula s, add_mul]
  refine add_le_add (deck_gap (pick o).limited s fun a l => ?_) le_rfl
  rcases eq_or_ne a (pick o) with rfl|n
  · exact le_rfl
  · exact (le_add_of_nonneg_right (depth_ok o).1.le).trans (street_gap s h a l n)

omit [Stage] in
theorem H_of_J (e : K) (h : J u = e • u) : H u = (e+offset) • u := by
  rw [add_smul]
  exact sub_eq_iff_eq_add.mp h

omit [Stage] in
theorem energy_eigen (p : kip2 u u = 1) (h : H u = e • u) : energy u = e := by
  rw [energy, h, kip2_real_right, p, KC.smul_re, KC.one_re, mul_one]

theorem energy_pick (o) : energy (pick o).state = (pick o).E + offset :=
  energy_eigen (pick o).unit (H_of_J _ (pick o).eigen)

structure Master (o : Bool) (u : Orbital) : Prop where
  soft : SoftZ u
  street : Street o u
  unit : kip2 u u = 1
  best (v : Orbital) : SoftZ v → Street o v →
    energy u * knorm2 v^2 ≤ energy v

theorem master_pick (o) : Master o (pick o).state :=
  ⟨(pick o).soft, street_pick o, (pick o).unit,
    fun _ s h => (energy_pick o) ▸ street_floor s h⟩

omit [Stage] in
theorem Parity.complex (h : Parity o u) (z : KC) : Parity o (z • u) :=
  show z • M u = _ by rw [h, smul_comm]

theorem Master.norm (h : Master o u) : knorm2 u = 1 :=
  (kip_unit h.soft).mp h.unit

theorem Master.phase (h : Master o u) :
    ∃ c : KC, c.abs = 1 ∧ u = c • (pick o).state := by
  let a := pick o
  have k := h.best _ a.soft (street_pick o)
  rw [a.one, one_pow, mul_one, energy_pick, energy_formula h.soft, h.norm, one_pow, mul_one] at k
  have neg : (kip2 u (residual a.E u)).re ≤ 0 := by
    rw [kip_residual _ h.soft, h.norm, one_pow, mul_one]
    exact sub_nonpos.mpr (le_of_add_le_add_right k)
  let c := cue u a
  let v := u - c • a.state
  have s : SoftZ v := soft_sub h.soft (soft_smul _ a.soft)
  have st : Street o v := by
    rintro rfl
    exact vertical_iff.mpr ((vertical_iff.mp (h.street rfl)).sub ((pick_parity _).complex _))
  have g := street_coercive s st (show cue v a = 0 from by
    change kip2 a.state (_ - _) = 0
    rw [kip2_sub_right, kip2_smul_right, a.unit, mul_one, sub_eq_zero]; rfl)
  have z : residual a.E a.state = 0 := sub_eq_zero.mpr a.eigen
  have ii : (kip2 v (residual a.E v)).re ≤ 0 := by
    unfold v
    rw [(jac_residual _).map_sub h.soft (soft_smul _ a.soft),
      (jac_residual _).map_smul a.soft, z, smul_zero, sub_zero, kip2_sub_left,
      kip2_smul_left, ← adj_residual _ a.soft h.soft, z, kip2_zero_left, mul_zero, sub_zero]
    exact neg
  rw [kip_residual _ s] at ii
  have van : v = 0 := by
    by_contra n
    have pos := mul_pos (depth_ok o).1 (sq_pos_of_pos (s.integrableZ.knorm2_pos.mpr n))
    change (a.E + _) * _ ≤ _ at g
    karith [pos, g, ii]
  have eq : u = c • a.state := sub_eq_zero.mp van
  have r := h.norm
  rw [eq, knorm2_smul, a.one, mul_one] at r
  exact ⟨c, r, eq⟩

theorem pick_pos : 0 < ((pick false).state 0).re := by
  have h := origin_lower 0
  rw [qRot_zero (pick false).soft] at h
  have p : 0 < K.real ((pick false).v 0) := by simpa using K.real_strictMono (pick false).pos
  exact (mul_pos amp_pos (mul_pos (by norm_num) p)).trans_le h

theorem ground_located :
    Master false ground ∧ (ground 0).im = 0 ∧ 0 < (ground 0).re := by
  let R (u : Orbital) := SoftZ u ∧ kip2 u u = 1 ∧ (u 0).im = 0 ∧ 0 < (u 0).re ∧
    ∀ v, SoftZ v → energy u * knorm2 v ^ 2 ≤ energy v
  have r : R ground :=
    Classical.epsilon_spec (p := R) ⟨_, (pick false).soft, (pick false).unit,
      (pick_mirror false).real 0,
      pick_pos,
      fun v s => (master_pick false).best v s (by intro; contradiction)⟩
  obtain ⟨s, un, i, g, b⟩ := r
  exact ⟨⟨s, by intro; contradiction, un, fun v t _ => b v t⟩, i, g⟩

theorem ground_eq : ground = (pick false).state := by
  obtain ⟨h, i, g⟩ := ground_located
  obtain ⟨c, a, e⟩ := h.phase
  have abs (w : KC) (b : w.im = 0) (p : 0 < w.re) : ↑w.abs = w := by
    have t : (w.re : KC) = w := KC.ext (KC.ofK_re _) ((KC.ofK_im _).trans b.symm)
    exact (show w.abs = w.re from by
      calc
        _ = (w.re : KC).abs := congrArg KC.abs t.symm
        _ = _ := by rw [KC.abs_ofK, abs_of_pos p]) ▸ t
  have k : ground 0 = c * (pick false).state 0 := congrFun e 0
  have r : ground 0 = (pick false).state 0 := by
    rw [← abs _ i g, k, KC.abs_mul, a, one_mul]
    exact abs _ ((pick_mirror false).real _) pick_pos
  have ne : ground 0 ≠ 0 := fun z => g.ne' (by rw [z, KC.zero_re])
  have : c = 1 := mul_right_cancel₀ ne (by rw [one_mul, r, ← k, r])
  rw [e, this, one_smul]

theorem cart_located : Master true cart ∧ Mirror true cart := by
  let R (u : Orbital) := SoftZ u ∧ kip2 u u = 1 ∧ Mirror true u ∧
    ∀ v, SoftZ v → Vertical v → energy u * knorm2 v ^ 2 ≤ energy v
  have r : R cart :=
    Classical.epsilon_spec (p := R) ⟨_, (pick true).soft, (pick true).unit,
      pick_mirror true, fun v s w => (master_pick true).best v s (fun _ => w)⟩
  obtain ⟨s, un, m, b⟩ := r
  exact ⟨⟨s, fun _ => vertical_iff.mpr m.parity, un, fun v t w => b v t (w rfl)⟩, m⟩

theorem seed_master (o) : Master o (seed o) := by
  cases o
  · exact ground_located.1
  · exact cart_located.1

theorem seed_mirror (o) : Mirror o (seed o) := by
  cases o
  · change Mirror false ground
    rw [ground_eq]; exact pick_mirror false
  · exact cart_located.2

/-- A resolved point mode up to phase. -/
def Tuned (a : Spoke) (u : Orbital) := ∃ c : KC, c.abs = 1 ∧ u = c • a.state

namespace Tuned
variable {a : Spoke} (h : Tuned a u)
include h

theorem regular : Regular u :=
  let ⟨_, l, e⟩ := h
  e.symm ▸ a.regular.smul (by rw [l])

theorem soft : SoftZ u := h.regular.soft

theorem norm : knorm2 u = 1 := by
  obtain ⟨c, l, e⟩ := h
  rw [e, knorm2_smul, a.one, l, mul_one]

theorem unit : kip2 u u = 1 := (kip_unit h.soft).mpr h.norm

theorem eigen : J u = a.E • u := by
  obtain ⟨c, l, e⟩ := h
  rw [e, jac_J.map_smul a.soft, a.eigen, smul_comm]
  rfl

theorem energy_eq : energy u = a.E + offset :=
  energy_eigen h.unit (H_of_J _ h.eigen)

theorem eigenH : H u = energy u • u :=
  h.energy_eq.symm ▸ H_of_J _ h.eigen

omit [Stage] in
theorem cue_zero : kip2 u v = 0 ↔ cue v a = 0 := by
  obtain ⟨c, l, e⟩ := h
  have ne : conj c ≠ 0 := fun z => zero_ne_one (α := K) (by
    rw [← l, ← KC.abs_conj, z, KC.abs_zero])
  rw [e, kip2_smul_left, mul_eq_zero, or_iff_right ne, cue]

theorem orth {b : Spoke} (k : Tuned b v) (ne : a ≠ b) : kip2 u v = 0 := by
  obtain ⟨_, _, e⟩ := k
  rw [h.cue_zero, cue, e, kip2_smul_right, a.orth b ne, mul_zero]

theorem sector : Sector a.m u := by
  obtain ⟨_, _, rfl⟩ := h
  exact fun _ _ ne => a.sector _ _ (fun z => ne (by rw [cf_smul, z, mul_zero]))

theorem parity : Parity a.odd u :=
  let ⟨_, _, e⟩ := h
  e.symm ▸ a.parity.complex _

end Tuned

theorem seed_tuned (o) : Tuned (pick o) (seed o) := (seed_master o).phase

theorem ground_tuned : Tuned (pick false) ground := seed_tuned false
theorem cart_tuned : Tuned (pick true) cart := seed_tuned true

theorem ground_spin : Spin 0 ground := by
  rw [ground_eq, ground_state_wave]
  simpa only [pick_m, Bool.toNat_false, Nat.cast_zero] using (pick false).toPoem.spin

theorem ground_radial {x y} : pairZ x x = pairZ y y → ground x = ground y :=
  (spin_zero_iff ground_tuned.soft).mp ground_spin _ _

theorem ground_note {n} (h : Occ n) :
    cf ground n n = axis (pick false).v n := by rw [ground_eq]; exact g_note h

theorem ground_gap (s : SoftZ u) (p : kip2 ground u = 0) :
    (energy ground + 0.495)*knorm2 u^2 ≤ energy u := by
  have k := street_coercive s (o := false) (by intro; contradiction)
    (ground_tuned.cue_zero.mp p)
  rw [depth, ite_eq_right (by decide)] at k
  rw [ground_tuned.energy_eq, energy_formula s]
  karith [k]

theorem cart_gap (s : SoftZ u) (v : Vertical u) (p : kip2 cart u = 0) :
    (energy cart + 0.1)*knorm2 u^2 ≤ energy u := by
  have k := street_coercive s (o := true) (fun _ => v) (cart_tuned.cue_zero.mp p)
  rw [depth, ite_eq_left rfl] at k
  rw [cart_tuned.energy_eq, energy_formula s]
  karith [k]

/-! ## Cartesian span -/

def swap (y : Y) : Y := arr2 (y 1) (y 0)

omit [Stage] in
theorem swap_turn (y) : swap y = turn (-(K.pi/2)) (mirror y) := by
  apply z_inj
  rw [z_turn, z_mirror, ← KC.conj_phase, KC.phase_pi_div_two, KC.conj_I,
    conj_z, neg_mul_neg, mul_sub, ←mul_assoc, ←sq, KC.I_sq, neg_one_mul,
    sub_neg_eq_add, add_comm]
  rfl

theorem c_state : (pick true).state = duo true (pick true).wave := by
  rw [Spoke.state, pick_m, pick_odd, Bool.toNat_true, ite_eq_right (by decide)]

theorem twin_state : twin.state = duo false (pick true).wave := by
  rw [Spoke.state, twin_m, ite_eq_right (by decide)]
  rfl

theorem c_spin : Spin 1 (pick true).wave := by
  simpa only [pick_m, Bool.toNat_true, Nat.cast_one] using (pick true).toPoem.spin

theorem swap_state (y) :
    (pick true).state (swap y) = -KC.I * twin.state y := by
  have s := (pick true).toPoem.soft
  have a := c_spin.turn s
  have b := (c_spin.M s).turn (soft_M s)
  rw [swap_turn, c_state, twin_state]
  simp only [duo, sign_true, sign_false, Pi.add_apply, Pi.smul_apply, a, b]
  simp only [mul_one, mul_neg_one, neg_neg, neg_one_smul, one_smul, M, oPull,
    Function.comp_apply, mirror_mirror]
  rw [← KC.conj_phase, KC.phase_pi_div_two, KC.conj_I, mul_smul_comm, mul_add,
    neg_mul, neg_mul, add_comm]

theorem horiz_tuned : Tuned twin horiz := by
  obtain ⟨c, l, e⟩ := cart_tuned
  refine ⟨c * (-KC.I), by rw [KC.abs_mul, l, KC.abs_neg, KC.abs_I, mul_one], ?_⟩
  funext y
  change cart (swap y) = _
  rw [e, Pi.smul_apply, swap_state, mul_smul, Pi.smul_apply]; rfl

omit [Stage] in
theorem residual_center (u) (e : K) :
    H u - e • u = residual (e-offset) u := by
  rw [residual, J, sub_smul]
  abel

theorem cart_off {B} (l : roof ≤ B) (h : Gal B u)
    (p : kip2 cart u = 0) (q : kip2 horiz u = 0) :
    knorm2 u ≲ₖ knorm2 (kProj B (H u - energy cart • u)) := by
  rw [cart_tuned.energy_eq, residual_center, add_sub_cancel_right]
  have gp (s : Spoke) (k : cue u s ≠ 0) : 0.003 ≤ |s.E - (pick true).E| :=
    gap_cart s (by rintro rfl; exact k (cart_tuned.cue_zero.mp p))
      (by rintro rfl; exact k (horiz_tuned.cue_zero.mp q))
  have r := resolvent_gal l h ((pick true).limited.add (finite_dec ..)) gp
  have i : (0.003:K)⁻¹ ≲ₖ 1 := by
    simpa only [map_inv₀, map_ofScientific] using KBound.real (b := Ultra.Budget.base) (0.003⁻¹)
  exact (KBound.of_le (knorm2_nonneg _) ((le_inv_mul_iff₀ (by norm_num)).mpr r)).trans
    (i.mul_left (.refl _))

/-! ## The vacuum offset and tightness

We only need to know the offset is limited. We can test the
positive part on the vacuum and the negative part on its
first excitation (which vanishes at zero).
-/

section
omit [Stage]

theorem lifts_regLog {ε : K} (he : ε ≠ 0) : Lifts (regLog ε) := by
  unfold regLog
  simp only [← knorm_sq]
  refine LiftsOn.div (.log (.add (.const _) (.pow (.knorm .id) _)) ?_) (.const _) (fun _ _ => by positivity)
  intro y _
  positivity

theorem log_sub {x : K} (h : 0 < x) : K.log x ≤ x - 1 :=
  let r := Reads.rep x
  (r.log h.ne').le (r.sub .one) ((r.ev_pos h).mono fun h => Real.log_le_sub_one_of_pos h)

theorem log_both {ε : K} (p : 0 < ε) (h : ε ≤ 1) (y) :
    regLog ε y ≤ knorm y ^ 2 ∧ -1 ≤ regLog ε y * knorm y ^ 2 := by
  rw [regLog, ← knorm_sq]
  have l := sq_nonneg (knorm y)
  have a : 0 < ε^2 + knorm y^2 := by positivity
  refine ⟨by karith [l, log_sub a, pow_le_pow_left₀ p.le h 2], ?_⟩
  have r := mul_le_mul_of_nonneg_right (log_sub (inv_pos.mpr a)) l
  rw [K.log_inv] at r
  have t : (ε^2 + knorm y^2)⁻¹ * knorm y^2 ≤ 1 :=
    (inv_mul_le_iff₀ a).mpr (by karith [sq_nonneg ε])
  karith [r, l, t]

def seat (p : K) (y : Y) := (cross (Lag p 0) (Lag p 0) y).re

theorem seat_pos (p y) : 0 ≤ seat p y := by rw [seat, cross, conj_prod]; positivity
end

theorem seat_one (y) : seat 1 y = knorm y ^ 2 * seat 0 y := by
  have e : z y * Lag 0 0 y = Lag 1 0 y := by rw [z_Lag]; simp
  simp only [seat, cross, conj_prod, ←e, KC.abs_mul, abs_z, mul_pow]

theorem seat_int (p) : IntegrableZ (seat p) volumeZ :=
  (soft_cross (soft_Lag ..) (soft_Lag ..)).re.integrableZ

theorem seat_mass {p} (h : Occ p) : (∫ᶻ y, seat p y) = 1 := by
  simp only [seat, ← re_integralZ]
  unfold cross
  rw [← kip2_kc]
  rw [kip_re (soft_Lag ..), norm_Lag h .zero, one_pow]

theorem approx_cell (p) :
    ∃ ε ∈ Set.Ioc (0:K) 1,
      |(∫ᶻ y, regLog ε y * seat p y) - cell p 0 p 0| ≤ 1 := by
  have s := soft_Lag p 0
  obtain ⟨n, r⟩ := (convs_logPair (soft_cross s s).integrableZ 1).exists
  refine ⟨mon n, ⟨mon_pos _, mon_zero ▸ mon_strictAnti.antitone (Nat.cast_nonneg n)⟩, ?_⟩
  have j := price_mon_all_iff.mp r.re 0 zero_lt_one
  simp only [KC.sub_re, regPair, re_integralZ, KC.smul_re, mon_zero] at j
  exact j.le

theorem seat_cost {ε : K} (h : 0 < ε) (p) :
    IntegrableZ (fun y => regLog ε y * seat p y) volumeZ :=
  (seat_int p).smul_left (lifts_regLog h.ne')

theorem offset_mem : |offset| ≤ 3 := by
  rw [abs_le]
  constructor
  · obtain ⟨ε, ⟨l, h⟩, a⟩ := approx_cell 1
    have t := integralZ_mono (seat_int 0).neg (seat_cost l 1) fun y _ => by
      rw [seat_one, ← mul_assoc, ← neg_one_mul]
      exact mul_le_mul_of_nonneg_right (log_both l h y).2 (seat_pos ..)
    rw [integralZ_neg, seat_mass .zero] at t
    have d := diag_succ Occ.zero
    rw [diag_zero, zero_add, diag] at d
    karith [t, (abs_le.mp a).2, d]
  · obtain ⟨ε, ⟨l, h⟩, a⟩ := approx_cell 0
    have t := integralZ_mono (seat_cost l 0) (seat_int 1) fun y _ => by
      rw [seat_one]
      exact mul_le_mul_of_nonneg_right (log_both l h y).1 (seat_pos ..)
    rw [seat_mass .one] at t
    rw [offset]
    karith [t, (abs_le.mp a).1]

theorem offset_bound : offset ≲ₖ 1 :=
  limited_iff.mp ((Shadows.real 3).limited.of_abs_le (by
    rw [map_ofNat]; exact offset_mem.trans (le_abs_self _)))

theorem Tuned.bound {a : Spoke} (h : Tuned a u) : energy u ≲ₖ 1 :=
  h.energy_eq ▸ (limited_iff.mp a.limited).add offset_bound

theorem ellipse_H {M} (h : Gal M u) (l : e ≲ₖ 1) (j) :
    sob j u ≲ₖ knorm2 u + sob j (kProj M (H u - e • u)) := by
  rw [residual_center, add_comm]
  exact elliptic h j (l.sub offset_bound)

theorem tight (C : ℝ) : ∃ B : ℝ, ∃ n : ℕ, ∀ u, SoftZ u →
    K.real C * knorm2 u ^ 2 ≤ energy u + K.real B * knorm2 (kProj n u) ^ 2 := by
  obtain ⟨n, l⟩ := diag_large (KBound.real (C+4))
  let d := K.real (C+4)
  refine ⟨C+4, n+n, fun u s => ?_⟩
  let t : K := ((n+n : ℕ) : K)
  have m := Gal.kProj t s
  have a := form_le s (soft_real d (soft_sub s m.soft)) s (soft_Dg s) fun p q hp hq => by
    rw [cf_real, cf_sub, cf_proj s, cf_Dg s, conj_prod_smul, conj_prod_smul, conj_prod]
    split
    · rw [sub_self, mul_zero, KC.zero_re, mul_zero]
      exact mul_nonneg (diag_nonneg (hp.max hq)) (sq_nonneg _)
    next h =>
      rw [sub_zero, conj_prod]
      have g : n ≤ max p q := by
        push_cast [t] at h
        karith [lt_of_not_ge h, le_max_left p q, le_max_right p q]
      exact mul_le_mul_of_nonneg_right (l.trans (diag_mono (.natCast _) (hp.max hq) g)) (sq_nonneg _)
  rw [kip2_real_right, kip2_sub_right, KC.smul_re, KC.sub_re, kip_re s,
    kip_re_symm u, ←kip_gal m s, kip_re m.soft] at a
  have b := (kip_abs s (soft_Down s)).trans
    (mul_le_mul_of_nonneg_left (Down_bound s) (knorm2_nonneg _))
  have g : K.real C ≤ d + offset - 1/2 := by
    unfold d; rw [map_add, map_ofNat]
    karith [(abs_le.mp offset_mem).1]
  rw [energy_formula s, bill_split s]
  change _ ≤ _ + d * knorm2 (kProj t u) ^ 2
  karith [a, (abs_le.mp b).1, mul_le_mul_of_nonneg_right g (sq_nonneg (knorm2 u))]

/-! ## The saving inequality

The estimate in the last field of `Spectral` is for a late stage
of the detuning proof (variation of relative densities).
For even k the three bands all interact with a favorable sign.
In fact on negative bands the output on the ground state is even
*dominated* by the ground state, coefficientwise. Thus one entire
norm-square term in the estimate is free. This shortcut lets us
treat k=2 in the same way as higher k.
-/

namespace Saving
open Ultra

variable {p q d k : K}

theorem smaller : Antitone (fun n => |(pick false).v n|) :=
  antitone_nat_of_succ_le fun n => by
    karith [song_root.decline root_lower root_upper n, abs_nonneg ((pick false).v n)]

theorem polarized (n d i : ℕ) :
    0 ≤ (pick false).v n * ((-1)^i * (pick false).v (n+(d+d+i))) := by
  have r := eigen_squeeze.2.1 (n+(d+d+i))
  rw [pow_add, pow_add, pow_add, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, mul_assoc] at r
  have t := mul_pos (eigen_squeeze.2.1 n) r
  rw [mul_mul_mul_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at t
  exact t.le

omit [Stage] in
theorem factor {x y : K} (h : |y| ≤ |x|) (l : 0 ≤ x*y) :
    ∃ a ∈ Set.Icc (0:K) 1, y = a*x := by
  rcases eq_or_ne x 0 with rfl|n
  · rw [abs_zero, abs_nonpos_iff] at h
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h]⟩
  refine ⟨y/x, ⟨?_, ?_⟩, (div_mul_cancel₀ _ n).symm⟩
  · apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero n)
    rw [sq, mul_assoc, mul_div_cancel₀ _ n]
    exact l
  refine (le_abs_self _).trans ?_
  rw [abs_div]
  exact (div_le_one (abs_pos.mpr n)).mpr h

def note (n : K) := axis (pick false).v n

theorem temper (hp : Occ p) (hd : Occ d) (i : ℕ) :
    ∃ a ∈ Set.Icc (0:K) 1, note (p+(d+d+i)) = ((-1)^i*a)*note p := by
  obtain ⟨n, r⟩ := hp.read
  obtain ⟨m, s⟩ := hd.read
  have x := axis_read song_root.decay.grows r
  have q : Reads (p+(d+d+i)) (↑(n+(m+m+i))) := by
    simpa only [Nat.cast_add] using r.add ((s.add s).add (.natCast i))
  have y := axis_read song_root.decay.grows q
  have z := ((Reads.one.neg.pow i).mul y)
  obtain ⟨a, l, e⟩ := factor (x := note p)
    (by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact y.abs.le x.abs (.of_forall (smaller (Nat.le_add_right ..))))
    (Reads.zero.le (x.mul z) (.of_forall (polarized ..)))
  refine ⟨a, l, ?_⟩
  rw [mul_assoc, ←e, ←mul_assoc, ←mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]; rfl

theorem drop (hp : Occ p) (q) (hd : Occ d) (i : ℕ) (e : k = d+d+i)
    {l : K} (hl : 0 < l) (h : l ≤ k) :
    ∃ b ∈ Set.Icc (0:K) (1/(2*l)),
      cf (band (-k) ground) p q = (-((-1)^i*b)) • cf ground p q := by
  have g : 0 < k := hl.trans_le h
  have hk : Occ k := e.symm ▸ (hd.add hd).add (.natCast i)
  rw [cf_band (dbl hk.int.neg) ground_tuned.soft, sub_neg_eq_add, sub_neg_eq_add]
  rcases eq_or_ne p q with rfl|ne
  case inr =>
    have z : cf ground (p+k) (q+k) = 0 := by
      by_contra c; exact ne (by karith [ground_spin _ _ c])
    exact ⟨0, ⟨le_rfl, by positivity⟩, by simp [z]⟩
  have f : -cell p p (p+k) (p+k) = 1/(2*k) := by
    have r := cell_rad hp (hp.add hk) (by intro t; karith [t, g])
    rw [add_sub_cancel_left, abs_of_pos g, cell_symm] at r
    exact (eq_div_iff (by positivity)).mpr (by karith [r])
  obtain ⟨a, ⟨al, au⟩, t⟩ := temper hp hd i
  refine ⟨(1/(2*k))*a, ⟨by positivity, ?_⟩, ?_⟩
  · exact (mul_le_of_le_one_right (by positivity) au).trans
      (one_div_le_one_div_of_le (by positivity) (by karith [h]))
  rw [ground_note (hp.add hk), ground_note hp, KC.smul_def, ←KC.ofK_mul, ←KC.ofK_mul]
  refine congrArg _ ?_
  rw [← f]
  change _ * note (p+k) = _ * note p
  rw [e, t]
  karith

theorem drop_h (hk : IntK (k/2)) (h : 2 ≤ k) (hp : Occ p) (q) :
    ∃ b ∈ Set.Icc (0:K) 0.98, cf (hband (-k) ground) p q = (-b) • cf ground p q := by
  have hd : Occ (k/2-1) := ⟨hk.sub .one, by karith [h]⟩
  obtain ⟨x, ⟨xl, xu⟩, a⟩ := drop hp q hd 2 (k := k) (by push_cast; karith) (by positivity) h
  obtain ⟨y, ⟨yl, yu⟩, b⟩ := drop hp q hd 3 (k := k+1) (by push_cast; karith) zero_lt_one (by karith [h])
  obtain ⟨z, ⟨zl, zu⟩, c⟩ := drop hp q hd 1 (k := k-1) (by push_cast; karith) zero_lt_one (by karith [h])
  refine ⟨x + 2⁻¹*(y+z), ⟨by positivity, by karith [xu, yu, zu]⟩, ?_⟩
  rw [hband, cf_sub, cf_real, cf_add, show -k-1 = -(k+1) by karith,
    show -k+1 = -(k-1) by karith, a, b, c, ←add_smul, smul_smul, ← sub_smul]
  exact congrArg (· • cf ground p q) (by karith)

omit [Stage] in
theorem dbl_int (hk : IntK (k/2)) : IntK k := by simpa only [show 2*(k/2) = k by karith] using dbl hk

theorem back (hk : IntK (k/2)) (h : 2 ≤ k) :
    knorm2 (hband (-k) ground)^2 ≤ -0.98 * (kip2 ground (hband k ground)).re := by
  have i := dbl_int hk
  have g := ground_tuned.soft
  have s := soft_hband i.neg g
  rw [← kip_re s, kip_re_symm ground, adj_hband i g g,
    ←KC.smul_re, ←kip2_real_right]
  refine form_le s s g (soft_real _ s) fun p q hp _ => ?_
  obtain ⟨b, ⟨l, r⟩, t⟩ := drop_h hk h hp q
  rw [cf_real, t, conj_prod, abs_smul, mul_pow, sq_abs, neg_sq,
    smul_smul, conj_prod_smul, conj_prod, neg_mul_neg]
  exact mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_mul_of_nonneg_right r l) (sq_nonneg _)

theorem pull (hk : IntK k) {b : K} (l : 0 < b) (h : b ≤ k) :
    knorm2 (band k ground) ≤ 1/(2*b) := by
  apply (le_div_iff₀' (by positivity)).mpr
  have t := bound_band hk ground_tuned.soft
  rw [abs_of_pos (l.trans_le h), ground_tuned.norm] at t
  exact (mul_le_mul_of_nonneg_right (by karith [h]) (knorm2_nonneg _)).trans t

theorem two : knorm2 (hband 2 ground) ≤ 7/12 := by
  have i : IntK 2 := by simpa using IntK.natCast 2
  have m := i.sub IntK.one
  have p := i.add IntK.one
  have s := ground_tuned.soft
  refine (triangle_sub (soft_band i s)
    (soft_real _ (soft_add (soft_band m s) (soft_band p s)))).trans ?_
  rw [knorm2_smulK, abs_of_pos (by positivity)]
  karith [triangle (soft_band m s) (soft_band p s),
    pull m (by norm_num) le_rfl, pull i (by norm_num) le_rfl, pull p (by norm_num) le_rfl]

theorem saving (hk : IntK (k/2)) (h : 2 ≤ k) :
    -(5/32) - (1/2) * (1 / (2*k*(k^2 - 1)) - (kip2 ground (hband k ground)).re) +
    (1/4) / 0.49 * (knorm2 (hband k ground)^2 + knorm2 (hband (-k) ground)^2)
      ≤ -(257/14112) := by
  have b := back hk h
  rcases h.eq_or_lt with e|l
  · subst k
    karith [b, pow_le_pow_left₀ (knorm2_nonneg _) two 2]
  have p : 0 < k := by karith [h]
  have g : 4 ≤ k := by karith [IntK.one.add_one_le hk (by karith [l])]
  have t := bound_hband (dbl_int hk) (by rwa [abs_of_pos p]) ground_tuned.soft
  rw [abs_of_pos p, ground_tuned.norm] at t
  have a : knorm2 (hband k ground) ≤ 1/2 := by
    karith [(mul_le_mul_of_nonneg_right g (knorm2_nonneg _)).trans t]
  have d : 0 < k^2 - 1 := by karith [pow_le_pow_left₀ (by positivity) h 2]
  have r : 0 ≤ 1/(2*k*(k^2 - 1)) := by positivity
  karith [b, pow_le_pow_left₀ (knorm2_nonneg _) a 2, r]

end Saving
end

theorem spectral [Stage] : Spectral where
  tame := regular_iff.mp ground_tuned.regular
  soft := ground_tuned.soft
  unit := ground_tuned.unit
  real := (seed_mirror false).real
  radial := ground_radial
  eigen := ground_tuned.eigenH
  bound := ground_tuned.bound
  gap := ground_gap
  saving := Saving.saving

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Hart.Point.spectral

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point
