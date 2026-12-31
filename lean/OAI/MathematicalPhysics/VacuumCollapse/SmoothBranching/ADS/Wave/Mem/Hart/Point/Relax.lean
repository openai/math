module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point.Pulse

/-!
# The saving for unmatched displacement

The dipole is a gradient of the logarithm; take its two spin combinations.
In the rotating frame the multiplier is a phase times a ladder commutator.
Read this commutator on a single log band, from the trigonometric moment of
the drive. This gives the triangular formula of ADS directly for general
testers without expanding a log-gradient kernel. Then apply the Schur bound.

Also includes the splitting and cross-coupling for Cartesian orbitals (`Fork`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped OClear KArith

section
open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

open scoped Stage
variable {u v : Orbital} {m k : K}

variable [Stage]

theorem ladder_M (s : SoftZ u) :
    kCreate U 0 (M u) = M (kCreate U 1 u) ∧ kAnnih U 0 (M u) = M (kAnnih U 1 u) := by
  constructor
  · exact cf_ext (softZ_kCreate _ _ (soft_M s)) (soft_M (softZ_kCreate _ _ s))
      fun p q _ _ => by rw [cf_create0 (soft_M s), cf_M s, cf_M (softZ_kCreate _ _ s), cf_create1 s]
  · exact cf_ext (softZ_kAnnih _ _ (soft_M s)) (soft_M (softZ_kAnnih _ _ s))
      fun p q _ _ => by rw [cf_annih0 (soft_M s), cf_M s, cf_M (softZ_kAnnih _ _ s), cf_annih1 s]

theorem rot_M (s : SoftZ u) (t) : qRot t (M u) = M (qRot t u) :=
  cf_ext (soft_qRot (soft_M s) _) (soft_M (soft_qRot s _))
    fun p q _ _ => by rw [cf_rot (soft_M s), cf_M s, cf_M (soft_qRot s _), cf_rot s, add_comm]

theorem create_rot (s : SoftZ u) (t) :
    kCreate U 0 (qRot (-t) u) = KC.phase (-t) • qRot (-t) (kCreate U 0 u) :=
  cf_ext (softZ_kCreate _ _ (soft_qRot s _))
      (soft_smul _ (soft_qRot (softZ_kCreate _ _ s) _)) fun p q _ _ => by
    rw [cf_create0 (soft_qRot s _), cf_rot s, cf_smul, cf_rot (softZ_kCreate _ _ s),
      cf_create0 s, ← mul_assoc, ← KC.phase_add, neg_neg,
      show t*(p-1+q) = -t+t*(p+q) by karith, mul_smul_comm]

theorem annih_rot (s : SoftZ u) (t) :
    kAnnih U 0 (qRot (-t) u) = KC.phase t • qRot (-t) (kAnnih U 0 u) :=
  cf_ext (softZ_kAnnih _ _ (soft_qRot s _))
      (soft_smul _ (soft_qRot (softZ_kAnnih _ _ s) _)) fun p q _ _ => by
    rw [cf_annih0 (soft_qRot s _), cf_rot s, cf_smul, cf_rot (softZ_kAnnih _ _ s),
      cf_annih0 s, ← mul_assoc, ← KC.phase_add, neg_neg,
      show t*(p+1+q) = t+t*(p+q) by karith, mul_smul_comm]

theorem force_M (s : SoftZ u) (t : SoftZ v) :
    conj (force (M u) (M v)) = -force v u := by
  rw [force_comm (soft_M s) (soft_M t), force_comm t s, (ladder_M s).1, (ladder_M t).2,
    M, M, M, M, logB_pull orth_mirror (softZ_kCreate _ _ s) t,
    logB_pull orth_mirror s (softZ_kAnnih _ _ t), map_sub, logB_symm, logB_symm]
  have l := congrArg conj (logB_Z (u := u) (v := v))
  rw [logB_symm, logB_symm, Zop_eq, Zbar_eq, logB_sub_left, logB_sub] at l
  linear_combination l

def drive (u v : Orbital) (θ : K) :=
  rotB θ v (kCreate U 0 u) - rotB θ (kAnnih U 0 v) u

theorem drive_force (s : SoftZ u) (t : SoftZ v) (θ) :
    KC.phase (-θ) * drive u v θ = conj (force (qRot (-θ) u) (qRot (-θ) v)) := by
  rw [force_comm (soft_qRot s _) (soft_qRot t _), create_rot s, annih_rot t,
    map_sub, logB_symm, logB_symm, logB_smul, logB_smul_left, KC.conj_phase, ← mul_sub]
  rfl

theorem dip_drive (s : SoftZ u) (t : SoftZ v) (θ) (r : Vec) :
    (∑ j, r j * qDip θ j u v) =
      (KC.phase (-θ) * (r 1 - KC.I*r 0)) * drive u v θ -
      (KC.phase (-θ) * (r 1 + KC.I*r 0)) * drive (M u) (M v) θ := by
  rw [mul_right_comm _ _ (drive u v θ), mul_right_comm _ _ (drive (M u) (M v) θ)]
  rw [drive_force s t, drive_force (soft_M s) (soft_M t), rot_M s, rot_M t,
    force_M (soft_qRot s _) (soft_qRot t _)]
  have l := soft_cross (soft_qRot s (-θ)) (soft_qRot t (-θ))
  rw [force, dzTest, map_div₀, map_sub, map_mul, map_ofNat, KC.conj_I, gp_conj l, gp_conj l,
    cross_symm, force, dzTest]
  rw [Fin.sum_univ_two]
  let d := fun i => qDip θ i u v
  change r 0 * d 0 + r 1 * d 1 =
    (d 1 - -KC.I*d 0)/2 * _ - -((d 1 - KC.I*d 0)/2) * _
  linear_combination r 0 * d 0 * KC.I_mul_I

/-! ## Half-angle bands -/

theorem rot_half (s : SoftZ u) (x) (i : IntK k) :
    qRot (-((x+2*K.pi*k)/2)) u =
      oPull (turn (K.pi*k)) (qRot (-(x/2)) u) :=
  cf_ext (soft_qRot s _) (soft_pull (orth_turn _) (soft_qRot s _)) fun p q _ b => by
    rw [cf_rot s, cf_turn (soft_qRot s _), cf_rot s, ← mul_assoc, ← KC.phase_add,
      neg_neg, neg_neg, show (x+2*K.pi*k)/2*(p+q) =
        K.pi*k*(p-q) + x/2*(p+q) + 2*K.pi*(k*q) by karith,
      PeriodicAngle.phase _ (i.mul b.int)]

theorem band_half (i : IntK k) (s : SoftZ u) (t : SoftZ v) :
    (∫ᶻ x, KC.phase (k*x) * rotB (x/2) u v ∂circleZ) = kip2 u (band k v) := by
  rw [twice, (band_spec (dbl i) t).2 _ s, screen]
  · exact integralZ_congr fun x _ => by rw [ray, show k*(2*x) = 2*k*x by karith,
      show 2*x/2 = x by karith]
  · apply (PeriodicAngle.phase_mul i).mul
    intro x j b
    beta_reduce
    rw [rotB, rot_half s x b, rot_half t x b,
      logB_pull (orth_turn _) (soft_qRot s _) (soft_qRot t _)]
    rfl
  · obtain ⟨w,hw,h,l⟩ := ((Filter.eventually_ge_atTop 0).and (s.bands.and t.bands)).exists
    apply LiftsOn.mul (((LiftsOn.const _).mul .id).phase)
    apply lifts_logB (p := w) <;> oclear <;> exact two_ne_zero

def dart (k : K) (u : Orbital) :=
  band k (kCreate U 0 u) - kCreate U 0 (band k u)

theorem soft_dart (i : IntK k) (s : SoftZ u) : SoftZ (dart k u) :=
  soft_sub (soft_band i (softZ_kCreate _ _ s)) (softZ_kCreate _ _ (soft_band i s))

theorem drive_dart (i : IntK k) (s : SoftZ u) (t : SoftZ v) :
    (∫ᶻ x, KC.phase (k*x) * drive u v (x/2) ∂circleZ) = kip2 v (dart k u) := by
  simp only [drive, mul_sub]
  rw [integralZ_sub, band_half i t (softZ_kCreate _ _ s),
    band_half i (softZ_kAnnih _ _ t) s, kip2_kAnnih _ _ t (soft_band i s), dart, kip2_sub_right]

theorem Spin.dart (p : Spin 0 u) (s : SoftZ u) (i : IntK k) : Spin 1 (Point.dart k u) := by
  intro a b
  contrapose!
  intro ne
  rw [Point.dart, cf_sub, cf_band (dbl i) (softZ_kCreate _ _ s), cf_create0 s,
    cf_create0 (soft_band i s), cf_band (dbl i) s, sub_right_comm a k 1,
    p.zero (by intro e; apply ne; karith [e])]
  simp

variable {n : K}

theorem dart_line (i : IntK k) (s : SoftZ u) (n : K) :
    cf (dart k u) (n+1) n = halfStep 0 (n-k) n • cf u (n-k) (n-k) := by
  rw [dart, cf_sub, cf_band (dbl i) (softZ_kCreate _ _ s), cf_create0 s,
    cf_create0 (soft_band i s), cf_band (dbl i) s, show n+1-k = n-k+1 by karith,
    add_sub_cancel_right, add_sub_cancel_right, halfStep, zero_add, zero_add, zero_add,
    slab_symm 1, slab_symm 0, slab, slab, add_comm 1, add_comm 1, zero_add, zero_add,
    sub_smul, mul_smul, mul_smul, mul_smul_comm, KC.smul_def (cell ..), KC.smul_def (cell ..)]

theorem dart_zero (p : Spin 0 u) (s : SoftZ u) (i : IntK k) (h : k < 0) : dart k u = 0 := by
  refine cf_ext (soft_dart i s) SoftZ.zero fun a n _ b => ?_
  rw [cf_zero]
  by_cases e : a-n = 1
  · rw [show a = n+1 by karith [e], dart_line i s,
      halfStep_zero Occ.zero ⟨b.int.sub i, by karith [b.2,h]⟩ b (by karith [h]), zero_smul]
  · exact (p.dart s i).zero e

theorem dart_nonneg (s : SoftZ u) (i : IntK k) (h : 0 ≤ k) (b : Occ n) :
    cf (dart k u) (n+1) n =
      (1/(2*K.sqrt (n+1))) • modeZ (Watt.raise k (raylet u)) n := by
  rw [dart_line i s, Watt.mode_raise, raylet_mode s (b.int.sub i)]
  by_cases c : Occ (n-k)
  · have e := skew_rad c b (sub_le_self _ h)
    rw [skew, zero_add] at e
    congr 1
    rw [eq_div_iff (mul_ne_zero two_ne_zero (K.sqrt_pos.mpr (by karith [b.2])).ne')]
    karith [e]
  · rw [cf_invalid (fun l => c l.1), smul_zero, smul_zero]

theorem M_norm_sq (s : SoftZ u) : knorm2 (M u) ^ 2 = knorm2 u ^ 2 := by
  rw [← kip_re (soft_M s), kip_M s s, kip_re s]

theorem Spin.parse (p : Spin m u) (s : SoftZ u) :
    ∃ B, Occ B ∧ knorm2 u ^ 2 = ∫ᶻ n, (cf u (n+m) n).abs^2 ∂row B := by
  have t := soft_M s
  obtain ⟨a,r,f⟩ := ((Filter.eventually_ge_atTop 0).and (eventually_fits t)).exists
  let B := a.floor + 1
  have l : a ≤ B := a.lt_floor_add_one.le
  refine ⟨B, ⟨(IntK.floor a).add .one, r.trans l⟩, ?_⟩
  rw [← M_norm_sq s, norm_parseval t (f.mono l)]
  refine (gridBoxZ_prod ((lifts_square t B).norm.pow 2)).trans <| integralZ_congr fun n _ => ?_
  rw [← cf_M s]
  have z (k) (ne : k ≠ n+m) : (cf (Point.M u) n k).abs^2 = 0 := by
    rw [cf_M s, p.zero (by intro e; apply ne; karith [e])]
    simp
  by_cases h : n+m ∈ (row B).set
  · exact gridBoxZ_eq_single h fun k _ => z k
  · have e : cf (Point.M u) n (n+m) = 0 :=
      of_not_not fun ne => h (mem_square.mp ((f.mono l).mem ne)).2
    rw [e, KC.abs_zero, zero_pow (by decide : 2 ≠ 0)]
    exact (integralZ_congr fun k b => z k (ne_of_mem_of_not_mem b h)).trans (integralZ_zero _)

theorem Spin.orth {n} (p : Spin m u) (q : Spin n v) (s : SoftZ u) (t : SoftZ v)
    (ne : m ≠ n) : kip2 u v = 0 := by
  by_contra e
  obtain ⟨a,b,h,k⟩ := overlap s t e
  exact ne ((p _ _ h).symm.trans (q _ _ k))

omit [Stage] in
theorem Spin.add (p : Spin m u) (q : Spin m v) : Spin m (u+v) :=
  fun a b h => of_not_not fun ne => h (by rw [cf_add, p.zero ne, q.zero ne, add_zero])

omit [Stage] in
theorem Spin.smul (p : Spin m u) (c : KC) : Spin m (c • u) :=
  fun a b h => of_not_not fun ne => h (by rw [cf_smul, p.zero ne, mul_zero])

/-! ## One-sided drives -/

namespace Relax

abbrev Wire := K → KC

def note (k : K) : Wire := fun x => KC.phase (k*x)

inductive Span (P : K → Prop) : Wire → Prop
  | tone {k : K} (i : IntK k) (p : P k) : Span P (note k)
  | add {f g} : Span P f → Span P g → Span P (f+g)
  | smul {f} : Span P f → ∀ c : KC, Span P (c • f)

def weight (f : Wire) : Wire := fun x => (1-K.cos x) • f x

def retro (f : Wire) : Wire := fun x => KC.phase (-x) * conj (f x)

variable {P Q' : K → Prop} {f : Wire}

section
omit [Stage]

theorem Span.shift (h : Span P f) {j} (i : IntK j) (s : ∀ k, P k → Q' (k+j)) :
    Span Q' (Watt.raise j f) := by
  induction h with
  | @tone k r p =>
    rw [show Watt.raise j (note k) = note (k+j) from funext fun x => by
      rw [Watt.raise, note, note, smul_eq_mul, ← KC.phase_add, add_mul, add_comm]]
    exact .tone (r.add i) (s _ p)
  | @add f g _ _ a b =>
    rw [show Watt.raise j (f+g) = Watt.raise j f + Watt.raise j g from
      funext fun x => smul_add _ (f x) (g x)]
    exact a.add b
  | @smul f _ c a =>
    rw [show Watt.raise j (c • f) = c • Watt.raise j f from
      funext fun x => smul_comm _ c (f x)]
    exact a.smul c

theorem Span.wt (h : Span P f) (s : ∀ j k, -1 ≤ j → j ≤ 1 → P k → Q' (k+j)) :
    Span Q' (weight f) := by
  let c : KC := ↑(-1/2 : K)
  have e : weight f = Watt.raise 0 f + c • (Watt.raise 1 f + Watt.raise (-1) f) := by
    funext x
    rw [Pi.add_apply, Pi.smul_apply, Pi.add_apply, Watt.raise, Watt.raise, Watt.raise,
      zero_mul, one_mul, neg_one_mul, KC.phase_zero, one_smul, ← add_smul, smul_smul,
      weight, KC.smul_def]
    have a : KC.phase x + KC.phase (-x) = ↑(2*K.cos x) := by
      apply KC.ext <;> simp [two_mul]
    rw [a, ← KC.ofK_mul, smul_eq_mul, KC.ofK_sub]
    push_cast
    ring
  rw [e]
  exact (h.shift .zero fun k => s _ k (by norm_num) (by norm_num)).add
    (((h.shift .one fun k => s _ k (by norm_num) le_rfl).add
      (h.shift (IntK.one.neg) fun k => s _ k le_rfl (by norm_num))).smul _)

abbrev High := Span (1 ≤ ·)
abbrev Low := Span (· ≤ -2)

theorem go_back (h : High f) : Low (retro f) := by
  induction h with
  | @tone k i p =>
    rw [show retro (note k) = note (-1-k) from funext fun x => by
      rw [retro, note, note, KC.conj_phase, ← KC.phase_add,
        show -x + -(k*x) = (-1-k)*x by karith]]
    exact .tone (IntK.one.neg.sub i) (by karith [p])
  | @add f g _ _ a b =>
    rw [show retro (f+g) = retro f + retro g from funext fun x => by
      rw [retro, Pi.add_apply, Pi.add_apply, retro, retro, map_add, mul_add]]
    exact a.add b
  | @smul f _ c a =>
    rw [show retro (c • f) = conj c • retro f from funext fun x => by
      rw [retro, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm]; rfl]
    exact a.smul _

theorem Span.lifts (h : Span P f) : Lifts f := by
  induction h with
  | tone => exact ((LiftsOn.const _).mul .id).phase
  | add _ _ a b => exact a.add b
  | smul _ c a => exact (LiftsOn.const c).smul a

theorem Span.period (h : Span P f) : PeriodicAngle f := by
  induction h with
  | tone i _ => exact PeriodicAngle.phase_mul i
  | add _ _ a b => exact a.add b
  | smul _ c a => exact (PeriodicAngle.const c).smul a

def act (f : Wire) (u v : Orbital) :=
  ∫ᶻ x, f x * drive u v (x/2) ∂circleZ

theorem act_add (f g u v) : act (f+g) u v = act f u v + act g u v := by
  simp only [act, Pi.add_apply, add_mul, integralZ_add]

theorem act_smul (c : KC) (f u v) : act (c • f) u v = c * act f u v := by
  simp only [act, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integralZ_const_mul_c ..

end

theorem low_zero (p : Spin 0 u) (s : SoftZ u) (t : SoftZ v) (h : Low f) :
    act (weight f) u v = 0 := by
  have w : Span (· < 0) (weight f) := h.wt fun j k _ b c => by karith [b,c]
  generalize weight f = g at w ⊢
  induction w with
  | tone i a => unfold act note; rw [drive_dart i s t, dart_zero p s i a, kip2_zero_right]
  | add _ _ a b => rw [act_add, a, b, add_zero]
  | smul _ _ a => rw [act_smul, a, mul_zero]

theorem high_dark (s : SoftZ u) (h : High f) (i : IntK n) (l : n ≤ 0) :
    modeZ (f * raylet u) n = 0 := by
  induction h with
  | @tone k r p =>
    change modeZ (Watt.raise k (raylet u)) n = 0
    rw [Watt.mode_raise, raylet_mode s (i.sub r)]
    exact cf_invalid (fun b => by karith [b.1.2,p,l]) _
  | add _ _ a b => rw [add_mul, modeZ_add, a, b, add_zero]
  | smul _ _ a => rw [smul_mul_assoc, modeZ_smul, a, smul_zero]

theorem nonneg_rep (p : Spin 0 u) (s : SoftZ u) (t : SoftZ v) (h : Span (0 ≤ ·) f) :
    ∃ w, SoftZ w ∧ Spin 1 w ∧ act f u v = kip2 v w ∧
      ∀ n, Occ n → cf w (n+1) n = (1/(2*K.sqrt (n+1))) • modeZ (f * raylet u) n := by
  induction h with
  | tone i a =>
    exact ⟨_, soft_dart i s, p.dart s i, drive_dart i s t, fun _ => dart_nonneg s i a⟩
  | add _ _ a b =>
    obtain ⟨_,l,r,e,k⟩ := a
    obtain ⟨_,L,R,E,K⟩ := b
    exact ⟨_, soft_add l L, r.add R, by rw [act_add, e, E, kip2_add_right], fun n i => by
      rw [cf_add, k _ i, K _ i, add_mul, modeZ_add, smul_add]⟩
  | smul _ c a =>
    obtain ⟨_,l,r,e,k⟩ := a
    exact ⟨_, soft_smul c l, r.smul c, by rw [act_smul, e, kip2_smul_right], fun n i => by
      rw [cf_smul, k _ i, smul_mul_assoc, modeZ_smul, smul_eq_mul, mul_smul_comm]⟩

def price (f : Wire) (u : Orbital) :=
  ∫ᶻ x, (1-K.cos x) * ((f * raylet u) x).abs^2 ∂circleZ

theorem high_rep [FourierTheory] (p : Spin 0 u) (s : SoftZ u) (t : SoftZ v) (h : High f) :
    ∃ w, SoftZ w ∧ Spin 1 w ∧ act (weight f) u v = kip2 v w ∧
      knorm2 w ^ 2 ≤ 0.225 * price f u := by
  obtain ⟨w,l,r,e,a⟩ := nonneg_rep p s t (h.wt fun _ _ b _ c => by karith [b,c])
  refine ⟨w,l,r,e,?_⟩
  obtain ⟨B,i,d⟩ := r.parse l
  have m : weight f * raylet u = weight (f * raylet u) := funext fun _ => smul_mul_assoc ..
  rw [d]
  refine le_of_eq_of_le ?_ (Schur.row_bound (g := f * raylet u)
    (h.lifts.mul (raylet_lifts s)) (h.period.mul (raylet_period s))
    (high_dark s h IntK.one.neg (by norm_num)) (high_dark s h .zero le_rfl) i)
  exact integralZ_congr fun n b => by rw [a _ (mem_row.mp b).1,m]; rfl

/-! ## Apply to displacement -/

def line (R : K → Vec) (j : Fin 2) : Wire := fun x => KC.phase (-(x/2)) * R x j

def wing (R : K → Vec) (c : KC) : Wire := line R 1 + c • line R 0

def Tune (P : K → Prop) (R : K → Vec) := ∀ j, Span P (line R j)

variable {R : K → Vec}

omit [Stage] in
theorem Tune.wing (h : Tune P R) (c) : Span P (Relax.wing R c) :=
  (h _).add ((h _).smul _)

theorem interact (t : SoftZ v) (R) :
    interaction R v =
      act (weight (wing R (-KC.I))) ground v - act (weight (wing R KC.I)) ground (M v) := by
  have s := ground_tuned.soft
  rw [interaction, act, act, ← integralZ_sub]
  refine integralZ_congr fun x _ => ?_
  rw [dip_drive s t, radial_M ground_spin s, smul_sub, weight, weight,
    smul_mul_assoc, smul_mul_assoc]
  rw [wing, wing, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, line, line,
    smul_eq_mul, smul_eq_mul, neg_mul, mul_left_comm KC.I, ← sub_eq_add_neg,
    ← mul_sub, ← mul_add]

omit [Stage] in
theorem kite (a b : KC) :
    (b + (-KC.I) • a).abs^2 + (b + KC.I • a).abs^2 = 2*(a.abs^2+b.abs^2) := by
  simp only [KC.sq_abs, KC.normSq_apply, KC.add_re, KC.add_im, smul_eq_mul, KC.mul_re, KC.mul_im,
    KC.neg_re, KC.neg_im, KC.I_re, KC.I_im]
  karith

omit [Stage] in
theorem bill (R) :
    price (wing R (-KC.I)) ground + price (wing R KC.I) ground = 2 * direct R := by
  rw [price, price, ← integralZ_add, direct, ← integralZ_const_mul]
  refine integralZ_congr fun x _ => ?_
  rw [← mul_add, Pi.mul_apply, Pi.mul_apply, KC.abs_mul, KC.abs_mul, mul_pow, mul_pow,
    ← add_mul, wing, wing, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    kite, line, line, KC.abs_mul, KC.abs_mul, KC.abs_phase, one_mul, one_mul,
    Fin.sum_univ_two, focus_half, glow]
  karith

theorem saving [FourierTheory] (h : Tune (1 ≤ ·) R) (t : SoftZ v) :
    (interaction R v).abs ^ 2 ≤ 0.45 * direct R * knorm2 v ^ 2 := by
  have s := ground_tuned.soft
  obtain ⟨a,l,p,d,e⟩ := high_rep ground_spin s t (h.wing (-KC.I))
  obtain ⟨b,L,q,D,E⟩ := high_rep ground_spin s (soft_M t) (h.wing KC.I)
  rw [interact t, d, D, kip_M_left t L, ← kip2_sub_right]
  refine (pow_le_pow_left₀ (KC.abs_nonneg _) (kip_cs t (soft_sub l (soft_M L))) 2).trans ?_
  rw [mul_pow, kip_sub_sq l (soft_M L), p.orth (q.M L) l (soft_M L) (by norm_num),
    KC.zero_re, M_norm_sq L, mul_comm]
  exact mul_le_mul_of_nonneg_right (by karith [e,E,bill R]) (sq_nonneg _)

theorem deaf (h : Tune (1 ≤ ·) R) (t : SoftZ v) :
    interaction (fun x j => conj (R x j)) v = 0 := by
  have r : Tune (· ≤ -2) (fun x j => conj (R x j)) := by
    intro j
    rw [show line _ j = retro (line R j) from funext fun x => by
      rw [retro, line, line, map_mul, KC.conj_phase, ← mul_assoc, ← KC.phase_add,
        show -x + - -(x/2) = -(x/2) by karith]]
    exact go_back (h _)
  have s := ground_tuned.soft
  rw [interact t, low_zero ground_spin s t (r.wing _),
    low_zero ground_spin s (soft_M t) (r.wing _), sub_self]

section
omit [Stage]

theorem side (x : K) (a b : KC) :
    K.cos x • a - K.sin x • b =
      ((a+KC.I*b)/2)*KC.phase x + ((a-KC.I*b)/2)*KC.phase (-x) := by
  apply mul_right_cancel₀ (two_ne_zero (α := KC))
  rw [add_mul, mul_right_comm ((a+KC.I*b)/2), mul_right_comm ((a-KC.I*b)/2),
    div_mul_cancel₀ _ two_ne_zero, div_mul_cancel₀ _ two_ne_zero, mul_two]
  apply KC.ext <;>
    simp only [KC.add_re, KC.add_im, KC.mul_re, KC.mul_im, KC.phase_re, KC.phase_im,
      KC.sub_re, KC.sub_im, KC.smul_re, KC.smul_im, KC.I_re, KC.I_im, K.cos_neg, K.sin_neg] <;>
    karith

theorem line_eq (k y p j) :
    line (displace k y p) j =
      ((y j + KC.I*p j)/2) • note k + ((y j - KC.I*p j)/2) • note (k-1) := by
  funext x
  rw [line, displace, side, ← mul_assoc, ← KC.phase_add, mul_add, mul_left_comm,
    ← KC.phase_add, mul_left_comm (KC.phase _) ((_ - _)/2), ← KC.phase_add,
    show -(x/2)+k*x+x/2 = k*x by karith, show -(x/2)+k*x+ -(x/2) = (k-1)*x by karith]
  rfl

theorem tuned {y p} (i : IntK k) (l : 0 ≤ k) (h : Unmatched k y p) :
    Tune (1 ≤ ·) (displace k y p) := by
  intro j
  rcases eq_or_lt_of_le l with z|z
  · obtain ⟨rfl,rfl⟩ := h.zero z.symm
    simpa [line_eq] using
      (Span.smul (P := (1 ≤ ·)) (.tone .one le_rfl) 0)
  rw [line_eq]
  have m : 1 ≤ k := by simpa using IntK.zero.add_one_le i z
  rcases eq_or_lt_of_le m with e|e
  · rw [h.one e.symm, zero_div, zero_smul, add_zero]
    exact .smul (.tone i m) _
  · exact .add (.smul (.tone i m) _)
      (.smul (.tone (i.sub .one) (by karith [IntK.one.add_one_le i e])) _)

end
end Relax

theorem relax [FourierTheory] {y p} (i : IntK k) (l : 0 ≤ k) (h : Unmatched k y p)
    (t : SoftZ v) :
    let R := displace k y p
    interaction (fun x j => conj (R x j)) v = 0 ∧
    (interaction R v).abs ^ 2 ≤ 0.45 * direct R * knorm2 v ^ 2 :=
  ⟨Relax.deaf (Relax.tuned i l h) t, Relax.saving (Relax.tuned i l h) t⟩

end

/-!
## The Cartesian split

Two Cartesian densities and their interference. After quadrature rotation
the states are a common radial factor times coordinate. A 45-degree orthogonal
change relates the diagonal splitting to a logarithmic pairing of interference
densities, strictly negative by the sign of a reflected logarithm.
-/

open Pack ZoomCalc
open scoped Stage ComplexConjugate

variable [Zoom] {u : Orbital} {m : K}

theorem Spin.rot [Stage] (p : Spin m u) (s : SoftZ u) (θ) : Spin m (qRot θ u) :=
  fun _ _ n => p _ _ (fun z => n (by rw [cf_rot s,z,mul_zero]))

theorem orth_swap : KOrth swap := fun x y => by rw [pairZ_y, pairZ_y, add_comm]; rfl

namespace Fork

/-- Cartesian densities in rotated quadrature. -/
def v (θ y) := (qRot (-θ) cart y).abs ^ 2
def h (θ y) := (qRot (-θ) horiz y).abs ^ 2
def g (θ y) := (qCross θ cart horiz y).re
def d (θ y) := v θ y - h θ y

section
variable [Stage]

theorem wave_frame (p : Spin 1 u) (s : SoftZ u) :
    ∃ a : K → KC, ∀ y, u y - M u y = y 1 • a (knorm y) := by
  refine ⟨fun r => 2 * u (arr2 0 r) / ↑r, fun y => ?_⟩
  change u y - u (mirror y) = _
  by_cases z : knorm y = 0
  · obtain rfl := knorm_eq_zero.mp z
    have e : mirror (0:Y) = 0 := knorm_eq_zero.mp ((orth_mirror.knorm _).trans z)
    rw [e, sub_self, Pi.zero_apply, zero_smul]
  rw [KC.smul_def, ← mul_div_assoc, eq_div_iff (by exact_mod_cast z), mul_comm, mul_sub,
    p.cart s y]
  have e := p.cart s (mirror y)
  rw [orth_mirror.knorm] at e
  rw [e, ← sub_mul, z_mirror, conj_z, Point.z]
  ring

theorem cart_frame (θ) :
    ∃ a : K → KC, ∀ y,
      qRot (-θ) cart y = y 1 • a (knorm y) ∧ qRot (-θ) horiz y = y 0 • a (knorm y) := by
  obtain ⟨c, _, e⟩ := cart_tuned
  rw [c_state, duo, sign_true, neg_one_smul, ← sub_eq_add_neg, real_smul, smul_smul] at e
  have s := (pick true).toPoem.soft
  obtain ⟨a,k⟩ := wave_frame (c_spin.rot s (-θ)) (soft_qRot s _)
  let b := fun r => (c * ↑halfAmp) * a r
  have f (y) : qRot (-θ) cart y = y 1 • b (knorm y) := by
    have l := map_sub (qRotLinear (-θ)) (pick true).wave (M (pick true).wave)
    change qRot _ _ = qRot _ _ - qRot _ _ at l
    rw [e, qRot_smul, l, rot_M s, Pi.smul_apply, Pi.sub_apply, k, smul_comm]
    rfl
  refine ⟨b,fun y => ⟨f y,?_⟩⟩
  change qRot (-θ) (cart ∘ swap) y = _
  rw [qRot_orth cart_tuned.soft orth_swap, Function.comp_apply, f, orth_swap.knorm]
  rfl

theorem frame (θ) :
    ∃ b : K → K, (∀ r, 0 ≤ b r) ∧
      (∀ y, v θ y = y 1 ^ 2 * b (knorm y)) ∧
      (∀ y, h θ y = y 0 ^ 2 * b (knorm y)) ∧
      (∀ y, g θ y = y 0 * y 1 * b (knorm y)) := by
  obtain ⟨a,k⟩ := cart_frame θ
  refine ⟨fun r => (a r).abs^2, fun _ => sq_nonneg _, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · rw [v, (k y).1, KC.smul_def, KC.abs_mul, KC.abs_ofK, mul_pow, sq_abs]
  · rw [h, (k y).2, KC.smul_def, KC.abs_mul, KC.abs_ofK, mul_pow, sq_abs]
  · beta_reduce
    rw [g, qCross, (k y).1, (k y).2, KC.mul_re, KC.conj_re, KC.conj_im, KC.sq_abs, KC.normSq_apply]
    simp only [KC.smul_re, KC.smul_im]
    karith

theorem cross_both (θ y) :
    qCross θ cart horiz y = g θ y ∧ qCross θ horiz cart y = g θ y := by
  obtain ⟨a,k⟩ := cart_frame θ
  simp only [g, qCross, (k y).1, (k y).2]
  constructor <;> apply KC.ext <;>
    simp only [KC.ofK_re, KC.ofK_im, KC.mul_re, KC.mul_im, KC.conj_re, KC.conj_im,
      KC.smul_re, KC.smul_im] <;> karith

theorem g_product (θ y) : y 0 * y 1 * g θ y = y 1 ^ 2 * h θ y := by
  obtain ⟨_,_,_,a,b⟩ := frame θ
  rw [a,b]
  karith

theorem g_mirror (θ y) : g θ (mirror y) = -g θ y := by
  obtain ⟨_,_,_,_,b⟩ := frame θ
  rw [b,b, orth_mirror.knorm]
  simp [mirror]

theorem g_reflect (θ y) : g θ (reflect y) = -g θ y := by
  obtain ⟨_,_,_,_,b⟩ := frame θ
  rw [b,b, orth_reflect.knorm]
  simp [reflect]

theorem density_swap (θ y) :
    v θ (swap y) = h θ y ∧ d θ (swap y) = -d θ y := by
  obtain ⟨_,_,a,b,_⟩ := frame θ
  simp only [d,a,b,orth_swap.knorm, neg_sub]
  exact ⟨rfl,rfl⟩

end

def slant (y : Y) : Y := arr2 (Trace.r * (y 1 - y 0)) (Trace.r * (y 1 + y 0))

theorem orth_slant : KOrth slant := by
  intro x y
  simp only [pairZ_y,slant,arr2_0,arr2_1]
  karith [congrArg (· * (x 0 * y 0 + x 1 * y 1)) Trace.r_sq]

theorem slant_twice (x) : slant (slant x) = x := by
  funext i
  fin_cases i
  · change slant (slant x) 0 = x 0
    simp only [slant,arr2_0,arr2_1]
    karith [congrArg (· * x 0) Trace.r_sq]
  · change slant (slant x) 1 = x 1
    simp only [slant,arr2_0,arr2_1]
    karith [congrArg (· * x 1) Trace.r_sq]

theorem diagonal (u θ y) : qCross θ u u y = ↑((qRot (-θ) u y).abs ^ 2) := by
  rw [qCross, mul_comm, KC.mul_conj, KC.sq_abs]

theorem soft_reverse {f : Y → K} (s : SoftZ f) (x) : SoftZ (fun y => f (x-y)) := by
  simp only [sub_eq_neg_add]
  exact (s.translate x).precomp (-LinearMap.id) (fun _ _ h => neg_injective h)

def pot (θ) := logPotential (v θ)
def punch (θ) := logPotential (g θ)

variable [Stage]

theorem tilt (θ y) : d θ (slant y) = 2 * g θ y := by
  obtain ⟨b,_,a,h,k⟩ := frame θ
  rw [d,a,h,k,orth_slant.knorm]
  simp only [slant, arr2_0, arr2_1]
  karith [congrArg (· * (y 0 * y 1 * b (knorm y))) Trace.r_sq]

theorem soft_diag (s : SoftZ u) (θ) :
    SoftZ (fun y => (qRot (-θ) u y).abs^2) := by
  have t := soft_qRot s (-θ)
  have l : SoftZ (fun y => (qCross θ u u y).re) := (soft_cross t t).re
  simpa only [diagonal, KC.ofK_re] using l

theorem soft_v (θ) : SoftZ (v θ) := soft_diag cart_tuned.soft θ

theorem soft_h (θ) : SoftZ (h θ) := soft_diag horiz_tuned.soft θ

theorem soft_d (θ) : SoftZ (d θ) := (soft_v θ).sub (soft_h θ)

theorem soft_g (θ) : SoftZ (g θ) :=
  (soft_cross (soft_qRot horiz_tuned.soft _) (soft_qRot cart_tuned.soft _)).re

theorem lp_pull {e : Y → Y} (w : KOrth e) {f : Y → K} (s : SoftZ f) (x) :
    logPotential f (e x) = logPotential (f ∘ e) x := by
  rw [logPotential, ← logPair_orth (soft_reverse s _).integrableZ w, logPotential]
  exact congrArg logPair (funext fun y => congrArg f (w.linear.map_sub x y).symm)

theorem spread (θ x) :
    pot θ x - pot θ (swap x) = logPotential (d θ) x := by
  rw [pot, lp_pull orth_swap (soft_v _),
    show v θ ∘ swap = h θ from funext fun y => (density_swap θ y).1,
    logPotential, logPotential, ← logPair_sub]
  rfl

theorem balance (θ x) :
    logPotential (d θ) (slant x) = 2 * punch θ x := by
  rw [lp_pull orth_slant (soft_d _), punch, logPotential, logPotential,
    ← smul_eq_mul, ← logPair_smul]
  exact congrArg logPair <| funext fun y => tilt θ _

omit [Stage] in
theorem lp_coe (f : Y → K) (x) :
    logPotential (fun y => (f y : KC)) x = logPotential f x := by
  rw [logPotential, logPotential]
  simp only [logPair_eq, coe_integralZ, KC.smul_def, smul_eq_mul, KC.ofK_mul]

theorem weighted_lift {f : Y → K} (s : SoftZ f) (r : K) :
    Lifts (fun y => logPotential f (r • y)) :=
  ((LiftsOn.const _).smul .id).post (lifts_logPotential s.integrableZ)

def exchange (r : K) (θ) := ∫ᶻ y, g θ y * punch θ (r • y)

theorem tilt_integral (r : K) (θ) :
    (∫ᶻ y, d θ y * logPotential (d θ) (r • y)) = 4 * exchange r θ := by
  rw [← orth_slant.integralZ_comp
    ((soft_d θ).integrableZ.mul_right (weighted_lift (soft_d θ) r)),
    exchange, ← integralZ_const_mul]
  exact integralZ_congr fun y _ => by
    rw [tilt, ← orth_slant.linear.map_smul, balance]
    karith

theorem pot_integral (r c : K) (θ) :
    (∫ᶻ y, d θ y * (pot θ (r • y) + c)) = 2 * exchange r θ := by
  apply mul_left_cancel₀ (two_ne_zero' K)
  rw [← mul_assoc, show (2:K)*2 = 4 by norm_num, ← tilt_integral, two_mul]
  have l : Lifts (fun y => pot θ (r • y) + c) :=
    (weighted_lift (soft_v θ) r).add (.const c)
  nth_rw 2 [← orth_swap.integralZ_comp ((soft_d θ).integrableZ.mul_right l)]
  rw [← integralZ_add]
  exact integralZ_congr fun y _ => by
    rw [(density_swap _ _).2, ← orth_swap.linear.map_smul, ← spread]
    karith

variable {s t : K}

section
variable [ForceTheory]

theorem q_cart (a : s ≠ 0) (b : t ≠ 0) (θ y) :
    qPot s t θ cart cart y = ↑(pot θ ((s/t) • y) + K.log t) := by
  rw [qPot_eq cart_tuned.soft cart_tuned.soft a b,
    show qCross θ cart cart = _ from funext (diagonal cart θ), lp_coe,
    cart_tuned.unit, KC.smul_def, mul_one, KC.ofK_add]
  rfl

theorem split_eq (a : s ≠ 0) (b : t ≠ 0) (θ) :
    split s t θ = -(2 * exchange (s/t) θ) := by
  have l := cart_tuned.soft
  have r := horiz_tuned.soft
  rw [split, kip2_logTrap l l r a b r, kip2_logTrap l l l a b l,
    ← integralZ_sub, ← pot_integral _ (K.log t), ← integralZ_neg]
  refine (congrArg KC.re ?_).trans (KC.ofK_re _)
  rw [coe_integralZ]
  exact integralZ_congr fun y _ => by
    rw [← sub_mul, diagonal, diagonal, q_cart a b,
      ← KC.ofK_sub, ← KC.ofK_mul, ← neg_mul, d, neg_sub]
    rfl

theorem q_interf (a : s ≠ 0) (b : t ≠ 0) (θ y) :
    qPot s t θ cart horiz y = punch θ ((s/t) • y) ∧
    qPot s t θ horiz cart y = punch θ ((s/t) • y) := by
  have l := cart_tuned.soft
  have r := horiz_tuned.soft
  rw [qPot_eq l r a b, qPot_eq r l a b, horiz_tuned.orth cart_tuned c_twin.symm,
    cart_tuned.orth horiz_tuned c_twin, smul_zero, add_zero, add_zero,
    show qCross θ cart horiz = _ from funext fun y => (cross_both θ y).1,
    show qCross θ horiz cart = _ from funext fun y => (cross_both θ y).2, lp_coe]
  exact ⟨rfl,rfl⟩

theorem mix (a : 0 < s) (b : 0 < t) (θ) :
    kip2 horiz (logTrap s t θ cart horiz cart) = (-split s t θ / 2) • (1 : KC) ∧
    kip2 horiz (logTrap s t θ horiz cart cart) = (-split s t θ / 2) • (1 : KC) := by
  have l := cart_tuned.soft
  have r := horiz_tuned.soft
  rw [kip2_logTrap l r l a.ne' b.ne' r, kip2_logTrap r l l a.ne' b.ne' r,
    KC.smul_def, mul_one, split_eq a.ne' b.ne', neg_neg, mul_div_cancel_left₀ _ two_ne_zero,
    exchange, coe_integralZ]
  constructor
  · exact integralZ_congr fun y _ => by
      rw [(cross_both θ y).1, (q_interf a.ne' b.ne' _ _).1, KC.ofK_mul]
  · exact integralZ_congr fun y _ => by
      rw [(cross_both θ y).1, (q_interf a.ne' b.ne' _ _).2, KC.ofK_mul]

end

/-! ## Sign of interference -/

section
omit [Stage]

theorem log_inc {a b D : K} (l : 0 < a) (u : b ≤ D) (h : a ≤ b) :
    b-a ≤ (K.log b - K.log a)*D := by
  have r := l.trans_le h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr (K.log_le_log l h)))
  have q := K.add_one_le_exp (ExpOK.log (a/b))
  rw [K.exp_log (div_pos l r), K.log_div l.ne' r.ne', le_div_iff₀ r] at q
  karith [q]

theorem log_gain {a b D : K} (l : 0 < a) (r : 0 < b) (x : a ≤ D) (y : b ≤ D) :
    (b-a)^2 ≤ (b-a) * ((K.log b - K.log a)*D) := by
  rcases le_total a b with p|p
  · rw [sq]; exact mul_le_mul_of_nonneg_left (log_inc l y p) (sub_nonneg.mpr p)
  · karith [mul_le_mul_of_nonneg_left (log_inc r x p) (sub_nonneg.mpr p)]

def xy (x : Y) := x 0 * x 1
def pad (x : Y) := 1 + pairZ x x
def dist (e : K) (x y : Y) := e^2 + pairZ (x-y) (x-y)

theorem pad_pos (x) : 0 < pad x := by rw [pad, ← knorm_sq]; positivity

variable {e : K}

theorem dist_pos (p : e ≠ 0) (x y) : 0 < dist e x y := by
  rw [dist, ← knorm_sq]; positivity

theorem dist_upper (l : e^2 ≤ 1) (x y) : dist e x y ≤ 2*pad x*pad y := by
  have a := sq_nonneg (knorm (x+y))
  have b := mul_nonneg (sq_nonneg (knorm x)) (sq_nonneg (knorm y))
  simp only [knorm_sq, dist, pad, pairZ_y, Pi.add_apply, Pi.sub_apply] at a b ⊢
  karith [l,a,b]

theorem dist_delta (e x y) :
    dist e x (mirror y) * dist e x (reflect y) -
      dist e x y * dist e x (mirror (reflect y)) = 16 * (xy x * xy y) := by
  simp only [dist, pairZ_y, Pi.sub_apply, mirror, reflect, arr2_0, arr2_1, xy]
  karith

theorem dist_gain (p : e ≠ 0) (l : e^2 ≤ 1) (x y) :
    2*(xy x * xy y)^2 ≤
      (pad x * pad y)^2 * (xy x * xy y) *
        (regLog e (x - mirror y) + regLog e (x - reflect y) -
          (regLog e (x-y) + regLog e (x - mirror (reflect y)))) := by
  have P := dist_pos p x
  have U {f} (r : KOrth f) : dist e x (f y) ≤ 2*pad x*pad y := by
    have h := dist_upper l x (f y)
    unfold pad at *
    rwa [r y y] at h
  have N : 0 ≤ 2*pad x*pad y := (P y).le.trans (dist_upper l x y)
  have g := log_gain
    (mul_pos (P y) (P (mirror (reflect y)))) (mul_pos (P (mirror y)) (P (reflect y)))
    (mul_le_mul (dist_upper l x y) (U (orth_mirror.comp orth_reflect)) (P _).le N)
    (mul_le_mul (U orth_mirror) (U orth_reflect) (P _).le N)
  rw [dist_delta, K.log_mul (P _).ne' (P _).ne', K.log_mul (P _).ne' (P _).ne'] at g
  have r (z) : regLog e (x-z) = (dist e x z).log / 2 := rfl
  simp only [r]
  karith [g]

theorem lifts_pad : Lifts pad :=
  (LiftsOn.const 1).add (LiftsOn.id.pairZ .id)

theorem lifts_xy : Lifts xy := by
  unfold xy
  oclear

end

def spot (θ y) := xy y * g θ y / pad y ^ 2

theorem spot_nonneg (θ y) : 0 ≤ spot θ y := by
  rw [spot, xy, g_product, h]; positivity

theorem spot_int (θ) : IntegrableZ (spot θ) volumeZ := by
  unfold spot; simp only [ div_eq_mul_inv]
  exact (((soft_g θ).integrableZ.mul_left lifts_xy).mul_right
    ((lifts_pad.pow _).inv (fun x _ => pow_ne_zero _ (pad_pos x).ne')))

def spotTotal (θ) := ∫ᶻ y, spot θ y

def bounce (e : K) (θ x y) := regLog e (x-y) * g θ y

variable {e : K}

theorem bounce_gain (p : e ≠ 0) (l : e^2 ≤ 1) (θ x y) :
    (2 * xy x ^ 2) * spot θ y ≤
      (-(pad x ^ 2) * xy x) *
        (bounce e θ x y + bounce e θ x (mirror y) +
          bounce e θ x (reflect y) + bounce e θ x (mirror (reflect y))) := by
  obtain ⟨b,r,_,_,k⟩ := frame θ
  have a : g θ y = xy y * b (knorm y) := k y
  simp only [spot, bounce, g_mirror, g_reflect, a]
  rw [← mul_div_assoc, div_le_iff₀ (pow_pos (pad_pos y) 2)]
  karith [mul_le_mul_of_nonneg_right (dist_gain p l x y) (r (knorm y))]

omit [Stage] in
theorem lifts_reg (p : e ≠ 0) : Lifts (regLog e) := by
  unfold regLog
  oclear
  · rw [← knorm_sq]; positivity
  · positivity

theorem bounce_int (p : e ≠ 0) (θ x) {f} (a : KOrth f) :
    IntegrableZ (fun y => bounce e θ x (f y)) volumeZ :=
  ((soft_g θ).precomp a.linear.mk' a.bijective.1).integrableZ.mul_left
    (((LiftsOn.const _).sub (LiftsOn.id.linear a.linear.mk')).post (lifts_reg p))

theorem bounce_pair (p : e ≠ 0) (θ x) :
    (∫ᶻ y, bounce e θ x y) = regPair e (fun y => g θ (x-y)) := by
  have i : IntegrableZ (bounce e θ x) volumeZ := bounce_int p θ x KOrth.id
  have j := (soft_reverse (soft_g θ) x).integrableZ.mul_left (lifts_reg p)
  rw [← volumeZ_translate x i]
  refine Eq.trans (integralZ_congr ?_) (volumeZ_neg j)
  intro y _
  beta_reduce
  rw [smul_eq_mul, bounce, show x - (y+x) = -y by abel, sub_neg_eq_add, add_comm x]

omit [Stage] in
theorem closed {ι : Type} {l : Filter ι} [l.NeBot] {f : ι → K} {a b : K}
    (h : LimZ l f b) (r : ∀ᶠ n in l, a ≤ f n) : a ≤ b := by
  rcases le_total a b with k|k
  · exact k
  apply le_of_eq (eq_of_price fun p => ?_)
  obtain ⟨_,i,j⟩ := ((h p).and r).exists
  exact i.of_abs_le ((abs_of_nonneg (sub_nonneg.mpr k)).le.trans
    ((sub_le_sub_right j _).trans (le_abs_self _)))

theorem reg_gain (p : e ≠ 0) (l : e^2 ≤ 1) (θ x) :
    xy x ^ 2 * spotTotal θ ≤
      (-2 * pad x ^ 2 * xy x) * regPair e (fun y => g θ (x-y)) := by
  have a : IntegrableZ (bounce e θ x) volumeZ := bounce_int p θ x KOrth.id
  have r := integralZ_mono ((spot_int θ).mul_left (.const _))
    ((((a.add (bounce_int p θ x orth_mirror)).add (bounce_int p θ x orth_reflect)).add
      (bounce_int p θ x (orth_mirror.comp orth_reflect))).mul_left (.const _))
    (fun y _ => bounce_gain p l θ x y)
  rw [integralZ_const_mul, integralZ_const_mul, integralZ_add, integralZ_add, integralZ_add,
    orth_mirror.integralZ_comp a, orth_reflect.integralZ_comp a,
    (orth_mirror.comp orth_reflect).integralZ_comp a, bounce_pair p] at r
  unfold spotTotal
  karith [r]

theorem punch_gain (θ x) :
    xy x ^ 2 * spotTotal θ ≤ (-2 * pad x ^ 2 * xy x) * punch θ x := by
  have c := convs_logPair (soft_reverse (soft_g θ) x).integrableZ
  exact closed ((LimZ.const _).mul c.limZ) (Filter.Eventually.of_forall fun n =>
    reg_gain (mon_pos _).ne' (pow_le_one₀ (mon_pos _).le
      ((mon_strictAnti.antitone (Nat.cast_nonneg n)).trans mon_zero.le)) θ x)

theorem spotTotal_nonneg (θ) : 0 ≤ spotTotal θ :=
  integralZ_nonneg (spot_int θ) fun _ _ => spot_nonneg ..

omit [Stage] in
theorem pad_smul (r : K) (y) :
    pad (r • y) ≤ (1+r^2)*pad y := by
  rw [pad, pad, pairZ_smul_left, pairZ_smul_right, ← knorm_sq]
  karith [sq_nonneg r,sq_nonneg (knorm y)]

theorem punch_smul {r : K} (p : r ≠ 0) (θ y) :
    (r^2 * spotTotal θ) * spot θ y ≤
      (-2*(1+r^2)^2) * (g θ y * punch θ (r • y)) := by
  have k := punch_gain θ (r • y)
  rw [show xy (r • y) = r^2 * xy y by simp only [xy, Pi.smul_apply, smul_eq_mul]; karith] at k
  obtain ⟨b,pos,_,_,f⟩ := frame θ
  have w : (r^2 * spotTotal θ) * (xy y * g θ y) ≤
      pad (r • y)^2 * (-2*g θ y*punch θ (r • y)) := by
    rw [show g θ y = xy y * b _ from f y]
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero p)
    karith [mul_le_mul_of_nonneg_right k (pos (knorm y))]
  have a : 0 ≤ -2*g θ y*punch θ (r • y) := by
    apply nonneg_of_mul_nonneg_right _ (pow_pos (pad_pos (r • y)) 2)
    exact (mul_nonneg (mul_nonneg (sq_nonneg _) (spotTotal_nonneg _))
      (by rw [xy, g_product,h]; positivity)).trans w
  rw [spot, ←mul_div_assoc, div_le_iff₀ (pow_pos (pad_pos y) 2)]
  exact w.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pad_pos _).le (pad_smul _ _) _) a).trans_eq (by karith))

theorem split_gain [ForceTheory] (a : s ≠ 0) (b : t ≠ 0) (θ) :
    (s/t)^2 * spotTotal θ ^ 2 ≤ (1+(s/t)^2)^2 * split s t θ := by
  have i : IntegrableZ (fun y => g θ y * punch θ ((s/t) • y)) volumeZ :=
    (soft_g θ).integrableZ.mul_right (weighted_lift (soft_g θ) _)
  have w := integralZ_mono ((spot_int θ).mul_left (.const _)) (i.mul_left (.const _))
    (fun y _ => punch_smul (div_ne_zero a b) θ y)
  rw [integralZ_const_mul, integralZ_const_mul] at w
  rw [split_eq a b, exchange]
  unfold spotTotal at *
  karith [w]

end Fork

variable [Stage]

/-- Position-derivative covariance, also used for quadratic quantization. -/
theorem covariance (s : SoftZ u) (i) :
    (kip2 (yOp i u) ((-KC.I) • pOp i u)).re = (kip2 u u).re / 2 := by
  have q : (1:Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * 1 = 1 := by simp
  have z : conj ((K.sqrt 2 : KC)/2) * (-KC.I * (KC.I * ↑(K.sqrt 2)/2)) = 1/2 := by
    rw [mul_div_assoc, ←mul_assoc (-KC.I), neg_mul, KC.I_mul_I, neg_neg, one_mul,
      map_div₀, map_ofNat, KC.conj_ofK, div_mul_div_comm, ← sq, ← KC.ofK_pow,
      K.sq_sqrt (by norm_num)]
    norm_num
  rw [yOp_ladder, pOp_ladder, smul_smul, kip2_smul_left, kip2_smul_right, ← mul_assoc, z,
    kip2_add_left, kip2_sub_right, kip2_sub_right,
    kip2_kCreate _ _ s (softZ_kCreate _ _ s), kAnnih_kCreate q _ _ s, ite_eq_left rfl,
    kip2_add_right, ← kip2_kAnnih _ _ s (softZ_kAnnih _ _ s),
    show (1/2:KC) = ↑(1/2:K) by norm_num, ← KC.smul_def, KC.smul_re, KC.add_re, KC.sub_re, KC.sub_re, KC.add_re]
  karith [kip_re_symm (kCreate 1 i u) (kAnnih 1 i u)]

theorem Regular.rot (r : Regular u) (θ) : Regular (qRot θ u) :=
  ⟨soft_qRot r.soft _,fun j => (sob_qRot r.soft _ _).symm ▸ r.sob j⟩

omit [Stage] in
theorem limited_ladder (j : ℕ) : (2:K)^j + 1 ≲ₖ 1 := by
  simpa [map_ofNat] using KBound.real (b := Ultra.Budget.base) (2^j + 1)

theorem Regular.zop (r : Regular u) : Regular (Zop u) :=
  ⟨soft_Zop r.soft, fun j =>
    (KBound.of_le (sob_nonneg ..) (sob_Zop r.soft j)).trans ((limited_ladder j).mul_left (r.sob _))⟩

theorem Regular.zbar (r : Regular u) : Regular (Zbar u) :=
  ⟨soft_Zbar r.soft, fun j =>
    (KBound.of_le (sob_nonneg ..) (sob_Zbar r.soft j)).trans ((limited_ladder j).mul_left (r.sob _))⟩

theorem Regular.rings (r : Regular u) : Regular (Point.rings u) := r.zop.zbar

namespace Fork

def mild (u : Orbital) (y) := (pad y)⁻¹ • yOp 1 u y

theorem mild_integral (s : SoftZ u) : IntegrableZ (mild u) volumeZ :=
  (soft_y s 1).integrableZ.smul_left (lifts_pad.inv fun _ _ => (pad_pos _).ne')

theorem mild_total (θ) : knorm2 (mild (qRot (-θ) horiz)) ^ 2 = spotTotal θ := by
  apply KC.ofK_injective
  rw [← (mild_integral (soft_qRot horiz_tuned.soft _)).kip2_self, kip2_kc, spotTotal, coe_integralZ]
  refine integralZ_congr fun y _ => ?_
  rw [mul_comm, KC.mul_conj, ← KC.sq_abs, mild, yOp, KC.smul_def, KC.abs_mul,
    KC.smul_def, KC.abs_mul, KC.abs_ofK, KC.abs_ofK, mul_pow, mul_pow, sq_abs, sq_abs,
    spot, xy, g_product, inv_pow, ← div_eq_inv_mul]
  rfl

omit [Stage] in
theorem mild_kip (u w) : kip2 (mild u) (w + rings w) = kip2 (yOp 1 u) w := by
  rw [kip2_kc, kip2_kc]
  refine integralZ_congr fun y _ => ?_
  rw [mild, KC.smul_def, map_mul, KC.conj_ofK, Pi.add_apply, rings_apply,
    show w y + _ = pad y • w y by rw [pad,add_smul,one_smul],
    mul_comm _ (conj _), mul_assoc, ← KC.smul_def, inv_smul_smul₀ (pad_pos y).ne']

theorem mild_bound (r : Regular u) (e : kip2 u u = 1) : 1 ≲ₖ knorm2 (mild u) := by
  have t := (r.push true).add (r.push true).rings
  have k := (le_abs_self _).trans ((KC.abs_re_le_abs _).trans
    ((mild_integral r.soft).kip2_abs_le t.soft.integrableZ))
  rw [mild_kip] at k
  have c := covariance r.soft 1
  rw [← push_X, e, KC.one_re] at c
  have w : (2:K) ≲ₖ 1 := by simpa [map_ofNat] using KBound.real (b := Ultra.Budget.base) 2
  exact (KBound.of_le zero_le_one (by karith [k,c])).trans
    (w.mul_left ((KBound.refl (knorm2 (mild u))).mul_right t.norm))

theorem spot_bound (θ) : 1 ≲ₖ spotTotal θ := by
  have l := mild_bound (horiz_tuned.regular.rot (-θ))
    (by rw [kip2_qRot horiz_tuned.soft horiz_tuned.soft, horiz_tuned.unit])
  simpa only [mild_total,one_pow] using l.pow 2

theorem spot_pos (θ) : 0 < spotTotal θ :=
  (spotTotal_nonneg θ).lt_of_ne <| fun z =>
    one_ne_zero (kbound_zero_iff.mp (z.symm ▸ spot_bound θ))

variable [ForceTheory] {s t : K}

theorem split_pos (a : s ≠ 0) (b : t ≠ 0) (θ) : 0 < split s t θ := by
  have u := spot_pos θ
  exact pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) (split_gain a b θ)) (sq_nonneg _)

theorem split_low (a : s ≠ 0) (b : t ≠ 0) (c : s ≐ₖ t) (θ) : 1 ≲ₖ split s t θ := by
  have l : (s/t)^2 ≲ₖ 1 := by
    have k : s/t ≲ₖ 1 := (div_kbound_iff b).mpr (by rw [one_mul]; exact c.1)
    simpa using k.pow 2
  have r : 1 ≲ₖ s/t := (kbound_div_iff b).mpr (by rw [one_mul]; exact c.2)
  have w : (1+(s/t)^2)^2 ≲ₖ 1 := by simpa using ((KBound.refl 1).add l).pow 2
  have z := (r.pow 2).mul ((spot_bound θ).pow 2)
  rw [one_pow,one_mul] at z
  exact (z.trans (KBound.of_le (by positivity) (split_gain a b θ))).trans
    (w.mul_left (KBound.refl _))

theorem split_bound (a : 0 < s) (b : 0 < t) (c : s ≐ₖ t) (θ) :
    split s t θ ≐ₖ 1 := by
  refine ⟨?_,split_low a.ne' b.ne' c θ⟩
  have u := cart_tuned.regular
  have v := horiz_tuned.regular
  have k := abs_qError_smooth (d := []) u.soft v.soft u.soft v.soft a.ne' b.ne'
    (by simp) 1 1 le_rfl θ
  rw [qError, logTrapβ, horiz_tuned.orth cart_tuned c_twin.symm, zero_mul, sub_zero,
    (mix a b θ).1, KC.smul_def, mul_one, KC.abs_ofK, abs_div, abs_neg,
    abs_of_pos (split_pos a.ne' b.ne' θ), abs_of_pos (by positivity : (0:K) < 2)] at k
  have l : t/s ≲ₖ 1 := (div_kbound_iff a.ne').mpr (by rw [one_mul]; exact c.2)
  have f : qFee (t/s) ≲ₖ 1 := by
    refine (qFee_sqrt _).trans ((pow_kbound_pow_iff (by decide : 2 ≠ 0)).mp ?_)
    rw [one_pow,K.sq_sqrt (abs_nonneg _)]
    exact l.abs
  have h := k.trans ((((f.mul_left (u.sob _)).mul_left (v.sob _)).mul_left
    (u.sob _)).mul_left v.norm)
  rw [div_kbound_iff two_ne_zero,one_mul] at h
  refine h.trans ?_
  simpa [map_ofNat] using KBound.real (b := Ultra.Budget.base) 2

end Fork

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point
