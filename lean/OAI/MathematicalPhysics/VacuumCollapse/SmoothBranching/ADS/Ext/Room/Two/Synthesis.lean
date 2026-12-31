module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Two.Preparation

/-!
# Two moments: elliptic ray synthesis

Angular packets, perturbed synthesis from envelope errors and
the ray synthesis lemma `elliptic`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Two

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZRead

/-!
# Geometry and angular packets

We select shifted frequencies to avoid a low-frequency exception.
To synthesize a plane wave one would place mass on a single
direction. Instead we use these smooth caps; shrinking their width as
the frequency increases lets us keep a fixed accuracy. Their width
still suffices to ensure all the angular regularity we need.
-/

section
open ZoomCalc
open scoped Matrix
open Set

theorem lifts_snd {A B C R S T : Type} [Reps A R] [Reps B S] [Reps C T] {u : Set A}
    {f : A → B → C} {a : A} (hf : LiftsOn (fun p : A × B => f p.1 p.2) (u ×ˢ univ))
    (ha : a ∈ u) : Lifts (f a) :=
  hf.comp ((LiftsOn.const a).pair .id) (fun _ _ => ⟨ha, trivial⟩)

variable [Zoom]

/-! ## Circle measure -/

abbrev circle : MeasureZ K := boxZ 0 (2 * K.pi)

theorem one_le_piK : 1 ≤ K.pi := by
  exact Reads.one.le .pi_const (.of_forall (le_trans (by norm_num) Real.two_le_pi))

theorem circle_mass : circle.mass = 2 * K.pi :=
  (boxZ_mass_k _ _).trans (sub_zero _)

theorem circle_price : Price 0 circle.mass := by
  rw [circle_mass]; zprice []

theorem circle_set : circle.set = Icc 0 (2 * K.pi) :=
  (boxZ_set_k _ _).trans (uIcc_of_le (by linarith [one_le_piK]))

theorem circle_mild : circle.set ⊆ mild := by
  rw [circle_set]
  intro x hx
  exact (show Price 0 (2 * K.pi) by zprice []).of_le hx.1 hx.2

-- Positive whenever the integration contracts are assumed.

theorem circle_pos [GenericTheory] [IntegrationTheory] : circle.Pos :=
  boxZ_pos_of_le (fun _ => show 0 ≤ 2 * K.pi by linarith [one_le_piK])

section
variable {A A₀ : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

theorem circle_translate [IntegrationTheory] {f : K → A}
    (hl : Lifts f) (hp : Function.Periodic f (2 * K.pi)) (t : K) :
    ∫ᶻ x, f (x + t) ∂circle = integralZ circle f := by
  have hls {s} : LiftsOn f s := hl.mono (subset_univ s)
  let b := 2 * K.pi
  let I (u v) := integralZ (boxZ u v) f
  rw [circle, boxZ_translate hls, zero_add]
  have h : I b (b + t) = I 0 t := by
    have h0 := boxZ_translate (a := 0) (b := t) (t := b) hls
    rw [zero_add, add_comm t] at h0
    exact h0.symm.trans (integralZ_congr (fun _ _ => hp _))
  change I t (b + t) = I 0 b
  have add (u v w) : I u v + I v w = I u w := boxZ_add_k hls
  exact add_left_cancel (show I 0 t + _ = _ from by
    rw [add, ← add 0 b (b + t), h, add_comm])

end

/-! ## Directions -/

def UnitVec (v : KV 2) := v ⬝ᵥ v = 1

theorem coord_sq (v : KV 2) (i : Fin 2) : (v i) ^ 2 ≤ v ⬝ᵥ v := by
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _)

theorem coord_disk {v : KV 2} {r : K} (hr : 0 ≤ r) (hv : v ∈ disk r) (i) : |v i| ≤ r :=
  (sq_le_sq₀ (abs_nonneg _) hr).mp ((sq_abs _).trans_le ((coord_sq v i).trans hv))

theorem UnitVec.bound {v : KV 2} (h : UnitVec v) (i) : |v i| ≤ 1 :=
  coord_disk zero_le_one (le_of_eq (h.trans (one_pow _).symm)) i

theorem UnitVec.limited {v : KV 2} (h : UnitVec v) : Limited v :=
  limited_pi_iff.mpr fun i => .of_bound (r := 1) ((h.bound i).trans_eq (map_one _).symm)

theorem omega_unit (θ) : UnitVec (omega θ) := by
  simp [UnitVec, dotProduct, omega, Fin.sum_univ_two, ← sq]
  rw [add_comm, K.sin_sq_add_cos_sq]

theorem omega_int (θ : K) {z : K} (hz : IntK z) :
    omega (θ + 2 * K.pi * z) = omega θ := by
  have hc := congrArg KC.re hz.wave_eq_one
  have hs := congrArg KC.im hz.wave_eq_one
  simp [KC.wave] at hc hs
  rw [omega, omega, K.cos_add, K.sin_add, hc, hs]
  simp

theorem omega_diff (x y : K) (i) : |omega x i - omega y i| ≤ |x - y| := by
  fin_cases i
  · exact x.abs_cos_sub_cos_le y
  · exact x.abs_sin_sub_sin_le y

theorem UnitVec.angle [IntegrationTheory] {v : KV 2} (h : UnitVec v) :
    ∃ θ, omega θ = v := by
  have hm : v 0 ∈ uIcc (K.cos K.pi) (K.cos 0) := by
    rw [K.cos_pi, K.cos_zero, uIcc_of_le (by norm_num : (-1 : K) ≤ 1)]
    exact abs_le.mp (h.bound 0)
  obtain ⟨θ, _, hθ⟩ := intermediate_valueZ (by zread) hm
  rw [UnitVec, dotProduct, Fin.sum_univ_two, ← hθ, ← sq, ← sq] at h
  have hs : K.sin θ ^2 = v 1 ^2 := by linarith [θ.sin_sq_add_cos_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hs|hs
  · exact ⟨θ, by rw [omega, hθ, hs]; funext i; fin_cases i <;> rfl⟩
  · exact ⟨-θ, by rw [omega, K.cos_neg, K.sin_neg, hθ, hs, neg_neg]; funext i; fin_cases i <;> rfl⟩

def rot (v : KV 2) : KV 2 := ![-v 1, v 0]

theorem rot_omega (θ) : rot (omega θ) = normal θ := rfl

theorem rot_rot (v) : rot (rot v) = -v := by
  funext i; fin_cases i <;> rfl

theorem rot_sub (v w) : rot (v - w) = rot v - rot w := by
  funext i; fin_cases i <;> simp [rot]
  abel

theorem rot_smul (c : K) (v) : rot (c • v) = c • rot v := by
  funext i; fin_cases i <;> simp [rot]

theorem UnitVec.rot {v : KV 2} (h : UnitVec v) : UnitVec (rot v) := by
  simp [UnitVec, dotProduct, Fin.sum_univ_two, Two.rot]
  rw [add_comm]
  simpa [UnitVec, dotProduct, Fin.sum_univ_two] using h

/-! ## The packet -/

namespace Packet

def bump (x : K) : K :=
  K.smoothTransition (2 + 2 * x) * K.smoothTransition (2 - 2 * x)

theorem bump_nonneg (x : K) : 0 ≤ bump x :=
  mul_nonneg (K.smoothTransition.nonneg _) (K.smoothTransition.nonneg _)

theorem bump_bound {x : K} (h : bump x ≠ 0) : |x| ≤ 1 := by
  rw [abs_le]
  constructor
  · by_contra! he
    exact left_ne_zero_of_mul h (K.smoothTransition.zero_of_nonpos (by linarith))
  · by_contra! he
    exact right_ne_zero_of_mul h (K.smoothTransition.zero_of_nonpos (by linarith))

theorem bump_one {x : K} (h : |x| ≤ 1 / 2) : bump x = 1 := by
  obtain ⟨_, _⟩ := abs_le.mp h
  rw [bump, K.smoothTransition.one_of_one_le (by linarith),
    K.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem bump_price (x) : Price 0 (bump x) :=
  ((Price.smoothTransition _).mul (Price.smoothTransition _)).mono (by norm_num)

theorem bump_hol [ElemTheory] (x) : Hol bump (disc 0 x) := by
  refine ((hol_smoothTransition (2 + 2 * x)).comp
    ((Hol.const (2 : K)).add ((Hol.const (2 : K)).mul .id)) ?_).mul
    ((hol_smoothTransition (2 - 2 * x)).comp
      ((Hol.const (2 : K)).sub ((Hol.const (2 : K)).mul .id)) ?_)
  · intro y hy
    rw [mem_disc, add_sub_add_left_eq_sub, ← mul_sub]
    zprice [hy]
  · intro y hy
    rw [mem_disc, sub_sub_sub_cancel_left, ← mul_sub]
    zprice [hy]

def seed (r : K) (w : KV 2) (θ : K) :=
  bump (r * (omega θ 0 - w 0)) * bump (r * (omega θ 1 - w 1))

def mass (r : K) (w : KV 2) := integralZ circle (seed r w)

def density (r : K) (w : KV 2) (θ : K) := (mass r w)⁻¹ * seed r w θ

variable {r : K} {w : KV 2}

theorem periodic_int (r w θ) {z : K} (hz : IntK z) :
    density r w (θ + 2 * K.pi * z) = density r w θ := by
  unfold density seed
  rw [omega_int θ hz]

theorem seed_nonneg (r w θ) : 0 ≤ seed r w θ :=
  mul_nonneg (bump_nonneg _) (bump_nonneg _)

theorem supp {θ} (h : density r w θ ≠ 0) (j) :
    |r * (omega θ j - w j)| ≤ 1 := by
  have hb := right_ne_zero_of_mul h
  fin_cases j
  · exact bump_bound (left_ne_zero_of_mul hb)
  · exact bump_bound (right_ne_zero_of_mul hb)

theorem seed_joint :
    Lifts (fun p : (K × KV 2) × K => seed p.1.1 p.1.2 p.2) := by
  unfold seed omega bump
  zread

theorem seed_lifts (r w) : Lifts (seed r w) :=
  lifts_snd (f := fun p : K × KV 2 => seed p.1 p.2) (a := (r, w)) (u := univ)
    (seed_joint.mono (subset_univ _)) trivial

theorem seed_reg [ElemTheory] {T : ℝ} (hT : 0 ≤ T)
    (hr : Price (-T) r) (w) : Reg T 0 univ (seed r w) := by
  refine Reg.of_stable stable_univ (seed_lifts r w) ?_
    (fun _ _ => ((bump_price _).mul (bump_price _)).mono (by norm_num))
  intro x _
  have each i : Hol (fun θ => bump (r * (omega θ i - w i))) (disc T x) := by
    refine (bump_hol (r * (omega x i - w i))).comp ((Hol.const r).mul
      ((((reg_omega.thin hT).apply i).hol trivial).sub (.const _))) ?_
    intro y hy
    rw [mem_disc, ← mul_sub, sub_sub_sub_cancel_right]
    have : High T (omega y i - omega x i) := (mem_disc.mp hy).of_abs_le (omega_diff _ _ _)
    zprice [this, hr]
  exact (each 0).mul (each 1)

variable [GenericTheory] [IntegrationTheory]

theorem mass_min (hr : 1 / 2 ≤ r) (hw : UnitVec w) :
    1 / (2 * r) ≤ mass r w := by
  obtain ⟨θ, hθ⟩ := hw.angle
  let c := 1 / (2 * r)
  let b := 2 * K.pi
  have hr0 : 0 < r := by linarith
  have hc : 0 ≤ c := by unfold c; positivity
  have hcb : c ≤ b := by
    have : c ≤ 1 := (div_le_one (by positivity : 0 < 2 * r)).mpr (by linarith)
    unfold b; linarith [one_le_piK]
  have hper : Function.Periodic (seed r w) (2 * K.pi) := by
    intro x
    unfold seed
    rw [show omega (x + 2 * K.pi) = omega x from by simpa using omega_int x IntK.one]
  rw [mass, ← circle_translate (seed_lifts r w) hper θ]
  let f := fun x => seed r w (x + θ)
  have hl {s} : LiftsOn f s :=
    (seed_lifts r w).comp (LiftsOn.id.add (.const θ)) (mapsTo_univ _ _)
  change c ≤ integralZ (boxZ 0 b) f
  let : (boxZ c b).Pos := boxZ_pos_of_le (fun _ => hcb)
  have hbig : 0 ≤ integralZ (boxZ c b) f :=
    integralZ_nonneg hl.integrableZ (fun _ _ => seed_nonneg ..)
  rw [← boxZ_add_k (b := c) hl]
  refine le_trans ?_ (le_add_of_nonneg_right hbig)
  have e : c = ∫ᶻ _ in (0:K)..c, (1:K) := by
    rw [integralZ_const, boxZ_mass_k, smul_eq_mul, sub_zero, mul_one]
  refine le_of_eq (e.trans (integralZ_congr ?_))
  intro x hx
  rw [boxZ_set_k, uIcc_of_le hc] at hx
  have hb (i) : bump (r * (omega (x + θ) i - w i)) = 1 := by
    rw [← hθ]
    apply bump_one
    rw [abs_mul, abs_of_pos hr0]
    have hd := omega_diff (x + θ) θ i
    rw [add_sub_cancel_right, abs_of_nonneg hx.1] at hd
    refine (mul_le_mul_of_nonneg_left (hd.trans hx.2) hr0.le).trans_eq ?_
    unfold c; field_simp
  unfold f seed
  rw [hb, hb, mul_one]

theorem mass_pos (hr : 1 / 2 ≤ r) (hw : UnitVec w) : 0 < mass r w :=
  (mass_min hr hw).trans_lt' (by
    have : 0 < r := by linarith
    positivity)

theorem nonneg (hr : 1 / 2 ≤ r) (hw : UnitVec w) (θ) : 0 ≤ density r w θ :=
  mul_nonneg (inv_nonneg.mpr (mass_pos hr hw).le) (seed_nonneg ..)

theorem integral (hr : 1 / 2 ≤ r) (hw : UnitVec w) :
    integralZ circle (density r w) = 1 := by
  unfold density
  rw [integralZ_const_mul]
  exact inv_mul_cancel₀ (mass_pos hr hw).ne'

theorem reg [ElemTheory] {T : ℝ} (hT : 0 ≤ T)
    (hr : 1 / 2 ≤ r) (hw : UnitVec w) (hp : Price (-T) r) :
    Reg T (-T) univ (density r w) := by
  have : Price (-T) (mass r w)⁻¹ := by
    have hle : (mass r w)⁻¹ ≤ 2 * r := by
      have : 0 < r := by linarith
      rw [inv_le_comm₀ (mass_pos hr hw) (by positivity)]
      simpa only [one_div] using mass_min hr hw
    exact Price.of_le (by zprice [hp]) (inv_nonneg.mpr (mass_pos hr hw).le) hle
  exact (Reg.const this).mulr (seed_reg hT hp w)

theorem joint :
    LiftsOn (fun p : (K × KV 2) × K => density p.1.1 p.1.2 p.2)
      {p | 1 / 2 ≤ p.1.1 ∧ UnitVec p.1.2} := by
  have hm : Lifts (fun p : K × KV 2 => mass p.1 p.2) :=
    LiftsOn.integralZ_finite (seed_joint.mono (subset_univ _))
  exact ((hm.comp LiftsOn.id.fst (mapsTo_univ _ _)).inv
    (fun _ h => (mass_pos h.1 h.2).ne')).mul (seed_joint.mono (subset_univ _))

end Packet

/-! ## Shifted mode geometry -/

def shift : KV 2 := ![1 / 2, 0]
def freq (m : KV 2) := m + shift
def size (m : KV 2) : K := K.sqrt (freq m ⬝ᵥ freq m)
def dir (m) := (size m)⁻¹ • freq m

def sign (e : Bool) : K := if e then 1 else -1
def center (m) (e : Bool) := (-sign e) • rot (dir m)
def offset (m) (e : Bool) (θ) :=
  (sign e * size m) • rot (omega θ - center m e)

variable {m : KV 2}

@[simp] theorem abs_sign (e) : |sign e| = 1 := by cases e <;> simp [sign]

theorem price_sign (e) : Price 0 (sign e) := by cases e; exact Price.one.neg; exact .one

theorem sign_sq (e) : sign e ^ 2 = 1 := by rw [← sq_abs, abs_sign, one_pow]

theorem sq_size (m) : size m ^2 = freq m ⬝ᵥ freq m :=
  K.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem size_bound (hm : CartInt m) : 1 / 2 ≤ size m := by
  have h : |freq m 0| ≤ size m :=
    coord_disk (K.sqrt_nonneg _) (le_of_eq (sq_size m).symm) 0
  change |m 0 + 1 / 2| ≤ _ at h
  rw [abs_le] at h
  rcases lt_or_ge (m 0) 0 with h0 | h0
  · have := (cartInt_k.mp (cartInt_pi.mp hm 0)).add_one_le .zero h0
    linarith [h.1]
  · linarith [h.2]

theorem size_pos (hm : CartInt m) : 0 < size m := lt_of_lt_of_le (by norm_num) (size_bound hm)

theorem size_dir (hm : CartInt m) : size m • dir m = freq m :=
  smul_inv_smul₀ (size_pos hm).ne' _

theorem unit_dir (hm : CartInt m) : UnitVec (dir m) := by
  rw [UnitVec, dir, smul_dotProduct, dotProduct_smul, ← sq_size, smul_eq_mul, smul_eq_mul]
  have := size_pos hm
  field_simp

theorem unit_center (hm : CartInt m) (e) : UnitVec (center m e) := by
  have h := (unit_dir hm).rot
  unfold UnitVec at *
  rw [center, smul_dotProduct, dotProduct_smul, h, smul_eq_mul, smul_eq_mul, mul_one,
    ← pow_two, neg_sq, sign_sq]

theorem offset_add (hm : CartInt m) (e θ) :
    freq m + offset m e θ = (sign e * size m) • normal θ := by
  have hc : (sign e * size m) • rot (center m e) = freq m := by
    rw [center, rot_smul, rot_rot, neg_smul_neg, smul_smul, mul_right_comm,
      ← pow_two, sign_sq, one_mul, size_dir hm]
  rw [offset, rot_sub, smul_sub, hc, rot_omega, add_sub_cancel]

theorem price_shift : Price 0 shift := by
  intro i; fin_cases i
  · change Price 0 ((1:K) / 2); zprice []
  · exact .zero

theorem price_freq {T : ℝ} (hT : 0 ≤ T) (hm : Price (-T) m) : Price (-T) (freq m) :=
  hm.add (price_shift.mono (by linarith))

theorem price_size {T : ℝ} (hT : 0 ≤ T) (hm : Price (-T) m) : Price (-T) (size m) := by
  unfold size
  zprice [price_freq hT hm]

theorem lifts_freq : Lifts freq := by unfold freq; zread
theorem lifts_size : Lifts size := by unfold size dotProduct; zread [lifts_freq]
theorem lifts_dir : LiftsOn dir gridZ.set :=
  ((lifts_size.mono (subset_univ _)).inv (fun _ h => (size_pos h).ne')).smul
    (lifts_freq.mono (subset_univ _))

theorem lifts_center (e) : LiftsOn (fun m => center m e) gridZ.set := by
  unfold center rot; zread [lifts_dir]

/-! ## Scale -/

structure Scale (s : K) : Prop where
  pos : 0 < s
  bound : s ≤ 1
  exact_price : ExactPrice 0 s

theorem scale_real {s : ℝ} (hs : 0 < s) (hb : s ≤ 1) : Scale (K.real s) where
  pos := by simpa using K.real_strictMono hs
  bound := by simpa using K.real_strictMono.monotone hb
  exact_price := .real hs.ne'

def sharp (s : K) (m) := size m / s

def pack (s : K) (m e) := Packet.density (sharp s m) (center m e)

namespace Scale

variable {s : K}

theorem limited (hs : Scale s) : Limited s :=
  Limited.one.of_le hs.pos.le hs.bound

theorem sharp_le' (hs : Scale s) (hm : CartInt m) : 1 / 2 ≤ sharp s m :=
  (size_bound hm).trans (le_div_self (size_pos hm).le hs.pos hs.bound)

theorem sharp_price (hs : Scale s) {T : ℝ} (hT : 0 ≤ T)
    (h : Price (-T) m) : Price (-T) (sharp s m) := by
  unfold sharp; zprice [hs.exact_price, price_size hT h]

theorem pack_bound (hs : Scale s) (hm : CartInt m)
    {e θ} (hp : pack s m e θ ≠ 0) :
    (∀ i, |offset m e θ i| ≤ s) ∧ (∀ i, |omega θ i - center m e i| ≤ 2 * s) := by
  have h (i) : size m * |omega θ i - center m e i| ≤ s := by
    have b := Packet.supp hp i
    rw [sharp, abs_mul, abs_div, abs_of_pos (size_pos hm), abs_of_pos hs.pos,
      div_mul_eq_mul_div, div_le_one hs.pos] at b
    exact b
  constructor
  · intro i
    rw [offset, Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul, abs_sign, one_mul,
      abs_of_pos (size_pos hm)]
    fin_cases i
    · change size m * |-(omega θ 1 - center m e 1)| ≤ s
      rw [abs_neg]; exact h 1
    · exact h 0
  · intro i
    linarith [h i, mul_le_mul_of_nonneg_right (size_bound hm)
      (abs_nonneg (omega θ i - center m e i))]

theorem lifts_sharp (hs : Scale s) : Lifts (sharp s) := by
  unfold sharp; zread [lifts_size]; exact hs.pos.ne'

variable [GenericTheory] [IntegrationTheory]

theorem pack_nonneg (hs : Scale s) (hm : CartInt m) (e θ) : 0 ≤ pack s m e θ :=
  Packet.nonneg (hs.sharp_le' hm) (unit_center hm e) θ

theorem pack_mass (hs : Scale s) (hm : CartInt m) (e) :
    integralZ circle (pack s m e) = 1 :=
  Packet.integral (hs.sharp_le' hm) (unit_center hm e)

theorem pack_joint (hs : Scale s) (e) :
    LiftsOn (fun p : KV 2 × K => pack s p.1 e p.2) (gridZ.set ×ˢ univ) := by
  refine Packet.joint.comp (f := fun p : KV 2 × K => ((sharp s p.1, center p.1 e), p.2))
    ?_ (fun _ h => ⟨hs.sharp_le' h.1, unit_center h.1 e⟩)
  zread [hs.lifts_sharp, lifts_center e]
  exact fun _ h => h.1

theorem pack_lifts (hs : Scale s) (hm : CartInt m) (e) : Lifts (pack s m e) :=
  lifts_snd (f := fun m => pack s m e) (hs.pack_joint e) hm

theorem pack_reg [ElemTheory] (hs : Scale s) (hm : CartInt m) {T : ℝ} (hT : 0 ≤ T)
    (h : Price (-T) m) (e) : Reg T (-T) univ (pack s m e) :=
  Packet.reg hT (hs.sharp_le' hm) (unit_center hm e) (hs.sharp_price hT h)

end Scale

end

/-!
# Envelopes and perturbed synthesis

Each column of our eventual parametrix matrix has Fourier output
given by a mode times adjacency (identity plus an envelope).
Here we define the envelopes from angular errors, establish small
solvable perturbation and obtain the perturbed synthesis identity on
the whole torus, using exact lattice Fourier inversion.
-/

section
open ZoomCalc
open scoped Matrix
open Set Two.Bracket
open scoped ContDiff

/-! ## Some synthesis manipulations -/

section
variable [Zoom]

theorem lifts_wave_joint : Lifts (fun p : KV 2 × KV 2 => waveZ p.1 p.2) := by
  simp only [wave_dot, dotProduct]
  zread

variable [GenericTheory] [IntegrationTheory] {Y R : Type} [Reps Y R] {μ : MeasureZ Y}
  [μ.Finite] {F : Y → KV 2 → KC}

theorem coeff_integral
    (hl : LiftsOn (fun p : Y × KV 2 => F p.1 p.2) (μ.set ×ˢ unitZ.set)) (k) :
    fourierCoeffZ (fun x => ∫ᶻ y, F y x ∂μ) k =
      ∫ᶻ y, fourierCoeffZ (F y) k ∂μ := by
  simp only [fourierCoeffZ_apply, smul_eq_mul, ← Grid.integralZ_cmul]
  symm
  apply integralZ_swap_finite
  exact (lifts_wave_joint.comp ((LiftsOn.const (-k)).pair LiftsOn.id.snd)
    (mapsTo_univ _ _)).mul hl

theorem decay_average [FourierTheory] [μ.Pos] {r : Y → K} {c}
    (hr : LiftsOn r μ.set) (h0 : ∀ y ∈ μ.set, 0 ≤ r y) (h1 : integralZ μ r = 1)
    (hF : LiftsOn (fun p : Y × KV 2 => F p.1 p.2) (μ.set ×ˢ unitZ.set))
    (hd : ∀ y ∈ μ.set, r y ≠ 0 → Decay c (F y)) :
    Decay c (fun x => ∫ᶻ y, KC.ofK (r y) * F y x ∂μ) := by
  have hr' : LiftsOn (fun y => KC.ofK (r y)) μ.set := by zread [hr]
  have e (k) : fourierCoeffZ (fun x => ∫ᶻ y, KC.ofK (r y) * F y x ∂μ) k =
      ∫ᶻ y, KC.ofK (r y) * fourierCoeffZ (F y) k ∂μ := by
    rw [coeff_integral (F := fun y x => KC.ofK (r y) * F y x)
      ((hr'.comp LiftsOn.id.fst (fun _ h => h.1)).mul hF)]
    exact integralZ_congr fun _ _ => fourierCoeffZ_smul ..
  constructor
  · intro k hk hn
    rw [e] at hn
    by_contra h
    refine hn ((integralZ_congr ?_).trans (integralZ_zero _))
    intro y hy
    dsimp only
    by_cases hz : r y = 0
    · rw [hz, KC.ofK_zero, zero_mul]
    have : fourierCoeffZ (F y) k = 0 :=
      by_contra fun hh => h ((hd y hy hz).localizes hk hh)
    rw [this, mul_zero]
  · intro k hk
    rw [e]
    have hg := hr'.mul (liftsOn_fourierCoeffZ (f := F) hF (.const k))
    have hg' : LiftsOn (fun y => (KC.ofK (r y) * fourierCoeffZ (F y) k).abs) μ.set := by
      zread [hg]
    refine (norm_integralZ_le_integralZ_norm hg.integrableZ).trans
      ((integralZ_mono hg'.integrableZ
        (hr.mul (LiftsOn.const (c * Grid.tail k))).integrableZ ?_).trans ?_)
    · intro y hy
      rw [KC.abs_mul, KC.abs_ofK, abs_of_nonneg (h0 y hy)]
      by_cases hz : r y = 0
      · rw [hz, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left ((hd y hy hz).bound hk) (h0 y hy)
    · rw [integralZ_mul_const, h1, one_mul]

end

section
variable [Zoom]

theorem decay_plus {f g : KV 2 → KC} {c}
    (hf : Decay (c / 2) f) (hg : Decay (c / 2) g) :
    Decay c (fun x => f x + g x) where
  localizes {k} hk hn := by
    rw [fourierCoeffZ_add] at hn
    by_cases h : fourierCoeffZ f k = 0
    · rw [h, zero_add] at hn; exact hg.localizes hk hn
    exact hf.localizes hk h
  bound hk := by
    rw [fourierCoeffZ_add]
    apply (KC.abs_add_le _ _).trans
    linarith [hf.bound hk, hg.bound hk]

/-! ## The envelope for one channel pair -/

def piece (s : K) (a : Amp) (b : Obs) (e : Bool) (m : KV 2) (θ : K) :=
  term a b s (offset m e θ) (omega θ) (dir m) (center m e)

def part (s : K) (a : Amp) (b : Obs) (e : Bool) (m x : KV 2) :=
  ∫ᶻ θ, KC.ofK (pack s m e θ) * piece s a b e m θ x ∂circle

def envelope (s : K) (a : Bool → Amp) (b : Obs) (m x : KV 2) :=
  ∑ e, part s (a e) b e m x

theorem amp_joint [TransferTheory] {a : Amp} (ha : ContDiff ℝ ∞ a) :
    LiftsOn (fun m => amp a (dir m)) gridZ.set :=
  (reg_std ha).lifts.comp lifts_dir (fun _ hm => (unit_dir hm).limited)

theorem envelope_periodic [TransferTheory] (s a b m) : PeriodicZ (envelope s a b m) := by
  intro x z hz
  unfold envelope part piece
  refine Finset.sum_congr rfl fun e _ => integralZ_congr ?_
  intro θ _
  dsimp only
  rw [term_periodic _ _ _ _ _ _ _ _ z hz]

end

section
variable {X A B C D X' A' B' C' D' : Type}
  [Reps X X'] [Reps A A'] [Reps B B'] [Reps C C'] [Reps D D']
  {s : Set X} {u : X → A} {v : X → B} {w : X → C}

-- Curried versions avoid defeq work on large expressions.

theorem lift₂ (f : A → B → D) {t}
    (hf : LiftsOn (fun p : A × B => f p.1 p.2) t)
    (hu : LiftsOn u s) (hv : LiftsOn v s) (hm : MapsTo (fun x => (u x, v x)) s t) :
    LiftsOn (fun x => f (u x) (v x)) s :=
  hf.comp (hu.pair hv) hm

theorem lift₃ (f : A → B → C → D) {t}
    (hf : LiftsOn (fun p : A × B × C => f p.1 p.2.1 p.2.2) t)
    (hu : LiftsOn u s) (hv : LiftsOn v s) (hw : LiftsOn w s)
    (hm : MapsTo (fun x => (u x, v x, w x)) s t) :
    LiftsOn (fun x => f (u x) (v x) (w x)) s :=
  hf.comp (hu.pair (hv.pair hw)) hm

end

section
variable [Zoom]
variable [TransferTheory] [ElemTheory] [ArcTheory]
  {a : Amp} {b : Obs} {s : K}

/-- All frequencies, angles and spatial points. We use global lifting
of the complex wave even off the packet support. -/
theorem piece_joint (hs : Scale s) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (e) :
    LiftsOn (fun p : KV 2 × K × KV 2 => piece s a b e p.1 p.2.1 p.2.2)
      (gridZ.set ×ˢ univ) := by
  let D : Set (KV 2 × K × KV 2) := gridZ.set ×ˢ univ
  have ht : LiftsOn (fun p => tile p.2.2) D := by zread [reg_tile.lifts]
  have ho : LiftsOn (fun p => omega p.2.1) D := by zread [reg_omega.lifts]
  have hf : LiftsOn (fun p => offset p.1 e p.2.1) D := by
    unfold offset rot
    zread [lifts_size, lifts_center e, reg_omega.lifts]
    exact fun _ h => h.1
  have hc := (lifts_center e).comp (U := D) LiftsOn.id.fst (fun _ h => h.1)
  unfold piece term
  refine ((amp_joint ha).comp LiftsOn.id.fst (fun _ h => h.1)).ofK.mul ?_
  refine ((lifts_wave_joint.comp (hf.pair ht) (mapsTo_univ _ _)).mul
    ((reg_std hb).lifts.comp (((LiftsOn.const s).smul ht).pair ho) ?_).ofK).sub
    ((reg_std hb).lifts.comp ((LiftsOn.const 0).pair hc) ?_).ofK
  · exact fun _ _ => limited_prod_iff.mpr
      ⟨hs.limited.smul (tile_limited _), omega_limited _⟩
  · exact fun _ h => limited_prod_iff.mpr ⟨.zero, (unit_center h.1 e).limited⟩

variable [GenericTheory] [IntegrationTheory]

theorem part_joint (hs : Scale s) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (e) :
    LiftsOn (fun p : KV 2 × KV 2 => part s a b e p.1 p.2) (gridZ.set ×ˢ univ) := by
  let D : Set ((KV 2 × KV 2) × K) := (gridZ.set ×ˢ univ) ×ˢ circle.set
  have hp : LiftsOn (fun p => pack s p.1.1 e p.2) D :=
    lift₂ (fun m => pack s m e) (hs.pack_joint e) LiftsOn.id.fst.fst LiftsOn.id.snd
      (fun _ h => ⟨h.1.1, trivial⟩)
  have hf : LiftsOn (fun p => piece s a b e p.1.1 p.2 p.1.2) D :=
    lift₃ _ (piece_joint hs ha hb e) LiftsOn.id.fst.fst LiftsOn.id.snd LiftsOn.id.fst.snd
      (fun _ h => ⟨h.1.1, trivial⟩)
  unfold part
  exact LiftsOn.integralZ_finite (hp.ofK.mul hf)

theorem envelope_joint {a : Bool → Amp} (hs : Scale s) (ha : ∀ e, ContDiff ℝ ∞ (a e))
    (hb : ContDiff ℝ ∞ b) :
    LiftsOn (fun p : KV 2 × KV 2 => envelope s a b p.1 p.2) (gridZ.set ×ˢ univ) := by
  unfold envelope
  exact LiftsOn.sum fun e _ => part_joint hs (ha e) hb e

end

section
variable [TransferTheory] [ElemTheory] [ArcTheory]
  [GenericTheory] [IntegrationTheory] [FourierTheory] {b : Obs}

open Filter Topology

theorem small_part {a : Amp} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {c : ℝ} (hc : 0 < c) (e : Bool) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ [Zoom], Scale (K.real t) →
      ∀ m, CartInt m → Decay (K.real c) (part (K.real t) a b e m) := by
  obtain ⟨δ, hδ, h⟩ := Bracket.small ha hb hc
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (half_pos hδ))] with t ht
  intro _ hs m hm
  let : circle.Pos := circle_pos
  unfold part
  refine decay_average ((hs.pack_lifts hm e).mono (subset_univ _))
    (fun θ _ => hs.pack_nonneg hm e θ) (hs.pack_mass hm e) ?_ ?_
  · exact lift₃ _ (piece_joint hs ha hb e) (LiftsOn.const m) LiftsOn.id.fst LiftsOn.id.snd
      (fun _ _ => ⟨hm, trivial⟩)
  · intro θ _ hp
    obtain ⟨hν, hu⟩ := hs.pack_bound hm hp
    have ht' : K.real t ≤ K.real δ / 2 := by
      simpa only [map_div₀, map_ofNat] using K.real_strictMono.monotone (show t ≤ δ / 2 from ht)
    have hle : K.real t ≤ K.real δ := by linarith [hs.pos]
    exact h _ _ _ _ _ ((abs_of_pos hs.pos).trans_le hle)
      (fun i => (hν i).trans hle) (fun i => (hu i).trans (by linarith))
      (unit_dir hm).bound (unit_center hm e).bound

theorem small_envelope {a : Bool → Amp} (ha : ∀ e, ContDiff ℝ ∞ (a e))
    (hb : ContDiff ℝ ∞ b) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ [Zoom], Scale (K.real t) →
      ∀ m, CartInt m → Decay (K.real c) (envelope (K.real t) a b m) := by
  filter_upwards [eventually_all.mpr fun e => small_part (ha e) hb (half_pos hc) e] with t ht
  intro _ hs m hm
  have h := fun e => ht e hs m hm
  simp only [map_div₀, map_ofNat] at h
  unfold envelope
  simp only [Fintype.sum_bool]
  exact decay_plus (h _) (h _)

end

/-! ## Synthesis by a batch of coefficients -/

section
variable [Zoom] {ι : Type} {T k : ℝ}

structure Batch (ι : Type) (T k : ℝ) where
  z : Grid.Data ι
  band : Grid.Band T k z

namespace Batch
variable [Fintype ι]

def mix (B : Batch ι T k) (f : ι → KV 2 → KC) : KC :=
  ∑ i, ∫ᶻ m, B.z i m * f i m ∂gridZ

variable (B : Batch ι T k)

theorem congr {f g : ι → KV 2 → KC}
    (h : ∀ i m, CartInt m → f i m = g i m) : B.mix f = B.mix g :=
  Finset.sum_congr rfl fun i _ =>
    integralZ_congr (fun m hm => congrArg (B.z i m * ·) (h i m hm))

theorem mix_add (f g : ι → KV 2 → KC) :
    B.mix (fun i m => f i m + g i m) = B.mix f + B.mix g := by
  simp only [mix, mul_add, integralZ_add, Finset.sum_add_distrib]

theorem mix_sum {α : Type} (s : Finset α) (f : α → ι → KV 2 → KC) :
    B.mix (fun i m => ∑ j ∈ s, f j i m) = ∑ j ∈ s, B.mix (f j) := by
  simp only [mix, Finset.mul_sum, integralZ_sum]
  rw [Finset.sum_comm]

theorem mix_const_mul (c : KC) (f : ι → KV 2 → KC) :
    B.mix (fun i m => c * f i m) = c * B.mix f := by
  simp only [mix, mul_left_comm _ c, Grid.integralZ_cmul, Finset.mul_sum]

variable {X R : Type} [Reps X R] {F : ι → KV 2 → X → KC}

/-- Joint lifting in the mode and the output variable. -/
def Joint (F : ι → KV 2 → X → KC) :=
  ∀ i, LiftsOn (fun p : KV 2 × X => F i p.1 p.2) (gridZ.set ×ˢ univ)

variable [IntegrationTheory]

theorem mix_integral [GenericTheory] {μ : MeasureZ X} [μ.Finite]
    (hf : ∀ i, LiftsOn (fun p : KV 2 × X => F i p.1 p.2) (gridZ.set ×ˢ μ.set)) :
    B.mix (fun i m => integralZ μ (F i m)) =
      ∫ᶻ x, B.mix (fun i m => F i m x) ∂μ := by
  unfold mix
  rw [integralZ_sum]
  simp only [← Grid.integralZ_cmul]
  refine Finset.sum_congr rfl fun i _ => integralZ_swap ?_ ?_
  · exact ((B.band.lifts i).comp LiftsOn.id.fst (fun _ h => h.1)).mul (hf i)
  · obtain ⟨a, b, _, _, h⟩ := Grid.big_box (-T)
    exact ⟨_, (gridBoxZ a b).compact_set.prod μ.compact_set, fun _ h => ⟨h.1.1, h.2⟩,
      fun p hp hn => ⟨h _ hp.1 (B.band.supp i hp.1 (left_ne_zero_of_mul hn)), hp.2⟩⟩

theorem mix_lifts [GenericTheory] (hf : Joint F) :
    Lifts (fun x => B.mix (fun i m => F i m x)) := by
  unfold mix
  refine LiftsOn.sum fun i _ => LiftsOn.integralZ ?_ ?_
  · exact ((B.band.lifts i).comp LiftsOn.id.snd (fun _ h => h.2)).mul
      (lift₂ (F i) (hf i) LiftsOn.id.snd LiftsOn.id.fst (fun _ h => ⟨h.2, h.1⟩))
  · obtain ⟨a, b, _, _, h⟩ := Grid.big_box (-T)
    exact ⟨_, (gridBoxZ a b).compact_set, fun _ h => h.1, fun _ _ _ hm hn =>
      h _ hm (B.band.supp i hm (left_ne_zero_of_mul hn))⟩

omit [Fintype ι] in
theorem integrable_term (hf : Joint F) (i : ι) (x) :
    IntegrableZ (fun m => B.z i m * F i m x) gridZ :=
  ((B.band.lifts i).mul (lift₂ (F i) (hf i) LiftsOn.id (LiftsOn.const x)
    (fun _ h => ⟨h, trivial⟩))).integrable_gridZ
      ⟨-T, fun _ hm hn => B.band.supp i hm (left_ne_zero_of_mul hn)⟩

variable [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X] {p : ℝ}

def Fields (T p : ℝ) (F : ι → KV 2 → X → KC) :=
  Joint F ∧ ∀ i m, CartInt m → Price (-T) m → Reg T p univ (F i m)

variable [AddCommGroup R] [Module ℝ R] [RepsCart X R]

omit [Fintype ι] [IntegrationTheory] in
theorem reg_term (hf : Fields T p F) (i) {m} (hm : CartInt m) :
    Reg T (k + p) univ (fun x => B.z i m * F i m x) := by
  by_cases h : B.z i m = 0
  · simp only [h, zero_mul]; exact .zero
  exact (Reg.const (B.band.price i hm)).cmul (hf.2 i m hm (B.band.supp i hm h))

theorem mix_reg [GenericTheory] (hT : 0 ≤ T) (hf : Fields T p F) :
    Reg T (k + p - 2 * T) univ (fun x => B.mix (fun i m => F i m x)) := by
  apply Reg.of_stable stable_univ (B.mix_lifts hf.1)
  · intro x _
    exact Hol.sum fun i _ => hol_integralZ (fun _ hm => (B.reg_term hf i hm).hol trivial)
      (fun y _ => B.integrable_term hf.1 i y)
  · intro x _
    refine Price.sum fun i _ => ?_
    have h := price_gridZ (B.integrable_term hf.1 i x).lifts
      (fun _ hm => (B.reg_term hf i hm).price trivial)
      (fun _ hm hn => B.band.supp i hm (left_ne_zero_of_mul hn))
    have hc : Nat.card (Cart.Index (KV 2)) = 2 := by
      change Nat.card (Σ _ : Fin 2, Unit) = 2
      simp [Nat.card_eq_fintype_card]
    simpa only [hc, Nat.cast_ofNat, min_eq_left (neg_nonpos.mpr hT), mul_neg,
      ← sub_eq_add_neg] using h

theorem mix_dif [ArcTheory] (hf : Fields T p F) (x v) :
    HasDifZ (fun x => B.mix (fun i m => F i m x)) x v
      (B.mix (fun i m => difZ (F i m) x v)) := by
  refine HasDifZ.sum fun i _ =>
    (hasDifZ_integralZ_hol (μ := gridZ) (f := fun y m => B.z i m * F i m y)
      (fun _ hm => (B.reg_term hf i hm).hol trivial)
      (fun y _ => B.integrable_term hf.1 i y)
      (.disc T x) v).congr_value (integralZ_congr ?_)
  intro m hm
  by_cases h : B.z i m = 0
  · simp only [h, zero_mul]
    exact (HasDifZ.const _).difZ
  exact (((hf.2 i m hm (B.band.supp i hm h)).atZ trivial).hasDifZ v |>.linear
    (LinearMap.mulLeft K (B.z i m))).difZ

end Batch
end

/-! ## Perturbed Fourier synthesis -/

section
variable [Zoom] {ι : Type} [Fintype ι] {T k : ℝ}

theorem Batch.coeff [GenericTheory] [IntegrationTheory] (B : Batch ι T k)
    {F : ι → KV 2 → KV 2 → KC} (hf : Joint F) (m : KV 2) :
    fourierCoeffZ (fun x => B.mix (fun i n => F i n x)) m =
      B.mix (fun i n => fourierCoeffZ (F i n) m) := by
  rw [fourierCoeffZ_apply]
  simp only [smul_eq_mul, ← mix_const_mul]
  simp only [fourierCoeffZ_apply, smul_eq_mul]
  exact (B.mix_integral (F := fun i n x => waveZ (-m) x * F i n x)
    (fun i => (lift₂ waveZ lifts_wave_joint (LiftsOn.const (-m)) LiftsOn.id.snd
      (mapsTo_univ _ _)).mul ((hf i).mono (fun _ h => ⟨h.1, trivial⟩)))).symm

open Classical in
def ident {α : Type} (i j : α) : KC := if i = j then 1 else 0

variable [IntegrationTheory] [FourierTheory]

theorem Batch.mix_ident (B : Batch ι T k) (i : ι) {m : KV 2} (hm : CartInt m) :
    B.mix (fun j n => fourierCoeffZ (fun _ => ident i j) (m - n)) = B.z i m := by
  classical
  dsimp only [mix]
  rw [Finset.sum_eq_single i]
  · rw [gridZ_eq_single hm]
    · rw [fourierCoeffZ_const _ (hm.sub hm)]
      simp [ident]
    · intro n hn h
      rw [fourierCoeffZ_const _ (hm.sub hn), ite_eq_right (sub_ne_zero.mpr h.symm), mul_zero]
  · intro j _ h
    simp only [ident, ite_eq_right h.symm, fourierCoeffZ_zero, mul_zero, integralZ_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

variable [GenericTheory]

theorem synth (hT : 0 ≤ T)
    (g : Grid.Data ι)
    (gr : ∀ i, Reg T k univ (g i)) (gp : ∀ i, PeriodicZ (g i))
    (E : ι → ι → KV 2 → KV 2 → KC)
    (el : ∀ i, Batch.Joint (E i))
    (ep : ∀ i j n, CartInt n → PeriodicZ (E i j n))
    (ed : ∀ i j n, CartInt n → Decay (K.real (Grid.tiny ι)) (E i j n)) :
    ∃ B : Batch ι T k, ∀ i x,
      B.mix (fun j n => waveZ n x * (ident i j + E i j n x)) = g i x := by
  let H : Grid.Kernel ι := fun i j p => fourierCoeffZ (E i j p.2) (p.1 - p.2)
  let f : Grid.Data ι := fun i => fourierCoeffZ (g i)
  have hs : Grid.Small H := by
    refine ⟨fun i j => liftsOn_fourierCoeffZ (f := fun p => E i j p.2) ?_
      (LiftsOn.id.fst.sub LiftsOn.id.snd),
      fun i j {_ n} hm hn => (ed i j n hn).localizes (hm.sub hn),
      fun i j {_ n} hm hn => (ed i j n hn).bound (hm.sub hn)⟩
    exact lift₂ (E i j) (el i j) LiftsOn.id.fst.snd LiftsOn.id.snd
      (fun _ h => ⟨h.1.2, trivial⟩)
  have hf : Grid.Band T k f := {
    lifts i := (lifts_fourierCoeffZ (gr i).lifts).mono (subset_univ _)
    price i _ _ := price_fourierCoeffZ ((gr i).lifts.mono (subset_univ _))
      (fun _ _ => (gr i).price trivial) _
    supp i _ hm := (hol_iff_fourierCoeffZ (gr i).lifts (gp i)).mp
      (fun _ => (gr i).hol trivial) _ hm
  }
  obtain ⟨z, hz, he⟩ := Grid.solve hs hT hf
  let B : Batch ι T k := ⟨z, hz⟩
  refine ⟨B, fun i => ?_⟩
  let F (j n x) := waveZ n x * (ident i j + E i j n x)
  have hl : Batch.Joint F := fun j =>
    (lifts_wave_joint.mono (subset_univ _)).mul ((LiftsOn.const _).add (el i j))
  refine congrFun (fourierCoeffZ_inj (B.mix_lifts hl) ?_ (gr i).lifts (gp i) ?_)
  · intro x u hu
    refine B.congr (fun j n hn => ?_)
    rw [periodicZ_waveZ hn x u hu, ep i j n hn x u hu]
  · intro m hm
    have hd (j n) : fourierCoeffZ (F j n) m =
        fourierCoeffZ (fun _ => ident i j) (m - n) + H i j (m, n) :=
      (fourierCoeffZ_modulate (fun x => ident i j + E i j n x) n m).trans
        (fourierCoeffZ_add _ _ _)
    rw [B.coeff hl]
    simp_rw [hd]
    rw [B.mix_add, B.mix_ident i hm]
    refine Eq.trans ?_ (he i m hm)
    exact congrArg (z i m + ·) (Finset.sum_congr rfl
      (fun _ _ => integralZ_congr (fun _ _ => mul_comm _ _)))

end

end

/-!
# A local right inverse for elliptic ray synthesis

Given coefficients `b i`, synthesize the field with components

```
∫ b_i(q,ω) u(θ,impact q θ) dθ + ∑_j ∂[v_ij] Y_j(q)
```

(see `Realizable`). The ellipticity hypothesis `Splits` asks that
any target polarization can be obtained, at the center and on each
unit spatial Fourier direction, from the two nominal directions
and gauge derivatives.

We construct single-mode controls `beam`, `gauge`; each yields a
mode in the desired polarization up to the envelope error. The
previous synthesis lemma then yields a right inverse.
-/

open ZoomCalc
open scoped Matrix
open Set Two.Bracket
open scoped ContDiff

variable {ι κ : Type}

section
variable [Zoom]

open Classical in
def Splits [Fintype κ] (b : ι → Obs) (v : ι → κ → KV 2)
    (a : ι → Bool → Amp) (c : ι → κ → Amp) :=
  ∀ (i l : ι) (p : KV 2), UnitVec p →
    (∑ e, amp (a l e) p * obs (b i) (0, (-sign e) • rot p)) +
      (∑ j, amp (c l j) p * (p ⬝ᵥ v i j)) = if i = l then 1 else 0

def Realizable [Fintype κ] (r : K) (b : ι → Obs) (v : ι → κ → KV 2) :=
  ∀ ⦃T k : ℝ⦄ ⦃G : ι → KV 2 → K⦄, 0 ≤ T → (∀ i, Reg T k mild (G i)) →
  ∃ (u : Weight) (Y : κ → KV 2 → K),
    Profile T (k - 3 * T) u ∧ (∀ j, Reg T (k - 3 * T) univ (Y j)) ∧
    ∀ i q, q ∈ disk r →
      (∫ᶻ θ, obs (b i) (q, omega θ) * u (θ, impact q θ) ∂circle) +
        ∑ j, difZ (Y j) q (v i j) = G i q

variable {s : K} {m : KV 2} {T : ℝ}

/-! ## Line controls -/

def pulse (s : K) (a : Amp) (e : Bool) (m : KV 2) (z : K × K) :=
  KC.ofK (pack s m e z.1) * KC.ofK (amp a (dir m)) *
    KC.wave (sign e * sharp s m * z.2)

def ray (b : Obs) (q : KV 2) (u : K × K → KC) :=
  ∫ᶻ θ, KC.ofK (obs b (q, omega θ)) * u (θ, impact q θ) ∂circle

theorem pulse_wave (hs : Scale s) (hm : CartInt m) (e x θ) :
    KC.wave (sign e * sharp s m * impact (s • x) θ) =
      waveZ (freq m) x * waveZ (offset m e θ) x := by
  rw [← waveZ_add_left, offset_add hm, wave_dot, smul_dotProduct,
    dotProduct_comm (normal θ), impact, smul_dotProduct, smul_eq_mul, smul_eq_mul, sharp]
  have := hs.pos
  congr 1
  field_simp

theorem ray_pulse [GenericTheory] [IntegrationTheory]
    (hs : Scale s) (hm : CartInt m) {x : KV 2} (hx : tile x = x) (a b e) :
    ray b (s • x) (pulse s a e m) =
      waveZ (freq m) x * (KC.ofK (amp a (dir m) * obs b (0, center m e)) +
        part s a b e m x) := by
  let c := amp a (dir m) * obs b (0, center m e)
  have h : KC.ofK c = ∫ᶻ θ, KC.ofK c * KC.ofK (pack s m e θ) ∂circle := by
    have h : KC.ofK (integralZ circle (pack s m e)) =
        ∫ᶻ θ, KC.ofK (pack s m e θ) ∂circle :=
      map_integralZ _ _ (Algebra.linearMap K KC)
    rw [Grid.integralZ_cmul, ← h, hs.pack_mass hm, KC.ofK_one, mul_one]
  rw [h, part, ← integralZ_add, ← Grid.integralZ_cmul]
  refine integralZ_congr fun θ _ => ?_
  dsimp only [pulse, piece, term, c]
  rw [pulse_wave hs hm, hx, KC.ofK_mul]
  ring

def beam (s : K) (a : Bool → Amp) (m) (z) := ∑ e, pulse s (a e) e m z

theorem beam_periodic (s a m θ t) {z} (hz : IntK z) :
    beam s a m (θ + 2 * K.pi * z, t) = beam s a m (θ, t) := by
  simp only [beam, pulse, pack, Packet.periodic_int _ _ θ hz]

section
variable [GenericTheory] [IntegrationTheory]

theorem ray_beam (hs : Scale s) (hm : CartInt m)
    {x : KV 2} (hx : tile x = x) (a b) :
    ray b (s • x) (beam s a m) =
      waveZ (freq m) x * (KC.ofK (∑ e, amp (a e) (dir m) * obs b (0, center m e)) +
        envelope s a b m x) := by
  rw [KC.ofK_sum, envelope, ← Finset.sum_add_distrib, Finset.mul_sum]
  simp only [beam, ray, Finset.mul_sum, integralZ_sum]
  exact Finset.sum_congr rfl (fun _ _ => ray_pulse hs hm hx _ _ _)

variable [TransferTheory]

theorem beam_joint (hs : Scale s) {a : Bool → Amp} (ha : ∀ e, ContDiff ℝ ∞ (a e)) :
    LiftsOn (fun p : KV 2 × K × K => beam s a p.1 p.2) (gridZ.set ×ˢ univ) := by
  unfold beam pulse
  refine LiftsOn.sum fun e _ =>
    ((lift₂ (fun m => pack s m e) (hs.pack_joint e) LiftsOn.id.fst LiftsOn.id.snd.fst
      (fun _ h => ⟨h.1, trivial⟩)).ofK.mul
      ((amp_joint (ha e)).comp LiftsOn.id.fst (fun _ h => h.1)).ofK).mul ?_
  zread [hs.lifts_sharp]

theorem beam_fields [ElemTheory] (hs : Scale s)
    {a : ι → Bool → Amp} (ha : ∀ i e, ContDiff ℝ ∞ (a i e))
    (hT : 0 ≤ T) :
    Batch.Fields T (-T) (fun i => beam s (a i)) := by
  refine ⟨fun i => beam_joint hs (ha i), fun i m hm hp => ?_⟩
  unfold beam pulse
  refine Reg.sum fun e _ => ?_
  have h₁ : Reg T (-T) univ (fun z : K × K => pack s m e z.1) :=
    (hs.pack_reg hm hT hp e).pre LiftsOn.id.fst (fun _ _ => Hol.id.fst)
      (fun _ _ _ h => (mem_disc.mp h).fst) (mapsTo_univ _ _)
  have h₂ : Reg T 0 univ (fun z : K × K => KC.wave (sign e * sharp s m * z.2)) := by
    refine Reg.wave.pre (by zread) (fun _ _ => (Hol.const _).mul Hol.id.snd) ?_ (mapsTo_univ _ _)
    intro z _ y hy
    rw [mem_disc, ← mul_sub]
    have : High T (y.2 - z.2) := (mem_disc.mp hy).snd
    zprice [this, price_sign e, hs.sharp_price hT hp]
  exact ((h₁.ofK.cmul (Reg.const ((reg_std (ha i e)).price (unit_dir hm).limited)).ofK).cmul
    h₂).mono (by simp)

end

/-! ## Gauge controls -/

def tau : KC := KC.I * (2 * KC.ofK K.pi)

theorem exact_tau : ExactPrice 0 tau := by unfold tau; zprice []

theorem wave_reg [ElemTheory] {ξ : KV 2} (hp : Price (-T) ξ) :
    Reg T 0 univ (waveZ ξ) := by
  rw [show waveZ ξ = fun x => KC.wave (ξ ⬝ᵥ x) from funext (wave_dot ξ)]
  refine Reg.wave.pre (by unfold dotProduct; zread) ?_ ?_ (mapsTo_univ _ _)
  · exact fun _ _ => .sum (fun i _ => (Hol.const _).mul (Hol.id.apply i))
  · intro x _ y hy
    rw [mem_disc, ← dotProduct_sub]
    zprice [hp, hy]

def via (ξ : KV 2) : KV 2 →ₗ[K] K where
  toFun v := ξ ⬝ᵥ v
  map_add' := dotProduct_add ξ
  map_smul' := by intros; rw [dotProduct_smul]; rfl

theorem wave_dif [ElemTheory] (ξ q v : KV 2) :
    HasDifZ (waveZ ξ) q v (waveZ ξ q * tau * KC.ofK (ξ ⬝ᵥ v)) := by
  rw [show waveZ ξ = fun x => KC.wave (ξ ⬝ᵥ x) from funext (wave_dot ξ)]
  rw [tau, ← mul_assoc _ KC.I]
  exact (HasDifZ.id.linear (via ξ)).wave

def gauge (s : K) (c : Amp) (m q : KV 2) : KC :=
  KC.ofK (amp c (dir m) * (sharp s m)⁻¹) * tau⁻¹ * waveZ (sharp s m • dir m) q

theorem Scale.sharp_pos (hs : Scale s) (hm : CartInt m) : 0 < sharp s m :=
  div_pos (size_pos hm) hs.pos

theorem gauge_dif [ElemTheory] (hs : Scale s) (hm : CartInt m) (x v c) :
    difZ (gauge s c m) (s • x) v =
      waveZ (freq m) x * KC.ofK (amp c (dir m) * (dir m ⬝ᵥ v)) := by
  have h : waveZ (sharp s m • dir m) (s • x) = waveZ (freq m) x := by
    rw [wave_dot, wave_dot, dotProduct_smul, ← smul_dotProduct,
      smul_smul, sharp, mul_div_cancel₀ _ hs.pos.ne', size_dir hm]
  unfold gauge
  rw [((HasDifZ.const _).mul (wave_dif _ _ _)).difZ, zero_mul, zero_add,
    h, smul_dotProduct, smul_eq_mul, KC.ofK_mul, KC.ofK_inv]
  rw [KC.ofK_mul, KC.ofK_mul]
  have ht : tau ≠ 0 := exact_tau.low.ne_zero
  have hd : KC.ofK (sharp s m) ≠ 0 := (KC.ofK_eq_zero _).not.mpr (hs.sharp_pos hm).ne'
  field_simp

section
variable [TransferTheory]

theorem gauge_joint (hs : Scale s) {c : Amp} (hc : ContDiff ℝ ∞ c) :
    LiftsOn (fun p : KV 2 × KV 2 => gauge s c p.1 p.2) (gridZ.set ×ˢ univ) := by
  have hl := (((amp_joint hc).mul ((hs.lifts_sharp.mono (subset_univ _)).inv
    (fun _ h => (hs.sharp_pos h).ne'))).ofK.mul (LiftsOn.const tau⁻¹))
  exact (hl.comp LiftsOn.id.fst (fun _ h => h.1)).mul
    (lift₂ waveZ lifts_wave_joint
      (((hs.lifts_sharp.mono (subset_univ _)).smul lifts_dir).comp LiftsOn.id.fst
        (fun _ h => h.1)) LiftsOn.id.snd (mapsTo_univ _ _))

theorem gauge_fields [ElemTheory] (hs : Scale s)
    {c : ι → Amp} (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hT : 0 ≤ T) :
    Batch.Fields T (-T) (fun i => gauge s (c i)) := by
  refine ⟨fun i => gauge_joint hs (hc i), fun i m hm hp => ?_⟩
  have hd : Low 0 (sharp s m) := by
    apply (show Low 0 ((1:K) / 2) by zprice []).of_abs_le
    rw [abs_of_pos (by norm_num : 0 < (1:K) / 2), abs_of_pos (hs.sharp_pos hm)]
    exact hs.sharp_le' hm
  have h := (unit_dir hm).limited
  have ha : Price 0 (amp (c i) (dir m)) := (reg_std (hc i)).price h
  have hw : Price (-T) (sharp s m • dir m) := by zprice [hs.sharp_price hT hp, h.price]
  unfold gauge
  refine ((Reg.const (k := 0) ?_).cmul (wave_reg hw)).mono (by linarith)
  zprice [ha, hd, exact_tau]

end

/-! ## Synthesis -/

def encode (s : K) (G : KV 2 → K) (x : KV 2) :=
  waveZ (-shift) (tile x) * KC.ofK (G (s • tile x))

theorem periodic_encode [TransferTheory] (s G) : PeriodicZ (encode s G) := by
  intro x z hz
  rw [encode, encode, tile_periodic x z hz]

variable {k : ℝ}

theorem reg_encode [TransferTheory] [ElemTheory] [ArcTheory]
    (hs : Scale s) (hT : 0 ≤ T)
    {G : KV 2 → K} (hG : Reg T k mild G) :
    Reg T k univ (encode s G) :=
  (((wave_reg (price_shift.neg.mono (by linarith))).global_comp reg_tile hT).cmul
    (hG.mild_comp ((Reg.const hs.exact_price.price).smull reg_tile) hT).ofK).mono (by simp)

variable [Fintype κ] {b : ι → Obs} {v : ι → κ → KV 2}
  {a : ι → Bool → Amp} {c : ι → κ → Amp}

theorem column [ElemTheory] [GenericTheory] [IntegrationTheory]
    (hs : Scale s) (he : Splits b v a c)
    (hm : CartInt m) {x} (hx : tile x = x) (i l) :
    ray (b i) (s • x) (beam s (a l) m) +
      (∑ j, difZ (gauge s (c l j) m) (s • x) (v i j)) =
    waveZ shift x * (waveZ m x * (ident i l + envelope s (a l) (b i) m x)) := by
  classical
  rw [ray_beam hs hm hx]
  simp_rw [gauge_dif hs hm]
  rw [← Finset.mul_sum, ← mul_add, add_right_comm, ← KC.ofK_sum, ← KC.ofK_add]
  unfold center
  rw [he _ _ _ (unit_dir hm), freq, add_comm m, waveZ_add_left, mul_assoc]
  by_cases h : i = l <;> simp only [ident, h, ↓reduceIte, KC.ofK_one, KC.ofK_zero]

variable [Fintype ι]

namespace Batch

def render {X : Type} (B : Batch ι T k) (F : ι → KV 2 → X → KC) (x : X) :=
  (B.mix (fun i m => F i m x)).re

theorem dif_render [IntegrationTheory] [ArcTheory]
    (B : Batch ι T k) {F : ι → KV 2 → KV 2 → KC}
    (hf : Fields T (-T) F) (q v) :
    difZ (B.render F) q v = (B.mix (fun i m => difZ (F i m) q v)).re :=
  ((B.mix_dif hf q v).linear KC.reₗ).difZ

variable [TransferTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem ray_render (B : Batch ι T k)
    {F : ι → KV 2 → K × K → KC} (hf : Joint F)
    {q} (hq : Limited q) {b : Obs} (hb : ContDiff ℝ ∞ b) :
    (∫ᶻ θ, obs b (q, omega θ) * B.render F (θ, impact q θ) ∂circle) =
      (B.mix (fun i m => ray b q (F i m))).re := by
  let z (θ) := (θ, impact q θ)
  let d (θ) := KC.ofK (obs b (q, omega θ))
  let D := (gridZ.set : Set (KV 2)) ×ˢ circle.set
  have ho : LiftsOn (fun p => omega p.2) D :=
    reg_omega.lifts.comp LiftsOn.id.snd (mapsTo_univ _ _)
  have hd : LiftsOn (fun p => d p.2) D := ((reg_std hb).lifts.comp
    ((LiftsOn.const q).pair ho) (fun _ _ => limited_prod_iff.mpr ⟨hq, omega_limited _⟩)).ofK
  have hz : LiftsOn (fun p => z p.2) D := by
    unfold z impact dotProduct normal
    zread
  have hmix : B.mix (fun i m => ray b q (F i m)) =
      ∫ᶻ θ, B.mix (fun i m => d θ * F i m (z θ)) ∂circle :=
    B.mix_integral (F := fun i m θ => d θ * F i m (z θ)) (fun i =>
      hd.mul (lift₂ (F i) (hf i) LiftsOn.id.fst hz (fun _ h => ⟨h.1, trivial⟩)))
  rw [hmix]
  symm
  refine (map_integralZ _ _ KC.reₗ).trans (integralZ_congr ?_)
  intro θ _
  dsimp only
  rw [B.mix_const_mul]
  simp [d, z, render]

end Batch

variable [TransferTheory]

theorem inside (hs : Scale s) {q} (hq : q ∈ disk (s / 32)) :
    ∃ x, q = s • x ∧ tile x = x := by
  refine ⟨s⁻¹ • q, (smul_inv_smul₀ hs.pos.ne' _).symm, tile_eq (fun i => ?_)⟩
  have := hs.pos
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hs.pos,
    inv_mul_lt_iff₀ hs.pos]
  exact (coord_disk (by positivity) hq i).trans_lt (by linarith)

variable [ElemTheory] [GenericTheory] [IntegrationTheory]
  [ArcTheory] [FourierTheory]

theorem realize (hs : Scale s)
    (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (ha : ∀ l e, ContDiff ℝ ∞ (a l e)) (hc : ∀ l j, ContDiff ℝ ∞ (c l j))
    (he : Splits b v a c)
    (hd : ∀ i l m, CartInt m → Decay (K.real (Grid.tiny ι)) (envelope s (a l) (b i) m)) :
    Realizable (s / 32) b v := by
  intro T k G hT hG
  obtain ⟨B, hB⟩ := synth hT (fun i => encode s (G i))
    (fun i => reg_encode hs hT (hG i)) (fun _ => periodic_encode _ _)
    (fun i l => envelope s (a l) (b i))
    (fun i l => envelope_joint hs (ha l) (hb i))
    (fun _ _ _ _ => envelope_periodic _ _ _ _) hd
  let F (l) := beam s (a l)
  let D (j l) := gauge s (c l j)
  have hf : Batch.Fields T (-T) F := beam_fields hs ha hT
  have hy (j) : Batch.Fields T (-T) (D j) := gauge_fields hs (fun l => hc l j) hT
  refine ⟨B.render F, fun j => B.render (D j),
    ⟨((B.mix_reg hT hf).re.mono (by linarith)).regular, fun θ t z hz => ?_⟩,
    fun j => (B.mix_reg hT (hy j)).re.mono (by linarith), fun i q hq => ?_⟩
  · exact congrArg KC.re (B.congr fun _ _ _ => beam_periodic _ _ _ _ _ hz)
  obtain ⟨x, rfl, hx⟩ := inside hs hq
  have hl : Limited (s • x) := hs.limited.smul (hx ▸ tile_limited x)
  rw [B.ray_render hf.1 hl (hb i)]
  simp_rw [fun j => B.dif_render (hy j) (s • x)]
  rw [← KC.re_sum, ← KC.add_re, ← B.mix_sum, ← B.mix_add]
  have eq := B.congr fun l m hm => column hs he hm hx i l
  unfold F D
  rw [eq, B.mix_const_mul, hB, encode, hx, waveZ_neg_left,
    mul_inv_cancel_left₀ (waveZ_ne_zero _ _)]
  simp

end

variable [TransferTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [ArcTheory] [FourierTheory] [Fintype ι] [Fintype κ]

open Filter Topology

theorem elliptic {b : ι → Obs} {a : ι → Bool → Amp} {c : ι → κ → Amp}
    (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (ha : ∀ l e, ContDiff ℝ ∞ (a l e)) (hc : ∀ l j, ContDiff ℝ ∞ (c l j)) :
    ∃ r : ℝ, 0 < r ∧ ∀ [Zoom] (v : ι → κ → KV 2), Splits b v a c →
      Realizable (K.real r) b v := by
  have hd := eventually_all.mpr fun i => eventually_all.mpr fun l =>
    small_envelope (ha l) (hb i) (Grid.tiny_pos ι)
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨s, ⟨hs, hsb⟩, hd⟩ := (hs.and hd).exists
  refine ⟨s / 32, by positivity, ?_⟩
  intro _ v he
  rw [map_div₀, map_ofNat]
  have h := scale_real hs hsb
  exact realize h hb ha hc he (fun i l => hd i l h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Two
