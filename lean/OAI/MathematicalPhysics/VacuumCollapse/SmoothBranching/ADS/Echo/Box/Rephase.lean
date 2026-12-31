module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Step and turn

Rephase both null coordinates by the same step. This descends even
through the poles. We also want to use a *family* of steps and pass to
comoving arcs: the inverse family needn't be analytic by itself, but
will take us back from comoving arcs. See `Step`.

* On scalar arguments we're dealing with a very nearly rigid
  translation. Invert by residual correction (Picard) for a price
  contraction. Doing this in families gives also the comoving rule
  `pop`.
* On the cylinder, we can read the turn straight from null
  coordinates; it preserves also box geometry with matched widths.
  For lifting through poles, the apparent division by zero is
  easy to regularize in an approximating sequence.
* Analyticity requires more care. In `arc_iff`, compare the arc
  conditions before and after rephasing, when before rephasing both
  null coordinates are confined to discs at the width ceiling.
  At a pole we work in log coordinates: the turn is given by even
  combinations of values and divided differences of the rephasing,
  at the two signs of a radius. Since radius **squared** is analytic
  these are analytic too. We can do this also in the reverse direction
  (`Carries`).
* Specializations for tube (conjugate by stereographic) and wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc Wave Rays

namespace Rephase
open Function (invFun)

/-! ## Scalar -/

section
variable [Request] [Design] [Block] {f : K → K}

lemma close_sin (h : Step f) {x y q} (hp : Price q (K.sin (x - y))) :
    Price (q + 20) (f x - f y - (x - y)) := by
  obtain ⟨c, hc, he⟩ := h.close x y
  rw [he, add_sub_cancel_left]
  exact hp.mul hc

lemma price_close (h : Step f) {x y q} (hp : Price q (x - y)) :
    Price (q + 20) (f x - f y - (x - y)) :=
  close_sin h hp.sin_of

lemma close_of {x y : K}
    (h : ∀ {q}, Price q (K.sin x) → Price (q + 20) (y - x)) :
    ∃ c, Price 20 c ∧ y = x + K.sin x * c := by
  by_cases hn : K.sin x = 0
  · refine ⟨0, .zero, ?_⟩
    rw [mul_zero, add_zero]
    exact eq_of_price fun q => (h (q := q) (by rw [hn]; exact .zero)).mono (by linarith)
  obtain ⟨q, hq⟩ := exists_exact hn
  exact ⟨_, hq.div_price_iff.mpr ((h hq.price).mono (add_comm ..).le),
    by rw [mul_div_cancel₀ _ hn, add_sub_cancel]⟩

section
variable (h : Step f)
include h

lemma strictMono : StrictMono f := by
  intro x y hxy
  obtain ⟨q, hq⟩ := exists_exact (sub_pos.mpr hxy).ne'
  have ha := ((price_close h hq.price).high (by linarith : q < _)).abs_lt hq.low
  rw [abs_of_pos (sub_pos.mpr hxy), abs_lt] at ha
  linarith [ha.1]

lemma price_sub {x y q} (hp : Price q (x - y)) : Price q (f x - f y) :=
  hp.also ((price_close h hp).mono (by linarith))

omit h in
lemma perturb_iff {a b : K} (hc : ∀ {q}, Price q a → High q (b - a))
    {p} : Price p b ↔ Price p a := by
  refine ⟨fun hb => ?_, fun ha => ha.also (hc ha).price⟩
  by_cases ha : a = 0
  · exact ha ▸ Price.zero
  obtain ⟨q, hq⟩ := exists_exact ha
  exact hq.price.mono (hb.le (hq.also (hc hq.price)).low)

lemma price_sub_iff {x y q} : Price q (f x - f y) ↔ Price q (x - y) :=
  perturb_iff fun hp => (price_close h hp).high (by linarith)

lemma price_sin_iff {x y q} : Price q (K.sin (f x - f y)) ↔ Price q (K.sin (x - y)) :=
  perturb_iff fun hp => (close_sin h hp).sin_sub.high (by linarith)

end

/-- Residual correction for the inverse. -/
def correct (f : K → K) (y x : K) : ℕ → K
  | 0 => x
  | n+1 =>
    let z := correct f y x n
    z - (f z - y)

lemma residual (h : Step f) {y x p} (h0 : Price p (f x - y)) (n : ℕ) :
    Price (p+n) (f (correct f y x n) - y) := by
  induction n with
  | zero => rwa [correct, Nat.cast_zero, add_zero]
  | succ n ih =>
    let z := correct f y x n
    have hs : correct f y x (n+1) - z = y - f z := by rw [correct]; dsimp [z]; abel
    have hb := price_close h (show Price (p+n) (correct f y x (n+1) - z) from hs ▸ ih.sub_symm)
    rw [hs, sub_sub_sub_cancel_right] at hb
    exact hb.mono (by push_cast; linarith)

lemma bijective (h : Step f) : Function.Bijective f := by
  refine ⟨(strictMono h).injective, fun y => ?_⟩
  let u := correct f y y
  have lim : Convs (fun n => f (u n)) y := by
    intro p
    filter_upwards [Filter.eventually_ge_atTop ⌈p⌉₊] with n hn
    exact (residual h (h.loose y) n).mono (by rw [zero_add]; exact Nat.ceil_le.mp hn)
  have cu : PriceCauchy u := by
    intro p
    obtain ⟨n, hn⟩ := lim.cauchy p
    exact ⟨n, fun i hi j hj => (price_sub_iff h).mp (hn i hi j hj)⟩
  obtain ⟨x, hx⟩ := cu.complete
  exact ⟨x, Convs.uniq (fun p => (hx p).mono fun _ => price_sub h) lim⟩

lemma cancel (h : Step f) (x) : f (invFun f x) = x :=
  Function.rightInverse_invFun (bijective h).surjective x

lemma left (h : Step f) (x) : invFun f (f x) = x :=
  Function.leftInverse_invFun (bijective h).injective x

lemma inv_lifts {X R : Type} [Reps X R] {g : X → K → K} {U : Set X}
    (ok : ∀ x ∈ U, Step (g x))
    (l : LiftsOn (Function.uncurry g) (U ×ˢ Set.univ)) {y : X → K} (ly : LiftsOn y U) :
    LiftsOn (fun x => invFun (g x) (y x)) U := by
  have it (n : ℕ) : LiftsOn (fun x => correct (g x) (y x) (y x) n) U := by
    induction n with
    | zero => exact ly
    | succ n ih =>
      exact ih.sub ((l.comp (LiftsOn.id.pair ih) fun _ h => ⟨h, trivial⟩).sub ly)
  apply LiftsOn.limit
  intro p
  refine ⟨_, it ⌈p⌉₊, fun x hx => (price_sub_iff (ok x hx)).mp ?_⟩
  rw [cancel (ok x hx)]
  exact (residual (ok x hx) ((ok x hx).loose _) _).mono (by rw [zero_add]; exact Nat.le_ceil p)

lemma joint_inv {X R : Type} [Reps X R] {g : X → K → K} {U : Set X}
    (ok : ∀ x ∈ U, Step (g x))
    (l : LiftsOn (Function.uncurry g) (U ×ˢ Set.univ)) :
    LiftsOn (fun p => invFun (g p.1) p.2) (U ×ˢ Set.univ) :=
  inv_lifts (U := U ×ˢ Set.univ) (g := fun p : X × K => g p.1) (fun p hp => ok p.1 hp.1)
    (l.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) fun _ hp => ⟨hp.1.1, hp.2⟩) LiftsOn.id.snd

section
variable [ArcTheory]

lemma scale_hol {x c} (hn : c ≠ 0) (a : Arc fun z => f (x + c * z)) :
    Hol f {y | High 0 ((y - x) / c)} := by
  intro g ag m
  have b := (ag.sub (.const x)).mul (.const c⁻¹)
  exact (a.comp b fun t ht => by rw [← div_eq_mul_inv]; exact m ht).congr
    fun t _ => by beta_reduce; rw [← div_eq_mul_inv, mul_div_cancel₀ _ hn, add_sub_cancel]

omit [ArcTheory] in
lemma cap_ex : ExactPrice (3 * Jj) cap := .mon _

lemma hol (h : Step f) (x) : Hol f (kBall (3 * Jj) x) :=
  (scale_hol cap_ex.ne_zero (h.arc x)).mono fun _ hx => cap_ex.div_high_zero_iff.mpr hx

lemma push {g} (h : Walk g) {x} {y : K → K}
    (m : Set.MapsTo y delta (kBall (3 * Jj) x)) (a : Arc y) :
    Arc fun t => g t (y t) :=
  arc_diag (fun t u => g t (y u)) (fun _ ht => hol (h.ok ht) x a m) fun _ _ => h.arc _

lemma pop {g} (h : Walk g) {x} {y : K → K}
    (m : ∀ t ∈ delta, y t ∈ kBall (3 * Jj) (g t x)) (a : Arc y) :
    Arc fun t => invFun (g t) (y t) := by
  let u (n : ℕ) (t : K) := correct (g t) (y t) x n
  have mu (n : ℕ) : Set.MapsTo (u n) delta (kBall (3 * Jj) x) := by
    intro t ht
    obtain ⟨q, hq, h0⟩ := m t ht
    have hp := (residual (h.ok ht) (Price.sub_symm h0) n).mono (le_add_of_nonneg_right n.cast_nonneg)
    exact ⟨q, hq, (price_sub_iff (h.ok ht)).mp (hp.sub_trans h0)⟩
  have au (n) : Arc (u n) := by
    induction n with
    | zero => exact .const _
    | succ n ih => exact ih.sub ((push h (mu n) ih).sub a)
  refine arc_of_convs au (fun t ht p => ?_)
  obtain ⟨q, -, h0⟩ := m t ht
  filter_upwards [Filter.eventually_ge_atTop ⌈p - q⌉₊] with n hn
  apply (price_sub_iff (h.ok ht)).mp
  rw [cancel (h.ok ht)]
  exact (residual (h.ok ht) (Price.sub_symm h0) n).mono (by linarith [Nat.ceil_le.mp hn])

omit [ArcTheory] in
lemma cap_shift (x) : Set.MapsTo (fun z => x + cap * z) delta (kBall (3 * Jj) x) := by
  intro z hz
  beta_reduce
  rw [mul_comm cap]
  exact mapsTo_line_disc x cap_ex.price hz

lemma inv (h : Step f) : Step (invFun f) where
  lifts := inv_lifts (g := fun _ => f) (fun _ _ => h)
    (h.lifts.comp LiftsOn.id.snd fun _ _ => trivial) LiftsOn.id
  loose t := by simpa only [cancel h] using (h.loose (invFun f t)).sub_symm
  close x y := close_of fun hp => by
    have h1 : Price _ (K.sin (invFun f x - invFun f y)) :=
      (price_sin_iff h).mp (by rw [cancel h, cancel h]; exact hp)
    simpa only [cancel h] using (close_sin h h1).sub_symm
  arc x := pop h.walk (x := invFun f x) (fun z hz => by rw [cancel h]; exact cap_shift x hz)
    ((Arc.const x).add ((Arc.const cap).mul Arc.id))

lemma comp (h : Step f) {g} (k : Step g) : Step (f ∘ g) where
  lifts := h.lifts.comp k.lifts fun _ h => h
  loose t := (h.loose _).sub_trans (k.loose t)
  close _ _ := close_of fun hp => (close_sin h ((price_sin_iff k).mpr hp)).sub_trans (close_sin k hp)
  arc x := hol h (g x) (k.arc x) (fun _ hz =>
    let ⟨_, hq, hu⟩ := cap_shift x hz; ⟨_, hq, price_sub k hu⟩)

lemma price_dif (h : Step f) (x) {v q} (hv : Price q v) :
    Price (q + 20) (difZ f x v - v) := by
  have a : HolAt f x := (hol h x).at_disc mem_kBall
  apply (a.hasDifZ v).limZ.sub_price
  filter_upwards [eventually_ne_puncturedZ] with t ht
  obtain ⟨p, hp⟩ := exists_exact ht
  have hc := price_close h (show Price (p+q) (x + t*v - x) from
    (add_sub_cancel_left x (t*v)).symm ▸ hp.price.mul hv)
  rw [add_sub_cancel_left] at hc
  simpa only [smul_eq_mul, mul_sub, inv_mul_cancel_left₀ ht, ← add_assoc, neg_add_cancel, zero_add]
    using hp.inv.price.mul hc

lemma arc_dif {g} (h : Walk g) (x v) : Arc fun t => difZ (g t) x v :=
  arc_of_hasDifZ (fun _ ht => ((hol (h.ok ht) x).at_disc mem_kBall).hasDifZ v)
    (Filter.Eventually.of_forall fun _ => h.arc _)

lemma hol_width {s : Strip} {k} (h : s.OK k) (x) :
    Hol s.L {y | High 0 ((y - x) / s.L x)} :=
  scale_hol (h.pos x).ne' (h.regL x)

lemma reg_width {s : Strip} {k} (h : s.OK k) : RegularZ k s.L Set.univ where
  lifts := h.liftL.mono (Set.subset_univ _)
  hol x _ := (hol_width h x).mono fun _ hy =>
    (High.div hy (h.low x)).mono (by rw [sub_self])

lemma arcL {s k g} (h : Strip.Slide s k g) (ok : ∀ t ∈ delta, (s t).OK k)
    {x} {y : K → K} (m : ∀ t ∈ delta, High 0 ((y t - g t x) / (s 0).L x))
    (a : Arc y) : Arc fun t => (s t).L (y t) := by
  obtain ⟨p, hp⟩ := (ok 0 High.zero).width.exactAt x
  have hcap := ((ok 0 High.zero).price x).le hp.low
  have m' (t) (ht : t ∈ delta) := hp.div_high_zero_iff.mp (m t ht)
  let z t := invFun (g t) (y t)
  have az : Arc z := pop h.step.walk (fun t ht => (m' t ht).mono hcap) a
  have mz (t) (ht : t ∈ delta) : High p (z t - x) := by
    obtain ⟨q, hq, hb⟩ := m' t ht
    refine ⟨q, hq, (price_sub_iff (h.step.ok ht)).mp ?_⟩
    rwa [show g t (z t) = _ from cancel (h.step.ok ht) _]
  have separate (t) (ht : t ∈ delta) : Arc fun u => (s t).L (g t (z u)) := by
    apply hol_width (ok t ht) (g t x)
    · exact hol (h.step.ok ht) x az fun u hu => (mz u hu).mono hcap
    intro u hu
    apply (hp.div_exact_zero_iff.mp (h.width_exact ht x)).div_high_zero_iff.mpr
    obtain ⟨q, hq, hb⟩ := mz u hu
    exact ⟨q, hq, price_sub (h.step.ok ht) hb⟩
  exact (arc_diag _ separate (fun _ _ => h.arcL _)).congr fun t ht =>
    congrArg _ (cancel (h.step.ok ht) (y t))

end

end

/-! ## Turn on the cylinder -/

local notation "sn" => Rays.s

section
variable [Zoom]

def dir (x : KESU) := KSph.toSph (KS3.xyz x.2)
def rad (f : K → K) (x : KESU) := (f (co x .minus) - f (co x .plus))/2

lemma turn_def (f : K → K) (x) :
    turn f x = ((f (co x .plus) + f (co x .minus))/2, KS3.polar (rad f x) (dir x)) := by
  rw [rad, co_plus, co_minus]
  rfl

lemma identity (x) : turn id x = x := by
  rw [turn_def, rad, co_plus, co_minus, id_eq, id_eq,
    show (x.1 - χ x + (x.1 + χ x))/2 = x.1 by ring,
    show (x.1 + χ x - (x.1 - χ x))/2 = χ x by ring]
  exact Prod.ext rfl (KS3.polar_chi x.2)

lemma cyl_ext {x y} (hc : ∀ σ, co x σ = co y σ) (hn : n x = n y) : x = y := by
  have h1 := hc .plus
  have h2 := hc .minus
  simp only [co_plus, co_minus] at h1 h2
  have he : χ x = χ y := by linarith
  refine Prod.ext (by linarith) (KS3.ext_xyz_z ?_ ?_)
  · rw [← s_smul_n, ← s_smul_n, hn, Rays.s, Rays.s, he]
  exact ((cos_χ x).symm.trans (congrArg _ he)).trans (cos_χ y)

end

variable [Request] [Design] [Block] {f : K → K}

section
variable (h : Step f)
include h

lemma shift {a} (ha : K.sin a = 0) (x) : f (x + a) = f x + a := by
  obtain ⟨_, _, he⟩ := h.close (x+a) x
  rw [add_sub_cancel_left, ha, zero_mul, add_zero] at he
  exact sub_eq_iff_eq_add'.mp he

lemma cut (x) {a} (ha : K.sin (2*a) = 0) :
    (rad f x ≤ a ↔ χ x ≤ a) ∧ (rad f x < a ↔ χ x < a) := by
  rw [rad, div_le_iff₀ zero_lt_two, div_lt_iff₀ zero_lt_two, sub_le_iff_le_add', sub_lt_iff_lt_add',
    mul_comm a, ← shift h ha, (strictMono h).le_iff_le, (strictMono h).lt_iff_lt,
    co_plus, co_minus]
  constructor <;> constructor <;> intro <;> linarith

lemma χ_turn (x) : χ (turn f x) = rad f x := by
  rw [turn_def]
  have a := cut h x (a := 0) (by rw [mul_zero, K.sin_zero])
  have b := cut h x (a := K.pi) (by rw [K.sin_two_mul, K.sin_pi, mul_zero, zero_mul])
  exact KS3.chi_polar _
    (not_lt.mp (a.2.not.mpr (χ_nonneg x).not_gt))
    (b.1.mpr (χ_le_pi x))

lemma co_turn (x) (σ) : co (turn f x) σ = f (co x σ) := by
  cases σ
  · rw [co_plus, χ_turn h, turn_def, rad, Prod.fst]
    ring
  · rw [co_minus, χ_turn h, turn_def, rad, Prod.fst]
    ring

lemma cut_mid (x) :
    (χ (turn f x) ≤ K.pi/2 ↔ χ x ≤ K.pi/2) ∧ (χ (turn f x) < K.pi/2 ↔ χ x < K.pi/2) := by
  rw [χ_turn h]
  exact cut h x (by rw [mul_div_cancel₀ _ (by norm_num : (2:K) ≠ 0), K.sin_pi])

lemma z_nonneg (x) : 0 ≤ KESU.z (turn f x) ↔ 0 ≤ KESU.z x :=
  (KS3.z_nonneg_iff _).trans ((cut_mid h x).1.trans (KS3.z_nonneg_iff _).symm)

lemma z_pos (x) : 0 < KESU.z (turn f x) ↔ 0 < KESU.z x :=
  (KS3.z_pos_iff _).trans ((cut_mid h x).2.trans (KS3.z_pos_iff _).symm)

lemma price_χ_turn {x q} (hp : Price q (sn x * KESU.z x)) :
    Price (q+20) (χ (turn f x) - χ x) := by
  have hb : Price q (K.sin (co x .minus - co x .plus)) := by
    rw [co_plus, co_minus, show x.1 + χ x - (x.1 - χ x) = 2*χ x by ring,
      K.sin_two_mul, cos_χ, mul_assoc]
    exact (exactPrice_two.price.mul hp).mono (zero_add _).symm.le
  have hc := (close_sin h hb).div exactPrice_two.low
  rw [χ_turn h, rad]
  rw [co_plus, co_minus, sub_zero, sub_div,
    show (x.1 + χ x - (x.1 - χ x))/2 = χ x by ring] at hc
  rwa [co_plus, co_minus]

lemma χ_by_s {x q} (hp : Price q (sn x)) : Price (q+20) (χ (turn f x) - χ x) :=
  price_χ_turn h ((hp.mul (KS3.price_z x.2)).mono (by rw [add_zero]))

lemma χ_by_z {x q} (hp : Price q (KESU.z x)) : Price (q+20) (χ (turn f x) - χ x) :=
  price_χ_turn h (((price_s x).mul hp).mono (by rw [zero_add]))

lemma price_s_turn {x q} (hp : Price q (sn x)) : Price (q+20) (sn (turn f x) - sn x) :=
  price_s_sub (χ_by_s h hp)

lemma price_z_turn {x q} (hp : Price q (KESU.z x)) :
    Price (q+20) (KESU.z (turn f x) - KESU.z x) :=
  price_z_sub (χ_by_z h hp)

lemma price_time {x q} (hp : Price q (sn x)) : Price (q+20) ((turn f x).1 - f x.1) := by
  have hc := (χ_by_s h hp).add (close_sin h (show Price q (K.sin (co x .plus - x.1)) by
    rw [co_plus, sub_right_comm, sub_self, zero_sub, K.sin_neg]; exact hp.neg))
  rw [← co_turn h, co_plus, co_plus] at hc
  convert hc using 1
  abel

lemma price_mid {x q} (hp : Price q (KESU.z x)) : Price (q+20) (mid (turn f x) - f (mid x)) := by
  have hc := (χ_by_z h hp).add (close_sin h (show Price q (K.sin (co x .plus - mid x)) by
    rw [co_plus, mid, sub_sub_sub_cancel_left, K.sin_pi_div_two_sub, cos_χ]; exact hp))
  rw [← co_turn h, co_plus, co_plus, mid] at hc
  rw [mid, mid]
  convert hc using 1
  abel

lemma exact_s {x q} (hp : ExactPrice q (sn x)) : ExactPrice q (sn (turn f x)) :=
  hp.also ((price_s_turn h hp.price).high (by linarith))

lemma s_zero {x} (hx : sn x = 0) : sn (turn f x) = 0 := by
  apply zero_of_price
  intro p
  have hp := price_s_turn h (hx.symm ▸ Price.zero (p := p))
  rw [hx, sub_zero] at hp
  exact hp.mono (by linarith)

lemma xyz_turn (x) : KS3.xyz (turn f x).2 = sn (turn f x) • (dir x).1 := by
  rw [Rays.s, χ_turn h, turn_def]
  exact KS3.xyz_polar _ _

omit h in
lemma dir_val {x} (hx : sn x ≠ 0) : (dir x).1 = n x := by
  have hc : sn x • (dir x).1 = KS3.xyz x.2 := by
    rw [Rays.s, ← KS3.xyz_polar]
    exact congrArg _ (KS3.polar_chi x.2)
  exact smul_right_injective _ hx (hc.trans (s_smul_n x).symm)

lemma n_turn (x) : n (turn f x) = n x := by
  by_cases hx : sn x = 0
  · simp only [n, s_zero h hx, hx, inv_zero, zero_smul]
  obtain ⟨_, hp⟩ := exists_exact hx
  rw [n, xyz_turn h, inv_smul_smul₀ (exact_s h hp).ne_zero, dir_val hx]

lemma mirror (x) : KESU.mirror (turn f x) = turn f (KESU.mirror x) := by
  apply cyl_ext
  · intro σ
    rw [co_mirror, co_turn h, co_turn h, co_mirror, sub_eq_add_neg, sub_eq_add_neg,
      shift h (by rw [K.sin_neg, σ.sin_val_mul, K.sin_pi, mul_zero, neg_zero])]
  rw [n_mirror, n_turn h, n_turn h, n_mirror]

lemma inversion (x) : KESU.inversion (turn f x) = turn f (KESU.inversion x) := by
  apply cyl_ext
  · intro σ; rw [co_inversion, co_turn h, co_turn h, co_inversion]
  rw [n_inversion, n_turn h, n_turn h, n_inversion]

lemma shift_turn {a} (ha : K.sin a = 0) (x) :
    KESU.shift a (turn f x) = turn f (KESU.shift a x) := by
  apply cyl_ext
  · intro σ; rw [co_shift, co_turn h, co_turn h, co_shift, shift h ha]
  rw [n_turn h]
  exact n_turn h x

lemma turn_turn [ArcTheory] {g} (k : Step g) (x) :
    turn f (turn g x) = turn (f ∘ g) x := by
  apply cyl_ext
  · intro σ; rw [co_turn h, co_turn k, co_turn (comp h k)]; rfl
  rw [n_turn h, n_turn k, n_turn (comp h k)]

lemma turn_inv [ArcTheory] (x) : turn f (turn (invFun f) x) = x := by
  rw [turn_turn h (inv h), show f ∘ invFun f = id from funext (cancel h), identity]

lemma inv_turn [ArcTheory] (x) : turn (invFun f) (turn f x) = x := by
  rw [turn_turn (inv h) h, show invFun f ∘ f = id from funext (left h), identity]

omit h in
lemma close_of_co {x y q} (hc : ∀ σ, Price q (co x σ - co y σ))
    (hn : Price q (sn y • (n x - n y))) : kClose q x y :=
  ⟨price_time_sub hc, price_val_sub (price_χ_sub hc) hn⟩

omit h in
lemma n_of_close {x y : KESU} {q} (hc : kClose q x y) :
    Price q (sn y • (n x - n y)) := by
  have hv : Price q (x.2.1 - y.2.1) := hc.2
  have hp := (price_s_sub hv.chi_sub).smul (price_n x)
  have hi : Price q (x.2.xyz - y.2.xyz) := by
    rw [KS3.xyz, KS3.xyz, ← kimQ_sub]
    exact hv.imQ
  rw [add_zero, sub_smul, s_smul_n] at hp
  rw [smul_sub, s_smul_n]
  exact hp.sub_symm.sub_trans hi

lemma close {x y : KESU} {q} (hc : kClose q x y) : kClose q (turn f x) (turn f y) := by
  apply close_of_co
  · intro σ; rw [co_turn h, co_turn h]
    exact price_sub h (price_co_sub hc.1 (Price.chi_sub hc.2) _)
  rw [n_turn h, n_turn h]
  by_cases hy : sn y = 0
  · rw [s_zero h hy, zero_smul]; exact .zero
  obtain ⟨p, hp⟩ := exists_exact hy
  have hz := hp.div_price_zero_iff.mpr (exact_s h hp).price
  simpa only [smul_smul, div_mul_cancel₀ _ hy, zero_add] using hz.smul (n_of_close hc)

lemma turn_nearby {g q} (k : Step g) (hb : ∀ x, Price q (f x - g x)) (x) :
    kClose q (turn f x) (turn g x) := by
  apply close_of_co
  · intro σ; rw [co_turn h, co_turn k]; exact hb _
  rw [n_turn h, n_turn k, sub_self, smul_zero]
  exact .zero

/-! ## Width geometry -/

lemma width_comp {L} (l : Width L) : Width (L ∘ f) where
  pos _ := l.pos _
  price _ := l.price _
  lip x y := by
    by_cases hn : K.sin (x-y) = 0
    · refine ⟨0, .zero, ?_⟩
      rw [zero_mul]
      exact zero_of_price fun _ =>
        l.price_sub_sin ((price_sin_iff h).mpr (hn.symm ▸ Price.zero))
    obtain ⟨_, hp⟩ := exists_exact hn
    exact ⟨_, hp.div_price_zero_iff.mpr (l.price_sub_sin ((price_sin_iff h).mpr hp.price)),
      (div_mul_cancel₀ _ hn).symm⟩

variable {L M} (l : Width L) (m : Width M)
variable (w : ∀ t, ExactPrice 0 (M (f t) / L t))

include w in
lemma inv_w (t) : ExactPrice 0 (L (invFun f t) / M t) := by
  simpa only [cancel h, neg_zero, inv_div] using (w (invFun f t)).inv

include m w in
lemma scale {x a} (he : ExactPrice a (L x.1)) (hs : Price a (sn x)) :
    ExactPrice a (M (turn f x).1) :=
  m.exact_of_sub (he.div_exact_zero_iff.mp (w _)) ((price_time h hs).high (by linarith))

include l m w

lemma to_core {x} (hx : Core L x) : Core M (turn f x) := by
  obtain ⟨_, he⟩ := l.exactAt x.1
  have hs := hx.high_s he
  exact (core_iff (scale h m w he hs.price)).mpr
    (hs.also ((price_s_turn h hs.price).high (by linarith)))

lemma rim {p} (hp : 0 < p) (x) : Rim M p (turn f x) ↔ Rim L p x := by
  obtain ⟨_, he⟩ := l.exactAt (co x .plus)
  rw [rim_iff_co m hp .plus, rim_iff_co l hp .plus, co_turn h, he.div_price_iff,
    (he.div_exact_zero_iff.mp (w _)).div_price_iff]
  exact perturb_iff fun hz => (price_z_turn h hz).high (by linarith)

variable [ArcTheory]

lemma core (x) : Core M (turn f x) ↔ Core L x :=
  ⟨fun hx => inv_turn h x ▸ to_core (inv h) m l (inv_w h w) hx, to_core h l m w⟩

lemma to_adj {p x y} (ha : Adj L p x y) : Adj M p (turn f x) (turn f y) := by
  by_cases hx : Core L x
  · obtain ⟨_, he⟩ := l.exactAt x.1
    rw [Adj.core_at_iff (to_core h l m w hx) (scale h m w he (hx.high_s he).price)]
    exact close h ((Adj.core_at_iff hx he).mp ha)
  apply Adj.of_polar ((core h l m w x).not.mpr hx)
  · intro σ
    obtain ⟨_, he⟩ := l.exactAt (co x σ)
    rw [co_turn h, co_turn h]
    exact (he.div_exact_zero_iff.mp (w _)).div_price_iff.mpr (price_sub h (ha.price_co l he.price))
  rw [n_turn h, n_turn h]
  exact ((Adj.polar_iff hx).mp ha).2

lemma adj {p x y} : Adj M p (turn f x) (turn f y) ↔ Adj L p x y :=
  ⟨fun ha => by
      simpa only [inv_turn h] using to_adj (inv h) m l (inv_w h w) ha,
    to_adj h l m w⟩

end

/-! ## Joint lift through the poles -/

lemma lift_χ : Lifts χ :=
  ⟨ESU.chi, models_iff.mpr fun _ _ h => h.kesu_chi⟩

lemma xyz_approx (h : Step f) (x p) :
    Price p ((sn (turn f x) / max (sn x) (mon p)) • KS3.xyz x.2 - KS3.xyz (turn f x).2) := by
  rw [← s_smul_n, ← s_smul_n, n_turn h, smul_smul]
  rcases le_total (mon p) (sn x) with hx|hx
  · rw [max_eq_left hx, div_mul_cancel₀ _ ((mon_pos p).trans_le hx).ne', sub_self]
    exact .zero
  rw [max_eq_right hx]
  have hp := (Price.mon p).of_le (s_nonneg x) hx
  have hy := hp.also ((price_s_turn h hp).mono (by linarith))
  have hz := (ExactPrice.mon p).div_price_zero_iff.mpr hy
  exact (((hz.mul hp).smul (price_n x)).mono (by rw [zero_add])).sub (hy.smul (price_n x))
    |>.mono (by rw [add_zero])

section
variable {X R : Type} [Reps X R] {g : X → K → K} {U : Set X}
variable (ok : ∀ x ∈ U, Step (g x))
variable (l : LiftsOn (Function.uncurry g) (U ×ˢ Set.univ))
include ok l

lemma joint : LiftsOn (fun p => turn (g p.1) p.2) (U ×ˢ Set.univ) := by
  let V : Set (X × KESU) := U ×ˢ Set.univ
  have e : LiftsOn id V := .id
  have a := lift_χ.comp e.snd fun _ _ => trivial
  have plus := l.comp (e.fst.pair (e.snd.fst.sub a)) fun _ hp => ⟨hp.1, trivial⟩
  have minus := l.comp (e.fst.pair (e.snd.fst.add a)) fun _ hp => ⟨hp.1, trivial⟩
  refine ((plus.add minus).div (.const 2) fun _ _ => two_ne_zero).pair ?_
  have b : LiftsOn (fun p => χ (turn (g p.1) p.2)) V :=
    ((minus.sub plus).div (.const 2) fun _ _ => two_ne_zero).congr fun p hp => by
      rw [χ_turn (ok _ hp.1), rad, co_plus, co_minus]; rfl
  have xyz : LiftsOn (fun p => KS3.xyz (turn (g p.1) p.2).2) V := by
    apply LiftsOn.limit
    intro r
    have c : LiftsOn (fun p => KS3.xyz p.2.2) V :=
      .pi fun i => e.snd.snd.ksph_val.apply i.castSucc
    exact ⟨_, (b.sin.div (a.sin.max (.const (mon r)))
      (fun _ _ => (lt_max_of_lt_right (mon_pos r)).ne')).smul c,
      fun _ hp => xyz_approx (ok _ hp.1) _ _⟩
  exact liftsOn_ksph_iff.mpr (.pi (Fin.lastCases (b.cos.congr fun _ _ => cos_χ _) (xyz.apply)))

end

/-! ## Arc continuation through a pole

First: even analytic combinations descend from a square-root argument.
-/

section
variable [ArcTheory]

lemma even_radius {z} (a : Arc f) (b : Arc fun t => (z t)^2)
    (m : Set.MapsTo z delta delta) : Arc fun t => f (-z t) + f (z t) := by
  have hpow (i : ℕ) : Arc fun t => (-z t)^i + (z t)^i := by
    rcases Nat.even_or_odd i with h|h
    · simp only [h.neg_pow]
      obtain ⟨j, rfl⟩ := h
      simp_rw [← two_mul j, pow_mul]
      exact (b.pow j).add (b.pow j)
    · simp only [h.neg_pow, neg_add_cancel]
      exact .const _
  apply arc_of_convs (g := fun j t =>
    (∑ i ∈ Finset.range j, (-z t)^i • coeffZ f i) +
    (∑ i ∈ Finset.range j, (z t)^i • coeffZ f i))
  · simp_rw [← Finset.sum_add_distrib, ← add_smul]
    exact fun _ => .sum fun i _ => (hpow i).smul (.const _)
  · exact fun _ ht => ((a.convs_sum_range (High.neg (m ht))).limZ.add
      (a.convs_sum_range (m ht)).limZ).convs

lemma even_diag {g : K → K → K} {z} (l : ∀ t ∈ delta, Arc (g t))
    (r : ∀ u ∈ delta, Arc fun t => g t u)
    (b : Arc fun t => (z t)^2) (m : Set.MapsTo z delta delta) :
    Arc fun t => g t (-z t) + g t (z t) :=
  arc_diag (fun t u => g t (-z u) + g t (z u)) (fun _ ht => even_radius (l _ ht) b m)
    fun _ hu => (r _ (High.neg (m hu))).add (r _ (m hu))

lemma even_shift {g : K → K → K} {z} (l : ∀ t ∈ delta, Arc (g t))
    (r : ∀ u ∈ delta, Arc fun t => g t u)
    (b : Arc fun t => (z t)^2) (m : Set.MapsTo z delta delta) :
    Arc fun t => shiftZ (g t) (-z t) + shiftZ (g t) (z t) := by
  refine even_diag (fun _ ht => (l _ ht).shift) (fun u hu => ?_) b m
  apply arc_slopeZ (x := fun _ => 0) (v := fun _ => 1) _ _ (.const _) (fun _ _ => hu)
  · simpa only [smul_eq_mul, mul_one, zero_add]
  · simpa only [smul_eq_mul, mul_one, zero_add]

end

local notation "d" => (3 * Jj)

omit [Block] in
lemma dnn : 0 ≤ d := by unfold Jj; positivity

def Pole (x : KESU) : Prop := High d (χ x)

lemma Pole.small {x} (h : Pole x) : χ x < K.pi/2 := by
  have e : ExactPrice 0 K.pi := .real Real.pi_pos.ne'
  have e' := e.div exactPrice_two
  rw [sub_zero] at e'
  have a := (High.mono h dnn).abs_lt e'.low
  rwa [abs_of_nonneg (χ_nonneg x), abs_of_pos (half_pos K.pi_pos)] at a

lemma Pole.safe {x} (h : Pole x) : χ x < K.pi :=
  h.small.trans (half_lt_self K.pi_pos)

lemma Pole.z {x} (h : Pole x) : Low 0 (1 + KS3.z x.2) := by
  have hx := (KS3.z_pos_iff _).mpr h.small
  apply ExactPrice.one.low.of_abs_le
  rw [abs_one]
  exact (le_add_of_nonneg_right hx.le).trans (le_abs_self _)

lemma Pole.log {x} (h : Pole x) : KS3.log x.2 = χ x • n x := by
  rw [KS3.log_eq h.safe, ← s_smul_n, smul_smul, Rays.s, ← K.sinc_mul_self,
    show x.2.chi = χ x from rfl, inv_mul_cancel_left₀ (K.sinc_pos (χ_nonneg x) h.safe).ne']

lemma Pole.turn {x} (h : Pole x) (hf : Step f) : Pole (turn f x) :=
  High.also h ((χ_by_s hf ((High.price h).sin_of)).high (by linarith))

def η (x : KESU) := χ x * cap⁻¹
def sweep (f : K → K) (x : KESU) := fun u => f (x.1 + cap * u)

lemma sweep_plus (f : K → K) (x) : sweep f x (-η x) = f (co x .plus) := by
  rw [sweep, η, mul_neg, ← div_eq_mul_inv, mul_div_cancel₀ _ cap_ex.ne_zero, co_plus, sub_eq_add_neg]

lemma sweep_minus (f : K → K) (x) : sweep f x (η x) = f (co x .minus) := by
  rw [sweep, η, ← div_eq_mul_inv, mul_div_cancel₀ _ cap_ex.ne_zero, co_minus]

lemma log_turn {x} (p : Pole x) (h : Step f) :
    KS3.log (turn f x).2 =
      (((shiftZ (sweep f x) (-η x) + shiftZ (sweep f x) (η x)) * 2⁻¹) * cap⁻¹) • KS3.log x.2 := by
  rw [(p.turn h).log, n_turn h, p.log, smul_smul, χ_turn h, rad]
  congr 1
  have a := smul_shiftZ (sweep f x) (-η x)
  have b := smul_shiftZ (sweep f x) (η x)
  rw [smul_eq_mul, sweep_plus] at a
  rw [smul_eq_mul, sweep_minus] at b
  unfold η at a b ⊢
  linear_combination a/2 - b/2

variable {g : K → K → K} {y : K → KESU}

/-- Ability to transform comoving scalar arcs. -/
def Carries (g : K → K → K) (y : K → KESU) : Prop :=
  ∀ (σ : Dir) (u : K → K), (∀ t ∈ delta, High d (u t - co (y t) σ)) → Arc u →
    Arc fun t => g t (u t)

lemma arc_of_log [KPolarAPI] (p : ∀ t ∈ delta, Pole (y t))
    (a : Arc fun t => (y t).1) (b : Arc fun t => KS3.log (y t).2) : Arc y :=
  a.pair ((b.ks3_exp fun _ ht =>
    (KS3.price_log (p _ ht).safe).sub (KS3.price_log (p 0 High.zero).safe)).congr
    fun _ ht => KS3.exp_log (p _ ht).safe)

lemma pole_arc [ArcTheory] [KPolarAPI]
    (ok : ∀ t ∈ delta, Step (g t)) (c : Carries g y)
    (p : ∀ t ∈ delta, Pole (y t)) (a : Arc y) :
    Arc fun t => turn (g t) (y t) := by
  have al := a.snd.ks3_log (p 0 High.zero).z
  have b : Arc fun t => (η (y t))^2 :=
    ((al.kdot al).mul (.const (cap⁻¹^2))).congr fun t ht => by
      beta_reduce
      rw [← krad_sq, KS3.krad_log (p t ht).safe, η, mul_pow]; rfl
  have m : Set.MapsTo (fun t => η (y t)) delta delta :=
    fun _ ht => by beta_reduce; rw [η, ← div_eq_mul_inv]; exact cap_ex.div_high_zero_iff.mpr (p _ ht)
  have l : ∀ t ∈ delta, Arc (sweep (g t) (y t)) := fun _ ht => (ok _ ht).arc _
  have r (u) (hu : u ∈ delta) : Arc fun t => sweep (g t) (y t) u := by
    apply c .plus _ _ (a.fst.add (.const (cap*u)))
    intro t ht
    exact High.sub_trans (cap_shift _ hu) (by rw [co_plus, sub_sub_cancel]; exact p _ ht)
  apply arc_of_log fun _ ht => (p _ ht).turn (ok _ ht)
  · exact ((even_diag l r b m).mul (.const 2⁻¹)).congr fun t _ => by
      beta_reduce
      rw [sweep_plus, sweep_minus, turn_def, ← div_eq_mul_inv]
  · exact ((((even_shift l r b m).mul (.const 2⁻¹)).mul (.const cap⁻¹)).smul al).congr
      fun _ ht => (log_turn (p _ ht) (ok _ ht)).symm

lemma polar_arc [KGeom] [KPolarAPI] (ok : ∀ t ∈ delta, Step (g t)) (c : Carries g y)
    {p} (e : ∀ t ∈ delta, ExactPrice p (sn (y t))) (a : Arc y) :
    Arc fun t => turn (g t) (y t) := by
  have he (t) (ht : t ∈ delta) : ExactPrice p (y t).2.xyz :=
    exactPrice_krad_iff.mp (by rw [← s_eq]; exact e _ ht)
  have hv : Arc fun t => χ (y t) := a.snd.chi he
  have xyz : Arc fun t => (y t).2.xyz :=
    arc_pi_iff.mpr fun i => a.snd.ksph_val.apply i.castSucc
  have w (σ) : Arc fun t => g t (co (y t) σ) := by
    apply c σ _ (fun _ _ => by rw [sub_self]; exact .zero)
    cases σ
    · simp_rw [co_plus]; exact a.fst.sub hv
    · simp_rw [co_minus]; exact a.fst.add hv
  have hp (t) (ht : t ∈ delta) : Price 0 (rad (g t) (y t)) := by
    rw [← χ_turn (ok t ht)]
    exact KS3.price_chi _
  simp_rw [turn_def]
  have r : Arc fun t => rad (g t) (y t) := by
    unfold rad; simp_rw [div_eq_mul_inv]; exact ((w _).sub (w _)).mul (.const _)
  apply Arc.pair
  · simp_rw [div_eq_mul_inv]; exact ((w _).add (w _)).mul (.const _)
  · exact r.polar (xyz.toSph he) fun _ ht => (hp _ ht).sub (hp 0 High.zero)

section
variable [ArcTheory] [KGeom] [KPolarAPI]

lemma north_iff (h : Walk g) {x} (hx : χ x ≤ K.pi/2)
    (m : ∀ t ∈ delta, ∀ σ, High d (co (y t) σ - co x σ)) :
    (Arc fun t => turn (g t) (y t)) ↔ Arc y := by
  let z t := turn (g t) (y t)
  have ok : ∀ t ∈ delta, Step (g t) := fun _ => h.ok
  have ok' := fun t ht => inv (ok t ht)
  have c : Carries g y :=
    fun σ _ hu => push h (fun _ ht => High.sub_trans (hu _ ht) (m _ ht σ))
  have c' : Carries (fun t => invFun (g t)) z := by
    intro σ u hu
    apply pop h (x := co x σ)
    intro t ht
    apply High.sub_trans (hu _ ht)
    obtain ⟨p, hp, hb⟩ := m t ht σ
    exact ⟨p, hp, by dsimp only [z]; rw [ co_turn (ok t ht)]; exact price_sub (ok t ht) hb⟩
  have cancelArc : (Arc fun t => turn (invFun (g t)) (z t)) → Arc y :=
    fun a => a.congr fun _ ht => inv_turn (h.ok ht) _
  have hc (t) (ht : t ∈ delta) : High d (χ (y t) - χ x) := by
    obtain ⟨p, hp, hb⟩ := (m t ht .plus).pair (m t ht .minus)
    exact ⟨p, hp, price_χ_sub (fun | .plus => hb.1 | .minus => hb.2)⟩
  by_cases hl : Low d (sn x)
  · obtain ⟨p, e⟩ := exists_exact hl.ne_zero
    have hy (t) (ht : t ∈ delta) : ExactPrice p (sn (y t)) := by
      obtain ⟨_, hq, hb⟩ := (hc t ht).mono (e.price.le hl)
      exact e.also ⟨_, hq, price_s_sub hb⟩
    have hz := fun t ht => exact_s (ok t ht) (hy t ht)
    exact ⟨fun a => cancelArc (polar_arc ok' c' hz a), polar_arc ok c hy⟩
  obtain ⟨_, hp, hb⟩ := not_low_iff.mp hl
  have px : High d (χ x) :=
    ⟨_, hp, Price.of_sin (by rwa [abs_of_nonneg (χ_nonneg x)]) hb⟩
  have hy : ∀ t ∈ delta, Pole (y t) := fun _ ht => px.also (hc _ ht)
  have hz := fun t ht => (hy t ht).turn (ok t ht)
  exact ⟨fun a => cancelArc (pole_arc ok' c' hz a), pole_arc ok c hy⟩

omit [ArcTheory] [KPolarAPI] in
lemma mirror_arc : (Arc fun t => KESU.mirror (y t)) ↔ Arc y :=
  ⟨fun a => (tightZ_kesu_mirror.arc a).congr fun t _ =>
    Prod.ext rfl (KS3.mirror_mirror (y t).2), tightZ_kesu_mirror.arc⟩

lemma arc_iff (h : Walk g) {x}
    (m : ∀ t ∈ delta, ∀ σ, High d (co (y t) σ - co x σ)) :
    (Arc fun t => turn (g t) (y t)) ↔ Arc y := by
  by_cases hx : χ x ≤ K.pi/2
  · exact north_iff h hx m
  have hx' : χ (KESU.mirror x) ≤ K.pi/2 := by rw [χ_mirror]; linarith
  have m' (t) (ht : t ∈ delta) (σ) :
      High d (co (KESU.mirror (y t)) σ - co (KESU.mirror x) σ) := by
    rw [co_mirror, co_mirror, sub_sub_sub_cancel_right]
    exact m t ht _
  rw [← mirror_arc, ← mirror_arc (y := y), ← north_iff h hx' m']
  exact ⟨fun a => a.congr fun _ ht => mirror (h.ok ht) _,
    fun a => a.congr fun _ ht => (mirror (h.ok ht) _).symm⟩

lemma arc_near (h : Walk g) {L x} (hl : Width L) (b : ∀ t, Price d (L t))
    (m : Set.MapsTo y delta (near L x)) :
    (Arc fun t => turn (g t) (y t)) ↔ Arc y := by
  apply arc_iff h (x := x)
  intro t ht σ
  obtain ⟨p, hp, ha⟩ := m ht
  exact (ha.price_co hl (b _)).high (by linarith)

lemma arc_ball (h : Walk g) {x} (m : Set.MapsTo y delta (kBall d x)) :
    (Arc fun t => turn (g t) (y t)) ↔ Arc y := by
  apply arc_iff h (x := x)
  intro t ht σ
  obtain ⟨p, hp, hc⟩ := m ht
  exact ⟨p, hp, price_co_sub hc.1 (Price.chi_sub hc.2) _⟩

lemma pop_turn (h : Walk g) {x} (m : ∀ t ∈ delta, y t ∈ kBall d (turn (g t) x))
    (a : Arc y) : Arc fun t => turn (invFun (g t)) (y t) := by
  have b : Set.MapsTo (fun t => turn (invFun (g t)) (y t)) delta (kBall d x) := by
    intro t ht
    obtain ⟨p, hp, hc⟩ := m t ht
    have hc' := close (inv (h.ok ht)) hc
    rw [inv_turn (h.ok ht)] at hc'
    exact ⟨p, hp, hc'⟩
  exact (arc_ball h b).mp (a.congr fun _ ht => (turn_inv (h.ok ht) _).symm)

lemma reg_turn (h : Step f) : RegularZ d (turn f) Set.univ where
  lifts := (joint (g := fun _ : K => f) (U := Set.univ) (fun _ _ => h)
    (h.lifts.comp LiftsOn.id.snd fun _ _ => trivial)).comp
    ((LiftsOn.const 0).pair .id) fun _ _ => ⟨trivial, trivial⟩
  hol _ _ := fun _ a m => (arc_ball h.walk m).mpr a

end

/-! ## Tube and wall -/

lemma denom (h : Step f) (x) : 1 + KESU.z (turn f (KESU.unstereo x)) ≠ 0 := by
  let y := KESU.unstereo x
  have hb : χ (turn f y) < K.pi := by
    rw [χ_turn h]
    exact (cut h y (by rw [K.sin_two_mul, K.sin_pi, mul_zero, zero_mul])).2.mpr
      (KESU.chi_unstereo_lt_pi _)
  have hc := K.strictAntiOn_cos (KS3.chi_mem (turn f y).2) K.pi_mem_Icc hb
  rw [K.cos_pi, KS3.cos_chi] at hc
  rw [add_comm]
  exact (neg_lt_iff_pos_add.mp hc).ne'

lemma un_turnT (h : Step f) (x) :
    KESU.unstereo (turnT f x) = turn f (KESU.unstereo x) :=
  KESU.unstereo_stereo _ (denom h x)

lemma tube (h : Step f) {x} : turnT f x ∈ kTube ↔ x ∈ kTube := by
  rw [kTube_iff, kTube_iff, ← KESU.z_unstereo, ← KESU.z_unstereo x, un_turnT h, z_nonneg h]

def equator (x : KCyl) : KESU := (x.1, KS3.equator x.2)

lemma stereo_equator (x) : KESU.stereo (equator x) = kCylMap x := by
  have hd : KSph.denom true (equator x).2 = 1 := by
    change 1 + _ * KS3.z (KS3.equator x.2) = 1
    rw [KS3.z_equator, mul_zero, add_zero]
  apply congrArg (vecT x.1)
  funext i
  rw [KSph.stereo, hd, inv_one, one_mul]
  exact congrFun (KS3.xyz_equator _) _

lemma χ_eq (x) : χ (equator x) = K.pi/2 := KS3.chi_equator _

lemma n_eq (x) : n (equator x) = x.2.1 := by
  rw [n, Rays.s, χ_eq, K.sin_pi_div_two, inv_one, one_smul]
  exact KS3.xyz_equator _

lemma cyl (h : Step f) (x) : turnT f (kCylMap x) = kCylMap (turnW f x) := by
  have hd : 1 + KESU.z (equator x) ≠ 0 := by
    change 1 + KS3.z (KS3.equator _) ≠ 0
    rw [KS3.z_equator, add_zero]; exact one_ne_zero
  rw [turnT, ← stereo_equator, ← stereo_equator, KESU.unstereo_stereo _ hd]
  apply congrArg
  apply cyl_ext
  · intro σ
    rw [co_turn h]
    cases σ
    · rw [co_plus, co_plus, χ_eq, χ_eq]
      exact (add_sub_cancel_right _ _).symm
    · rw [co_minus, co_minus, χ_eq, χ_eq]
      change f (x.1 + _) = f (x.1 - K.pi/2) + _ + _
      rw [show x.1 + K.pi/2 = (x.1 - K.pi/2) + K.pi by ring, shift h K.sin_pi]
      ring
  rw [n_turn h, n_eq, n_eq]; rfl

section
variable {X R : Type} [Reps X R] {u : X → K → K} {U : Set X}

lemma jointW (l : LiftsOn (Function.uncurry u) (U ×ˢ Set.univ)) :
    LiftsOn (fun p => turnW (u p.1) p.2) (U ×ˢ Set.univ) :=
  ((l.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.sub (.const _)))
    (fun _ hp => ⟨hp.1, trivial⟩)).add (.const _)).pair LiftsOn.id.snd.snd

lemma jointT (ok : ∀ x ∈ U, Step (u x))
    (l : LiftsOn (Function.uncurry u) (U ×ˢ Set.univ)) :
    LiftsOn (fun p => turnT (u p.1) p.2) (U ×ˢ Set.univ) := by
  have a : Lifts KESU.unstereo :=
    ⟨ESU.stereo.symm, models_iff.mpr fun _ _ h => h.kesu_unstereo⟩
  have b : LiftsOn KESU.stereo {x | 1 + KESU.z x ≠ 0} :=
    ⟨ESU.stereo, fun _ hd _ h => h.kesu_stereo hd⟩
  exact b.comp ((joint ok l).comp (LiftsOn.id.fst.pair
    (a.comp LiftsOn.id.snd fun _ _ => trivial)) fun _ hp => ⟨hp.1, trivial⟩)
    fun _ hp => denom (ok _ hp.1) _

end

lemma closeW (h : Step f) {x y : KCyl} {q} (hc : kClose q x y) :
    kClose q (turnW f x) (turnW f y) := by
  refine ⟨?_, hc.2⟩
  change Price q (f (_ - _) + _ - (f (_ - _) + _))
  rw [add_sub_add_right_eq_sub]
  exact price_sub h (by rw [sub_sub_sub_cancel_right]; exact hc.1)

section
variable [ArcTheory] {x : KCyl} {w : K → KCyl}

lemma pushW (h : Walk g) (m : Set.MapsTo w delta (kBall d x)) (a : Arc w) :
    Arc fun t => turnW (g t) (w t) :=
  ((push h (x := x.1-K.pi/2) (fun _ ht =>
    let ⟨p, hp, hc⟩ := m ht
    ⟨p, hp, by change Price p ((_ - _) - _); rw [sub_sub_sub_cancel_right]; exact hc.1⟩)
    (a.fst.sub (.const _))).add (.const _)).pair a.snd

lemma popW (h : Walk g) (m : ∀ t ∈ delta, w t ∈ kBall d (turnW (g t) x)) (a : Arc w) :
    Arc fun t => turnW (invFun (g t)) (w t) := by
  have b (t) (ht : t ∈ delta) : (w t).1 - K.pi/2 ∈ kBall d (g t (x.1-K.pi/2)) := by
    obtain ⟨p, hp, hc⟩ := m t ht
    refine ⟨p, hp, ?_⟩
    change Price p (_ - _ - _)
    rw [sub_sub, add_comm]
    exact hc.1
  exact ((pop h b (a.fst.sub (.const _))).add (.const _)).pair a.snd

lemma regW (h : Step f) : RegularZ d (turnW f) Set.univ where
  lifts := (jointW (u := fun _ : K => f) (U := Set.univ)
    (h.lifts.comp LiftsOn.id.snd fun _ _ => trivial)).comp
    ((LiftsOn.const 0).pair .id) fun _ _ => ⟨trivial, trivial⟩
  hol _ _ := fun _ a m => pushW h.walk m a

end

variable [KGeom]

local notation "domain" => kThick 0 kTube
local notation "target" => kThick 0 KESU.half

lemma to_half {q} (hq : 0 ≤ q) : Set.MapsTo KESU.unstereo (kThick q kTube) (kThick q KESU.half) :=
  tightZ_kesu_unstereo.thick_maps hq KESU.mapsTo_unstereo

omit [KGeom] in
lemma stay (h : Step f) {q} : Set.MapsTo (turn f) (kThick q KESU.half) (kThick q KESU.half) :=
  fun _ ⟨x, hx, p, hp, hc⟩ => ⟨_, (z_nonneg h x).mpr hx, p, hp, close h hc⟩

lemma thick (h : Step f) {q} (hq : 0 ≤ q) : Set.MapsTo (turnT f) (kThick q kTube) (kThick q kTube) :=
  fun _ hx => tightZ_kesu_stereo.thick_maps hq KESU.mapsTo_stereo (stay h (to_half hq hx))

lemma un_close {x y : Vec4} {q} (hy : y ∈ domain) (hc : kClose q x y) :
    kClose q (KESU.unstereo x) (KESU.unstereo y) := by
  have h : Price q (x - y) := hc
  refine ⟨h 0, Price.close fun r hr => ?_⟩
  rcases le_total 0 r with hr'|hr'
  · obtain ⟨_, hp, hb⟩ := tightZ_kesu_unstereo.mapsTo_thick hr' y hy ⟨q, hr, hc⟩
    exact Price.mono hb.2 hp.le
  · exact ((exactPrice_ksph_val _).price.sub (exactPrice_ksph_val _).price).mono hr'

lemma space_price {x} (hx : x ∈ domain) : Price 0 (space x) := by
  obtain ⟨y, hy, p, hp, hc⟩ := hx
  have h : Price 0 (x - y) := Price.mono hc hp.le
  exact (price_kTube hy).also fun i => h i.succ

lemma st_close {x y} {q} (hx : x ∈ target) (hy : y ∈ target) (hc : kClose q x y) :
    kClose q x.stereo y.stereo := by
  apply Price.close
  intro r hr
  rcases le_total 0 r with hr'|hr'
  · obtain ⟨_, hp, hb⟩ := tightZ_kesu_stereo.mapsTo_thick hr' y hy ⟨q, hr, hc⟩
    exact Price.mono hb hp.le
  · have m := tightZ_kesu_stereo.thick_maps le_rfl KESU.mapsTo_stereo
    have hp := ((space_price (m hx)).sub (space_price (m hy))).mono hr'
    exact Fin.cases (Price.mono hc.1 hr.le) (fun i => hp i)

lemma closeT (h : Step f) {x y q} (hx : x ∈ domain) (hy : y ∈ domain) (hc : kClose q x y) :
    kClose q (turnT f x) (turnT f y) :=
  st_close (stay h (to_half le_rfl hx)) (stay h (to_half le_rfl hy)) (close h (un_close hy hc))

lemma nearbyT (h : Step f) {f' q} (k : Step f') (hb : ∀ x, Price q (f x - f' x))
    {x} (hx : x ∈ domain) : kClose q (turnT f x) (turnT f' x) :=
  st_close (stay h (to_half le_rfl hx)) (stay k (to_half le_rfl hx)) (turn_nearby h k hb _)

omit [KGeom] in
lemma ball {x} (hx : x ∈ domain) : kBall d x ⊆ domain :=
  fun _ hy => (kThick_idem.subset ⟨x, hx, kBall_anti dnn hy⟩)

variable [ArcTheory] [KPolarAPI]

lemma pushT (h : Walk g) {x} {w : K → Vec4} (hx : x ∈ domain)
    (m : Set.MapsTo w delta (kBall d x)) (a : Arc w) : Arc fun t => turnT (g t) (w t) := by
  have b := tightZ_kesu_unstereo.hol a (fun _ ht => ball hx (m ht))
  exact tightZ_kesu_stereo.hol
    ((arc_ball h ((tightZ_kesu_unstereo.mapsTo_thick dnn x hx).comp m)).mpr b)
    (fun _ ht => stay (h.ok ht) (to_half le_rfl (ball hx (m ht))))

lemma popT (h : Walk g) {x} {w : K → Vec4} (hx : x ∈ domain)
    (m : ∀ t ∈ delta, w t ∈ kBall d (turnT (g t) x)) (a : Arc w) :
    Arc fun t => turnT (invFun (g t)) (w t) := by
  have u := fun t ht => thick (h.ok (t := t) ht) le_rfl hx
  have v : Set.MapsTo w delta domain := fun _ ht => ball (u _ ht) (m _ ht)
  have near (t) (ht : t ∈ delta) :
      KESU.unstereo (w t) ∈ kBall d (turn (g t) (KESU.unstereo x)) := by
    rw [← un_turnT (h.ok ht)]
    exact tightZ_kesu_unstereo.mapsTo_thick dnn _ (u _ ht) (m _ ht)
  exact tightZ_kesu_stereo.hol (pop_turn h near (tightZ_kesu_unstereo.hol a v))
    (fun _ ht => stay (inv (h.ok ht)) (to_half le_rfl (v ht)))

omit [KGeom] [ArcTheory] [KPolarAPI] in
lemma drop_left {F : Vec4 → Vec4}
    (a : LiftsOn (fun p : K × Vec4 => F p.2) (Set.univ ×ˢ Set.univ)) {s} : LiftsOn F s :=
  a.comp ((LiftsOn.const 0).pair .id) fun _ _ => ⟨trivial, trivial⟩

lemma regT (h : Step f) : RegularZ d (turnT f) domain where
  lifts := drop_left (jointT (u := fun _ : K => f) (U := Set.univ) (fun _ _ => h)
    (h.lifts.comp LiftsOn.id.snd fun _ _ => trivial))
  hol _ hx := fun _ a m => pushT h.walk hx m a

omit [KGeom] [ArcTheory] [KPolarAPI] in
lemma small (v : Vec4) : ∀ᶠ s in nhdsZ (0 : K), ∀ x, x + s • v ∈ kBall d x := by
  obtain ⟨q, hq⟩ := exists_price v
  filter_upwards [eventually_high_nhdsZ (d-q)] with s hs x
  rw [sub_zero] at hs
  change High _ (_ - _)
  rw [add_sub_cancel_left]
  exact (hs.smul_price hq).mono (by rw [sub_add_cancel])

lemma hasT (h : Step f) {x} (hx : x ∈ domain) (v) :
    HasDifZ (turnT f) x v (difZ (turnT f) x v) :=
  (((regT h).hol x hx).at_disc mem_kBall).hasDifZ v

lemma difT (h : Step f) {x} (hx : x ∈ domain) {v q} (hv : Price q v) :
    Price q (difZ (turnT f) x v) := by
  apply (hasT h hx v).limZ.price
  filter_upwards [eventually_ne_puncturedZ, (small v).filter_mono puncturedZ_le] with t ht b
  obtain ⟨p, hp⟩ := exists_exact ht
  have hc : Price (p+q) (turnT f (x+t•v) - turnT f x) :=
    closeT h (ball hx (b x)) hx (by
      change Price _ (_ - _)
      rw [add_sub_cancel_left]
      exact hp.price.smul hv)
  exact (hp.inv.price.smul hc).mono (by rw [neg_add_cancel_left])

lemma arc_difT (h : Walk g) {x} (hx : x ∈ domain) (v) :
    Arc fun t => difZ (turnT (g t)) x v :=
  arc_of_hasDifZ (fun _ ht => hasT (h.ok ht) hx v)
    ((small v).mono fun _ hs => pushT h hx (fun _ _ => hs x) (.const _))

lemma arc_difT_inv (h : Walk g) {x} (hx : x ∈ domain) (v) :
    Arc fun t => difZ (turnT (invFun (g t))) (turnT (g t) x) v := by
  apply arc_of_hasDifZ (fun _ ht => hasT (inv (h.ok ht)) (thick (h.ok ht) le_rfl hx) v)
  have a : Arc fun t => turnT (g t) x := pushT h hx (fun _ _ => mem_kBall) (.const _)
  exact (small v).mono fun _ hs => popT h hx (fun _ _ => hs _) (a.add (.const _))

end Rephase

theorem provideStep [ArcTheory] [KGeom] [KPolarAPI] : StepTheory where
  strictMono := Rephase.strictMono
  bijective := Rephase.bijective
  regularZ := fun h => ⟨h.lifts.mono (Set.subset_univ _), fun x _ => Rephase.hol h x⟩
  inv := Rephase.inv
  comp := Rephase.comp
  price_close := Rephase.price_close
  price_sub := Rephase.price_sub
  price_dif := Rephase.price_dif
  joint_inv := Rephase.joint_inv
  co_turn := Rephase.co_turn
  n_turn := Rephase.n_turn
  turn_id := Rephase.identity
  turn_turn := fun h _ k => Rephase.turn_turn h k
  mirror_turn := Rephase.mirror
  inversion_turn := Rephase.inversion
  shift_turn := Rephase.shift_turn
  z_turn_nonneg := Rephase.z_nonneg
  z_turn_pos := Rephase.z_pos
  price_χ_turn := Rephase.price_χ_turn
  price_s_turn := Rephase.price_s_turn
  price_z_turn := Rephase.price_z_turn
  price_time_turn := Rephase.price_time
  price_mid_turn := Rephase.price_mid
  regularZ_turn := Rephase.reg_turn
  close_turn := Rephase.close
  turn_nearby := Rephase.turn_nearby
  joint_turn := Rephase.joint
  un_turnT := Rephase.un_turnT
  turnT_tube := Rephase.tube
  turnT_thick := Rephase.thick
  turnT_kCylMap := Rephase.cyl
  regularZ_turnT := Rephase.regT
  close_turnT := Rephase.closeT
  price_dif_turnT := Rephase.difT
  turnT_nearby := Rephase.nearbyT
  joint_turnT := Rephase.jointT
  regularZ_turnW := Rephase.regW
  close_turnW := Rephase.closeW
  joint_turnW := fun _ => Rephase.jointW
  core_turn := fun h _ _ l m w => Rephase.core h l m w
  rim_turn := Rephase.rim
  adj_turn := fun h _ _ l m w _ _ _ _ => Rephase.adj h l m w
  width_comp := Rephase.width_comp
  push := Rephase.push
  pop := Rephase.pop
  arc_dif := Rephase.arc_dif
  push_turn := fun h _ _ m => (Rephase.arc_ball h m).mpr
  pop_turn := fun h _ _ => Rephase.pop_turn h
  push_turnT := Rephase.pushT
  pop_turnT := Rephase.popT
  arc_dif_turnT := Rephase.arc_difT
  arc_dif_turnT_inv := Rephase.arc_difT_inv
  push_turnW := fun h _ _ => Rephase.pushW h
  pop_turnW := fun h _ _ => Rephase.popW h
  arc_near_iff := fun h _ _ l b _ => Rephase.arc_near h l b
  hol_width := Rephase.hol_width
  regularZ_width := Rephase.reg_width
  arcL_small := Rephase.arcL

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.Box.provideStep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box
