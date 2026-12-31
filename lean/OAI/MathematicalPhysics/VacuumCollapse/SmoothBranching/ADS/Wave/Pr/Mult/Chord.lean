module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult.Detail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Normal

/-!
# Chord resolution and layer density

For the tidal operator on a high-impact tube. After resolution by
Gaussians of scale `t*h*G` in angle and rescaling of energy and angular
jumps, here is the density (`score`) underlying the normal form.

To extend in output longitude and latitude smoothly over the whole
coordinate plane, fold to the equatorial chart, and use a modified
divided difference (average of equatorial tangents, not differentiating
the fold). Preserves reciprocity and the exact formula in the range
of interest; also as the layer parameter goes down to zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side
open ZoomCalc Pack Screen Matrix
open scoped ComplexConjugate

variable [Zoom]

-- Carry common background through the internal analytic lemmas.

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [FourierTheory] [KAreaRender] [KAreaSym] [SpinTheory] [PolarTheory] [KGeom]
set_option linter.unusedSectionVars false
variable [TubeTheory] [MomentTheory] [KPolarAPI]

open Normal Tide

section

abbrev XY := K × K

def foldZ (z : K) : K :=
  z * K.smoothTransition (1 - 2*z) * K.smoothTransition (1 + 2*z)

section
variable {z : K}

lemma foldZ_eq (h : High 0 z) : foldZ z = z := by
  have hz : High 0 (2*z) := by zprice [h]
  rw [foldZ, K.smoothTransition.one_of_small, K.smoothTransition.one_of_small, mul_one, mul_one]
  · rw [← sub_sub, sub_self, zero_sub]; exact hz.neg
  · rwa [sub_sub_cancel]

lemma foldZ_le (z) : |foldZ z| ≤ 1/2 := by
  by_cases n : foldZ z = 0
  · rw [n, abs_zero]; norm_num
  have h := sw_support (right_ne_zero_of_mul (left_ne_zero_of_mul n))
  have h' := sw_support (right_ne_zero_of_mul n)
  have m (x y : K) : |x*y.smoothTransition| ≤ |x| := by
    rw [abs_mul, abs_of_nonneg (K.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (K.smoothTransition.le_one _)
  exact (m ..).trans ((m ..).trans (abs_le.mpr ⟨by linarith only [h'.1], by linarith only [h.1]⟩))

lemma foldZ_lt (z) : |foldZ z| < 1 :=
  (foldZ_le _).trans_lt (by norm_num)

lemma sec_foldZ (z) : Firm 0 (1 - foldZ z^2) := by
  have := sq_le_sq.mpr ((foldZ_le z).trans (le_abs_self _))
  have a : 3/4 ≤ 1 - foldZ z^2 := by linarith only [this]
  have b : 1 - foldZ z^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  zprice +sign [a, b]

lemma arc_foldZ {f : K → K} (h : Arc f) (hf : ∀ t ∈ delta, High 0 (f t - f 0)) :
    Arc (fun t => foldZ (f t)) := by
  refine Arc.mul (.mul h (.smoothTransition (.sub (.const _) (.mul (.const _) h)) ?_))
    (.smoothTransition (.add (.const _) (.mul (.const _) h)) ?_)
  · intro t ht
    rw [sub_sub_sub_cancel_left, ← mul_sub]; zprice [hf t ht]
  · intro t ht
    rw [add_sub_add_left_eq_sub, ← mul_sub]; zprice [hf t ht]

end

def sashC (x : XY) := K.sqrt (1 - foldZ x.2 ^ 2)
def seat (r : KS3) (x : XY) := latS r x.1 (foldZ x.2)
def east (r : KS3) (x : XY) : V :=
  r.rotate *ᵥ arr3 (-K.sin x.1) (K.cos x.1) 0
def north (r : KS3) (x : XY) : V :=
  r.rotate *ᵥ arr3 (-foldZ x.2 * K.cos x.1) (-foldZ x.2 * K.sin x.1) (sashC x)
def leanDir (r : KS3) (x d : XY) : V :=
  (sashC x * d.1) • east r x + (d.2 / sashC x) • north r x
def chord (r : KS3) (x : XY) (l : K) (d : XY) : V :=
  ∫ᶻ t : K, leanDir r (x + t • l • d) d ∂unitZ

variable (r : KS3) (x d : XY)

lemma sashC_firm : Firm 0 (sashC x) := by
  unfold sashC; zprice +sign [sec_foldZ x.2]

lemma sashC_sq : sashC x ^ 2 = 1 - foldZ x.2 ^ 2 := K.sq_sqrt (sec_foldZ _).1.le

lemma spot_seat : spot (seat r x) =
    r.rotate *ᵥ arr3 (sashC x * x.1.cos) (sashC x * x.1.sin) (foldZ x.2) := by
  rw [seat, spot_latS, KS2.longitude_val _ _ (foldZ_lt _).le]; rfl

lemma east_unit : east r x ⬝ᵥ east r x = 1 := by
  simp only [east, KS3.rotate_dot]
  simp [dotProduct, Fin.sum_univ_three, arr3]
  linear_combination x.1.sin_sq_add_cos_sq

lemma north_unit : north r x ⬝ᵥ north r x = 1 := by
  simp only [north, KS3.rotate_dot]
  simp [dotProduct, Fin.sum_univ_three, arr3]
  linear_combination foldZ x.2 ^ 2 * x.1.sin_sq_add_cos_sq + sashC_sq x

lemma east_north : east r x ⬝ᵥ north r x = 0 := by
  simp only [east, north, KS3.rotate_dot]
  simp [dotProduct, Fin.sum_univ_three, arr3]
  ring

lemma chord2_lean : chord2 (leanDir r x d) =
    (sashC x * d.1)^2 + (d.2 / sashC x)^2 := by
  simp only [chord2, leanDir, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, east_unit, north_unit, east_north,
    dotProduct_comm (north r x) (east r x), smul_eq_mul]
  ring

lemma price_lean {p} : Price p (leanDir r x d) ↔ Price p d := by
  change _ ↔ Price p (d.1, d.2)
  constructor <;> intro h <;> zprice +sign [h, chord2_lean r x d, sashC_firm x]

lemma cross_east : cross3 (east r x) (spot (seat r x)) = -north r x := by
  rw [east, north, spot_seat, rot_cross, ← mulVec_neg]
  apply congrArg
  funext i; fin_cases i <;> simp [cross3, arr3]
  · ring
  · ring
  · linear_combination -sashC x * x.1.sin_sq_add_cos_sq

lemma cross_north : cross3 (north r x) (spot (seat r x)) = east r x := by
  rw [east, north, spot_seat, rot_cross]
  apply congrArg
  funext i; fin_cases i <;> simp [cross3, arr3]
  · linear_combination -x.1.sin * sashC_sq x
  · linear_combination x.1.cos * sashC_sq x
  · ring

section
variable {A R : Type} [Reps A R] {S : Set A}
  {x d : A → XY} {l : A → K}

@[scoped zmove]
lemma lift_seat (h : LiftsOn x S) : LiftsOn (fun y => seat r (x y)) S := by
  unfold seat foldZ
  zmove [lift_latS, h]

@[scoped zmove]
lemma lift_lean (h : LiftsOn x S) (g : LiftsOn d S) :
    LiftsOn (fun y => leanDir r (x y) (d y)) S := by
  unfold leanDir east north sashC foldZ arr3
  zmove [h, g]
  exact fun y _ => (sashC_firm (x y)).ne

@[scoped zmove]
lemma lift_chord (h : LiftsOn x S) (g : LiftsOn d S) (a : LiftsOn l S) :
    LiftsOn (fun y => chord r (x y) (l y) (d y)) S := by
  unfold chord
  apply LiftsOn.integralZ_finite
  zmove [h, g, a]; zside

end

section
variable {x : K → XY}

abbrev wiggle (x : K → XY) := ∀ t ∈ delta, High 0 (x t - x 0)

lemma arc_seat (h : Arc x) (m : wiggle x) : Arc (fun y => seat r (x y)) :=
  arc_spin (.const _) (arc_lonSp h.fst (arc_foldZ h.snd fun _ hy => (m _ hy).snd)
    (fun _ hy => (m _ hy).fst) (fun _ _ => foldZ_lt _) (fun _ _ => (sec_foldZ _).2))

@[scoped zmove]
lemma arc_mv {f : K → V} (hf : Arc f) (Q : Spectrum2) :
    Arc (fun y => Q *ᵥ f y) := by unfold mulVec; zmove [hf]

lemma arc_lean (h : Arc x) (m : wiggle x) : Arc (fun y => leanDir r (x y) d) := by
  have hz := arc_foldZ h.snd (fun _ hy => (m _ hy).snd)
  have hc : Arc (fun y => sashC (x y)) :=
    .sqrt (.sub (.const _) (hz.pow 2)) (sec_foldZ _).2.low
      (fun _ _ => (sec_foldZ _).2.price.sub (sec_foldZ _).2.price)
  have q := Arc.div (.const d.2) hc (fun _ _ => (sashC_firm _).2.price) (sashC_firm _).2.low
  have f y hy := (m y hy).fst.price
  unfold leanDir east north arr3
  zmove [hc, q, hz, h.fst.sin f, h.fst.cos f]

lemma price_unit {y : K} (hy : y ∈ unitZ.set) : Price 0 y := by
  rw [unitZ_set_k] at hy
  exact Price.one.of_le hy.1 hy.2

lemma arc_chord (h : Arc x) (m : wiggle x) {l : K → K} (g : Arc l)
    (p : ∀ t ∈ delta, High 0 (l t • d)) :
    Arc (fun y => chord r (x y) (l y) d) := by
  refine arc_integralZ_finite (fun t ht => arc_lean _ _ ?_ ?_) (fun y hy => ?_)
  · zmove [h, g]
  · intro y hy
    rw [add_sub_add_comm, ← smul_sub]
    zprice [m y hy, price_unit ht, p y hy, p 0 zero_mem_delta]
  · zmove

end

variable (l : K)

lemma chord_zero : chord r x 0 d = leanDir r x d := by
  simp only [chord, zero_smul, smul_zero, add_zero, unitZ_const]

lemma price_chord {p} (h : Price p d) : Price p (chord r x l d) := by
  rw [← zero_add p]
  exact price_integralZ_finite (by rw [unitZ_mass]; exact .one) (by zmove)
    (fun _ _ => (price_lean ..).mpr h)

lemma radius_change {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (f : K → A) (b c : ℝ) {p} {u : K}
    (h : ∀ {l}, Arc l → (∀ t ∈ delta, High b (l t)) → Arc (fun t => f (l t)))
    (hp : ∀ {t}, High b t → Price c (f t))
    (hb : b < p) (hu : Price p u) :
    Price (c + (p - b)) (f u - f 0) := by
  have k t (ht : t ∈ delta) : High b (mon b*t) := by zprice [show High 0 t from ht]
  have m : Price (p - b) (u/mon b) := by zprice [hu]
  have n : u/mon b ∈ delta := m.high (sub_pos.mpr hb)
  have v := (h (.mul (.const _) .id) k).price_sub (fun _ ht => hp (k _ ht)) n zero_mem_delta
    (by rwa [sub_zero])
  rwa [mul_div_cancel₀ _ (mon_pos _).ne', mul_zero] at v

lemma wiggle_const : wiggle (fun _ => x) := by
  intro t ht; rw [sub_self]; exact .zero

lemma via_chord {p b : ℝ} (hd : Price b d) (hl : High (-b) l)
    (h : Price p (chord r x l d)) : Price p d := by
  by_contra hn
  obtain ⟨c, hc⟩ := exists_exact (show d ≠ 0 by zprice [hn])
  obtain ⟨e, he, hl⟩ := hl
  have v := radius_change (fun s => chord r x s d) (-b) c (fun g k =>
    arc_chord _ _ (.const _) (wiggle_const _) g (fun t ht => by zprice [hd, k t ht]))
    (fun _ => price_chord _ _ _ _ hc.price) he hl
  rw [chord_zero] at v
  apply hc.low
  have hlean : High c (leanDir r x d) := by zprice [hc, v, he, h, hn]
  obtain ⟨_, ha, k⟩ := hlean
  exact ⟨_, ha, (price_lean ..).mp k⟩

lemma lean_neg : leanDir r x (-d) = -leanDir r x d := by
  simp only [leanDir, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_div, neg_smul, neg_add]

lemma reflect_unit {f : K → V} (hf : Lifts f) :
    integralZ unitZ f = ∫ᶻ t, f (1 - t) ∂unitZ := by
  have v := boxZ_eq_unitZ (a := 1) (b := 0) (hf.restrict _)
  rw [boxZ_symm_k (hf.restrict _), Cart.content_k, zero_sub, neg_one_smul, neg_inj] at v
  exact v.trans (integralZ_congr' (fun x _ => by
    change f (1 + (0 - 1)*x) = _
    rw [zero_sub, neg_one_mul, ← sub_eq_add_neg]))

lemma chord_reverse : chord r (x + l • d) l (-d) = -chord r x l d := by
  rw [chord, chord, reflect_unit (by zmove), ← integralZ_neg]
  refine integralZ_congr' (fun t _ => ?_)
  rw [lean_neg, smul_neg, smul_neg, sub_smul, one_smul]
  rw [neg_sub, ← add_sub_assoc, add_right_comm, add_sub_cancel_right]

abbrev periodX (n : K) : XY := (2*K.pi*n, 0)

section
variable {n : K} (hn : IntK n)
include hn

lemma lean_period : leanDir r (x + periodX n) d = leanDir r x d := by
  simp only [leanDir, east, north, sashC, periodX, Prod.fst_add, Prod.snd_add, add_zero,
    mul_comm (2*K.pi) n, K.sin_add_int_mul_two_pi _ hn, K.cos_add_int_mul_two_pi _ hn]

lemma chord_period : chord r (x + periodX n) l d = chord r x l d := by
  unfold chord
  exact integralZ_congr' (fun t _ => by rw [add_right_comm, lean_period _ _ _ hn])

lemma seat_period : seat r (x + periodX n) = twist (K.pi*n) (seat r x) := by
  apply Subtype.ext
  simp only [seat, periodX, Prod.snd_add, add_zero, Prod.fst_add, latS, polarUnit, lonSp_period _ _ hn,
    spin_phase]
  rfl

lemma wing_seat_period (i : Fin 2) :
    wing (seat r (x + periodX n)) i = wing (seat r x) i := by
  simp only [wing, seat_period _ _ hn, spark_twist, sq, ← KC.phase_add,
    show K.pi*n + K.pi*n = n*(2*K.pi) by ring, KC.phase_int_mul_two_pi hn, one_smul]

lemma spot_period : spot (seat r (x + periodX n)) = spot (seat r x) := by
  rw [seat_period _ _ hn, spot_twist]

end

def plane (x : XY) : V :=
  let c := K.sqrt (1 - x.2^2)
  arr3 (c * x.1.cos) (c * x.1.sin) x.2

lemma seat_eq (hz : High 0 x.2) : seat r x = latS r x.1 x.2 := by
  rw [seat, foldZ_eq hz]

lemma spot_plane (hz : High 0 x.2) : r.rotate *ᵥ plane x = spot (seat r x) := by
  rw [spot_seat, sashC, foldZ_eq hz]
  rfl

lemma has_plane {f : K → XY} {t} (h : HasDifZ f t 1 d) (hz : High 0 (f t).2) :
    HasDifZ (fun u => r.rotate *ᵥ plane (f u)) t 1 (leanDir r (f t) d) := by
  rw [leanDir, east, north, ← mulVec_smul, ← mulVec_smul, ← mulVec_add]
  have nz := (sashC_firm (f t)).ne
  have p := (sec_foldZ (f t).2).1
  unfold sashC at *
  rw [foldZ_eq hz] at *
  have a := ((HasDifZ.const 1).sub (h.snd.pow 2)).sqrt p
  refine HasDifZ.linear (f := fun u => plane (f u)) ?_ (Matrix.toLin' r.rotate)
  refine hasDifZ_pi_iff.mpr (fun i => ?_)
  fin_cases i <;> simp [plane, arr3, nz]
  · exact d_eq (a.mul h.fst.cos) (by ring)
  · exact d_eq (a.mul h.fst.sin) (by ring)
  · exact h.snd

lemma lean_smul : leanDir r x (l • d) = l • leanDir r x d := by
  simp only [leanDir, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_left_comm _ l, mul_div_assoc,
    smul_add, smul_smul]

lemma chord_true (hz : High 0 x.2) (hj : High 0 (l • d)) :
    l • chord r x l d = jump (seat r x) (seat r (x + l • d)) := by
  rw [chord, ← integralZ_smul, unitZ]
  let f (t : K) := r.rotate *ᵥ plane (x + t • l • d)
  rw [show (Cart.one : K) = 1 from rfl, integralZ_eq_sub (f := f)]
  · rw [jump, ← spot_plane r x hz, ← spot_plane r (x + l • d) (hz.add hj.snd)]
    simp only [f, one_smul, zero_smul, add_zero]
  · unfold f plane arr3; zmove
  · zmove
  intro t ht
  have ha : High 0 (x + t • l • d).2 := by
    have h : High 0 (t • l • d) := by
      rw [Set.uIoo_of_le zero_le_one] at ht
      zprice [hj, show Price 0 t from Price.one.of_le ht.1.le ht.2.le]
    exact hz.add h.snd
  rw [← lean_smul]
  apply has_plane _ _ (f := fun u => x + u • l • d) _ ha
  simpa using (HasDifZ.const x).add ((HasDifZ.id (x := t) (v := 1)).smul (.const (l • d)))

end

/-! ## Layer density -/

abbrev spanG (a : ℝ) := mon (-100*a)

def snip (a : ℝ) (d : XY) : K :=
  cap (-200*a) d.1 * cap (-200*a) d.2

def cloud (a : ℝ) (d : V) : K :=
  (2 / spanG a ^ 2) * K.exp (-(chord2 d * (spanG a ^ 2)⁻¹))

/-- Actual frequency jump k written in terms of midpoint n and chord d. -/
def wire (h t e f : K) (d n : V) : V :=
  ((f - e) * h⁻¹) • n + ((e + f)/2*t) • d

/-- Integrand before energy Fourier transform. Scaled out and in energies
e and f; angular input x + th d, output x. -/
def score (a : ℝ) (r : KS3) (i j : Fin 2) (h t : K)
    (x d : XY) (e f : K) (D : Bell) : KC :=
  let m := chord r x (t*h) d
  let o := seat r x
  let b := seat r (x + (t*h) • d)
  ((snip a d * cloud a m * door (50*a) e f : K) : KC) *
    amp h t e f m (mid o b) (wire h t e f m (mid o b))
      (bar (wing o i)) (wing b j) D

variable (a : ℝ) (r : KS3) (i j : Fin 2) (h t : K) (x d : XY) (e f : K) (D : Bell)

lemma score_add (F) :
    score a r i j h t x d e f (D + F) =
      score a r i j h t x d e f D + score a r i j h t x d e f F := by
  rw [score, score, score, amp_add, mul_add]

lemma score_smul (z : K) :
    score a r i j h t x d e f (z • D) = (z : KC) * score a r i j h t x d e f D := by
  rw [score, score, amp_smul, mul_left_comm]

lemma snip_neg : snip a (-d) = snip a d := by
  simp only [snip, Prod.fst_neg, Prod.snd_neg, cap_neg]

lemma cloud_neg (v) : cloud a (-v) = cloud a v := by
  simp only [cloud, chord2_neg]

lemma mid_swap (b o) : mid b o = mid o b := by rw [mid, mid, add_comm]

lemma wire_swap (v n) : wire h t f e (-v) n = -wire h t e f v n := by
  rw [wire, wire, neg_add, ← neg_smul, ← neg_mul, neg_sub, smul_neg, add_comm e]

lemma score_reverse :
    score a r j i h t (x + (t*h) • d) (-d) f e D =
      conj (score a r i j h t x d e f D) := by
  rw [score, score, snip_neg, chord_reverse, cloud_neg, smul_neg, add_neg_cancel_right, wire_swap,
    door_swap, mid_swap, map_mul, KC.conj_ofK, conj_amp, bar_bar]

lemma score_period {n} (hn : IntK n) :
    score a r i j h t (x + periodX n) d e f D = score a r i j h t x d e f D := by
  simp only [score, add_right_comm x (periodX n), mid, chord_period _ _ _ _ hn,
    wing_seat_period _ _ hn, spot_period _ _ hn]

section
variable {A R : Type} [Reps A R] {S : Set A}

lemma lift_cloud {v} (hv : LiftsOn v S) : LiftsOn (fun u => cloud a (v u)) S :=
  .mul (.const _) (.exp (.neg (.mul (lift_chord2 hv) (.const _))) (fun _ _ =>
    .of_nonpos (neg_nonpos.mpr (mul_nonneg (chord2_nonneg _) (by positivity)))))

@[scoped zmove]
lemma lift_score : ∀ {t x d e f D}, LiftsOn t S → LiftsOn x S → LiftsOn d S →
    LiftsOn e S → LiftsOn f S → LiftsOn D S →
    LiftsOn (fun u => score a r i j h (t u) (x u) (d u) (e u) (f u) (D u)) S := by
  unfold score snip mid wing wire; dsimp only
  zmove [lift_door, lift_cloud] <;> zside

end

lemma arc_score {e f D} (he : Arc e) (hf : Arc f) (hc : Arc D)
    (ve : ∀ u ∈ delta, Price (50*a) (e u - e 0)) (vf : ∀ u ∈ delta, Price (50*a) (f u - f 0)) :
    Arc (fun u => score a r i j h t x d (e u) (f u) (D u)) := by
  unfold score wire; dsimp only
  zmove [he, hf, hc, arc_door he hf ve vf]

variable {a r i j h t x d e f D}

lemma snip_cut (n : snip a d ≠ 0) : Price (-200*a) d :=
  ⟨cap_support (left_ne_zero_of_mul n), cap_support (right_ne_zero_of_mul n)⟩

lemma cloud_cut {v} (n : cloud a v ≠ 0) : Price (-100*a) v := by
  have k := exp_neg_support (mul_nonneg (chord2_nonneg _) (by positivity)) (right_ne_zero_of_mul n)
  unfold spanG at k; zprice [k]

structure Scroll (a : ℝ) (d : XY) (e f : K) (D : Bell) : Prop where
  angle : Price (-200*a) d
  out : Price (-50*a) e
  inp : Price (-50*a) f
  test : D ≠ 0

lemma back_ne {x : K} (h : (x : KC) ≠ 0) : x ≠ 0 := fun n => h (by rw [n, KC.ofK_zero])

lemma scroll (n : score a r i j h t x d e f D ≠ 0) : Scroll a d e f D := by
  have k := back_ne (left_ne_zero_of_mul n)
  obtain ⟨_, he, hf, p, _⟩ := door_support (right_ne_zero_of_mul k)
  refine ⟨snip_cut (left_ne_zero_of_mul (left_ne_zero_of_mul k)),
    by zprice [he, p], by zprice [hf, p], fun w => right_ne_zero_of_mul n ?_⟩
  rw [w, amp_zero]

lemma arc_cloud {v} (h : Arc v) (p : ∀ t ∈ delta, Price (-100*a) (v t)) :
    Arc (fun t => cloud a (v t)) := by
  refine .mul (.const _) (.exp (.neg (.mul (arc_chord2 h) (.const _)))
    (.of_nonpos (neg_nonpos.mpr (mul_nonneg (chord2_nonneg _) (by positivity)))) ?_)
  intro t ht; unfold spanG
  zprice [p t ht, p 0 zero_mem_delta]

lemma arc_wing {s} (h : Arc s) : Arc (fun t => wing (s t) i) := by
  unfold wing
  zmove [h]

/-- Angular regularity, also allowing `h` to vary if the only possible
singularity (energy difference over h) is controlled. -/
lemma arc_score_row {h x}
    (hh : Arc h) (hx : Arc x) (m : wiggle x)
    (k : ∀ u ∈ delta, High (200*a) (t*h u))
    (v : Arc (fun u => (f - e)*(h u)⁻¹)) :
    Arc (fun u => score a r i j (h u) t (x u) d e f D) := by
  apply arc_supp
  intro u hu n
  have hd := (scroll n).angle
  have hd' : Price (-100*a) d :=
    via_chord r (x u) d (t*h u) hd (by zprice [k u hu]) (cloud_cut
      (right_ne_zero_of_mul (left_ne_zero_of_mul (back_ne (left_ne_zero_of_mul n)))))
  have l := (Arc.const t).mul hh
  have g s (hs : s ∈ delta) : High 0 ((t*h s) • d) := by zprice [k s hs, hd]
  have c := arc_chord r d hx m l g
  have ac := arc_cloud c (fun _ _ => price_chord _ _ _ _ hd')
  have i₀ := arc_seat r hx m
  have i₁ := arc_seat r (hx.add (l.smul (.const d))) (fun s hs => by
    rw [add_sub_add_comm]
    exact (m s hs).add ((g s hs).sub (g 0 zero_mem_delta)))
  unfold score wire mid; dsimp only
  zmove [hh, v, c, ac, i₀, i₁, arc_wing]

lemma price_snip (a) (d) : Price 0 (snip a d) :=
  ((price_cap _ _).mul (price_cap _ _)).mono (zero_add _).ge

lemma price_cloud (a) (v) : Price (200*a) (cloud a v) := by
  unfold cloud spanG
  zprice [exp_neg_price (mul_nonneg (chord2_nonneg v)
    (show 0 ≤ (mon (-100*a) ^ 2)⁻¹ by positivity))]

lemma price_seat_wing {b w : ℝ} (hd : Price (-b) d) (hw : 0 ≤ w) (hh : Price (b + w) h) :
    Price w (wing (seat r (x + h • d)) i - wing (seat r x) i) := by
  rcases hw.eq_or_lt with hb|hb
  · rw [← hb]
    exact (price_wing _ _).sub (price_wing _ _)
  have k := radius_change (fun u => wing (seat r (x + u • d)) i) b 0
    (fun v n => arc_wing (arc_seat _ (.add (.const _) (v.smul (.const _))) (fun u hu => by
      rw [add_sub_add_left_eq_sub]
      zprice [hd, n u hu, n 0 zero_mem_delta]))) (fun _ => price_wing _ _)
    (by zprice [hb]) hh
  rwa [zero_smul, add_zero, zero_add, add_sub_cancel_left] at k

/-- Flip gain (see `price_amp`; the non-flip case uses w=0). Degree-four
requires equal energies so the large longitudinal jump drops out. -/
lemma price_score_big {w q : ℝ}
    (ha : 0 < a) (hh : Price 0 h) (ht : Price 0 t)
    (hD : Price q D) (static : f = e ∨ D.1.2 = 0) (hw : 0 ≤ w)
    (flip : 0 < w → i ≠ j ∧ Price (200*a + w) h ∧ Price (w/2 - 300*a) (f - e)) :
    Price (q + 2*w - 10^4*a) (score a r i j h t x d e f D) := by
  by_cases n : score a r i j h t x d e f D = 0
  · rw [n]; exact .zero
  obtain ⟨hd, he, hf, -⟩ := scroll n
  unfold score
  let o := seat r x
  let b := seat r (x + (t*h) • d)
  let m := chord r x (t*h) d
  let k := ((e + f)/2*t) • m
  change Price _ (((snip a d * cloud a m * door (50*a) e f : K) : KC) *
    amp h t e f m (mid o b) (wire h t e f m (mid o b)) (bar (wing o i)) (wing b j) D)
  have eq : amp h t e f m (mid o b) (wire h t e f m (mid o b)) (bar (wing o i)) (wing b j) D =
      amp h t e f m (mid o b) k (bar (wing o i)) (wing b j) D := by
    rcases static with rfl|s
    · rw [wire, sub_self, zero_mul, zero_smul, zero_add]
    · simp only [amp, electric, dab, s, Pi.zero_apply, smul_zero]
  rw [eq, ← wing_rev]
  have mp : Price (-200*a) m := price_chord _ _ _ _ hd
  have kp : Price (-(300*a)) k := by unfold k; zprice [ha, he, hf, mp, ht]
  have wb := price_wing b j
  have wo := price_wing o i.rev
  have jump : Price w (wing b j - wing o i.rev) ∧ Price (w/2 - 300*a) (f - e) := by
    rcases hw.eq_or_lt with u|u
    · rw [← u]; exact ⟨wb.sub wo, by zprice [ha, he, hf]⟩
    obtain ⟨n, g, p⟩ := flip u
    rw [show i.rev = j from by revert n; fin_cases i <;> fin_cases j <;> decide]
    exact ⟨price_seat_wing (b := 200*a) (by zprice [hd]) hw (by zprice [g, ht]), p⟩
  have hp := price_amp (by zprice [ha]) hh ht (he.mono (by zprice [ha]))
    (hf.mono (by zprice [ha])) (by zprice [ha]) mp (price_mid o b) kp wo wb
    (wing_null ..) (wing_null ..) hw jump.1 jump.2 hD
  zprice [price_snip a d, price_cloud a m, price_door (50*a) e f, hp, ha]

lemma price_score {q : ℝ}
    (ha : 0 < a) (hh : Price 0 h) (ht : Price 0 t)
    (hD : Price q D) (s : f = e ∨ D.1.2 = 0) :
    Price (q - 10^4*a) (score a r i j h t x d e f D) :=
  (price_score_big ha hh ht hD s le_rfl (fun n => (lt_irrefl _ n).elim)).mono (by zprice [])

section
variable (a r i t x d e D)

/-! ## Static principal numerator -/

def quad (Q : Spectrum2) (m : V) : K :=
  ∑ i, ∑ j, Q i j * (m i * m j)
def quart (Q : Spectrum4) (m : V) : K :=
  ∑ i, ∑ j, ∑ k, ∑ l, Q i j k l * (m i * m j * m k * m l)

def sound (t e : K) (m n : V) (D : Bell) : KC :=
  ((t * e^4 * quad D.1.1 m - t^3 * e^6 * quart D.1.2 m : K) : KC) -
    (KC.I/K.pi) * ((e^3 * (D.2 ⬝ᵥ cross3 m n) : K) : KC)

lemma zip_dab (Q : Spectrum) (m : V) :
    zipWV (dab (t • m) Q) (liftV m) (liftV m) =
      ((quad Q.1 m - t^2 * quart Q.2 m : K) : KC) := by
  simp only [zipWV, dab, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Pi.smul_apply,
    liftV, smul_eq_mul, ← KC.ofK_mul, ← KC.ofK_sum, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, quad, quart]
  rw [sum_22]
  simp only [Finset.mul_sum]
  apply congrArg; apply congrArg
  iterate 4 refine Finset.sum_congr rfl (fun _ _ => ?_)
  ring

lemma cyc (v m n : V) : liftV n ⬝ᵥ liftV (cross3 v m) = ((v ⬝ᵥ cross3 m n : K) : KC) := by
  rw [← kcross3_dot, dotProduct_comm _ n]
  simp only [dotProduct, liftV, ← KC.ofK_mul, ← KC.ofK_sum]

lemma amp_static (m n : V) (c b : W) (h : c ⬝ᵥ b = 2) :
    amp 0 t e e m n (wire 0 t e e m n) c b D = 8 * sound t e m n D := by
  simp only [amp, electric, current, pole, wire, h, sub_self, zero_mul, zero_smul, add_zero, zero_add,
    pow_two, mul_zero, zip_both, zip_dab, deck, KC.ofK_zero, smul_dotProduct, smul_eq_mul, cyc, sound]
  push_cast
  rw [add_self_div_two]
  ring

lemma mid_self (q) : mid q q = spot q := by
  rw [mid, ← two_smul K, inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)]

lemma score_nil :
    score a r i i 0 t x d e e D =
      ((snip a d * cloud a (leanDir r x d) * door (50*a) e e : K) : KC) *
        (8 * sound t e (leanDir r x d) (spot (seat r x)) D) := by
  rw [score, mul_zero, chord_zero, zero_smul, add_zero, mid_self, amp_static _ _ _ _ _ _ _ (wing_norm ..)]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult
