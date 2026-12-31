module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone.Signal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxStep
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude

/-!
# Angle of motion

The light cone measure through an arc rephasing both null coordinates
together (ADS qpackwall: Motion of the light cone). As there, the key is
that both distances to the angular endpoints have a product formula in
sines.

* Diagonal Fubini and rectangle formula for the pulse.
* Product identities.
* Under motion the sines change by near-unit factors. Thus the angle
  varies on an arc and by very little.
* Comoving change of variables on the rectangle; arc integration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone.Car

set_option autoImplicit false

noncomputable section

section

open ZoomCalc Box

open scoped ZoomCalc.ZRead KArith

local notation "sin" => K.sin
local notation "cos" => K.cos
local notation "π" => K.pi

/-! ## Diagonal shear of a rectangle -/

section
variable [Zoom] [IntegrationTheory] [GenericTheory]

theorem continuous {f : K → KC} (hf : Lifts f) : ContAtZ f 0 := by
  intro p
  obtain ⟨q,hq⟩ := (boxZ (-1:K) 1).compact_set.uniform (hf.restrict _) (p+1)
  rw [interval (by karith)] at hq
  refine ⟨max 0 q, fun x (hx : High _ _) => (hq _ ?_ _ ?_ ?_).high (by karith)⟩
  · have h := (hx.mono (le_max_left ..)).abs_lt ExactPrice.one.low
    rw [sub_zero, abs_one] at h
    exact abs_le.mp h.le
  · exact ⟨by karith, by karith⟩
  · exact hx.price.mono (le_max_right ..)

variable {w : K → K → KC}
open ZoomCalc.LiftsOn renaming id → lId
open Function (uncurry)

omit [IntegrationTheory] [GenericTheory] in
theorem both (hw : Lifts (uncurry w)) {X R : Type} [Reps X R] {s : Set X} {f g : X → K}
    (hf : LiftsOn f s) (hg : LiftsOn g s) : LiftsOn (fun x => w (f x) (g x)) s :=
  (hf.pair hg).post hw

theorem lim_primitive (h : Lifts (uncurry w)) (a : K) :
    LimZ (puncturedZ 0)
      (fun t => t⁻¹ • ((∫ᶻ x in 0..a+t, w t x) - ∫ᶻ x in 0..a, w t x))
      (w 0 a) := by
  have l : Lifts (fun t => ∫ᶻ x, w t (a+t*x) ∂unitZ) :=
    .integralZ_finite (both h lId.fst (.add (.const a) (.mul lId.fst lId.snd)))
  have e := LimZ.punctured.cont (continuous l)
  simp only [zero_mul, add_zero, integralZ_const, unitZ_mass, one_smul] at e
  refine e.congr (eventually_ne_puncturedZ.mono ?_)
  intro t ht
  have m : Lifts (w t) := both h (.const t) .id
  have b : Cart.boxMap a (a+t) = fun x => a+t*x := by
    funext x; change a + (a+t - a)*x = _; rw [add_sub_cancel_left]
  simp only

  rw [← boxZ_add_k (b := a) (m.restrict _), add_sub_cancel_left,
      boxZ_eq_unitZ (m.restrict _), b, Cart.content_k, add_sub_cancel_left, inv_smul_smul₀ ht]

omit [IntegrationTheory] [GenericTheory] in
theorem int_self (a : K) (f : K → KC) : integralZ (boxZ a a) f = 0 := by
  have e : Set.EqOn f (fun _ => f a) (boxZ a a).set := by rw [interval le_rfl]; simp
  rw [integralZ_congr e, integralZ_const_boxZ, Cart.content_k, sub_self, zero_smul]

/-- Differentiate the integral on a rectangle with top right corner
moving diagonally. -/
theorem triangle (h : Lifts (uncurry w)) (a c : K) :
    (∫ᶻ x in 0..a, ∫ᶻ s in 0..x+c, w x s) +
      (∫ᶻ x in 0..a, ∫ᶻ y in 0..x, w y (x+c)) =
    ∫ᶻ s in 0..a+c, ∫ᶻ x in 0..a, w x s := by
  let P (x b : K) := ∫ᶻ s in 0..b, w x s
  let Q (s b : K) := ∫ᶻ x in 0..b, w x s
  have p : Lifts (uncurry P) := liftsOn_boxZ (.const _) lId.snd (both h lId.fst.fst lId.snd)
  have q : Lifts (uncurry Q) := liftsOn_boxZ (.const _) lId.snd (both h lId.snd lId.fst.fst)
  let F (x : K) := ∫ᶻ y in 0..x, P y (x+c)
  have l : Lifts F :=
    liftsOn_boxZ (.const _) lId (both p lId.snd (lId.fst.add (.const c)))
  have swap (b d) : (∫ᶻ x in 0..b, P x d) = ∫ᶻ s in 0..d, Q s b :=
    integralZ_swap_finite (h.restrict _)
  change (∫ᶻ x in 0..a, P x (x+c)) + (∫ᶻ x in 0..a, Q (x+c) x) = _

  rw [← integralZ_add, integralZ_eq_sub (l.restrict _)]
  · rw [show F 0 = 0 from int_self _ _, sub_zero]
    exact swap a (a+c)
  · exact (both p .id (lId.add (.const c))).add (both q (lId.add (.const c)) .id)
  intro x _
  rw [hasDifZ_iff_limZ]
  have lx := lim_primitive (w := fun t y => P y (x+t+c)) (both p lId.snd (by zread)) x
  have ls := lim_primitive (w := fun _ s => Q s x) (both q lId.snd (.const x)) (x+c)
  rw [add_zero] at lx
  refine (lx.add ls).congr (.of_forall fun t => ?_)
  simp only [show t • (1:K) = t by rw [smul_eq_mul, mul_one]]
  rw [← swap, ← swap, add_right_comm x c, ← smul_add, sub_add_sub_cancel]

omit [GenericTheory] in
theorem int_sub {f : K → KC} (h : Lifts f) (a b c : K) :
    integralZ (boxZ a c) f - integralZ (boxZ a b) f = integralZ (boxZ b c) f :=
  (sub_eq_iff_eq_add'.mpr (boxZ_add_k (h.restrict _)).symm)

omit [IntegrationTheory] [GenericTheory] in
theorem int_congr {a b : K} (h : a ≤ b) {f g : K → KC}
    (e : ∀ x ∈ Set.Icc a b, f x = g x) : integralZ (boxZ a b) f = integralZ (boxZ a b) g :=
  integralZ_congr (by rw [interval h]; exact fun x => e x)

theorem diagonal (h : Lifts (uncurry w)) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ᶻ x in 0..a, ∫ᶻ y in 0..b, w x (x+y)) =
    ∫ᶻ s in 0..a+b, ∫ᶻ x in max 0 (s-b)..min a s, w x s := by
  let Q (s z : K) := ∫ᶻ x in 0..z, w x s
  have q : Lifts (uncurry Q) := liftsOn_boxZ (.const _) lId.snd (both h lId.snd lId.fst.fst)
  have hi :
      (∫ᶻ s in 0..a+b, Q s (min a s)) =
      (∫ᶻ s in 0..a, Q s s) + ∫ᶻ s in a..a+b, Q s a := by
    rw [← boxZ_add_k (b := a) (both q .id (by zread))]

    exact congrArg₂ _ (int_congr ha fun x hx => by rw [min_eq_right hx.2])
      (int_congr (le_add_of_nonneg_right hb) fun x hx => by rw [min_eq_left hx.1])
  have lo : (∫ᶻ s in 0..a+b, Q s (max 0 (s-b))) = ∫ᶻ x in 0..a, Q (x+b) x := by
    have e : Lifts (fun s => Q s (max 0 (s-b))) := both q .id (by zread)
    have p : (∫ᶻ s in 0..b, Q s (max 0 (s-b))) = 0 := by
      refine (int_congr hb (g := fun _ => 0) ?_).trans (integralZ_zero _)
      intro s hs
      rw [max_eq_left (sub_nonpos.mpr hs.2)]
      exact int_self _ _
    have t := boxZ_translate (a:=0) (b:=a) (t:=b) (e.restrict _)
    rw [zero_add] at t
    rw [← boxZ_add_k (b := b) (e.restrict _), p, zero_add, ← t]
    exact int_congr ha fun x hx => by rw [add_sub_cancel_right, max_eq_right hx.1]
  let J (c : K) := ∫ᶻ x in 0..a, ∫ᶻ s in 0..x+c, w x s
  have e (c : K) : J c =
      (∫ᶻ s in 0..a+c, Q s a) - ∫ᶻ x in 0..a, Q (x+c) x :=
    eq_sub_of_add_eq (triangle h a c)
  calc
    _ = J b - J 0 := by
      unfold J
      rw [← integralZ_sub]
      apply integralZ_congr
      intro x _
      have l : Lifts (w x) := both h (.const _) .id
      simp only [add_zero, int_sub l]
      simpa only [add_zero, add_comm _ x] using boxZ_translate (a:=0) (b:=b) (t:=x) (l.restrict _)
    _ = (∫ᶻ s in 0..a+b, Q s (min a s)) - ∫ᶻ s in 0..a+b, Q s (max 0 (s-b)) := by
      rw [e, e, hi, lo]
      simp only [add_zero]
      rw [sub_sub_sub_comm, int_sub (both q .id (.const a)), sub_sub_eq_add_sub, add_comm]
    _ = _ := by
      rw [← integralZ_sub]
      exact integralZ_congr fun s _ => int_sub (both h .id (.const s)) ..

end

/-! ## Sphere geometry -/

section
open scoped KArith.Vector
variable [Zoom]

open Rays (Vec)
variable (n : KS2)

theorem align : ∃ L : Vec →ₗ[K] Vec, L zenith = n.val ∧
    ∀ u v, L u ⬝ᵥ L v = u ⬝ᵥ v := by
  obtain ⟨e,h⟩ := Cell.orient (n.val ⬝ᵥ zenith)
  have g : flipBase e n.val ≠ 0 := by
    rw [flipBase, dotProduct_smul, smul_eq_mul]; karith [h]
  exact ⟨_, by rw [← flip_u n.2 g, flip_flip n.2 g], flip_dot n.2 g⟩

def aim (u : KS2) : KS2 := ⟨(align n).choose u.val,
  ((align n).choose_spec.2 ..).trans u.2⟩

theorem lifts_aim : Lifts (aim n) :=
  liftsOn_ksph_iff.mpr ((liftsOn_ksph_iff.mp LiftsOn.id).linear _)

def east (φ : K) : KS2 := aim n (KS2.longitude φ 0)

theorem perp (φ : K) : n.val ⬝ᵥ (east n φ).val = 0 := by
  have e := (align n).choose_spec.2 zenith (KS2.longitude φ 0).val
  rw [(align n).choose_spec.1, zenith_dot, KS2.longitude_z _ (by simp)] at e
  exact e

theorem aim_latitude (φ h : K) (he : |h| ≤ 1) :
    (aim n (KS2.longitude φ h)).val =
      h • n.val + K.sqrt (1-h^2) • (east n φ).val := by
  have e :
      (KS2.longitude φ h).val =
      h • zenith + K.sqrt (1-h^2) • (KS2.longitude φ 0).val := by
    rw [KS2.longitude_val _ _ he, KS2.longitude_val _ _ (by simp)]
    ext i
    fin_cases i <;> simp [K.sqrt_one, zenith]
  change (align n).choose _ = _
  rw [e, map_add, map_smul, map_smul, (align n).choose_spec.1]
  rfl

/-- Transverse azimuth. This also has a harmless rotation depending on r
(because we use the quaternion frame). -/
def sidereal (φ r : K) : Vec :=
  (-cos r) • (east n φ).val + (-sin r) • cross3 (east n φ).val n.val

def ray (φ r u v : K) : Vec := u • n.val + v • sidereal n φ r

theorem ray_dot (φ r u v : K) :
    ray n φ r u v ⬝ᵥ ray n φ r u v = u^2 + v^2 := by
  have e := perp n φ
  have d := (dotProduct_comm ..).trans e
  simp only [ray, sidereal, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, kcross3_dot_left, kcross3_dot_right, kcross3_dot_self,
    dot_kcross3_left, dot_kcross3_right, n.2, (east n φ).2, e, d, smul_eq_mul]
  karith [K.sin_sq_add_cos_sq r * v^2]

theorem sample_quaternion (φ r s h : K) (he : |h| ≤ 1) :
    (KS3.polar (-s) (aim n (KS2.longitude φ h)) * KS3.polar r n).val =
    packQ (ray n φ r (cos s * sin r - sin s * cos r * h) (sin s * K.sqrt (1-h^2)))
      (cos s * cos r + sin s * sin r * h) := by
  rw [KS3.val_mul, KS3.val_polar, KS3.val_polar, K.sin_neg, K.cos_neg, aim_latitude _ _ _ he]
  simp only [kmulQ, imQ_packQ, reQ_packQ]
  apply congrArg₂
  · rw [smul_kcross3, kcross3_smul, add_kcross3, smul_kcross3, smul_kcross3,
      kcross3_self, smul_zero, ray, sidereal]
    kmodule K
  · have e := (dotProduct_comm ..).trans (perp n φ)
    simp only [dotProduct_smul, add_dotProduct, smul_dotProduct, e, n.2, smul_eq_mul]
    karith

def along (r s d : K) : K := (cos s - cos r * cos d) * (sin r)⁻¹

def crop (r s d : K) : K := max (-|sin d|) (min |sin d| (along r s d))

/-- Sample on the cone at source polar radius d. We extend to all d
for integration. -/
def sample (φ r s d : K) : KS3 :=
  ⟨packQ (ray n φ r (crop r s d) (K.sqrt (sin d^2 - crop r s d^2))) (cos d), by
    have le : |crop r s d| ≤ |sin d| := abs_le.mpr
      ⟨le_max_left .., max_le (neg_le_self (abs_nonneg _)) (min_le_left ..)⟩
    rw [dot_packQ, ray_dot, K.sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr le))]
    karith [K.sin_sq_add_cos_sq d]⟩

theorem lifts_sample (r : K) :
    Lifts (fun u : K × K × K => sample n u.1 r u.2.1 u.2.2) := by
  have e : Lifts (fun φ => (east n φ).val) := liftsOn_ksph_iff.mp
    (show Lifts (east n) from
     (show Lifts (fun φ => KS2.longitude φ 0) by zread [@Reads.longitude]).post (lifts_aim n))
  apply liftsOn_ksph_iff.mpr
  simp only [sample, ray, sidereal, crop, along]
  zread [e,@Reads.packQ,@Reads.cross3]

variable {n} {φ r s d : K}

theorem sample_eq (hr : sin r ≠ 0) (q : KS3) (u v : K) (hv : 0 ≤ v)
    (hu : u * sin r = cos s - cos r * cos d)
    (e : q.val = packQ (ray n φ r u v) (cos d)) :
    sample n φ r s d = q := by
  have h := q.2
  rw [e, dot_packQ, ray_dot] at h
  have sq : sin d^2 - u^2 = v^2 := by karith [K.sin_sq_add_cos_sq d, h]
  have l : u^2 ≤ sin d^2 := sub_nonneg.mp (by rw [sq]; exact sq_nonneg v)
  obtain ⟨a,b⟩ := abs_le.mp (sq_le_sq.mp l)
  have g : crop r s d = u := by
    rw [crop, along, ← hu, mul_inv_cancel_right₀ hr, min_eq_right b, max_eq_right a]
  apply Subtype.ext
  simp only [sample, g, sq, K.sqrt_sq hv, e]

theorem sample_at_height (n : KS2) (φ : K) (hr : sin r ≠ 0) (hs : 0 ≤ sin s)
    {h : K} (he : |h| ≤ 1) (z : cos d = cos s * cos r + sin s * sin r * h) :
    sample n φ r s d =
      KS3.polar (-s) (aim n (KS2.longitude φ h)) * KS3.polar r n := by
  apply sample_eq hr _ _ _ _ _ (by rw [z]; exact sample_quaternion n φ r s h he)
  · exact mul_nonneg hs (K.sqrt_nonneg _)
  · rw [z]
    karith [K.sin_sq_add_cos_sq r * cos s]

end

/-! ## The rectangle formula -/

section
variable [Zoom] {r s : K}

theorem sine_pos (hr : r ∈ Set.Ioo 0 π) : 0 < sin r :=
  K.sin_pos_of_pos_of_lt_pi hr.1 hr.2

/-- On a diagonal of the rectangle, x increases with latitude h. -/
theorem latitude [ElemTheory] [IntegrationTheory] (hr : r ∈ Set.Ioo 0 π)
    (hs : s ∈ Set.Icc 0 π) {g j : K → KC} (hg : Lifts g)
    (e : ∀ d h : K, |h| ≤ 1 → cos d = cos s * cos r + sin s * sin r * h → j d = g h) :
    sin s • (∫ᶻ h in -1..1, g h) =
    ∫ᶻ x in max 0 (s-(π-r))..min r s,
      (2 * sin (r-x+(s-x)) * (sin r)⁻¹) • j (r-x+(s-x)) := by
  rcases hs.1.eq_or_lt with h | h
  · subst s
    rw [min_eq_right hr.1.le, max_eq_left (by karith [hr.2]), int_self, K.sin_zero, zero_smul]
  rcases hs.2.eq_or_lt with h' | h'
  · subst s
    rw [min_eq_left hr.2.le, sub_sub_cancel, max_eq_right hr.1.le, int_self, K.sin_pi, zero_smul]
  let a := max 0 (s-(π-r))
  let b := min r s
  let d (x : K) := r-x+(s-x)
  let f (x : K) := (cos (d x)-cos s*cos r) * (sin s*sin r)⁻¹
  have hab : a ≤ b := max_le (le_min hr.1.le h.le)
    (le_min (by karith [h']) (by karith [hr.2]))
  have ps := sine_pos (r:=s) ⟨h,h'⟩
  have p := mul_pos ps (sine_pos hr)
  have left : f a = -1 := by
    have k : cos (d a) = cos (s+r) := by
      unfold a d
      cases max_choice (0:K) (s-(π-r)) with
      | inl e => rw [e, sub_zero, sub_zero, add_comm]
      | inr e =>
        rw [e, show r-_+(s-(s-(π-r))) = π-(s+r)+π by karith, K.cos_add_pi,
          K.cos_pi_sub, neg_neg]
    unfold f; rw [k,K.cos_add]
    karith [mul_inv_cancel₀ p.ne']
  have right : f b = 1 := by
    have k : cos (d b) = cos (s-r) := by
      unfold b d
      rcases min_choice r s with x|x
      · rw [x, sub_self, zero_add]
      · rw [x, sub_self, add_zero, ← neg_sub s r, K.cos_neg]
    unfold f; rw [k,K.cos_sub]
    karith [mul_inv_cancel₀ p.ne']
  have D {x} (hx : x ∈ Set.Icc a b) : d x ∈ Set.Icc 0 π :=
    let ⟨sa,sb⟩ := le_min_iff.mp hx.2
    let ⟨sc,sd⟩ := max_le_iff.mp hx.1
    ⟨by unfold d; karith [sa,sb], by unfold d; karith [sc,sd]⟩
  have mono : MonotoneOn f (Set.Icc a b) := by
    intro x hx y hy xy
    have k := K.strictAntiOn_cos.antitoneOn (D hy) (D hx) (by unfold d; karith [xy])
    exact mul_le_mul_of_nonneg_right (sub_le_sub k le_rfl) (inv_nonneg.mpr p.le)
  let jac (x : K) := 2 * sin (d x) * (sin s*sin r)⁻¹
  have ch : ∀ x ∈ Set.uIoo a b, HasDifZ f x 1 (jac x) := by
    intro x _
    have k : HasDifZ d x 1 (0-1+(0-1)) := .add (.sub (.const _) .id) (.sub (.const _) .id)
    exact ((((hasDifZ_cos _ _).comp_k k).sub (.const _)).mul (.const _)).congr_value
      (by unfold jac; rw [smul_eq_mul]; karith)
  have t := boxZ_subst hg (by unfold f d; zread) (by unfold jac d; zread) ch
  rw [left,right] at t
  rw [← t, ← integralZ_smul]
  apply int_congr hab
  intro x hx
  have h1 := mono ⟨le_rfl,hab⟩ hx hx.1
  have h2 := mono hx ⟨hab,le_rfl⟩ hx.2
  rw [left] at h1
  rw [right] at h2
  have z : cos (d x) = cos s * cos r + sin s * sin r * f x := by
    unfold f
    karith [mul_inv_cancel₀ p.ne' * (cos (d x)-cos s*cos r)]
  rw [← e (d x) _ (abs_le.mpr ⟨h1,h2⟩) z, smul_smul]
  congr 1
  change _ = 2 * sin (d x) * _
  unfold jac
  rw [mul_inv]
  karith [mul_inv_cancel₀ ps.ne' * (2 * sin (d x) * (sin r)⁻¹)]

variable (n : KS2)

def density (b : KESU → KC) (t r s d : K) : KC :=
  KC.phase (-2*s) * kArea2.mass⁻¹ • ((2 * sin d * (sin r)⁻¹) •
    ∫ᶻ φ in 0..2*π, b (t-s, sample n φ r s d))

variable {b : KESU → KC}
open Function (uncurry)

theorem lifts_trace (hb : Lifts b) (t r s d : K) :
    Lifts (fun φ => b (t-s, sample n φ r s d)) := by
  zread [hb,lifts_sample n r]

variable [IntegrationTheory] [GenericTheory]

theorem lifts_density (hb : Lifts b) (t r : K) :
    Lifts (uncurry (density n b t r)) := by
  unfold density Function.uncurry
  refine .mul (by zread) (.smul (.const _) (.smul (by zread) (.integralZ_finite ?_)))
  unfold Function.uncurry
  zread [hb,lifts_sample n r]

variable [KBridgeTheory] [ElemTheory]

theorem slice (hr : r ∈ Set.Ioo 0 π) (hb : Lifts b) (t : K) (hs : s ∈ Set.Icc 0 π) :
    KC.phase (-2*s) * KS3.sine s (fun q => b (t-s,q)) (KS3.polar r n) =
    ∫ᶻ x in max 0 (s-(π-r))..min r s, density n b t r s (r-x+(s-x)) := by
  let f u := b (t-s, KS3.polar (-s) u * KS3.polar r n)
  have lf : Lifts f := by unfold f; zread [hb, @Reads.polar]
  have lg : Lifts (fun u => f (aim n u)) := (lifts_aim n).post lf
  let g (h : K) := ∫ᶻ φ in 0..2*π, f (aim n (KS2.longitude φ h))
  have l : Lifts g := by
    refine .integralZ_finite ?_
    exact (show LiftsOn (fun z : K × K => KS2.longitude z.2 z.1) _ by
      zread [@Reads.longitude]).post lg
  have e : integralZ kArea2 f = ∫ᶻ h in -1..1, g h :=
    (kArea_comp_matrix _ (aim n) lf (fun u => ((align n).choose.toMatrix'_mulVec u.val).symm)).symm.trans
      (kArea2_longitude lg)
  let j d := ∫ᶻ φ in 0..2*π, b (t-s, sample n φ r s d)
  have k := latitude hr hs (j:=j) l fun d h he z => by
    unfold j g f
    apply integralZ_congr
    intro φ _
    simp only [sample_at_height n φ (sine_pos hr).ne' (K.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2) he z]
  unfold KS3.sine density
  change KC.phase (-2*s) * sin s • integralZ kProb2 f = _
  rw [kProb_integral lf, e, smul_comm (sin s), k, integralZ_const_mul_c, integralZ_smul]

/-- Pulse at a point with polar coordinates (r,n), via a rectangle
of incoming null coordinates. -/
theorem rectangle (hr : r ∈ Set.Ioo 0 π) (hb : Lifts b) (t : K) :
    pulse b (t, KS3.polar r n) =
    ∫ᶻ x in 0..r, ∫ᶻ y in 0..π-r, density n b t r (x+y) (r-x+y) := by
  let w x s := density n b t r s (r-x+(s-x))
  have h : Lifts (uncurry w) := both (lifts_density n hb t r) LiftsOn.id.snd (by zread)
  have e := diagonal h hr.1.le (sub_nonneg.mpr hr.2.le)
  simp only [w, add_sub_cancel_left, add_sub_cancel] at e
  rw [e, pulse]
  exact int_congr K.pi_pos.le fun _ => slice n hr hb t

end

/-! ## Endpoint factors -/

section
variable [Zoom]
variable {r x y : K}

/-- The two endpoint complements: halves of one minus and one plus
the cosine of the angle between directions. -/
def lower (r x y : K) :=
  (sin x * sin y) * (sin r * sin (r-x+y))⁻¹
def upper (r x y : K) :=
  (sin (r-x) * sin (r+y)) * (sin r * sin (r-x+y))⁻¹
def width (r x y : K) := K.sqrt (lower r x y * upper r x y)
def bearing (n : KS2) (φ r x y : K) : Rays.Vec :=
  ray n φ r (upper r x y - lower r x y) (2 * width r x y)

/-- A point of the rectangle where both radii are interior. -/
structure Interior (r x y : K) : Prop where
  here : r ∈ Set.Ioo 0 π
  left : x ∈ Set.Icc 0 r
  right : y ∈ Set.Icc 0 (π-r)
  there : r-x+y ∈ Set.Ioo 0 π

theorem cosine_lower (r x y : K) :
    cos r * cos (r-x+y) + sin r * sin (r-x+y) =
    cos (x+y) + 2 * (sin x * sin y) := by
  rw [← K.cos_sub, show r-(r-x+y) = x-y by karith, K.cos_sub, K.cos_add]
  karith

theorem cosine_upper (r x y : K) :
    cos r * cos (r-x+y) - sin r * sin (r-x+y) =
    cos (x+y) - 2 * (sin (r-x) * sin (r+y)) := by
  rw [← K.cos_add, show r+(r-x+y) = r+y+(r-x) by karith,
    show x+y = (r+y)-(r-x) by karith, K.cos_sub, K.cos_add]
  karith

namespace Interior

variable (h : Interior r x y)
include h

theorem denom : 0 < sin r * sin (r-x+y) :=
  mul_pos (sine_pos h.here) (sine_pos h.there)

theorem low : 0 ≤ lower r x y :=
  mul_nonneg (mul_nonneg
    (K.sin_nonneg_of_nonneg_of_le_pi h.left.1 (h.left.2.trans h.here.2.le))
    (K.sin_nonneg_of_nonneg_of_le_pi h.right.1 (by karith [h.here.1,h.right.2])))
    (inv_nonneg.mpr h.denom.le)

theorem up : 0 ≤ upper r x y :=
  mul_nonneg (mul_nonneg
    (K.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h.left.2) (by karith [h.here.2,h.left.1]))
    (K.sin_nonneg_of_nonneg_of_le_pi (add_nonneg h.here.1.le h.right.1) (by karith [h.right.2])))
    (inv_nonneg.mpr h.denom.le)

theorem sum : lower r x y + upper r x y = 1 := by
  unfold lower upper
  rw [← add_mul]
  exact (mul_inv_eq_one₀ h.denom.ne').mpr (by karith [cosine_lower r x y, cosine_upper r x y])

theorem unit (n : KS2) (φ : K) : bearing n φ r x y ⬝ᵥ bearing n φ r x y = 1 := by
  rw [bearing, ray_dot, width, mul_pow, K.sq_sqrt (mul_nonneg h.low h.up)]
  karith [congrArg (fun u : K => u^2) h.sum]

theorem sample_polar (n : KS2) (φ : K) (n' : KS2)
    (hn : n'.val = bearing n φ r x y) :
    sample n φ r (x+y) (r-x+y) = KS3.polar (r-x+y) n' := by
  apply sample_eq (sine_pos h.here).ne' _
    (sin (r-x+y) * (upper r x y - lower r x y)) (sin (r-x+y) * (2 * width r x y))
  · exact mul_nonneg (sine_pos h.there).le (mul_nonneg (by karith) (K.sqrt_nonneg _))
  · unfold upper lower
    karith [cosine_lower r x y, cosine_upper r x y, mul_inv_cancel₀ h.denom.ne' *
      (sin (r-x) * sin (r+y) - sin x * sin y)]
  · rw [KS3.val_polar, hn, bearing, ray, ray, smul_add, smul_smul, smul_smul]

end Interior

end

/-! ## Relative variations -/

section
variable [Zoom]

structure Relative (a : K → K) : Prop where
  arc : Arc a
  control : (∀ t ∈ delta, a t = 0) ∨
    ∃ p, ExactPrice p (a 0) ∧ ∀ t ∈ delta, Price (p+20) (a t - a 0)

namespace Relative

variable {a b : K → K}

theorem close (h : Relative a) (ha : Price 0 (a 0)) {t} (ht : t ∈ delta) :
    Price 20 (a t - a 0) := by
  rcases h.control with h | ⟨p,hp,g⟩
  · rw [h t ht,h 0 zero_mem_delta,sub_self]
    exact .zero
  exact (g t ht).mono (by karith [ha.le hp.low])

theorem of_zero (h : ∀ t ∈ delta, a t = 0) : Relative a :=
  ⟨(Arc.const 0).congr fun _ ht => (h _ ht).symm, .inl h⟩

theorem mul (ha : Relative a) (hb : Relative b) :
    Relative (fun t => a t * b t) := by
  refine ⟨ha.arc.mul hb.arc,?_⟩
  rcases ha.control with h|⟨p,p0,pv⟩
  · exact .inl fun t ht => by rw [h t ht, zero_mul]
  rcases hb.control with h|⟨q,q0,qv⟩
  · exact .inl fun t ht => by rw [h t ht, mul_zero]
  refine .inr ⟨_,p0.mul q0,fun t ht => ?_⟩
  have p1 := p0.also ((pv t ht).high (by karith))
  rw [show a t*b t-a 0*b 0 = a t*(b t-b 0) + (a t-a 0)*b 0 by karith]
  exact ((p1.price.mul (qv t ht)).mono (by karith)).add
    (((pv t ht).mul q0.price).mono (by karith))

theorem inv [ArcTheory] (h : Relative a) : Relative (fun t => (a t)⁻¹) := by
  rcases h.control with h|⟨p,p0,pv⟩
  · exact of_zero fun t ht => by rw [h t ht,inv_zero]
  have pe t ht := p0.also ((pv t ht).high (by karith))
  refine ⟨h.arc.inv (fun t ht => (pe t ht).price) p0.low, .inr ⟨_,p0.inv,fun t ht => ?_⟩⟩
  rw [inv_sub_inv (pe t ht).ne_zero p0.ne_zero]
  exact ((pv t ht).sub_symm.div ((pe t ht).mul p0).low).mono (by karith)

theorem sqrt [ElemTheory] (h : Relative a) (ha : ∀ t ∈ delta, 0 ≤ a t) :
    Relative (fun t => K.sqrt (a t)) := by
  rcases h.control with h|⟨p,p0,pv⟩
  · exact of_zero fun t ht => by rw [h t ht,K.sqrt_zero]
  have ps := p0.sqrt (ha 0 zero_mem_delta)
  refine ⟨h.arc.sqrt p0.low (fun t ht => (pv t ht).mono (by karith)), .inr ⟨_,ps,fun t ht => ?_⟩⟩
  have eq :
      (K.sqrt (a t) - K.sqrt (a 0)) * (K.sqrt (a t) + K.sqrt (a 0)) = a t - a 0 := by
    karith [K.sq_sqrt (ha t ht),K.sq_sqrt (ha 0 zero_mem_delta)]
  have low : Low (p/2) (K.sqrt (a t) + K.sqrt (a 0)) :=
    ps.low.of_abs_le (by
      rw [abs_of_nonneg (K.sqrt_nonneg _)]
      exact (le_add_of_nonneg_left (K.sqrt_nonneg _)).trans (le_abs_self _))
  rw [show K.sqrt (a t) - K.sqrt (a 0) = _ from (eq_div_iff low.ne_zero).mpr eq]
  exact ((pv t ht).div low).mono (by karith)

end Relative

end

section
variable [Zoom]

theorem close_add {u v s t : Rays.Vec} (h : Price 20 (u-v)) (k : Price 20 (s-t)) :
    Price 20 (u+s - (v+t)) := by
  rw [add_sub_add_comm]
  exact h.add k

theorem close_smul {u : Rays.Vec} (hu : Price 0 u) {a b : K} (h : Price 20 (a-b)) :
    Price 20 (a • u - b • u) := by
  rw [← sub_smul]
  exact (h.smul hu).mono (by karith)

theorem sub_sidereal (n : KS2) (φ : K) {a b : K} (h : Price 20 (a-b)) :
    Price 20 (sidereal n φ a - sidereal n φ b) := by
  have hn := (KSph.exactPrice_val n).price
  have he := (KSph.exactPrice_val (east n φ)).price
  refine close_add (close_smul he ?_) (close_smul ((he.kcross3 hn).mono (by karith)) ?_)
  · rw [neg_sub_neg]; exact h.cos_sub.sub_symm
  · rw [neg_sub_neg]; exact h.sin_sub.sub_symm

theorem price_sidereal (n : KS2) (φ a : K) : Price 0 (sidereal n φ a) := by
  have hn := (KSph.exactPrice_val n).price
  have he := (KSph.exactPrice_val (east n φ)).price
  unfold sidereal; zprice [he,he.kcross3 hn]

/-- The incoming direction moves in a small arc if the six relevant
sines do so in relative terms. -/
theorem moving_angle [ElemTheory] [ArcTheory] (n : KS2) (φ : K) (r x y : K → K)
    (interior : ∀ t ∈ delta, Interior (r t) (x t) (y t)) (ar : Arc r)
    (hr : ∀ t ∈ delta, Price 20 (r t - r 0))
    (h₁ : Relative (fun t => sin (x t))) (h₂ : Relative (fun t => sin (y t)))
    (h₃ : Relative (fun t => sin (r t-x t))) (h₄ : Relative (fun t => sin (r t+y t)))
    (h₅ : Relative (fun t => sin (r t))) (h₆ : Relative (fun t => sin (r t-x t+y t))) :
    ∃ N : K → KS2, Arc N ∧ (∀ t ∈ delta, N t ∈ kBall 18 (N 0)) ∧
      ∀ t ∈ delta,
        sample n φ (r t) (x t+y t) (r t-x t+y t) = KS3.polar (r t-x t+y t) (N t) := by
  have hden := (h₅.mul h₆).inv
  have lo : Relative (fun t => lower (r t) (x t) (y t)) := (h₁.mul h₂).mul hden
  have up : Relative (fun t => upper (r t) (x t) (y t)) := (h₃.mul h₄).mul hden
  have w : Relative (fun t => width (r t) (x t) (y t)) :=
    (lo.mul up).sqrt fun t ht => mul_nonneg (interior t ht).low (interior t ht).up
  have c := ar.cos fun t ht => (hr t ht).mono (by karith)
  let B t := bearing n φ (r t) (x t) (y t)
  have ab : Arc B :=
    ((up.arc.sub lo.arc).smul (.const n.val)).add
      (((Arc.const 2).mul w.arc).smul
        ((c.neg.smul (.const _)).add (h₅.arc.neg.smul (.const _))))
  classical
  let N (t : K) : KS2 := if ht : t ∈ delta then ⟨B t, (interior t ht).unit n φ⟩ else n
  have e t (ht : t ∈ delta) : (N t).val = B t := by simp only [N, dite_eq_left ht]
  refine ⟨N, KSph.arc_iff.mpr (ab.congr fun _ ht => (e _ ht).symm), ?_,
    fun t ht => (interior t ht).sample_polar _ _ _ (e _ ht)⟩
  have i := interior 0 zero_mem_delta
  have plo : Price 0 (lower (r 0) (x 0) (y 0)) :=
    ExactPrice.one.price.of_abs_le (by rw [abs_one, abs_of_nonneg i.low]; karith [i.sum,i.up])
  have pup : Price 0 (upper (r 0) (x 0) (y 0)) :=
    ExactPrice.one.price.of_abs_le (by rw [abs_one, abs_of_nonneg i.up]; karith [i.sum,i.low])
  have pw : Price 0 (width (r 0) (x 0) (y 0)) := by unfold width; zprice [plo,pup]
  intro t ht
  refine ⟨20,by karith,?_⟩
  change Price 20 ((N t).val - (N 0).val)

  rw [e t ht, e 0 zero_mem_delta]
  refine close_add (close_smul (KSph.exactPrice_val n).price ?_) ?_
  · rw [sub_sub_sub_comm]; exact (up.close pup ht).sub (lo.close plo ht)
  refine Price.sub_trans (b := (2 * width (r 0) (x 0) (y 0)) • sidereal n φ (r t)) ?_ ?_
  · apply close_smul (price_sidereal n φ _)
    rw [← mul_sub]
    zprice [w.close pw ht]
  · rw [← smul_sub]
    zprice [pw, sub_sidereal n φ (hr t ht)]

end

/-! ## Rephasing -/

section
variable [Zoom]

def atPolar (n : KS2) (p r : K) : KESU := (p-r, KS3.polar r n)

def gap (g : K → K) (p x : K) := (2:K)⁻¹ * (g p - g (p-2*x))

theorem gap_zero (g : K → K) (p : K) : gap g p 0 = 0 := by simp [gap]

theorem gap_add (g : K → K) (p x y : K) :
    gap g p (x+y) = gap g p x + gap g (p-2*x) y := by
  unfold gap; rw [mul_add, ← sub_sub]; karith

theorem gap_sub (g : K → K) (p x y : K) :
    gap g (p-2*x) (y-x) = gap g p y - gap g p x := by
  rw [eq_sub_iff_add_eq, add_comm, ← gap_add, add_sub_cancel]

theorem turn_interior (g : K → K) (p : K) {r : K} (hr : r ∈ Set.Ioo 0 π) (n : KS2) :
    turn g (atPolar n p r) = atPolar n (g p) (gap g p r) := by
  let q := KS3.polar r n
  let e := KSph.toSph (KS3.xyz q)
  have hc : KS3.chi q = r := KS3.chi_polar _ hr.1.le hr.2.le
  have h := KS3.polar_chi q
  rw [hc] at h
  have u : e = n := by
    apply Subtype.ext
    exact smul_right_injective _ (sine_pos hr).ne' (by
      simp only
      rw [← KS3.xyz_polar, ← KS3.xyz_polar, show KS3.polar r e = _ from h])
  change ((g (p-r-KS3.chi q)+g (p-r+KS3.chi q))/2,
    KS3.polar ((g (p-r+KS3.chi q) - g (p-r-KS3.chi q))/2) e) = _
  rw [hc,sub_add_cancel,show p-r-r = p-2*r by karith,u]
  unfold atPolar gap
  exact Prod.ext (by dsimp; karith) (by dsimp; rw [div_eq_inv_mul])

end

variable [Request] [Design] [Block]
variable {g : K → K} {f : K → K → K}

theorem gap_adjust (hg : Step g) (p x : K) :
    ∃ c : K, Price 20 c ∧ gap g p x = x + sin x*c := by
  obtain ⟨c,hc,e⟩ := hg.close p (p-2*x)
  rw [sub_sub_cancel, K.sin_two_mul] at e
  refine ⟨cos x * c, by zprice [hc], ?_⟩
  rw [gap,e]; karith

theorem gap_pi (hg : Step g) (p : K) : gap g p π = π := by
  obtain ⟨_,_,e⟩ := gap_adjust hg p π
  rw [e,K.sin_pi,zero_mul,add_zero]

theorem gap_complement (hg : Step g) (p r : K) :
    gap g (p-2*r) (π-r) = π - gap g p r := by rw [gap_sub,gap_pi hg]

theorem gap_initial (hf : StepArc f) (p x : K) : gap (f 0) p x = x := by
  rw [hf.init,gap,id_eq,id_eq]; karith

theorem gap_close (hf : StepArc f) (p x : K) (t : K) (ht : t ∈ delta) :
    Price 20 (gap (f t) p x - gap (f 0) p x) := by
  obtain ⟨_,hc,e⟩ := gap_adjust (hf.ok ht) p x
  rw [gap_initial hf,e,add_sub_cancel_left]
  zprice [hc]

theorem arc_gap (hf : StepArc f) (p x : K) : Arc (fun t => gap (f t) p x) :=
  (Arc.const _).mul ((hf.arc p).sub (hf.arc _))

theorem relative_gap [ElemTheory] (hf : StepArc f) (p x : K) :
    Relative (fun t => sin (gap (f t) p x)) := by
  refine ⟨(arc_gap hf p x).sin (fun t ht => (gap_close hf p x t ht).mono (by karith)), ?_⟩
  by_cases h : sin x = 0
  · refine .inl fun t ht => ?_
    obtain ⟨_,_,e⟩ := gap_adjust (hf.ok ht) p x
    rw [e,h,zero_mul,add_zero,h]
  obtain ⟨q,hq⟩ := exists_exact h
  rw [gap_initial hf]
  refine .inr ⟨q,hq,fun t ht => Price.sin_sub ?_⟩
  obtain ⟨_,hc,e⟩ := gap_adjust (hf.ok ht) p x
  rw [e,add_sub_cancel_left]
  exact hq.price.mul hc

variable [StepTheory]

theorem gap_mono (hg : Step g) (p : K) : StrictMono (gap g p) := by
  intro x y h
  have k := hg.strictMono (show p-2*y < p-2*x by karith [h])
  unfold gap; karith [k]

theorem gap_interior (hg : Step g) (p : K) {x : K} (h : x ∈ Set.Ioo 0 π) :
    gap g p x ∈ Set.Ioo 0 π := by
  have a := gap_mono hg p h.1
  have b := gap_mono hg p h.2
  rw [gap_zero] at a
  rw [gap_pi hg] at b
  exact ⟨a,b⟩

theorem gap_interval (hg : Step g) (p : K) {x a : K} (h : x ∈ Set.Icc 0 a) :
    gap g p x ∈ Set.Icc 0 (gap g p a) :=
  ⟨(gap_zero g p).symm.le.trans ((gap_mono hg p).monotone h.1), (gap_mono hg p).monotone h.2⟩

variable [IntegrationTheory] [ArcTheory] [ElemTheory]
variable {b : K → KESU → KC}

/-- Follow one cone rectangle entry (both null coordinates
at each end move by f). -/
theorem arc_density (hf : StepArc f) (hb : Band f b) (lift : ∀ t ∈ delta, Lifts (b t))
    (n : KS2) (p : K) {r x y : K} (hr : r ∈ Set.Ioo 0 π)
    (hx : x ∈ Set.Icc 0 r) (hy : y ∈ Set.Icc 0 (π-r)) :
    let R t := gap (f t) p r
    let X t := gap (f t) p x
    let Y t := gap (f t) (p-2*r) y
    Arc (fun t => density n (b t) (f t p-R t) (R t) (X t+Y t) (R t-X t+Y t)) := by
  intro R X Y
  let d := r-x+y
  have d_eq (t) : gap (f t) (p-2*x) d = R t-X t+Y t := by
    rw [show d = (r+y)-x by unfold d; karith, gap_sub, gap_add]; unfold R X Y; karith
  by_cases hd : d ∈ Set.Ioo 0 π
  case neg =>
    have low : 0 ≤ d := add_nonneg (sub_nonneg.mpr hx.2) hy.1
    have high : d ≤ π := by unfold d; karith [hx.1,hy.2]
    refine (Arc.const 0).congr fun t ht => ?_
    have z : sin (R t-X t+Y t) = 0 := by
      rw [← d_eq]
      rcases low.eq_or_lt with e|e
      · rw [← e,gap_zero,K.sin_zero]
      rw [high.eq_or_lt.resolve_right (fun k => hd ⟨e,k⟩), gap_pi (hf.ok ht), K.sin_pi]
    simp [density,z]
  have inside (t) (ht : t ∈ delta) : Interior (R t) (X t) (Y t) :=
    let g := hf.ok ht
    ⟨gap_interior g p hr, gap_interval g p hx,
      gap_complement g p r ▸ gap_interval g _ hy,
      d_eq t ▸ gap_interior g _ hd⟩
  have sr := relative_gap hf p r
  have c := relative_gap hf (p-2*x) (r-x)
  simp only [gap_sub] at c
  have a := relative_gap hf p (r+y)
  simp only [gap_add] at a
  have sd := relative_gap hf (p-2*x) d
  simp only [d_eq] at sd
  have ph : Arc (fun t => KC.phase (-2*(X t+Y t))) := by
    refine .phase ((Arc.const _).mul ((arc_gap hf _ _).add (arc_gap hf _ _))) ?_
    intro t ht
    rw [← mul_sub, add_sub_add_comm]
    have Xc : Price 20 (X t-X 0) := gap_close hf _ _ t ht
    have Yc : Price 20 (Y t-Y 0) := gap_close hf _ _ t ht
    zprice [Xc,Yc]
  refine ph.mul ((Arc.const _).smul ((((Arc.const _).mul sd.arc).mul sr.inv.arc).smul
    (arc_integralZ_finite ?_ (fun t ht => (lifts_trace n (lift t ht) _ _ _ _).restrict _))))
  intro φ _
  obtain ⟨N,an,bn,s⟩ := moving_angle n φ R X Y inside (arc_gap hf _ _) (gap_close hf _ _)
    (relative_gap hf _ _) (relative_gap hf _ _) c a sr sd
  refine (hb.arc ((p-2*x)-d) d ⟨hd.1.le,hd.2.le⟩ N an bn).congr ?_
  intro t ht
  change b t (turn (f t) (atPolar (N t) (p-2*x) d)) = b t _
  rw [turn_interior _ _ hd, d_eq, atPolar, s t ht]
  have e : f t (p-2*x) - (R t-X t+Y t) = f t p-R t - (X t+Y t) := by
    unfold X; rw [gap]; karith
  rw [e]

variable [KmanTheory]

omit [ElemTheory] in
theorem arc_gap_integral (hf : StepArc f) (p : K) {a : K} (ha : 0 ≤ a) {w : K → K → KC}
    (lift : ∀ t ∈ delta, Lifts (w t))
    (hw : ∀ x ∈ Set.Icc 0 a, Arc (fun t => w t (gap (f t) p x))) :
    Arc (fun t => ∫ᶻ u in 0..gap (f t) p a, w t u) := by
  let jac t x := difZ (f t) (p-2*x) 1
  have pair t (ht : t ∈ delta) : Lifts (gap (f t) p) ∧ Lifts (jac t) := by
    have s := hf.ok ht
    exact ⟨by unfold gap; zread [s.lifts],
      (show Lifts (fun x => p-2*x) by zread).post (s.regularZ.difZ_self (.const 1)).liftsOn⟩
  have h : Arc (fun t => ∫ᶻ x in 0..a, jac t x • w t (gap (f t) p x)) := by
    refine arc_integralZ_finite ?_ ?_
    · rw [interval ha]
      exact fun x hx => (hf.walk.arc_dif _ _).smul (hw x hx)
    · exact fun t ht => ((pair t ht).2.smul ((pair t ht).1.post (lift t ht))).restrict _
  refine h.congr fun t ht => ?_
  have k (x) : HasDifZ (gap (f t) p) x 1 (jac t x) := by
    have u : HasDifZ (fun y => p-2*y) x 1 (0 - (2:K) • 1) :=
      (HasDifZ.const p).sub (HasDifZ.id.const_smul 2)
    have hol : HolAt (f t) (p-2*x) := ⟨_, (hf.ok ht).regularZ.hol _ trivial⟩
    have d := (hol.hasDifZ 1).comp_k (g := fun y => p-2*y) (x := x) u
    exact (((HasDifZ.const (f t p)).sub d).const_smul (2:K)⁻¹).congr_value
      (by unfold jac; simp only [smul_eq_mul]; karith)
  simpa only [gap_zero] using boxZ_subst (a:=0) (b:=a) (lift t ht)
    ((pair t ht).1.restrict _) ((pair t ht).2.restrict _) (fun x _ => k x)

variable [GenericTheory] [KBridgeTheory]

theorem ride_interior (hf : StepArc f) (hb : Band f b) (lift : ∀ t ∈ delta, Lifts (b t))
    (n : KS2) (p : K) {r : K} (hr : r ∈ Set.Ioo 0 π) :
    Arc (fun t => pulse (b t) (turn (f t) (atPolar n p r))) := by
  let R t := gap (f t) p r
  let S t := gap (f t) (p-2*r) (π-r)
  let w t x y := density n (b t) (f t p-R t) (R t) (x+y) (R t-x+y)
  have l t (ht : t ∈ delta) : Lifts (Function.uncurry (w t)) :=
    both (lifts_density n (lift t ht) _ _) (by zread) (by zread)

  have h : Arc (fun t => ∫ᶻ x in 0..R t, ∫ᶻ y in 0..S t, w t x y) := by
    refine arc_gap_integral hf p hr.1.le (fun t ht => .integralZ_finite ((l t ht).restrict _)) ?_
    intro x hx
    exact arc_gap_integral hf _ (sub_nonneg.mpr hr.2.le)
      (fun t ht => both (l t ht) (.const _) .id)
      (fun _ hy => arc_density hf hb lift n p hr hx hy)
  refine h.congr fun t ht => ?_
  have e : S t = π - R t := gap_complement (hf.ok ht) p r
  dsimp only
  rw [turn_interior _ _ hr,e]
  exact (rectangle n (gap_interior (hf.ok ht) p hr) (lift t ht) _).symm

/-- Include both polar axes by pointwise arc closure. -/
theorem ride (hf : StepArc f) (hb : Band f b) (lift : ∀ t ∈ delta, Lifts (b t)) (z : KESU) :
    Arc (fun t => pulse (b t) (turn (f t) z)) := by
  let r := KS3.chi z.2
  have hr := KS3.chi_mem z.2
  let n := KSph.toSph (KS3.xyz z.2)
  let p := z.1 + r
  let R (u : K) := (1 - min |u| 1) * r + min |u| 1 * (π/2)
  let Z u := atPolar n p (R u)
  have l : Lifts Z := by unfold Z atPolar R; zread [@Reads.polar]
  have e : Z 0 = z := by simp [Z,atPolar,p,R,r,n,KS3.polar_chi]
  refine arc_of_limZ (g:=fun u t => pulse (b t) (turn (f t) (Z u)))
    (eventually_ne_puncturedZ (x := 0) |>.mono ?_) ?_
  · intro u hu
    have a := sub_nonneg.mpr (min_le_right |u| 1)
    have c : 0 < min |u| 1 := lt_min (abs_pos.mpr hu) zero_lt_one
    exact ride_interior hf hb lift n p (by
      change 0 < (1-_) * KS3.chi z.2 + _ ∧ (1-_) * KS3.chi z.2 + _ < _
      constructor
      · karith [a * hr.1, c * K.pi_pos]
      · karith [a * hr.2, c * K.pi_pos])
  · intro t ht
    simpa only [e] using LimZ.punctured.cont (continuous
      ((l.post (hf.ok ht).regularZ_turn.liftsOn).post (lifts_pulse (lift t ht))))

public theorem rideTheory : RideTheory := ⟨ride⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.Cone.Car.rideTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone.Car
