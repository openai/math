module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale.Direct

/-!
# Exchange model; the ground columns

Assembling entrywise estimates into matrix and column estimates,
for both the shift and pose arguments.

For context and comparison with ADS (stability of the primary).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow ZoomCalc.KRing

/-!
## Exchange in a moving band

Leading formula (including errors after two profile shifts) and
specializations for the ground tests.
-/

section
open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate

open Mem.Sideband (Mark)

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor] [Through] [UniformPair]

/-- Bundle of the analytic and geometric interfaces used in this argument. -/
class House : Prop where
  toBlue : Blue
  toFanTheory : FanTheory
  toQuadTheory : QuadTheory
  toKinematics : Kinematics
  toMomentTheory : MomentTheory
  toIntegrationTheory : IntegrationTheory
  toArcTheory : ArcTheory
  toTubeTheory : TubeTheory
  toKIPTheory : KIPTheory
  toAFTheory : AFTheory
  toPrimeLaws : PrimeLaws
  toPoseTheory : PoseTheory
  toSidebandTheory : SidebandTheory
  toSobTheory : SobTheory
  toImage : Image
  toGenericTheory : GenericTheory
  toLinChangeTheory : LinChangeTheory
  toCLogTheory : CLogTheory
  toKGeom : KGeom
  toKSphCalc : KSphCalc
  toElemTheory : ElemTheory

namespace House
attribute [scoped instance]
  toBlue toFanTheory toQuadTheory toKinematics toMomentTheory
  toIntegrationTheory toArcTheory toTubeTheory toKIPTheory toAFTheory
  toPrimeLaws toPoseTheory toSidebandTheory toSobTheory toImage
  toGenericTheory toLinChangeTheory toCLogTheory toKGeom toKSphCalc
  toElemTheory
end House
open scoped House

variable [House]

/-! ### Square root amplitudes -/

/-- Square root mass. -/
def me (i : Side) : K := K.sqrt (mass i)
/-- Square root mass on the other ruling, used in excitation norms. -/
def you (i : Side) : K := me (other i)

lemma me_pos (i) : 0 < me i := by unfold me; kgrow [Blue.mass_pos i]
lemma me_sq (i) : me i ^ 2 = mass i := K.sq_sqrt (Blue.mass_pos i).le
lemma me_price (i) : ExactPrice 0 (me i) := by kgrow [me_sq i, Blue.mass_price i]
lemma me_size (i) : me i ≲ₖ[haze] 1 := by
  rcases i with ⟨j, _|_⟩
  · change me (major j) ≲ₖ[haze] 1; kgrow [Blue.mass_major j, me_sq (major j)]
  · change me (minor j) ≲ₖ[haze] 1; kgrow [Blue.mass_minor j, me_sq (minor j), Blue.log_big]

lemma you_pos (i) : 0 < you i := me_pos _
lemma you_sq (i) : you i ^ 2 = mass (other i) := me_sq _
lemma you_price (i) : ExactPrice 0 (you i) := me_price _
lemma you_size (i) : you i ≲ₖ[haze] 1 := me_size _

/-- Square root of mass times temporal frequency (both under root). -/
def amp (i : Side) : K := f i * idealVol i

lemma amp_sq (i) : amp i ^ 2 = f i * mass i := by
  unfold amp; kring [idealVol_sq i, (Blue.f_pos i).ne']

lemma amp_size (i) : amp i ≐ₖ[haze] me i := by kgrow [amp_sq i, me_sq i, Blue.f_size i]

lemma amp_price (i) : ExactPrice 0 (amp i) := by kgrow [amp_size i, me_price i]

lemma amp_pos (i) : 0 < amp i := by unfold amp idealVol; kgrow [Blue.mass_pos i, Blue.f_pos i]

lemma vol_pair (i j) : vol i * vol j ≐ₖ[haze] me i * me j := by
  have f u : idealVol u ≐ₖ[haze] me u := by kgrow [idealVol_sq u, me_sq u, Blue.f_size u]
  kgrow [f i, f j, volume_error i j, me_price i, me_price j]

/-! ### Low-sideband exchange -/

/-- Actual exchange including all errors. -/
def kickEx (k : K) (b : Bool) (i j : Side) (m n : Mark) (u v : Profile) : KC :=
  (vol i * vol j) • kickResidual k b i j m n u v

lemma kick_split (k b i j m n u v) :
    entry k b (kick k b i m u) (kick k b j n v) =
      kickDir k i j m n u v + kickEx k b i j m n u v :=
  kick_eq ..

variable {k : K} {i j : Side} {m n : Mark} {u v a c : Profile}

/-- Exchange with profiles replaced. -/
lemma kickEx_model (hk : GoodK k) (low : Price 0 k) (b) (ru : Ready i m u) (rv : Ready j n v)
    (hu : Copy u a) (hv : Copy v c) :
    kickEx k b i j m n u v =[∼0.9] (amp i * amp j) •
      beat k m n (beamCore k b (modelDyad i m a) (modelDyad j n c).turn) := by
  have prodVol : Price 0 (vol i * vol j) := by kgrow [vol_price i, vol_price j]
  apply (((kick_low hk low b ru rv).mono (by kgrow [])).scale0 prodVol).trans
  rw [Blur, ← map_smul, ← map_smul, ← map_sub]
  refine (beam_shift (copy_modelDyad _ _ hu) (copy_modelDyad _ _ hv).turn
    hk.1 b _ _ prodVol ?_).beat_price
    hk m n
  rw [show vol i * vol j * (f i * f j) - amp i * amp j =
      (vol i * vol j - idealVol i * idealVol j) * (f i * f j) by unfold amp; kring]
  kgrow [volume_error i j, Blue.f_size i, Blue.f_size j]

/-- Chamber contribution (before restricting to opposite pairs). -/
def trapKick (k : K) (b : Bool) (i j : Side) (m n : Mark) (a c : Profile) : KC :=
  beat k m n (trapPart k (modelDyad i m (parting b a)) (modelDyad j n (parting b c)).turn)

omit [Loom] [Prime] [Rotor] [Through] [House] in
/-- Odd parity has no chamber contribution with an ideal ground test. -/
lemma trapKick_odd (k i j m n a) : trapKick k false i j m n a (ideal j) = 0 := by
  simp [trapKick, parting_ideal, trapPart_none_right]

/-- Classical term using the **actual** profiles (for orthogonality). -/
def classKick (k : K) (b : Bool) (i j : Side) (m n : Mark) (u v : Profile) : KC :=
  (accent k i m * accent k j n) • classicalPart k b (slotDyad i m u) (slotDyad j n v).turn

lemma kickEx_classKick (hk : GoodK k) (low : Price 0 k) (b) (ru : Ready i m u) (rv : Ready j n v)
    (hu : Copy u a) (hv : Copy v c) :
    kickEx k b i j m n u v =[∼0.9] (amp i * amp j) •
      (classKick k b i j m n u v - if j = other i then trapKick k b i j m n a c else 0) := by
  have hp := copy_modelDyad i m hu
  have hq := (copy_modelDyad j n hv).turn
  have blur := classicalPart_shift hp hq hk.1 b
  have cost := classicalPart_price hp.next hq.next hk.1 b
  apply (kickEx_model hk low b ru rv hu hv).trans
  refine Blur.scale0 ?_ (by kgrow [amp_price i, amp_price j])
  rw [beamCore, map_sub, trapBeam_exchange]
  refine Blur.sub ((beat_classEnv i j low m n cost).trans
    (blur.symm.scale0 (by kgrow [accent_haze k i m, accent_haze k j n]))) ?_
  split
  · exact .rfl
  · rw [map_zero]

omit [Through] [Rotor] [UniformPair] [House] in
lemma classKick_trans (k b i j m n u v) (e : kip2 (seed i) u = 0) :
    classKick k b i j m n u v = 0 := by
  have h : kip2 u (seed i) = 0 := by rw [← kip2_conj_symm, e, map_zero]
  have l : kip2 (slotDyad i m u).v (slotDyad i m u).u = 0 := by
    unfold slotDyad; split
    · exact h
    · exact e
  simp [classKick, classicalPart, l]

lemma classKick_ground (k b i j m n) :
    classKick k b i j m n (seed i) (seed j) =
      (accent k i m * accent k j n) • (if b then tone i j k else 0) := by
  simp [classKick, classicalPart, slotDyad_seed, seedDyad, Dyad.turn, seed_square]

lemma kickEx_odd (hk : GoodK k) (low : Price 0 k) (ru : Ready i m u) (j n) :
    Price 0.9 (kickEx k false i j m n u (seed j)) := by
  simpa [classKick, classicalPart, trapKick_odd, Blur] using
    kickEx_classKick hk low false ru (seed_ready j n) (.same ru.fit) (copy_seed j)

lemma kickEx_far (hk : GoodK k) (low : Price 0 k) (b) (ru : Ready i m u) (rv : Ready j n v)
    (e : kip2 (seed i) u = 0) (h : j ≠ other i) :
    Price 0.9 (kickEx k b i j m n u v) := by
  simpa [classKick_trans _ _ _ _ _ _ _ _ e, Blur, h] using
    kickEx_classKick hk low b ru rv (.same ru.fit) (.same rv.fit)

lemma trapKick_bound (hk : GoodK k) (low : Price 0 k) (b i j m n)
    (ha : Sideband.Fit a) {W : K} (pw : ExactPrice 0 W) (hw : knorm2 a ≲ₖ[haze] W) :
    (trapKick k b i j m n a (ideal j)).abs ≲ₖ[haze] W / (1 + |k|) := by
  have pe : ExactPrice 0 (W / (1 + |k|)) := by kgrow [pw, low]
  have mean {z : KC} (h : (1 + |whirl i k|) * z.abs ≲ₖ[haze] knorm2 (parting b a)) :
      z.abs ≲ₖ[haze] W / (1 + |k|) := by
    rw [whirl_abs] at h
    kgrow [parting_squares ha.band b, hw, h]
  cases b
  · rw [trapKick_odd, KC.abs_zero]
    exact .zero
  rw [trapKick, parting_ideal, ite_eq_left rfl, modelDyad_base, trapPart]
  unfold modelDyad
  split
  · have keys : FitQuartet (ideal i) (ideal j) (parting true a) (ideal j) :=
      ⟨ideal_fit i, ideal_fit j, parting_fit ha true, ideal_fit j⟩
    exact keys.beat_bound i j _ pe (fun d => mean (bound_tide
      (ideal_tame _) (ideal_tame _) keys.c.band (ideal_tame _)
      (nominal_size i) (nominal_size j) d (whirl_int hk.1 i))) hk [] m n
  have keys : FitQuartet (parting true a) (ideal j) (ideal i) (ideal j) :=
    ⟨parting_fit ha true, ideal_fit j, ideal_fit i, ideal_fit j⟩
  exact keys.beat_bound i j _ pe (fun d => mean (bound_tide'
    keys.a.band (ideal_tame _) (ideal_tame _) (ideal_tame _)
    (nominal_size i) (nominal_size j) d (whirl_int hk.1 i))) hk [] m n

omit [Book] [Loom] [Prime] [Rotor] [Through] [UniformPair] [House] in
lemma find_zeta (hi : ¬Price 0 k) : ∃ ζ : ℝ, 0 < ζ ∧ ExactPrice (-ζ) k := by
  obtain ⟨p, hp⟩ := exists_exact (show k ≠ 0 by rintro rfl; simp at hi)
  have n : p < 0 := lt_of_not_ge fun g => hi (by kgrow [hp, g])
  exact ⟨-p, neg_pos.mpr n, by simpa⟩

lemma kickEx_hi (hk : GoodK k) (hi : ¬Price 0 k) (b) (ru : Ready i m u) (rv : Ready j n v) :
    High 0 (kickEx k b i j m n u v) := by
  obtain ⟨ζ, hz, pk⟩ := find_zeta hi
  unfold kickEx
  kgrow [(kick_high hk hz pk b ru rv).tiny, vol_price i, vol_price j]

/-- Exchange between a transverse excitation and a ground test. -/
lemma kickEx_cross (hk : GoodK k) (b j n) (ru : Ready i m u) (e : kip2 (seed i) u = 0)
    {W : K} (pw : ExactPrice 0 W) (hw : knorm2 u ≲ₖ[haze] W) :
    (kickEx k b i j m n u (seed j)).abs ≲ₖ[haze] you i * you j * W := by
  have cost : ExactPrice 0 (you i * you j * W) := by kgrow [pw, you_price i, you_price j]
  by_cases low : Price 0 k
  · by_cases opp : j = other i
    · have d := (kickEx_classKick hk low b ru (seed_ready j n) (.same ru.fit) (copy_seed j)).price
      rw [classKick_trans _ _ _ _ _ _ _ _ e, ite_eq_left opp] at d
      have id : you i * you j = me i * me j := by simp [you, opp, other_other, mul_comm]
      kgrow [d, cost, id, amp_size i, amp_size j, trapKick_bound hk low b i j m n ru.fit pw hw]
    kgrow [kickEx_far hk low b ru (seed_ready j n) e opp, cost]
  kgrow [kickEx_hi hk low b ru (seed_ready j n), cost]

/-- Ordinary low-sideband remainder. Includes an extra gain across
different chambers / on a single carrier. -/
structure Halo (k : K) (i j : Side) (r : KC) : Prop where
  far : j ≠ other i → Price 0.9 r
  size : r.abs ≲ₖ[haze] me i * me j / (1 + |k|)

namespace Halo

variable {r s : KC}

omit [Rotor] [Through] [UniformPair] [House] in
lemma add (hr : Halo k i j r) (hs : Halo k i j s) : Halo k i j (r + s) :=
  ⟨fun h => (hr.far h).add (hs.far h), by kgrow [hr.size, hs.size]⟩

omit [Rotor] [Through] [UniformPair] [House] in
lemma smul (hr : Halo k i j r) {c : K} (hc : c ≲ₖ[haze] 1) : Halo k i j (c • r) :=
  ⟨fun h => by kgrow [hr.far h, hc], by kgrow [hr.size, hc]⟩

lemma tiny (low : Price 0 k) (hr : Price 0.9 r) : Halo k i j r :=
  ⟨fun _ => hr, by kgrow [hr, me_price i, me_price j, low]⟩

lemma price (hr : Halo k i j r) : Price 0 r := by kgrow [hr.size, me_price i, me_price j]

end Halo

def tonePart (k : K) (b : Bool) (i j : Side) : KC :=
  if b then tone i j k else 0

lemma kickEx_ground (hk : GoodK k) (low : Price 0 k) (b i j m n) :
    Halo k i j (kickEx k b i j m n (seed i) (seed j) -
      (amp i * amp j) • (accent k i m * accent k j n) • tonePart k b i j) := by
  have d := (kickEx_classKick hk low b (seed_ready i m) (seed_ready j n)
    (copy_seed i) (copy_seed j)).price
  rw [classKick_ground, smul_sub, ← sub_add] at d
  constructor
  · intro h
    simpa [h, tonePart] using d
  unfold tonePart
  have s := trapKick_bound hk low b i j m n (ideal_fit i)
    (W := 1) (by kgrow []) (by rw [ideal_norm])
  by_cases e : j = other i
  · rw [ite_eq_left e] at d
    kgrow [d, s, amp_size i, amp_size j, me_price i, me_price j, low]
  rw [ite_eq_right e, smul_zero, add_zero] at d
  kgrow [d, me_price i, me_price j, low]

end

/-!
## Ground columns of the sideband Hessian

In the scaled phase coordinates (`post` at true) and the radial
coordinates (`post` at false), we get
* a speed pairing radial with phase, a diagonal camber term, and an
  exchange matrix;
* in low sidebands a factored formula for the exchange matrix, with
  a quantified remainder.
-/

section
open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate

open scoped House
open Mem.Sideband (Mark)

/-! ### Bundling two kicks (or just one) -/

section
variable [Zoom]

def seats (s : Bool) (m : Mark) : Prop := (s = true ↔ m = .rise)

/-- Row transform assembling a ground test from kicks. -/
def blend (s : Bool) (z : Mark → KC) : KC :=
  root • (if s then z .rise else z .front + z .back)

lemma root_size : root ≲ₖ[haze] 1 := by kgrow [root_sq]

lemma blend_add (s) (z y : Mark → KC) :
    blend s (fun m => z m + y m) = blend s z + blend s y := by
  unfold blend; split <;> kring

lemma blend_property {s} {z : Mark → KC} {P : KC → Prop}
    (add : ∀ {x y}, P x → P y → P (x + y)) (mul : ∀ {x}, P x → P (root • x))
    (h : ∀ m, seats s m → P (z m)) :
    P (blend s z) := by
  cases s
  · exact mul (add (h .front (by simp [seats])) (h .back (by simp [seats])))
  · exact mul (h .rise (by simp [seats]))

lemma blend_bound {s} {z : Mark → KC} {M : K}
    (h : ∀ m, seats s m → (z m).abs ≲ₖ[haze] M) :
    (blend s z).abs ≲ₖ[haze] M :=
  blend_property (P := fun x => x.abs ≲ₖ[haze] M)
    (fun hx hy => by kgrow [hx, hy]) (fun hx => by kgrow [hx, root_size]) h

lemma blend_price {s} {z : Mark → KC} {p : ℝ}
    (h : ∀ m, seats s m → Price p (z m)) : Price p (blend s z) :=
  blend_property (fun hx hy => hx.add hy) (fun hx => by simpa using root_cost.smul hx) h

end

variable [Request] [Design] [Block]

/-- Scale associated to a column. -/
def tilt (k : K) (s : Bool) := if s then 1 else stride k

lemma stride_all {k} (hk : GoodK k) : Price 0.01 (stride k) := by
  unfold stride; split
  · kgrow [plank_price]
  · exact step_cost_all hk

lemma tilt_size {k} (hk : GoodK k) (s) : tilt k s ≲ₖ[haze] 1 := by
  unfold tilt; split <;> kgrow [stride_all hk]

lemma stride_low {k} (low : Price 0 k) : Price (2 * (1 - a₀)) (stride k) := by
  unfold stride; split
  · exact plank_price.price
  · exact low_step low

/-! ### Column expansion -/

variable [Book] [Loom] [Prime] [Rotor] {k : K}

/-- Ground column, radial (false) or normalized phase (true). -/
def post (k : K) (b : Bool) (i : Side) (s : Bool) : pins.V :=
  if s then Q k b i else R k b i

variable [Through]

/-- The ground-ground exchange matrix. -/
def postEx (k : K) (b : Bool) (i j : Side) (s t : Bool) : KC :=
  blend s fun m => blend t fun n => kickEx k b i j m n (seed i) (seed j)

/-- Direct part on the ground coordinates. -/
def postDir (k : K) (i j : Side) (s t : Bool) : K :=
  if i = j then
    if s = t then camber k i * tilt k s ^ 2
    else if k = 0 then 0 else rate k i
  else 0

variable [UniformPair] [House]

lemma test_post (hk : GoodK k) (b i s v) :
    entry k b v (post k b i s) =
      blend s fun m => entry k b v (kick k b i m (seed i)) := by
  cases s <;> simp [post, Q_kick hk, R_kick hk, blend, test_scale, test_add]

lemma entry_post (hk : GoodK k) (b i s v) :
    entry k b (post k b i s) v =
      blend s fun m => entry k b (kick k b i m (seed i)) v := by
  cases s <;> simp [post, Q_kick hk, R_kick hk, blend, entry_scale hk, entry_add hk]

lemma kickDir_post (hk : GoodK k) (i j s t) :
    (blend s fun m => blend t fun n => kickDir k i j m n (seed i) (seed j)) =
      postDir k i j s t := by
  unfold postDir
  split
  · subst j
    have speed : step k * rate k i = stride k * (if k = 0 then 0 else rate k i) := by
      unfold stride; split
      · subst k; simp
      · rfl
    simp_rw [kickDir_same, diagonal_direct hk i, diagonal_direct hk.neg i,
      (diagonal_pair i k).1, (diagonal_pair i k).2, speed]
    generalize (if k = 0 then 0 else rate k i) = w
    cases s <;> cases t <;> simp [blend, note, tilt] <;> kring [stride_ne k, root_sq]
  rename_i h
  simp [blend, kickDir_other h]

lemma post_post (hk : GoodK k) (b i j s t) :
    entry k b (post k b i s) (post k b j t) =
      postDir k i j s t + postEx k b i j s t := by
  simp only [entry_post hk, test_post hk, kick_split, blend_add, kickDir_post hk, postEx]

lemma postEx_odd (hk : GoodK k) (low : Price 0 k) (i j s t) :
    Price 0.9 (postEx k false i j s t) :=
  blend_price fun m _ => blend_price fun n _ => kickEx_odd hk low (seed_ready i m) j n

lemma rate_price (hk : GoodK k) (i) : Price 0 (rate k i) := by
  kgrow [rate_rule hk i, stream_price i, stream_haze i, Blue.mass_price (other i)]

lemma postDir_price (hk : GoodK k) (i j s t) : Price 0 (postDir k i j s t) := by
  unfold postDir; split_ifs
  · kgrow [(camber_rule hk i).1, tilt_size hk s]
  · exact .zero
  · exact rate_price hk i
  · exact .zero

/-! ### Factored formula -/

/-- Column weight in the classical term. -/
def ribbon (k : K) (i : Side) (s : Bool) : K :=
  amp i * root * if s then accent k i .rise else 2

lemma ribbon_size (k i s) : ribbon k i s ≲ₖ[haze] me i := by
  unfold ribbon; split <;> kgrow [amp_size i, root_size, accent_haze k i .rise]

/-- Classically shaped part of ground-column coupling. -/
def postClass (k : K) (b : Bool) (i j : Side) (s t : Bool) : KC :=
  (ribbon k i s * ribbon k j t) • tonePart k b i j

lemma postClass_price (hk : IntK k) (b i j s t) : Price 0 (postClass k b i j s t) := by
  have r i s : Price 0 (ribbon k i s) := by kgrow [ribbon_size k i s, me_price i]
  unfold postClass tonePart
  split <;> kgrow [r i s, r j t, tone_price i j hk]

omit [House] [Rotor] [Through] [UniformPair] in
lemma blend_halo {i j s} {z : Mark → KC}
    (h : ∀ m, seats s m → Halo k i j (z m)) : Halo k i j (blend s z) :=
  blend_property Halo.add (fun hx => hx.smul root_size) h

lemma postEx_low (hk : GoodK k) (low : Price 0 k) (b i j s t) :
    Halo k i j (postEx k b i j s t - postClass k b i j s t) := by
  let z m n := kickEx k b i j m n (seed i) (seed j) -
    (amp i * amp j) • (accent k i m * accent k j n) • tonePart k b i j
  have e : postEx k b i j s t - postClass k b i j s t =
      blend s (fun m => blend t (z m)) := by
    cases s <;> cases t <;>
      simp only [postEx, blend, Bool.false_eq_true, ↓reduceIte, z, postClass, ribbon,
        show ∀ i, accent k i .front = 1 from fun _ => rfl,
        show ∀ i, accent k i .back = 1 from fun _ => rfl] <;> kring
  rw [e]
  exact blend_halo fun m _ => blend_halo fun n _ => kickEx_ground hk low b i j m n

lemma postEx_price (hk : GoodK k) (low : Price 0 k) (b i j s t) :
    Price 0 (postEx k b i j s t) := by
  kgrow [(postEx_low hk low b i j s t).price, postClass_price hk.1 b i j s t]

lemma post_price (hk : GoodK k) (low : Price 0 k) (b i j s t) :
    Price 0 (entry k b (post k b i s) (post k b j t)) := by
  rw [post_post hk]; kgrow [postEx_price hk low b i j s t, postDir_price hk i j s t]

/-! ### Two estimates at non-pose harmonics -/

/-- Classical proportionality between normalized phase and radial exchange rows. -/
def dial (i : Side) := (2 * g i 0)⁻¹

lemma dial_size (i) : dial i ≐ₖ[haze] 1 := by unfold dial; kgrow [center_size i]

lemma dial_pos (i) : 0 < dial (major i) := by
  unfold dial; rw [center_eq]; kgrow [Blue.f_pos (major i), beta_positive i]

lemma me_major (i) : me (major i) ≐ₖ[haze] 1 := by
  kgrow [me_sq (major i), Blue.mass_major i]

lemma me_minor (i) : me (minor i) ≺ₖ[haze] (1 : K) := by
  kgrow [me_sq (minor i), Blue.mass_minor i, Blue.log_big]

lemma me_you (i) : me i * you i ≺ₖ[haze] (1 : K) := by
  rcases i with ⟨n, _|_⟩
  · change me (major n) * me (minor n) ≺ₖ[haze] (1 : K)
    kgrow [me_major n, me_minor n]
  · change me (minor n) * me (major n) ≺ₖ[haze] (1 : K)
    kgrow [me_major n, me_minor n]

lemma Halo.strict {i j r} (h : Halo k i j r) : r.abs ≺ₖ[haze] (1 : K) := by
  by_cases e : j = other i
  · subst j
    have t : me i * me (other i) ≺ₖ[haze] (1 : K) := me_you i
    kgrow [h.size, t]
  kgrow [h.far e]

/-- When the classical term is not small, the exchange has approximately
proportional rows in each carrier. -/
lemma postEx_dial (hk : GoodK k) (low : Price 0 k) (ne : k ≠ 0) (b i j s) :
    (postEx k b i j s true - dial j • postEx k b i j s false).abs ≺ₖ[haze] (1 : K) := by
  have e : postClass k b i j s true = dial j • postClass k b i j s false := by
    simp only [postClass, dial, ribbon, ↓reduceIte, accent, ne, Bool.false_eq_true]
    kring
  rw [show postEx k b i j s true - dial j • postEx k b i j s false =
    (postEx k b i j s true - postClass k b i j s true) -
    dial j • (postEx k b i j s false - postClass k b i j s false) by kring [e]]
  kgrow [(postEx_low hk low b i j s true).strict, (postEx_low hk low b i j s false).strict,
    dial_size j]

/-- Weight in the shifted-band argument. -/
def shield (k : K) (i : Side) (s : Bool) :=
  you i * |tilt k s| + |k|⁻¹ * me i

lemma shield_pos (k i s) : 0 < shield k i s := by
  have t : tilt k s ≠ 0 := by unfold tilt; split; exact one_ne_zero; exact stride_ne k
  unfold shield; kgrow [t, you_pos i, me_pos i]

lemma shield_terms (k i s) :
    you i * tilt k s ≲ₖ[haze] shield k i s ∧ |k|⁻¹ * me i ≲ₖ[haze] shield k i s := by
  unfold shield; kgrow [me_pos i, you_pos i]

lemma shield_size (hk : GoodK k) (hl : 1 < |k|) (i s) :
    shield k i s ≲ₖ[haze] 1 := by
  unfold shield; kgrow [you_size i, me_size i, tilt_size hk s, hl]

omit [Book] [Loom] [Prime] [Rotor] [Through] [UniformPair] [House] in
lemma blend_high {s} {z : Mark → KC} {p : ℝ}
    (h : ∀ m, seats s m → High p (z m)) : High p (blend s z) :=
  blend_property (fun hx hy => hx.add hy)
    (fun hx => by simpa using root_cost.smul_high hx) h

/-- Exchange is small in the shield weights; or, across distinct
carriers, we can instead have a different bound using Fourier gain. -/
lemma postEx_shield (hk : GoodK k) (hl : 1 < |k|) (b i j s t) :
    (postEx k b i j s t).abs ≺ₖ[haze] shield k i s * shield k j t ∨
    i ≠ j ∧ (postEx k b i j s t).abs ≲ₖ[haze] |k|⁻¹ * me i * me j := by
  by_cases low : Price 0 k
  · have h := postEx_low hk low b i j s t
    by_cases e : i = j
    · subst j
      have z : postClass k b i i s t = 0 := by simp [postClass, tonePart, tone_same i hk.1 hl]
      rw [z, sub_zero] at h
      left
      kgrow [h.far (other_ne i).symm, low, hl, (shield_terms k i s).2, (shield_terms k i t).2,
        me_price i]
    have z : (postClass k b i j s t).abs ≲ₖ[haze] |k|⁻¹ * me i * me j := by
      unfold postClass tonePart
      split <;> kgrow [ribbon_size k i s, ribbon_size k j t, tone_large i j hk.1 hl]
    exact .inr ⟨e, by kgrow [z, h.size, hl]⟩
  obtain ⟨ζ, hz, pk⟩ := find_zeta low
  have phase u : you u ≲ₖ[haze] shield k u true := by
    simpa [tilt] using (shield_terms k u true).1
  by_cases rise : s = true ∧ t = true
  · rcases rise with ⟨rfl, rfl⟩
    have h : High 0 (postEx k b i j true true) :=
      blend_high fun m _ => blend_high fun n _ =>
        kickEx_hi hk low b (seed_ready i m) (seed_ready j n)
    exact .inl (by kgrow [h, phase i, phase j, you_price i, you_price j])
  by_cases diff : i ≠ j
  · refine .inr ⟨diff, blend_bound fun m hm => blend_bound fun n hn => ?_⟩
    have h : m ≠ .rise ∨ n ≠ .rise :=
      not_and_or.mp (fun r => rise ⟨hm.mpr r.1, hn.mpr r.2⟩)
    unfold kickEx
    kgrow [kick_sharp hk hz pk b diff h, vol_pair i j]
  left
  obtain rfl : i = j := not_not.mp diff
  have take (p : ℝ)
      (use : ∀ m n z, seats s m → seats t n → Delta ζ m n (i = i) z → High p z) :
      High p (postEx k b i i s t) := by
    refine blend_high fun m hm => blend_high fun n hn => ?_
    unfold kickEx
    kgrow [vol_price i, use m n _ hm hn (kick_high hk hz pk b (seed_ready i m) (seed_ready i n))]
  have radial := (shield_terms k i false).2
  by_cases none : s = false ∧ t = false
  · rcases none with ⟨rfl, rfl⟩
    have h := take _ fun _ _ _ hm hn d => d.plain rfl
      (fun r => Bool.false_ne_true (hm.mpr r)) (fun r => Bool.false_ne_true (hn.mpr r))
    rcases min_choice (2 * ζ) (4 * (1 - a₀) - 2 * ζ) with r|r
    · rw [r] at h
      kgrow [radial, pk, h, me_price i]
    · rw [r] at h
      have a : ExactPrice (2 * (1 - a₀) - ζ) (tilt k false) := by
        rw [tilt, ite_eq_right Bool.false_ne_true, stride, ite_eq_right pk.ne_zero, step]
        kgrow [pk, plank_price]
      kgrow [a, h, (shield_terms k i false).1, you_price i]
  have mix : s = true ↔ ¬t = true := by cases s <;> cases t <;> simp at rise none ⊢
  have h := take _ fun m n _ hm hn d => d.mixed rfl (hm.symm.trans (mix.trans (not_congr hn)))
  cases s <;> cases t
  · exact (none ⟨rfl, rfl⟩).elim
  · kgrow [radial, phase i, pk, h, me_price i, you_price i]
  · kgrow [radial, phase i, pk, h, me_price i, you_price i]
  · exact (rise ⟨rfl, rfl⟩).elim

end

/-!
## Two slots per carrier

Some bookkeeping for thin excitations of normal size, the heat norm,
and the transverse space.
-/

section
open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate

open scoped House

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor]

/-- Two profiles per carrier, true in the positive slot. -/
abbrev Staff := Side → Bool → Profile

/-- Slot representation, with profiles of price zero. -/
structure Choir (k : K) (b : Bool) (v : pins.V) (x : Staff) : Prop where
  cast : Cast k b v (fun i => x i true) (fun i => x i false)
  fits (i t) : Sideband.Fit (x i t)

variable {k : K} {b : Bool} {v : pins.V} {x : Staff}

lemma Choir.ready (h : Choir k b v x) (i t) : Ready i (plain t) (x i t) :=
  .plain (h.fits i t) i t

lemma Trans.ksmul (t : Trans k b v) (a : K) : Trans k b (a • v) := by
  intro i
  simp [Pins.V.ip_ksmul, (t i).1, (t i).2]

variable [Through] [UniformPair] [House]

lemma choir (hk : GoodK k) (b) (hv : Thin v) (pv : Price 0 v) :
    ∃ x, Choir k b v x := by
  obtain ⟨x, y, h⟩ := cast hk b hv
  refine ⟨fun i t => if t then x i else y i, h, fun i t => ?_⟩
  cases t
  · exact (h.fit hk pv i).2
  · exact (h.fit hk pv i).1

namespace Choir
variable (h : Choir k b v x) (hk : GoodK k)
include h hk

lemma null (tx : Trans k b v) (i t) : kip2 (seed i) (x i t) = 0 := by
  cases t
  · exact (h.cast.null hk tx i).2
  · exact (h.cast.null hk tx i).1

lemma parts :
    v = ∑ i, ∑ t, kick k b i (plain t) (x i t) := by
  simpa [Fintype.sum_bool, plain] using h.cast.parts hk

lemma heat_eq :
    heat k b v = ∑ i, ∑ t, mass (other i) * knorm2 (x i t) ^ 2 := by
  simpa [Fintype.sum_bool, mul_add] using h.cast.heat_eq hk

lemma unit_slot (w : heat k b v = 1) (i t) :
    knorm2 (x i t) ≲ₖ[haze] (you i)⁻¹ := by
  have a := h.cast.warm hk i
  rw [w, ← you_sq] at a
  cases t <;> kgrow [a, you_pos i]

end Choir

lemma heat_pos (hk : GoodK k) (b) (e : v ≠ 0) : 0 < heat k b v := by
  kgrow [thermal hk b v, show 0 ≤ heat k b v from heat_nonneg, v.size_pos.mpr e]

lemma heat_zero (hk : GoodK k) (b) : heat k b 0 = 0 := by
  kgrow [thermal hk b 0, (Pins.V.size_eq_zero (0:pins.V)).mpr rfl]

lemma heat_price (hk : GoodK k) (b) (pv : Price 0 v) : Price 0 (heat k b v) := by
  kgrow [thermal hk b v, pv.size]

lemma heat_unit_price (hk : GoodK k) (w : heat k b v = 1) : Price 0 v := by
  rw [← Pins.V.price_size_iff]
  kgrow [thermal hk b v, w]

lemma heat_scale (hk : GoodK k) (b v) (a : K) :
    heat k b (a • v) = a ^ 2 * heat k b v := by
  simp only [heat, emit_ksmul hk, echo_ksmul hk, Pi.smul_apply, knorm2_smulK, Finset.mul_sum,
    mul_pow, sq_abs]
  exact Finset.sum_congr rfl fun i _ => by kring

/-- Normalize to heat one. -/
lemma normalize (hk : GoodK k) (hv : Thin v) (tx : Trans k b v) (ne : v ≠ 0) :
    ∃ (a : K) (u : pins.V), a ≠ 0 ∧ v = a • u ∧ heat k b u = 1 ∧ Thin u ∧ Trans k b u := by
  let a := K.sqrt (heat k b v)
  have ha : a ≠ 0 := (K.sqrt_pos.mpr (heat_pos hk b ne)).ne'
  obtain ⟨_, _, c⟩ := cast hk b hv
  refine ⟨a, a⁻¹ • v, ha, (smul_inv_smul₀ ha v).symm, ?_, (c.ksmul hk _).thin hk, tx.ksmul _⟩
  rw [heat_scale hk, inv_pow]
  unfold a
  rw [K.sq_sqrt heat_nonneg, inv_mul_cancel₀ (heat_pos hk b ne).ne']

/-! ### Ground columns against transverse vectors -/

omit [Book] [Loom] [Prime] [Rotor] [Through] [UniformPair] [House] in
lemma note_tilt {s n} (hs : seats s n) (k t) :
    note k n t * stride k ≲ₖ[haze] tilt k s := by
  cases n <;> cases s <;> simp [seats] at hs
  all_goals cases t <;> simp only [note, tilt, Bool.false_eq_true, ↓reduceIte] <;> kgrow []

lemma kickDir_tilt (hk : GoodK k) (i t) {s n} (hs : seats s n) {u} (hu : Sideband.Fit u) :
    ∃ l, GoodK l ∧
      (kickDir k i i (plain t) n u (seed i)).abs ≲ₖ[haze] tilt k s * (start i l u).abs := by
  have abs : |stride (-k)| = |stride k| := by
    by_cases z : k = 0
    · simp [z]
    rw [stride_neg z, abs_neg]
  have d {l} (hl : GoodK l) :
      direct i l u (seed i) = conj (stride l • start i l u) := by
    rw [start, smul_inv_smul₀ (stride_ne l), direct_flip hl i (seed_fit i) hu]
  rw [kickDir_same, note_plain, note_plain, d hk, d hk.neg]
  cases t
  · refine ⟨-k, hk.neg, ?_⟩
    simp only [Bool.true_eq_false, ↓reduceIte]
    kgrow [abs, note_tilt hs k false]
  · refine ⟨k, hk, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    kgrow [note_tilt hs k true]

lemma unit_cross (hk : GoodK k) (hv : Thin v) (tx : Trans k b v) (w : heat k b v = 1) (j s) :
    (entry k b v (post k b j s)).abs ≲ₖ[haze] you j := by
  obtain ⟨x, h⟩ := choir hk b hv (heat_unit_price hk w)
  rw [h.parts hk, entry_sum hk]
  apply csum
  intro i _
  rw [entry_sum hk]
  apply csum
  intro t _
  rw [test_post hk]
  refine blend_bound fun n hs => ?_
  have hw := h.unit_slot hk w i t
  have pw : ExactPrice 0 (you i)⁻¹ := by kgrow [you_price i]
  have e := h.null hk tx i t
  have bnd := kickEx_cross hk b j n (h.ready i t) e pw hw
  rw [kick_split]
  by_cases side : i = j
  · subst j
    obtain ⟨l, hl, d⟩ := kickDir_tilt hk i t hs (h.fits i t)
    have z := start_haze hl i (h.fits i t) pw hw
    rw [← kip2_conj_symm, e, map_zero, smul_zero, sub_zero, ← you_sq] at z
    kgrow [z, d, tilt_size hk s, bnd]
  rw [kickDir_other side]
  kgrow [bnd]

omit [UniformPair] [House] in
lemma test_zero (k b v) : entry k b v 0 = 0 := Pins.V.zero_ip _

lemma entry_zero (hk : GoodK k) (b v) : entry k b 0 v = 0 := by
  rw [← entry_flip hk, test_zero, map_zero]

/-- The transverse column estimate. -/
lemma cross (hk : GoodK k) (hv : Thin v) (tx : Trans k b v) (j s) :
    (entry k b v (post k b j s)).abs ^ 2 ≲ₖ[haze] mass (other j) * heat k b v := by
  by_cases ne : v = 0
  · rw [ne, entry_zero hk]; kgrow []
  obtain ⟨a, u, _, rfl, w, g, t⟩ := normalize hk hv tx ne
  rw [entry_scale hk, heat_scale hk, w, ← you_sq]
  kgrow [unit_cross hk g t w j s]

lemma cross_price (hk : GoodK k) (hv : Thin v) (tx : Trans k b v) (pv : Price 0 v) (j s) :
    Price 0 (entry k b v (post k b j s)) := by
  kgrow [cross hk hv tx j s, Blue.mass_price (other j), heat_price hk b pv]

/-! ### Separated chambers -/

variable {c : Chamber}

lemma Choir.kick_away (h : Choir 1 true v x) (hv : Here1 v c) {i : Side} (e : i.1 ≠ c) (t) :
    kick 1 true i (plain t) (x i t) = 0 := by
  obtain ⟨l, r⟩ := hv i e
  rw [h.cast.emit] at l
  rw [h.cast.echo] at r
  have zero : recv 1 true 0 0 = 0 := by
    have g := FanTheory.recv_emit GoodK.one true 0
    rw [show emit 1 true 0 = 0 from map_zero (emitLinear GoodK.one true),
      show echo 1 true 0 = 0 from map_zero (echoLinear GoodK.one true)] at g
    exact g
  rw [plain_kick, hit, liftPair, ← zero]
  congr 1
  all_goals
    funext j
    by_cases d : j = i
    · subst j; cases t <;> simp [lone, l, r, ray_zero]
    · cases t <;> simp [lone, d, ray_zero]

lemma Choir.entry_away (h : Choir 1 true v x) (hv : Here1 v c) (tx : Trans 1 true v)
    {j : Side} (e : j.1 ≠ c) {m u} (hu : Ready j m u) :
    Price 0.9 (entry 1 true v (kick 1 true j m u)) := by
  rw [h.parts .one, entry_sum .one]
  apply Price.sum
  intro i _
  rw [entry_sum .one]
  apply Price.sum
  intro t _
  by_cases d : i.1 ≠ c
  · rw [h.kick_away hv d, entry_zero .one]; exact .zero
  have di : i ≠ j := by rintro rfl; exact d e
  have dj : j ≠ other i := by rintro rfl; exact d e
  rw [kick_split, kickDir_other di, zero_add]
  exact kickEx_far .one .one true (h.ready i t) hu (h.null .one tx i t) dj

lemma across (hv : Thin v) (pv : Price 0 v) (iv : Here1 v c) (tx : Trans 1 true v) :
    (∀ j : Side, j.1 ≠ c → ∀ s, Price 0.9 (entry 1 true v (post 1 true j s))) ∧
    ∀ d, d ≠ c → ∀ w : pins.V, Thin w → Price 0 w → Here1 w d →
      Price 0.9 (entry 1 true v w) := by
  obtain ⟨x, h⟩ := choir .one true hv pv
  constructor
  · intro j e s
    rw [test_post .one]
    exact blend_price fun m _ => h.entry_away iv tx e (seed_ready j m)
  intro d e w hw pw iw
  obtain ⟨y, g⟩ := choir .one true hw pw
  rw [g.parts .one, test_sum]
  apply Price.sum
  intro j _
  rw [test_sum]
  apply Price.sum
  intro t _
  by_cases f : j.1 = d
  · exact h.entry_away iv tx (f ▸ e) (g.ready j t)
  rw [g.kick_away iw f, test_zero]; exact .zero

/-! ### Spin -/

omit [Book] [Loom] [Prime] [Rotor] [Through] [UniformPair] [House] in
lemma odd_copy {u} (hu : Sideband.Fit u) (e : Price 0.9 (reflect u + u)) :
    Copy u (parting false u) ∧ parting true (parting false u) = 0 := by
  refine ⟨⟨hu, parting_fit hu false, ?_⟩, (parting_pure (reflect_parting _ _)).2⟩
  rw [show u - parting false u = (2 : K)⁻¹ • (reflect u + u) by
    funext y; simp [parting, shade]; kring]
  simpa using (show Price 0 (2 : K)⁻¹ by kgrow []).smul e

lemma Choir.spin (h : Choir k false v x) (hk : GoodK k) (low : Price 0 k) (j s)
    (ho : s = true → ∀ i t, Price 0.9 (reflect (x i t) + x i t)) :
    Price 0.9 (entry k false v (post k false j s)) := by
  rw [h.parts hk, entry_sum hk]
  apply Price.sum
  intro i _
  rw [entry_sum hk]
  apply Price.sum
  intro t _
  rw [test_post hk]
  apply blend_price
  intro n hs
  rw [kick_split]
  refine Price.add ?_ (kickEx_odd hk low (h.ready i t) j n)
  by_cases e : i = j
  · subst j
    obtain ⟨l, hl, d⟩ := kickDir_tilt hk i t hs (h.fits i t)
    cases s
    · rw [tilt, ite_eq_right Bool.false_ne_true] at d
      kgrow [d, start_price hl i (h.fits i t), stride_low low]
    · obtain ⟨g, r⟩ := odd_copy (h.fits i t) (ho rfl i t)
      kgrow [d, (start_odd hl i g r).2, tilt_size hk true]
  rw [kickDir_other e]; exact .zero

omit [Through] [UniformPair] [House] in
lemma phase_post (k b i) : P k b i = stride k • post k b i true :=
  phase_def ..

/-- Spin columns decouple in the low sidebands. -/
lemma spin {L} (hL : Price 0 L) (hk : GoodK k) (low : Price 0 k) : Spin L k := by
  apply Spin.detune hL hk low
  constructor
  · intro i j
    change Price 0.9 (entry k false (post k false j false) (post k false i false))
    rw [post_post hk]
    refine Price.add ?_ (postEx_odd hk low ..)
    unfold postDir
    split
    · rw [ite_eq_left rfl, tilt, ite_eq_right Bool.false_ne_true]
      kgrow [(camber_rule hk j).1, stride_low low]
    · kgrow []
  · intro i j
    change Price _ (entry k false (P k false j) (P k false i))
    rw [phase_post k, phase_post k, entry_scale hk, test_scale]
    kgrow [stride_low low, post_price hk low false j i true true]
  · refine ⟨rate k, rate_rule hk, fun i j => ?_⟩
    change Price _ (entry k false (P k false j) (post k false i false) - _)
    have e : (if i = j then plank * k * rate k i else 0) = stride k * postDir k j i true false := by
      unfold postDir stride
      by_cases d : i = j
      · subst j
        by_cases h : k = 0 <;> simp [h, step]
      · simp [d, Ne.symm d]
    rw [phase_post k, entry_scale hk, post_post hk, e, KC.ofK_mul, ← KC.smul_def, ← smul_sub,
      add_sub_cancel_left]
    exact (stride_low low).smul (postEx_odd hk low ..)
  · intro i v hv tx pv
    obtain ⟨x, h⟩ := choir hk false hv pv
    refine ⟨h.spin hk low i false (by simp), ?_⟩
    change Price _ (entry k false v (P k false i))
    rw [phase_post k, test_scale]
    kgrow [stride_low low, cross_price hk hv tx pv i true]
  · rintro i v ⟨p, q, e, u⟩
    let x : Staff := fun j t => if t then p j else q j
    have h : Choir k false v x := by
      rw [e]
      refine ⟨cast_lift hk false (fun j => (u j).1.band) (fun j => (u j).2.1.band), ?_⟩
      rintro j (_|_)
      · exact (u j).2.1
      · exact (u j).1
    have d j t : Price 0.9 (reflect (x j t) + x j t) := by
      cases t
      · exact (u j).2.2.2
      · exact (u j).2.2.1
    have a t : Price 0.9 (kip2 (seed i) (x i t)) := by
      obtain ⟨g, r⟩ := odd_copy (h.fits i t) (d i t)
      exact (start_odd hk i g r).1
    have z : Price 0.9 (kip2 (x i false) (seed i)) := by
      rw [← kip2_conj_symm]; kgrow [a false]
    refine ⟨?_, ?_, h.spin hk low i false (fun _ => d), ?_⟩
    · rw [h.cast.tone hk]; kgrow [a true, z, root_cost]
    · rw [h.cast.pitch hk]; kgrow [a true, z, root_cost]
    · change Price _ (entry k false v (P k false i))
      rw [phase_post k, test_scale]
      exact (stride_low low).smul (h.spin hk low i true (fun _ => d))

end

/-!
## The aiming columns

At the first even harmonic we assemble a second version of the
ground-column estimates, in coordinates adapted to density changes
and signature.
-/

open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate

open scoped House
open Pins.V

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor]

lemma J_add (u v : pins.V) : J (u + v) = J u + J v := by
  ext1; simp [J, mul_add]

lemma J_scale (u : pins.V) (a : K) : J (a • u) = a • J u := by
  ext1; simp [J]; kring

lemma J_R (k b i) : J (R k b i) = P k b i := rfl

variable [Through] [UniformPair] [House] {k : K}

lemma ip_P_R (hk : GoodK k) (b i j) : (P k b i).ip (R k b j) = 0 := by
  rw [← conj_ip, ip_R_P hk, map_zero]

lemma signature (hk : GoodK k) (b i j s t) :
    (post k b i s).ip (J (post k b j t)) =
      if i = j ∧ s ≠ t then (((stride k)⁻¹ : K) : KC) else 0 := by
  cases s <;> cases t <;> simp [post, Q, J_R, J_scale, J_P hk, ksmul_ip, ip_ksmul,
    ip_R hk, ip_P hk, ip_P_R hk, ip_R_P hk]

def aimR (i : Side) (s : Bool) : K := shade s / (2 * K.sqrt (f i))

def aimQ (i : Side) : K := g i 0 / K.sqrt (f i)

lemma aimR_size (i s) : aimR i s ≐ₖ[haze] 1 := by
  unfold aimR; kgrow [Blue.f_pos i, Blue.f_size i, shade_size s]

lemma aimQ_size (i) : aimQ i ≐ₖ[haze] 1 := by
  unfold aimQ; kgrow [center_size i, Blue.f_pos i, Blue.f_size i]

omit [Book] [Loom] [Prime] [Rotor] [Through] [UniformPair] [House] in
lemma stride_one : stride 1 = plank := by simp [stride, step]

-- Expansion of the aiming columns.

omit [Through] [UniformPair] [House] in
lemma aim_post (i s) :
    aim i s = plume • (aimR i s • post 1 true i false + aimQ i • post 1 true i true) := by
  simp only [aim, aimR, aimQ, phase_post, stride_one]
  change _ • (_ • post 1 true i false + _) = _
  rw [smul_add, smul_add]
  simp only [smul_smul]
  congr 2 <;> kring [plank_pos.ne']

lemma icon_pair (i s t) :
    aimR i s * aimQ i + aimQ i * aimR i t = icon i i s t := by
  unfold aimR aimQ
  rw [center_eq]
  cases s <;> cases t <;> simp [shade, icon] <;>
    kring [K.sq_sqrt (Blue.f_pos i).le, (Blue.f_pos i).ne']

lemma aim_icon (i j s t) : (aim i s).ip (J (aim j t)) = icon i j s t := by
  simp only [aim_post, ksmul_ip, add_ip, J_scale, ip_ksmul, J_add, ip_add,
    signature GoodK.one, stride_one]
  by_cases e : i = j
  · subst j
    rw [← icon_pair]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, Bool.false_eq_true,
      not_false_eq_true, and_self, Bool.true_eq_false]
    kring [show plank = plume ^ 2 from rfl, plank_pos.ne']
  · simp [e, icon]

/-! ### Aiming matrix -/

/-- Two-sided change of basis, with the test index first. -/
def frame (i j : Side) (s t : Bool) (Z : Bool → Bool → KC) : KC :=
  aimR i s • (aimR j t • Z false false + aimQ j • Z false true) +
    aimQ i • (aimR j t • Z true false + aimQ j • Z true true)

lemma frame_halo {i j s t} {Z : Bool → Bool → KC}
    (h : ∀ a c, Halo 1 j i (Z a c)) : Halo 1 j i (frame i j s t Z) :=
  let row a := ((h a false).smul (aimR_size j t).1).add ((h a true).smul (aimQ_size j).1)
  ((row false).smul (aimR_size i s).1).add ((row true).smul (aimQ_size i).1)

/-- The quantity at the start of `resid`. -/
def aimPair (i j : Side) (s t : Bool) : KC :=
  plank⁻¹ • entry 1 true (aim j t) (aim i s)

lemma aimPair_frame (i j s t) :
    aimPair i j s t =
      frame i j s t (fun a c => postDir 1 j i c a) +
      frame i j s t (fun a c => postEx 1 true j i c a) := by
  simp only [aimPair, aim_post, test_scale, test_add, entry_scale GoodK.one,
    entry_add GoodK.one, post_post GoodK.one, frame]
  kring [show plank = plume ^ 2 from rfl, plank_pos.ne']

/-- Adjusted curvature in the aiming basis. -/
def bend (i : Side) : K := (aimQ i) ^ 2 * camber 1 i

lemma bend_size (i) : 0 < bend i ∧ bend i ≐ₖ[haze] mass (other i) := by
  unfold bend; kgrow [aimQ_size i, (camber_rule GoodK.one i).2 one_ne_zero]

def baseCost (i j : Side) (s t : Bool) : K :=
  icon i j s t * rate 1 i + if i = j then bend i else 0

lemma base_price (i j s t) : Price 0 (baseCost i j s t) := by
  have c : Price 0 (icon i j s t) := by
    unfold icon; split <;> kgrow [Blue.beta_size i, shade_size s]
  unfold baseCost
  split <;> kgrow [c, rate_price GoodK.one i, bend_size i, Blue.mass_price (other i)]

lemma frame_postDir (i j s t) :
    Price 0.9 (frame i j s t (fun a c => postDir 1 j i c a) - baseCost i j s t) := by
  by_cases e : i = j
  · subst j
    simp only [frame, postDir, baseCost, bend, ← icon_pair, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true, one_ne_zero, tilt, stride_one]
    rw [show _ - (_ : KC) = ((aimR i s * aimR i t * camber 1 i * plank ^ 2 : K) : KC) from ?_]
    · kgrow [aimR_size i s, aimR_size i t, (camber_rule GoodK.one i).1, plank_price]
    · kring
  · simp [baseCost, icon, frame, postDir, e, Ne.symm e]

lemma amp_sqrt (i) : amp i = K.sqrt (f i) * me i := by
  apply (sq_eq_sq₀ (amp_pos i).le (mul_nonneg (K.sqrt_nonneg _) (me_pos i).le)).mp
  rw [amp_sq, mul_pow, K.sq_sqrt (Blue.f_pos i).le, me_sq]

lemma joint (i j) : K.sqrt (mass i * mass j) = me i * me j := by
  apply (sq_eq_sq₀ (K.sqrt_nonneg _) (mul_nonneg (me_pos i).le (me_pos j).le)).mp
  rw [K.sq_sqrt (mul_pos (Blue.mass_pos i) (Blue.mass_pos j)).le, mul_pow, me_sq, me_sq]

lemma frame_ribbon (i s) :
    aimR i s * ribbon 1 i false + aimQ i * ribbon 1 i true =
      if s then 2 * root * me i else 0 := by
  have g : g i 0 ≠ 0 := by kgrow [center_size i]
  cases s <;> simp [aimR, aimQ, ribbon, accent, amp_sqrt, shade] <;>
    kring [g, (K.sqrt_pos.mpr (Blue.f_pos i)).ne']

/-- Classical term in the aiming basis. -/
def aimClass (i j : Side) (s t : Bool) : KC :=
  if s = true ∧ t = true then (2 * me i * me j) • tone j i 1 else 0

lemma frame_note (i j s t) :
    frame i j s t (fun a c => postClass 1 true j i c a) = aimClass i j s t := by
  calc
    _ = ((aimR i s * ribbon 1 i false + aimQ i * ribbon 1 i true) *
        (aimR j t * ribbon 1 j false + aimQ j * ribbon 1 j true)) • tone j i 1 := by
          simp only [frame, postClass, tonePart, ↓reduceIte]; kring
    _ = _ := by
      rw [frame_ribbon, frame_ribbon]
      cases s <;> cases t <;> simp [aimClass]
      kring [root_sq]

omit [Loom] [Prime] [Rotor] [Through] [UniformPair] [House] in
lemma frame_sub (i j s t) (Z Y : Bool → Bool → KC) :
    frame i j s t Z - frame i j s t Y =
      frame i j s t (fun a c => Z a c - Y a c) := by
  unfold frame; kring

/-- Master matrix estimate in the aiming basis. -/
lemma aimPair_est (i j s t) :
    Halo 1 j i (aimPair i j s t - baseCost i j s t - aimClass i j s t) := by
  rw [aimPair_frame, ← frame_note, add_sub_right_comm, add_sub_assoc, frame_sub]
  exact (Halo.tiny .one (frame_postDir i j s t)).add
    (frame_halo fun a c => postEx_low GoodK.one .one true j i c a)

lemma aimPair_price (i j s t) : Price 0 (aimPair i j s t) := by
  have z : Price 0 (aimClass i j s t) := by
    unfold aimClass; split <;> kgrow [me_price i, me_price j, tone_price j i GoodK.one.1]
  kgrow [z, (aimPair_est i j s t).price, base_price i j s t]

lemma aim_bend : ∃ w κ : Side → K, Bend w κ := by
  refine ⟨rate 1, bend, rate_rule GoodK.one, fun i => (bend_size i).1, fun i => (bend_size i).2,
    ?_, ?_⟩
  · intro i j s t h
    change (aimPair i j s t - baseCost i j s t).abs ≲ₖ[haze] _
    rw [joint]
    have z : (aimClass i j s t).abs ≲ₖ[haze] me i * me j := by
      unfold aimClass
      split
      · rename_i p
        have e : i ≠ other j := by simpa [p] using h
        kgrow [tone_haze e GoodK.one.1]
      · kgrow []
    kgrow [z, (aimPair_est i j s t).size]
  · intro i j s t h p
    change Price 0.9 (aimPair i j s t - baseCost i j s t)
    have z : aimClass i j s t = 0 := by rcases p with rfl|rfl <;> simp [aimClass]
    simpa only [z, sub_zero] using (aimPair_est i j s t).far h

lemma straddle (i j : Side) (h : i.1 ≠ j.1) :
    Price 0.9 (plank⁻¹ • (aim i true).ip (H 0 1 true (aim j true)) -
      (2 * K.sqrt (mass i * mass j)) • Sideband.delay plume 1 (key j 0) (key i 0)) := by
  have e : i ≠ other j := by rintro rfl; exact h rfl
  have ne : i ≠ j := by rintro rfl; exact h rfl
  change Price 0.9 (aimPair i j true true - _)
  simpa [baseCost, icon, ne, aimClass, tone_plain e, joint, mul_assoc] using
    (aimPair_est i j true true).far e

/-! ### Cross and detuning -/

lemma aim_trans (i : Side) (s : Bool) (x : pins.V) (hx : Thin x) (tx : Trans 1 true x) :
    ((aim i s).ip (H 0 1 true x)).abs ^ 2 ≲ₖ[haze] plank * mass (other i) * heat 1 true x := by
  change (entry 1 true x (aim i s)).abs ^ 2 ≲ₖ[haze] _
  rw [aim_post, test_scale, test_add, test_scale, test_scale, plank]
  kgrow [cross .one hx tx i false, cross .one hx tx i true, aimQ_size i, aimR_size i s]

lemma aim_cross_price (i s) (x : pins.V) {p}
    (h : ∀ t, Price p (entry 1 true x (post 1 true i t))) :
    Price p (plume⁻¹ • (aim i s).ip (H 0 1 true x)) := by
  change Price _ (plume⁻¹ • entry 1 true x (aim i s))
  rw [aim_post, test_scale, inv_smul_smul₀ plume_pos.ne', test_add, test_scale, test_scale]
  kgrow [h false, h true, aimQ_size i, aimR_size i s]

lemma aim_price {L} (hL : Price 0 L) : AimPrice L :=
  .detune hL fun i s => ⟨fun j t => aimPair_price i j s t,
    fun x hx tx px => aim_cross_price i s x (cross_price .one hx tx px i)⟩

lemma straddle_trans (i j : Chamber) (h : i ≠ j)
    (x : pins.V) (hx : Thin x) (px : Price 0 x) (ix : Here1 x j) (tx : Trans 1 true x) :
    (∀ l : Side, l.1 = i → ∀ s, Price 0.9 (plume⁻¹ • (aim l s).ip (H 0 1 true x))) ∧
      ∀ y : pins.V, Thin y → Price 0 y → Here1 y i → Price 0.9 (y.ip (H 0 1 true x)) := by
  obtain ⟨a, b⟩ := across hx px ix tx
  exact ⟨fun l e s => aim_cross_price l s x (a l (e ▸ h)), b i h⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale
