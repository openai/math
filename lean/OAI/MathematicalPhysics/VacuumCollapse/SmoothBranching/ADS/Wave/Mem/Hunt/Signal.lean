module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt.Listen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Phase-localized arrows

Restore the angle, then use the shutter in each slot, recovering the
ray by averaging the pins. We get tight support control and can use
the mixing moment condition before imposing collinearity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt

set_option autoImplicit false

@[expose] public section

noncomputable section

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

open KSpin

variable {r m k : ℝ} {ℓ s : K}

/-- Frame shutter with integral one. -/
def curtain : Taper := fun t => kip (kVac t) (kVac t)

lemma band_curtain [RotateTheory] (hm : 0 ≤ m) : Band m curtain :=
  (band_kVac.bilinear band_kVac kipLinear).mono hm hm

lemma avg_curtain [RotateTheory] : integralZ volumeZ curtain = 1 := kip2_kVac (A := K)

lemma price_curtain [RotateTheory] : Price 0 curtain := by
  intro t
  have h : Price 0 (kVac t) := price_kVac t
  unfold curtain
  simpa using h.kip h

namespace Arrow

def head (a : Arrow) (θ : K) : Head := ⟨a.post, θ⟩

def center (a : Arrow) (ℓ θ : K) : Zond := ℓ⁻¹ • (a.head θ).anchor

def pin (a : Arrow) (ℓ θ : K) : Rad :=
  fun z => (2*K.pi/ℓ) • Pi.single a.hel (a.post.shot ℓ a.hel θ curtain a.tile z)

def clock (a : Arrow) (ℓ : K) : K :=
  ℓ⁻¹^2 * (a.post.L.τ*a.post.f)

/-- Centered pin, constant and linear phases stripped. -/
def leaf (a : Arrow) (ℓ θ : K) : Rad :=
  fun z => ℓ • KC.phase (winding a.hel * θ) • Pi.single a.hel
    (a.post.blowup ℓ a.hel curtain a.tile (phase (-θ) z))

end Arrow

structure Cut (r m k : ℝ) (ℓ s : K) : Prop extends WarpPitch r m ℓ where
  room' : 10^9*m < r
  kpos : 0 < k
  k_le : k ≤ r
  spos : 0 < s
  size : ExactPrice k s

lemma Chord.mono {x y z a b} (h : Chord r a b x y z) (le : m ≤ r) :
    Chord m a b x y z :=
  ⟨fun i => (h.pos i).mono le, fun i => (h.mom i).mono le⟩

lemma price_quat {z : Sp} (h : Price r (qa z)) (g : Price r (qb z)) : Price r z := by
  simpa using free_ofCol.price (x := (qa z, qb z)) ⟨h, g⟩

lemma Near.mono {x y} (h : Near r x y) (le : m ≤ r) : Near m x y :=
  ⟨h.1.mono le, h.2.mono le⟩

variable {a b c : Arrow}
variable [RotateTheory] [WarpTheory]

-- Common context for pin calculations.

set_option linter.unusedSectionVars false

namespace Arrow.Mild

section
variable (p : WarpPitch r m ℓ)
include p

lemma ray (ha : a.Mild m) : Post.RayLaw r m ℓ a.post a.hel a.tile :=
  p.law.ray ha.1 _ ha.2

lemma shot (ha : a.Mild m) : Post.ShotLaw r m ℓ a.post a.hel curtain a.tile :=
  p.law.shot ha.1 _ (band_curtain p.nonneg) ha.2

lemma band (ha : a.Mild m) : Band (r+10000*m) (a.signal ℓ) :=
  (ha.ray p).band.linear (LinearMap.single K (fun _ => KC) a.hel)

lemma band_pin (ha : a.Mild m) (θ) : Band (r+10000*m) (a.pin ℓ θ) :=
  (((ha.shot p).band θ).linear (LinearMap.single K (fun _ => KC) a.hel)).const_smul (2*K.pi/ℓ)

lemma helic (ha : a.Mild m) : Pack.helic (a.signal ℓ) := by
  intro θ z i
  simp only [signal, Post.vector, (ha.ray p).phase, Pi.single_apply]
  split
  · subst i; rfl
  · rw [mul_zero]

lemma lifts_pin (ha : a.Mild m) (s : Set K) :
    LiftPacket (a.pin ℓ) s := by
  have hv := band_curtain p.nonneg
  have h := p.law.lifts_shot (s := s) (.const _) (fun _ _ => ha.1) a.hel .id
    (hv.lifts.comp (.snd .id) (Set.mapsTo_univ _ _)) (fun _ _ => hv)
    (ha.2.lifts.comp (.snd .id) (Set.mapsTo_univ _ _)) (fun _ _ => ha.2)
  exact (LiftsOn.const (2*K.pi/ℓ)).smul
    ((h.linear (LinearMap.single K (fun _ => KC) a.hel)).mono (fun _ ht => ⟨ht, trivial⟩))

lemma spool (ha : a.Mild m) : spool circleZ (a.pin ℓ) = a.signal ℓ := by
  funext z
  let f θ := a.post.shot ℓ a.hel θ curtain a.tile z
  let M := LinearMap.single K (fun _ => KC) a.hel
  change (∫ᶻ θ, (2*K.pi/ℓ) • M (f θ) ∂circleZ) = M _
  rw [integralZ_smul, ← map_integralZ, ← map_smul]
  unfold f
  rw [(ha.shot p).avg, avg_curtain, one_mul, smul_smul,
    div_mul_div_cancel₀ p.pos.ne', div_self (mul_ne_zero two_ne_zero K.pi_pos.ne'), one_smul]

lemma open_pin (ha : a.Mild m) (θ : K) (z : Sp) :
    a.pin ℓ θ ((a.center ℓ θ).1 + z) =
      KC.phase (a.clock ℓ + pairZ (a.center ℓ θ).2 z) • a.leaf ℓ θ z := by
  have e : phase θ (phase (-θ) z) = z := by simp [← phase_add]
  have eq : a.clock ℓ + pairZ (a.center ℓ θ).2 z =
      a.post.L.τ*a.post.f/ℓ^2 + pairZ a.post.ζ (phase (-θ) z)/ℓ := by
    change _ + pairZ (ℓ⁻¹ • phase θ a.post.ζ) z = _
    rw [pairZ_smul_left, ← kOrth_phase θ a.post.ζ, e, clock]
    ring
  have h := (ha.shot p).phase θ 0 (ℓ⁻¹ • a.post.Z + phase (-θ) z)
  rw [zero_add, (kOrth_phase _).free.add, (kOrth_phase _).free.smul, e] at h
  change a.post.shot _ _ _ curtain _ ((a.center ℓ θ).1 + z) = _ at h
  rw [pin, h, eq, leaf, Post.blowup]
  simp only [← Pi.single_smul]
  have sc (u t : KC) (d : K) :
      (2*K.pi/ℓ) • (u*t) =
        KC.phase d • ℓ • u • (2*K.pi/ℓ^2) • (KC.phase (-d)*t) := by
    rw [smul_comm u, smul_smul ℓ, show ℓ * (2*K.pi/ℓ^2) = 2*K.pi/ℓ by
      have := p.pos.ne'; field_simp]
    rw [smul_comm (KC.phase d), smul_comm (KC.phase d)]
    simp only [smul_eq_mul]
    rw [← mul_assoc (KC.phase d), ← KC.phase_add]
    simp
  rw [← sc]

lemma band_leaf (ha : a.Mild m) (θ) : Band (10000*m) (a.leaf ℓ θ) := by
  have tr : Band (10000*m) (fun z => a.post.blowup ℓ a.hel curtain a.tile (phase (-θ) z)) := by
    have g := kOrth_phase (-θ)
    refine (ha.shot p).band_blowup.comp (g.free.lifts .id)
      (fun _ h => g.price_iff.mp h) ?_ ?_
    · exact fun _ _ h _ => g.free.arc h
    · rintro y v ⟨q, l, h⟩
      exact ⟨q, l, g.free.sub _ _ ▸ g.free.price h⟩
  exact ((tr.linear (LinearMap.single K (fun _ => KC) a.hel)).const_smul
    (KC.phase (winding a.hel * θ))).const_smul ℓ

lemma offset (ha : a.Mild m) {θ z} (h : a.pin ℓ θ z ≠ 0) :
    Price (-(10000*m)) (z - (a.center ℓ θ).1) :=
  (ha.band_leaf p θ).support _ fun e => h (by
    have q := ha.open_pin p θ (z - (a.center ℓ θ).1)
    rwa [add_sub_cancel, e, smul_zero] at q)

lemma tagged (ha : a.Mild m) (θ) :
    Tagged (10000*m) (fun Z => Z = a.center ℓ θ) (a.pin ℓ θ) := by
  intro z h
  refine ⟨_, rfl, ha.offset p h, fun u _ => ?_⟩
  let d := (a.center ℓ θ).1
  let ζ := (a.center ℓ θ).2
  have g := (((ha.band_leaf p θ).const_smul
    (KC.phase (a.clock ℓ - pairZ ζ d))).hol (u - d)).comp
    (Hol.id (U := disc (10000*m) u) |>.sub (.const d))
    (fun v hv => show High _ (v-d-(u-d)) by simpa using (show High _ (v-u) from hv))
  refine g.congr ?_
  intro v _
  have pin := ha.open_pin p θ (v-d)
  rw [show (a.center ℓ θ).1 + (v-d) = v by exact add_sub_cancel ..] at pin
  dsimp only [ζ]
  rw [pin, smul_smul, ← KC.phase_add, pairZ_sub_right]
  congr 2
  abel

lemma price_pin (ha : a.Mild m) (hp : Price 0 a.tile) (θ) :
    Price (r-10000*m) (a.pin ℓ θ) := by
  have pay : Price (0+0-10000*m) (a.post.blowup ℓ a.hel curtain a.tile) := by
    have better := (ha.shot p).approx price_curtain hp
    simpa using (better.mono (by linarith only [p.toPitch.r_pos])).add
      ((ha.shot p).price_emit price_curtain hp)
  intro v
  obtain ⟨z, rfl⟩ : ∃ z, v = (a.center ℓ θ).1 + z := ⟨_, (add_sub_cancel _ _).symm⟩
  rw [ha.open_pin p, leaf]
  intro i
  simp only [Pi.smul_apply, Pi.single_apply]
  split <;> zprice [pay (phase (-θ) z), p.price]

lemma focus (ha : a.Mild m) (hb : b.Mild m) (α β) :
    Band (10000*m) (focusTwin (a.center ℓ α) (b.center ℓ β)
      (pair (a.pin ℓ α) (b.pin ℓ β))) := by
  have e : focusTwin (a.center ℓ α) (b.center ℓ β) (pair (a.pin ℓ α) (b.pin ℓ β)) =
      fun v => KC.phase (a.clock ℓ + b.clock ℓ) •
        pair (a.leaf ℓ α) (b.leaf ℓ β) v := by
    funext v i j
    simp only [focusTwin, pair, Pi.smul_apply, ha.open_pin p, hb.open_pin p, smul_eq_mul]
    rw [mul_mul_mul_comm, ← mul_assoc, ← KC.phase_add, ← KC.phase_add]
    congr 2
    abel
  rw [e]
  exact (band_pair (ha.band_leaf p α) (hb.band_leaf p β)).const_smul _

lemma center_price (ha : a.Mild m) (θ) : Price (-(r+2*m)) (a.center ℓ θ) := by
  have pos := (WarpTheory.la p.nonneg ha.1).price_center
  have lab : Price (-2*m) (a.head θ).anchor :=
    ⟨(kOrth_phase θ).price_iff.mpr pos.fst, (kOrth_phase θ).price_iff.mpr pos.snd⟩
  rw [center]
  zprice [p.price, lab]

lemma center_low (ha : a.Mild m) (θ) : Low (-r+m/2) (a.center ℓ θ).1 := by
  change Low _ (ℓ⁻¹ • (a.head θ).anchor.1)
  zprice [p.price, (a.head θ).low_pos ha.1.freq.pos ha.1.freq.low]

lemma signal_pos (ha : a.Mild m) {z} (h : a.signal ℓ z ≠ 0) :
    ∃ θ, Price (-(10000*m)) (z - (a.center ℓ θ).1) := by
  rw [← ha.spool p] at h
  by_contra! n
  exact h ((integralZ_congr' (fun θ _ => show a.pin ℓ θ z = 0 from
    Classical.byContradiction fun hz => n θ (ha.offset p hz))).trans (integralZ_zero _))

lemma radBand (ha : a.Mild m) : RadBand (r+10^8*m) (a.signal ℓ) := by
  have le : r+10000*m ≤ r+10^8*m := by linarith only [p.nonneg]
  refine ⟨(ha.band p).mono le le, ha.helic p, fun z h => ?_⟩
  obtain ⟨θ, hθ⟩ := ha.signal_pos p h
  zprice [p.nonneg, p.room, hθ, ha.center_low p θ]

lemma near (ha : a.Mild m) (hb : b.Mild m)
    (same : a.post.L.frm = b.post.L.frm)
    {z w} (hz : a.signal ℓ z ≠ 0) (hw : b.signal ℓ w ≠ 0)
    (le : k ≤ r) (h : Price (k-(r+10000*m)) (z-w)) :
    Near (k-10^8*m) a.post b.post := by
  obtain ⟨α, pos⟩ := ha.signal_pos p hz
  obtain ⟨β, pos'⟩ := hb.signal_pos p hw
  have pay : Price (k-(r+10000*m)) ((a.center ℓ α).1 - (b.center ℓ β).1) := by
    simpa using ((pos.mono (by linarith only [le])).neg.add h).add
      (pos'.mono (by linarith only [le]))
  have f : Price (k-10000*m) ((a.head α).anchor.1 - (b.head β).anchor.1) := by
    change Price _ (ℓ⁻¹ • (a.head α).anchor.1 - ℓ⁻¹ • (b.head β).anchor.1) at pay
    rw [← smul_sub] at pay
    zprice [pay, p.price]
  have g := notes_near (x := a.head α) (y := b.head β)
    ha.1.freq hb.1.freq (listen_sub same f)
  exact g.mono (by linarith only [p.nonneg])

end
end Arrow.Mild

lemma postLaws (p : WarpPitch r m ℓ) : PostLaws r m ℓ where
  band ha := ha.radBand p
  overlap ha hb same _ hz hw := ha.near p hb same hz hw le_rfl (by rw [sub_self]; exact .zero)

/-! ## Localization for the small sector -/

private lemma tilt_near (qs : Price k s) (hs : s ≠ 0) (hk : 0 < k)
    {θ} (h : θ ∈ Set.Icc 0 K.pi) (cut : mixCut θ ≠ 0)
    (ir : iris ((K.sin (θ/2) / K.cos (θ/2)) / s) ≠ 0) (φ) :
    Price k ((kHopf θ φ 0).1 - (1 : KS3).1) := by
  obtain ⟨nn, lo⟩ := cos_half h cut
  have e : 0 < 2 - ((K.sin (θ/2) / K.cos (θ/2)) / s)^2 :=
    lt_of_not_ge fun g => ir (K.smoothTransition.zero_of_nonpos g)
  have si : Price k (K.sin (θ/2)) := by
    zprice +sign [e, lo, qs, hs]
  have co : Price k (K.cos (θ/2) - 1) := by
    have f : (K.cos (θ/2)-1)*(K.cos (θ/2)+1) = -(K.sin (θ/2)^2) := by
      linear_combination K.sin_sq_add_cos_sq (θ/2)
    zprice +sign [nn, si, hk, f]
  apply price_quat
  · rw [free_qa.sub, qa_mix, qa_one, ← KC.ofK_one, ← KC.ofK_sub]
    zprice [co]
  · rw [free_qb.sub, qb_hopf, mixB, qb_one]
    zprice [si]

lemma small_near (p : Cut r m k ℓ s) (L : K) (ha : a.Mild m) (hb : b.Mild m) (hc : c.Mild m)
    (same : b.post.L.frm = c.post.L.frm)
    (ne : small_order L s (a.signal ℓ) (b.signal ℓ) (c.signal ℓ) ≠ 0) :
    Near (k-10^8*m) b.post c.post := by
  obtain ⟨v, hz, diag | ⟨θ, h, cut, ir, φ, g⟩⟩ := small_active ne
  · exact hb.near p.toWarpPitch hc same (pair_ne diag).2 hz p.k_le
      (by rw [sub_self]; exact .zero)
  rw [← tilt_mix] at g
  refine hb.near p.toWarpPitch hc same (pair_ne g).2 hz p.k_le ?_
  have cash := (band_pair (ha.band p.toWarpPitch) (hb.band p.toWarpPitch)).support _ g
  have pay := (tilt_orth _).price_iff.mp cash
  have z := free_tilt.price (tilt_near p.size.price p.spos.ne' p.kpos h cut ir φ) pay
  rw [free_tilt.sub_left, tilt_one] at z
  exact z.snd

/-! ## Expand one angle at a time -/

def lens (s : K) (x y w z : Rad) : KC :=
  view s (pair x y) (pair w z)

structure Unroll (z : KC) (f : K → KC) : Prop where
  lifts : Lifts f
  eqn : z = ∫ᶻ θ, f θ ∂circleZ

namespace Unroll
variable {z : KC} {f : K → KC}

lemma ne (h : Unroll z f) (nz : z ≠ 0) : ∃ θ, f θ ≠ 0 := by
  rw [h.eqn] at nz
  obtain ⟨θ, _, n⟩ := point_of_int nz
  exact ⟨_, n⟩

variable [GenericTheory] [IntegrationTheory]

lemma arc {v : K → KC} {g : K → K → KC}
    (h : ∀ t ∈ delta, Unroll (v t) (g t))
    (a : ∀ θ, Arc (fun t => g t θ)) : Arc v :=
  (arc_integralZ_finite (μ := circleZ) (fun θ _ => a θ)
    (fun t ht => (h t ht).lifts.mono (Set.subset_univ _))).congr
      fun t ht => (h t ht).eqn.symm

lemma price (h : Unroll z f) (hp : ∀ θ, Price r (f θ)) : Price r z := by
  rw [h.eqn]
  simpa using price_integralZ_finite (p := 0) (μ := circleZ) (by rw [circleZ_mass]; exact Price.one)
    (h.lifts.mono (Set.subset_univ _)) (fun θ _ => hp θ)

end Unroll

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  [LinChangeTheory] [KIPTheory] [FourierTheory]
  [KHopfTheory] [KAreaRender] [KAreaSym]

variable {x y w z : Rad}

private lemma unroll_left (hs : 0 < s) {u : K → Twin} {v : Twin}
    (hu : LiftPacket u Set.univ) (hv : SoftZ v) :
    Unroll (view s (avg circleZ u) v) (fun t => view s (u t) v) := by
  refine ⟨?_, view_left hs ?_ hv⟩
  · obtain ⟨_, h⟩ := hv
    exact lift_view hs hu (.constFamily h.lifts) (fun _ _ => h)
  · exact hu.mono (fun _ _ => trivial)

private lemma unroll_right (hs : 0 < s) {u : Twin} {v : K → Twin}
    (hu : SoftZ u) (hv : LiftPacket v Set.univ) {p : ℝ} (bnd : ∀ t, Band p (v t)) :
    Unroll (view s u (avg circleZ v)) (fun t => view s u (v t)) :=
  ⟨lift_view hs (.constFamily hu.lifts) hv (fun t _ => bnd t),
   view_right hs hu (hv.mono (fun _ _ => trivial))⟩

namespace Cut
variable (p : Cut r m k ℓ s)
include p

lemma unrollX (ha : a.Mild m) (hy : SoftZ y) (hw : SoftZ w) (hz : SoftZ z) :
    Unroll (lens s (a.signal ℓ) y w z) (fun t => lens s (a.pin ℓ t) y w z) := by
  rw [lens, ← ha.spool p.toWarpPitch, spool_left]
  exact unroll_left p.spos
    (lifts_pair (ha.lifts_pin p.toWarpPitch _) (.constFamily hy.lifts)) (soft_pair hw hz)

lemma unrollY (hx : SoftZ x) (ha : a.Mild m) (hw : SoftZ w) (hz : SoftZ z) :
    Unroll (lens s x (a.signal ℓ) w z) (fun t => lens s x (a.pin ℓ t) w z) := by
  rw [lens, ← ha.spool p.toWarpPitch, spool_right]
  exact unroll_left p.spos
    (lifts_pair (.constFamily hx.lifts) (ha.lifts_pin p.toWarpPitch _)) (soft_pair hw hz)

lemma unrollW (hx : SoftZ x) (hy : SoftZ y) (ha : a.Mild m) (hz : SoftZ z) :
    Unroll (lens s x y (a.signal ℓ) z) (fun t => lens s x y (a.pin ℓ t) z) := by
  rw [lens, ← ha.spool p.toWarpPitch, spool_left]
  obtain ⟨_, h⟩ := hz
  exact unroll_right p.spos (soft_pair hx hy)
    (lifts_pair (ha.lifts_pin p.toWarpPitch _) (.constFamily h.lifts))
    (fun t => band_pair ((ha.band_pin p.toWarpPitch t).mono
      (le_max_left ..) (le_max_left ..)) (h.mono (le_max_right ..) (le_max_right ..)))

lemma unrollZ (hx : SoftZ x) (hy : SoftZ y) (hw : SoftZ w) (ha : a.Mild m) :
    Unroll (lens s x y w (a.signal ℓ)) (fun t => lens s x y w (a.pin ℓ t)) := by
  rw [lens, ← ha.spool p.toWarpPitch, spool_right]
  obtain ⟨_, h⟩ := hw
  exact unroll_right p.spos (soft_pair hx hy)
    (lifts_pair (.constFamily h.lifts) (ha.lifts_pin p.toWarpPitch _))
    (fun t => band_pair (h.mono (le_max_left ..) (le_max_left ..))
      ((ha.band_pin p.toWarpPitch t).mono (le_max_right ..) (le_max_right ..)))

lemma box (ha : a.Mild m) (hb : b.Mild m) (hw : SoftZ w) (hz : SoftZ z) :
    wide_box s (a.signal ℓ) (b.signal ℓ) w z =
    lens s (a.signal ℓ) (b.signal ℓ) w z :=
  box_view p.spos (ha.band p.toWarpPitch).softZ (hb.band p.toWarpPitch).softZ hw hz
    (ha.helic p.toWarpPitch) (hb.helic p.toWarpPitch)

/-! ## Rays on at most two rulings -/

lemma pin_witness (ha : a.Mild m) (hb : b.Mild m) (hc : c.Mild m)
    (ne : wide_order s (a.signal ℓ) (b.signal ℓ) (c.signal ℓ) ≠ 0) :
    ∃ α β γ w, SoftZ w ∧ Tagged (10000*m) (fun _ => True) w ∧
      lens s (a.pin ℓ α) (b.pin ℓ β) w (c.pin ℓ γ) ≠ 0 := by
  have hx := ha.band p.toWarpPitch
  have hy := hb.band p.toWarpPitch
  have hz := hc.band p.toWarpPitch
  obtain ⟨w, hw, tw, n⟩ := probe (s := 10000*m) (by linarith only [p.nonneg])
    ((laws p.spos).band (by linarith only [p.nonneg, p.room]) hx hy hz).softZ ne
  rw [← wide_box, p.box ha hb hw hz.softZ] at n
  obtain ⟨α, n⟩ := (p.unrollX ha hy.softZ hw hz.softZ).ne n
  have A := (ha.band_pin p.toWarpPitch α).softZ
  obtain ⟨β, n⟩ := (p.unrollY A hb hw hz.softZ).ne n
  obtain ⟨γ, n⟩ := (p.unrollZ A (hb.band_pin p.toWarpPitch β).softZ hw hc).ne n
  exact ⟨_, _, _, _, hw, tw, n⟩

variable {α β γ : K}

lemma pin_align (ha : a.Mild m) (hb : b.Mild m) (hc : c.Mild m)
    {q : KS3} (hw : SoftZ w) {P} (tw : Tagged (10000*m) P w)
    (ne : noteAt q (pair (a.pin ℓ α) (b.pin ℓ β)) (pair w (c.pin ℓ γ)) ≠ 0) :
    ∃ W, P W ∧ Aligned (r-10000*m) (tilt q.1)
      (a.head α).anchor (b.head β).anchor (ℓ • W) (c.head γ).anchor := by
  obtain ⟨_, _, W, _, rfl, rfl, pw, rfl, h⟩ :=
    gate (tilt_orth q) (coat_linear _) lifts_D hol_D
      (band_pair (ha.band_pin p.toWarpPitch α) (hb.band_pin p.toWarpPitch β)).lifts
      (soft_pair hw (hc.band_pin p.toWarpPitch γ).softZ)
      (ha.tagged p.toWarpPitch α) (hb.tagged p.toWarpPitch β)
      tw (hc.tagged p.toWarpPitch γ) ne
  refine ⟨W, pw, ?_⟩
  simpa [sub_eq_add_neg, Arrow.center, smul_smul, p.pos.ne'] using h.scale p.price.price

lemma pin_moment (ha : a.Mild m) (hb : b.Mild m)
    {d : Twin} (ne : view s (pair (a.pin ℓ α) (b.pin ℓ β)) d ≠ 0) :
    Price (r-10002*m) (twX (a.head α).anchor (b.head β).anchor) := by
  have h := Test.bracket (by linarith only [p.nonneg]) (by linarith only [p.room, p.nonneg])
    p.spos p.size.low (ha.center_price p.toWarpPitch α) (hb.center_price p.toWarpPitch β)
    (ha.focus p.toWarpPitch hb α β) (view_ne ne)
  rw [max_eq_right (by linarith only [p.k_le, p.nonneg]), Arrow.center, Arrow.center,
    twX_smul] at h
  zprice [p.price, h]

lemma wide_near (hk : k < r-10^8*m)
    (ha : a.Mild m) (hb : b.Mild m) (hc : c.Mild m)
    (ac : a.post.L.frm = c.post.L.frm) (bc : b.post.L.frm = c.post.L.frm)
    (two : a.post.L = b.post.L ∨ a.post.L = c.post.L ∨ b.post.L = c.post.L)
    (spa : Split m a.post.L c.post.L) (spb : Split m b.post.L c.post.L)
    (ne : wide_order s (a.signal ℓ) (b.signal ℓ) (c.signal ℓ) ≠ 0) :
    a.post.L = c.post.L ∧ b.post.L = c.post.L ∧
    Price (r-10^8*m) (wrapAngle (a.post.α - c.post.α)) ∧
    Price (r-10^8*m) (wrapAngle (b.post.α - c.post.α)) := by
  obtain ⟨α, β, γ, w, hw, tw, n⟩ := p.pin_witness ha hb hc ne
  have moment := p.pin_moment ha hb n
  rw [lens, view_haar p.spos
      (band_pair (ha.band_pin p.toWarpPitch α) (hb.band_pin p.toWarpPitch β)).lifts
      (soft_pair hw (hc.band_pin p.toWarpPitch γ).softZ)] at n
  obtain ⟨q, -, h⟩ := point_of_int n
  obtain ⟨_, -, align⟩ := p.pin_align ha hb hc hw tw (right_ne_zero_of_smul h)
  have mass := left_ne_zero_of_smul h
  have g := align.chord ac bc
  have lz := low_note (x := c.head γ) hc.1.freq.pos hc.1.freq.low false
  have room : m/2+m < r-10000*m := by linarith only [p.room, p.nonneg]
  have ea := g.lines ha.1.valid hc.1.valid two spa
    (low_note ha.1.freq.pos ha.1.freq.low false) lz (low_off p.spos p.size.low q mass).neg
    room (by linarith only [hk, p.nonneg])
  have eb := g.swap.lines hb.1.valid hc.1.valid (.inr (.inr ea)) spb
    (low_note hb.1.freq.pos hb.1.freq.low false) lz (low_diag p.spos q mass)
    room (by simpa using room)
  have h' := note_moment (ea.trans eb.symm) ha.1.valid moment
  obtain ⟨a', b'⟩ := (g.mono (by linarith only [p.nonneg])).headings p.nonneg
    (free_qb.price (qprice q)).neg ha.1.freq hb.1.freq hc.1.freq h'
  have le : r-10^8*m ≤ r-10002*m-2*m := by linarith only [p.nonneg]
  exact ⟨ea, eb, a'.mono le, b'.mono le⟩

end Cut

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt
