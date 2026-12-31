module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff.PosePennon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.CuspUnfold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOptic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APISpin

/-!
# Vertical-sector crossings

Here we apply the simple crossing lemma and compute off-diagonal pairing
entries explicitly, including the sign and precession factors in each
parity. We organize the ket and bra variations as two carriers: the
effective displacements recombine only *after* taking the shadow. For
the non-singular terms (in particular, the smooth symbol), the variation
in a single slot already comes with vertical oddness, so no such precision
is needed.

Likewise we evaluate the torch readout on the motion scaffold: the probe
sees a vertical translation of the optical cusp, yielding a linear
combination of error functions. Finally we use the same formula for the
equator-subtracted potential.

For total columns in vertical parity we can use the exact Ward cancellations.
The remaining potential probes a pushed *angular* density. The equatorial
constant drops out or makes a lower-order contribution. The leading term
thus probes the local optical cusp, pairing its unfolded absolute value
profile with a second derivative of the limiting angular Gaussian.
Together with the off-diagonal calculation this determines the energy,
and controls couplings. Thus we conclude the vertical stability theorem PolarGap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff.Kite

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack Mem WGeo Fan Ward
open scoped ComplexConjugate
open WGeo.Pose (major minor)
open scoped Gen

open scoped ZoomCalc.FPrice

-- Internal; same ambient toolkit throughout.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Book] [Block] [Loom] [Through] [WGeo.Prime] [Rotor]
  [Preset] [UniformPair] [KiteKit]

section
open Puff Deck

variable {i j : Side} {k : K} {d : Gen}
open Mem.Sideband

lemma reflect_kip {u v : Screen} (hu : Band 0 u) (hv : Band 0 v) :
    kip2 (u ∘ yflip) (v ∘ yflip) = kip2 u v := by
  have e : KOrth yflip := by
    intro x y
    simp [yflip, pairZ_pi, Fin.sum_univ_two, pairZ_k]
  exact e.kip2_comp hu.softZ hv.softZ

lemma damp (i) (hd : d.Vertical) :
    Price pitch (kip2 (stock i) (spar i d)) := by
  have a := kip_price (u := stock i ∘ yflip - stock i)
    ((flip_band (stock_band i)).sub (stock_band i))
    (flip_band (spar_band i d)) (stock_even i)
    (show Price 0 (spar i d ∘ yflip) from fun y => (spar_fit i hd).price _)
  have b := kip_price (v := spar i d ∘ yflip + spar i d) (stock_band i)
    ((flip_band (spar_band i d)).add (spar_band i d))
    (stock_price i) (spar_parity i hd)
  rw [kip2_sub_left, reflect_kip (stock_band i) (spar_band i d), add_zero] at a
  rw [kip2_add_right, zero_add] at b
  set x := kip2 (stock i) (spar i d)
  set y := kip2 (stock i) (spar i d ∘ yflip)
  rw [show x = ((x-y)+(y+x))/2 by ring]
  fprice [a, b]

lemma damp_hel (i) (hd : d.Vertical) (r) :
    Price pitch (kip2 (pairHel true (stock i) r) (pairHel false (spar i d) r)) := by
  fin_cases r
  · exact damp i hd
  change Price pitch (kip2 ((1 : K) • (stock i ∘ yflip)) ((-1 : K) • (spar i d ∘ yflip)))
  rw [one_smul, neg_one_smul, kip2_neg_right, reflect_kip (stock_band i) (spar_band i d)]
  exact (damp i hd).neg

lemma delay_price [CLogTheory] (a b : Key) (k : K) :
    Price 0 (Sideband.delay plume k a b) := by
  let m (t : K) := KC.phase (-(k*t))
  have u : Lifts (fun t => (1-K.cos t) • m (0-t)) :=
    ((LiftsOn.const _).sub LiftsOn.id.cos).smul
      (((LiftsOn.const _).mul ((LiftsOn.const _).sub LiftsOn.id)).neg.phase)
  have v : Price 0 (fun t => (1-K.cos t) • m (0-t)) := by
    intro t
    unfold m
    fprice [Price.cos t, Price.phase (-(k*(0-t)))]
  have h : Price 0 (hit m 0) := price_circleZ (u.mono (Set.subset_univ _)) (fun t _ => v t)
  have g (t) : Price 0 (hitLog t m 0) := price_clog u v t
  have p (t : K) : Price 0 (t.log • hit m 0) := by fprice [h, Price.log t]
  unfold Sideband.delay flatDelay
  apply ((g 0).sub h).sub
  split
  · exact p _
  · exact (g _).add (p _)

lemma key_ok (i) (tk : Tiny k) (r) :
    (Pale.key i r).Ok plume (g i k) where
  frm := rfl
  time := (time_shadow i.1).keelBound.up
  radius :=
    ⟨((beta_shadow i).keelUnit (arm_ne i)).1.up, ((beta_shadow i).keelUnit (arm_ne i)).2.up⟩
  pos := key_f i r k ▸ f0_pos i tk.good
  freq := by
    rw [key_f]
    rcases i with ⟨i, _|_⟩
    · exact ⟨(f0_level (major i) tk).1.up, (f0_level (major i) tk).2.up⟩
    · exact f0_level (minor i) tk
  wind := by
    rw [g, plank, mul_div_cancel_left₀ _ (pow_ne_zero _ plume_pos.ne')]
    exact (PoseTheory.omega_int i).add tk.int

lemma space (h : i.1 ≠ j.1) :
    1 ≲ₖ[haze] (Fan.line i).τ - (Fan.line j).τ :=
  (((time_shadow _).sub (time_shadow _)).keelUnit (Flake.gap_ne h)).2.up

lemma stagger (h : i.1 ≠ j.1) :
    (Fan.line i).τ ≠ (Fan.line j).τ :=
  sub_ne_zero.mp (((time_shadow _).sub (time_shadow _)).ne_zero (Flake.gap_ne h))

lemma edge (h : i.1 ≠ j.1) : Fan.line i ≠ Fan.line j :=
  fun e => stagger h (congrArg Line.τ e)

variable [SidebandTheory] [CLogTheory]

lemma law : Sideband.Law pitch plume :=
  SidebandTheory.law (by price []) (by price []) plume_pos plume_price

/-! ## Duets

A duet has two slots, with carrier frequencies separated by `k`. We
consistently write a duet in the order for the ket leg. If the duet
is on the bra leg, the two slots need to be read in reverse order.
-/

structure Duet (i : Side) (k : K) where
  plus : Bool
  u : Screen
  v : Screen

namespace Duet

def step (m : Bool) (k : K) := if m then 0 else -k

variable (p : Duet i k) (q : Duet j k)

def a := step p.plus k
def freq := g i p.a
def X := packet i (p.a+k) (!p.plus) p.u
def Y := packet i p.a p.plus p.v
def upper := pairHel (!p.plus) p.u
def lower := pairHel p.plus p.v
def left (r : Fin 2) : Pair := ⟨Pale.key i r, p.upper r, p.lower r⟩
def right (r : Fin 2) : Pair := ⟨Pale.key i r, p.lower r, p.upper r⟩
def horn (r) := (Pale.key i r).put plume (p.upper r) (g i (p.a+k))
def pipe (r) := (Pale.key i r).put plume (p.lower r) p.freq
def note (r s t z) := afO 0 (p.horn r) (q.pipe s) (p.pipe t) (q.horn z)
/-- Duet pairing, normalized for a finite limit at a simple crossing. -/
def val := plume⁻¹ • afO 0 p.X q.Y p.Y q.X

structure Adept : Prop where
  up : Trim p.u
  low : Trim p.v

/-- Saving price pitch in every matched slot overlap. -/
def Soft := ∀ r, Price pitch (kip2 (p.lower r) (p.upper r))

lemma tiny (tk : Tiny k) : Tiny p.a := by
  unfold a step; split <;> [exact Tiny.zero; exact tk.neg]

lemma tiny' (tk : Tiny k) : Tiny (p.a+k) := (p.tiny tk).add tk

lemma matched (h : i.1 ≠ j.1) (r s) :
    p.note q r s r s = score plume k (p.left r) (q.right s) p.freq q.freq := by
  have g_bump (i a) : g i a + bump plume k = g i (a+k) := by
    rw [add_comm, ← eq_sub_iff_add_eq, g_sub, add_sub_cancel_left]; rfl
  rw [score, booked, freq, freq, g_bump, g_bump, ite_eq_right (fun e => edge h e.1), add_zero]
  rfl

variable {p q}

lemma Adept.good (hp : p.Adept) (hq : q.Adept) (h : i.1 ≠ j.1) (tk : Tiny k) (r s) :
    Sideband.Good plume (p.left r) (q.right s) p.freq q.freq :=
  ⟨key_ok i (p.tiny tk) r, key_ok j (q.tiny tk) s,
    .inr (.inr (space h)), hel_trim hp.up _ r, hel_trim hp.low _ r,
    hel_trim hq.low _ s, hel_trim hq.up _ s⟩

lemma Adept.mismatch (hp : p.Adept) (hq : q.Adept) (h : i.1 ≠ j.1)
    (tk : Tiny k) {r s t z} (e : ¬ (r = t ∧ s = z)) :
    Price (6*pitch) (p.note q r s t z) :=
  law.mismatch (key_ok i (p.tiny' tk) r) (key_ok j (q.tiny tk) s)
    (key_ok i (p.tiny tk) t) (key_ok j (q.tiny' tk) z)
    (.inr (.inr (space h))) ⟨rfl, rfl,
      by_contradiction fun w => e (by
        push Not at w
        exact ⟨congrArg Key.hel w.1, congrArg Key.hel w.2⟩),
      .inl fun u => edge h (congrArg Key.L u)⟩
    (hel_trim hp.up _ r) (hel_trim hq.low _ s) (hel_trim hp.low _ t) (hel_trim hq.up _ z)

lemma Adept.cheap (hp : p.Adept) (hq : q.Adept) (h : i.1 ≠ j.1)
    (tk : Tiny k) (soft : p.Soft) (r s t z) :
    Price pitch (p.note q r s t z) := by
  by_cases e : r = t ∧ s = z
  · obtain ⟨rfl, rfl⟩ := e
    let lc := lead plume k (p.left r) (q.right s) p.freq q.freq
    rw [matched _ _ h, ← sub_add_cancel (score ..) lc]
    have g := hp.good hq h tk r s
    apply Price.add
    · exact law.low g (fun w => (edge h w).elim) tk.int tk.price .front .front
    unfold lc
    rw [lead, ite_eq_right (fun e => stagger h e.1), sub_zero]
    have x : Price pitch (kip2 (p.left r).v (p.left r).u) := soft r
    have y := kip_price g.qv.band g.qu.band g.qv.price g.qu.price
    rw [add_zero] at y
    have u : Price 0 ((p.left r).a.f p.freq) := by
      rw [freq, left, key_f]
      exact (f0_shadow _ (p.tiny tk)).price
    have v : Price 0 ((q.right s).a.f q.freq) := by
      rw [freq, right, key_f]
      exact (f0_shadow _ (q.tiny tk)).price
    fprice [x, y, u, v, delay_price (p.left r).a (q.right s).a k]
  · exact (hp.mismatch hq h tk e).mono (by linarith [pitch_pos])

private lemma oct (x y z : Fin 2 → Rad) (w : Fin 2 → Rad) (l : K) :
    afO 0 (l • ∑ r, x r) (l • ∑ s, y s) (l • ∑ t, z t) (l • ∑ u, w u) =
      ↑(l^4) * ∑ t, ∑ r, ∑ s, ∑ u, afO 0 (x r) (y s) (z t) (w u) := by
  have dist : afOrder 0 (∑ r, x r) (∑ s, y s) (∑ u, w u) =
      ∑ r, ∑ s, ∑ u, afOrder 0 (x r) (y s) (w u) := by
    simp only [Fin.sum_univ_two]
    simp_rw [afOrder_add_fst, afOrder_add_snd, afOrder_add_thd]
  simp only [afO]
  rw [kipK_left, af_sm1, af_sm2, af_sm3, dist, kipK_right, kipK_right, kipK_right,
    kip2_sum_left, KC.ofK_pow]
  simp_rw [kip2_sum_right]
  ring

lemma Adept.split (hp : p.Adept) (hq : q.Adept) (tk : Tiny k) :
    p.val q = ↑(half^4) *
      ∑ t, ∑ r, ∑ s, ∑ z, plume⁻¹ • p.note q r s t z := by
  simp only [← Finset.smul_sum, val, X, Y]
  rw [packet_hel _ (p.tiny' tk).good hp.up.band, packet_hel _ (q.tiny tk).good hq.low.band,
    packet_hel _ (p.tiny tk).good hp.low.band, packet_hel _ (q.tiny' tk).good hq.up.band,
    oct, mul_smul_comm]
  rfl

lemma Adept.price (hp : p.Adept) (hq : q.Adept) (h : i.1 ≠ j.1)
    (tk : Tiny k) (soft : p.Soft) : Price 0 (p.val q) := by
  rw [hp.split hq tk]
  nth_rw 1 [← zero_add (0 : ℝ)]
  apply Price.mul ((half_shadow.pow 4).ofK.price)
  refine .sum fun t _ => .sum fun r _ => .sum fun s _ => .sum fun z _ => ?_
  fprice [plume_cost, hp.cheap hq h tk soft r s t z]

lemma Adept.cusp (hp : p.Adept) (hq : q.Adept) (h : i.1 ≠ j.1)
    (tk : Tiny k) (sp : p.Soft) (sq : q.Soft) (r s) :
    Price (pitch/2) (plume⁻¹ • p.note q r s r s -
      plume⁻¹ • Sideband.cusp plume k (p.left r) (q.right s) p.freq q.freq) := by
  have u : Price pitch (kip2 (q.right s).v (q.right s).u) := by
    rw [← kip2_conj_symm]
    exact (sq s).conj
  have g := law.corner (hp.good hq h tk r s) (space h) tk.int tk.price (sp r) u
  rw [matched _ _ h, ← smul_sub]
  exact (plume_cost.inv.price.smul g).mono (by linarith)

open Flake

variable (p)
/-- Odd limiting vertical density at this crossing, with its complex
coefficient. -/
structure Feather (j : Side) (x : ℂ) : Prop extends p.Adept where
  soft : p.Soft
  crest {θ w} (v : Vista i j θ w) (r : Fin 2) :
    Scarf ((p.left r).dens p.freq θ w) (spread i j) (gust1 (spread i j)) (x * spark i) ∧
    Scarf ((p.right r).dens p.freq θ w) (spread i j) (gust1 (spread i j)) (conj x * spark i)

def landing (i j : Side) (z x y : ℂ) : ℂ :=
  ↑(china i j * weight i * weight j) * (z * x * conj y)

private lemma scarf_flight {f g : Screen} {u v : ℝ} {x y : ℂ}
    (h : Scarf f u (gust1 u) x) (l : Scarf g v (gust1 v) y) :
    Shadows (∫ᶻ a, ∫ᶻ b, |a 1 + b 1| • (f a * g b))
      (y * x * ↑(2 * snow (v + u) 0)) := by
  push_cast
  convert h.pair l using 1
  congr 1
  ext a : 1
  rw [Puff.arc, ← integralZ_mul_const_c]
  congr 1
  ext b : 1
  rw [KC.smul_def, mul_assoc, mul_comm (g b)]

variable {p} {x y z : ℂ}

lemma Feather.fall (hp : p.Feather j x) (hq : q.Feather i y) (h : i.1 ≠ j.1)
    (tk : Tiny k) (hz : Shadows (KC.phase (k * Flake.root i j)) z) (r s) :
    Shadows (plume⁻¹ • p.note q r s r s) (landing i j z x y) := by
  refine Shadows.keelPrice ?_ (hp.toAdept.cusp hq.toAdept h tk hp.soft hq.soft r s)
    (by linarith [pitch_pos])
  have w := vista h
  have g := scarf_flight (hp.crest w r).1 (hq.crest w.swap s).2
  simp only [Sideband.cusp]
  rw [smul_smul, ← mul_assoc, ← mul_assoc, mul_neg, ← mul_div_assoc,
    inv_mul_cancel₀ plume_pos.ne']
  have u : Shadows ((p.left r).a.f p.freq) (rate i) :=
    key_f i r p.a ▸ f0_shadow _ (p.tiny tk)
  have v : Shadows ((q.right s).a.f q.freq) (rate j) :=
    key_f j s q.a ▸ f0_shadow _ (q.tiny tk)
  rw [KC.smul_def]
  convert! (((Shadows.one.div w.span (width_pos h).ne').neg.mul
    (u.mul v)).mul (jump h)).ofK.mul (hz.mul g) using 1
  rw [landing, china, filmDrop, ← spark_rate, ← spark_rate]
  push_cast
  ring

lemma Feather.land (hp : p.Feather j x) (hq : q.Feather i y) (h : i.1 ≠ j.1)
    (tk : Tiny k) (hz : Shadows (KC.phase (k * Flake.root i j)) z) :
    Shadows (p.val q) (landing i j z x y) := by
  set a := landing i j z x y
  let m (t r s w : Fin 2) := if r = t ∧ s = w then a else 0
  have u : Shadows (∑ t, ∑ r, ∑ s, ∑ w, plume⁻¹ • p.note q r s t w)
      (∑ t, ∑ r, ∑ s, ∑ w, m t r s w) := by
    refine .sum fun t _ => .sum fun r _ => .sum fun s _ => .sum fun w _ => ?_
    unfold m
    split
    · rename_i e
      obtain ⟨rfl, rfl⟩ := e
      exact hp.fall hq h tk hz r s
    · rename_i e
      refine Shadows.zero.keelPrice ?_ (show 0 < -pitch + 6*pitch by linarith [pitch_pos])
      rw [sub_zero]
      exact plume_cost.inv.price.smul (hp.toAdept.mismatch hq.toAdept h tk e)
  rw [hp.toAdept.split hq.toAdept tk]
  convert (half_shadow.pow 4).ofK.mul u using 1
  rw [inv_pow, show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt zero_le_two]
  simp [m, Fin.sum_univ_two]
  ring

def plusLeg (i : Side) (k : K) (u : Screen) : Duet i k := ⟨true, u, stock i⟩
def minusLeg (i : Side) (k : K) (u : Screen) : Duet i k := ⟨false, stock i, u⟩

def brush (i j : Side) (d : Gen) :=
  palm (yard i.1) (az i j) (Flake.t i j) (sail d) (yaw i d)

lemma crest_plus (hd : d.Vertical) :
    (plusLeg i k (spar i d)).Feather j (brush i j d) where
  up := spar_fit i hd
  low := stock_fit i
  soft := damp_hel i hd
  crest v r := by
    simp only [Pair.dens, left, right, freq, key_f, env]
    have g := v.focus .zero
    exact ⟨g.gust (sail_shadow d) (yaw_shadow i d) (spar_mist i hd .zero r)
      (stock_mist i .zero r), g.gust_echo (sail_shadow d) (yaw_shadow i d)
      (stock_mist i .zero r) (spar_mist i hd .zero r)⟩

lemma crest_minus (tk : Tiny k) (hd : d.Vertical) :
    (minusLeg i k (spar i d)).Feather j (conj (brush i j d)) where
  up := stock_fit i
  low := spar_fit i hd
  soft r := by
    rw [← kip2_conj_symm]
    exact (damp_hel i hd r).conj
  crest v r := by
    simp only [Pair.dens, left, right, freq, key_f, env, starRingEnd_self_apply]
    have g := v.focus tk.neg
    exact ⟨g.gust_echo (sail_shadow d) (yaw_shadow i d)
      (stock_mist i tk.neg r) (spar_mist i hd tk.neg r),
      g.gust (sail_shadow d) (yaw_shadow i d) (spar_mist i hd tk.neg r)
      (stock_mist i tk.neg r)⟩

lemma brush_pair (i j d) : brush i j d + conj (brush i j d.twin) = gustAt i j d := by
  unfold brush gustAt
  rw [twin_sail, twin_yaw, ← palm_joint (yard_pos _).ne', Complex.conj_ofReal]

lemma plus_X (i k u) :
    (plusLeg i k u).X = packet i k false u := by simp [X, a, step, plusLeg]
lemma plus_Y (i k u) :
    (plusLeg i k u).Y = Fan.X i := stock_packet i
lemma minus_X (i k u) :
    (minusLeg i k u).X = Fan.X i := by simp [X, a, step, minusLeg, stock_packet]
lemma minus_Y (i k u) :
    (minusLeg i k u).Y = packet i (-k) false u := rfl

end Duet

/-! ### Recombination and off-diagonal conclusions -/

open Duet Flake

variable {m : Deck} {v w : pins.V}

/-- Four dyad pairs, already divided by the crossing scale. -/
lemma interact {x y z t : Screen} (h : i ≠ j) (b : m.b = false)
    (hv : m.Cast i v x y) (hw : m.Cast j w z t) :
    plume • chord m w v =
     ((plusLeg i m.k x).val (minusLeg j m.k t) +
      (plusLeg i m.k x).val (plusLeg j m.k z)) +
     ((minusLeg i m.k y).val (minusLeg j m.k t) +
      (minusLeg i m.k y).val (plusLeg j m.k z)) := by
  rw [hw.solo.cross hv.solo h.symm, hv.fore, hv.rear, hw.fore, hw.rear, b, twine]
  simp only [val, ray_eq, plus_X, plus_Y, minus_X, minus_Y, smul_add]
  simp only [afO]
  simp_rw [af_sm1, af_sm2, af_sm3]
  simp only [kipK_left, kipK_right, KC.smul_def]
  have h₁ (u : KC) : ↑plume * (↑(plume⁻¹) * u) = u := by
    rw [← mul_assoc, ← KC.ofK_mul, mul_inv_cancel₀ plume_pos.ne', KC.ofK_one, one_mul]
  simp only [h₁]

lemma rib_tiny (r : Rib m) : Tiny m.k := r.step ▸ Tiny.step _

lemma rib_vert (r : Rib m) (b : m.b = false) : r.gen.Vertical := r.parity.trans b

lemma roll (r : Rib m) (b : m.b = false) (h : i.1 ≠ j.1) :
    Shadows (KC.phase (m.k * Flake.root i j)) (wheel i j r.gen) := by
  cases r <;> try contradiction
  case Tilt =>
    rw [show shear.k = 1 from rfl, one_mul]
    exact leap h
  all_goals
    rw [show list.k = 0 from rfl, zero_mul, KC.phase_zero]
    exact Shadows.one

lemma sidereal (r s : Rib m) (b : m.b = false) (h : i.1 ≠ j.1) :
    Shadows (plume • chord m (s.oar j) (r.oar i)) (thump i j r.gen s.gen) := by
  have tk := rib_tiny r
  have e := roll r b h
  have a := crest_plus (i := i) (j := j) (k := m.k) (rib_vert r b)
  have u := crest_plus (i := j) (j := i) (k := m.k) (rib_vert s b)
  have c := crest_minus (i := i) (j := j) tk (twin_vert (rib_vert r b))
  have v := crest_minus (i := j) (j := i) tk (twin_vert (rib_vert s b))
  rw [interact (fun p => h (congrArg Prod.fst p)) b (r.cast i) (s.cast j)]
  convert ((a.land v h tk e).add (a.land u h tk e)).add
    ((c.land v h tk e).add (c.land u h tk e)) using 1
  rw [thump, ← brush_pair, ← brush_pair, map_add]
  unfold landing
  ring

lemma off_block (r s : Rib m) (b : m.b = false) {u v} (h : u ≠ v) :
    Shadows (plume • chord m (s.mast v) (r.mast u))
      (thump (major u) (major v) r.gen s.gen) := by
  have g (i j : Bool) := sidereal (i := ⟨u, i⟩) (j := ⟨v, j⟩) r s b h
  rw [r.tap_mast_right, s.tap_mast_left, s.tap_mast_left, smul_add, smul_add, smul_add]
  convert! ((g false false).add (g false true)).add
    ((g true false).add (g true true)) using 1
  rw [← show minor u = (u, true) from rfl, ← show minor v = (v, true) from rfl,
    thump_minor_right, thump_minor_left, thump_minor_left, add_zero, add_zero, add_zero]
  rfl

/-- A cheap single-side column. -/
def Fitted (m : Deck) (i : Side) (v : pins.V) :=
  ∃ x y, m.Cast i v x y ∧ Trim x ∧ Trim y

lemma fitted_oar (r : Rib m) (b : m.b = false) (i) :
    Fitted m i (r.oar i) :=
  ⟨_, _, r.cast i, spar_fit i (rib_vert r b), spar_fit i (twin_vert (rib_vert r b))⟩

lemma fitted_float (e : m.Float i v) : Fitted m i v := e.profiles

lemma Fitted.away (hv : Fitted m j v) (r : Rib m) (b : m.b = false) (h : i.1 ≠ j.1) :
    Price 0 (plume • chord m v (r.oar i)) := by
  obtain ⟨x, y, c, u, v⟩ := hv
  have tk := rib_tiny r
  have a := crest_plus (i := i) (j := j) (k := m.k) (rib_vert r b)
  have e := crest_minus (i := i) (j := j) tk (twin_vert (rib_vert r b))
  have f : (plusLeg j m.k x).Adept := ⟨u, stock_fit j⟩
  have g : (minusLeg j m.k y).Adept := ⟨stock_fit j, v⟩
  rw [interact (fun p => h (congrArg Prod.fst p)) b (r.cast i) c]
  exact ((a.toAdept.price g h tk a.soft).add (a.toAdept.price f h tk a.soft)).add
    ((e.toAdept.price g h tk e.soft).add (e.toAdept.price f h tk e.soft))

lemma Fitted.off (hv : Fitted m j v) (r : Rib m) (b : m.b = false)
    {u : Chamber} (h : u ≠ j.1) :
    Price 0 (plume • chord m v (r.mast u)) := by
  rw [r.tap_mast_right, smul_add]
  exact (hv.away r b h).add (hv.away r b h)

end

section

open Puff Deck

/-! ## Torch and ground potential -/

variable [OpticTheory] [UnfoldTheory]

variable {i : Side} {a b : Bool} {L t : K} {u v : Screen}

def basePt (t : K) : Zond := ((2 : K) • momUnit (KS2.longitude 0 (plume*t)), 0)

def glint (L t : K) (x y : Rad) := afOpt L x y (basePt t)

open Pack.PolarTheory in
lemma glint_dark [Pack.PolarTheory] {x y} {p q}
    (hx : Fit p i 0 true x) (hy : Fit q i 0 false y) (L) :
    glint L 0 x y = 0 := by
  let w := lonSp 0 0
  let n := KS2.longitude 0 0
  let Z : Zond := ((2 : K) • w, 0)
  obtain ⟨θ, e⟩ := exists_sp_phase (z := w) (w := momUnit n)
    (by unfold erg w; rw [dot_lonSp, (momUnit_spec _).2])
    ((dir_lonSp ..).trans (momUnit_spec n).1.symm)
  have pt : twPhase θ Z = basePt 0 := by
    simp only [twPhase, Z, basePt, mul_zero]
    rw [(kOrth_phase θ).free.smul, (kOrth_phase θ).free.zero, e]
  have g : twSpin (KS3.az K.pi) (antip Z.1, antip Z.2) = Z := by
    simp only [Z, twSpin, w]
    rw [kOrth_antip.free.smul, kOrth_antip.free.zero, (kOrth_spin _).free.smul,
      (kOrth_spin _).free.zero, antip_lonSp, spin_az_lonSp, sub_add_cancel, neg_zero]
  have u := hx.ess.1
  have v := hy.ess.1
  have h := (afOpt_rspin (rflip_laws.soft u) (rflip_laws.soft v) L (KS3.az K.pi) _).trans
    (afOpt_rflip u v L Z)
  rw [g] at h
  change afOpt L (rf x) (rf y) Z = _ at h
  rw [hx.parity, hy.parity, show shade true = 1 from rfl, one_smul,
    (afOpt_anti u L Z).smulK v, show shade false = -1 from rfl, neg_one_smul] at h
  rw [glint, ← pt, afOpt_twPhase u v]
  linear_combination -h/2

def twinSheet (a : Bool) (u : Screen) (y : Y) : Hel := fun j => half • pairHel a u j y

lemma sheet_band (a) (hu : Trim u) : Band 0 (twinSheet a u) :=
  PhaseBand.pi fun j => (hel_trim hu a j).band.const_smul half

lemma sheet_price (a) (hu : Trim u) : Price 0 (twinSheet a u) := by
  intro y j
  simpa only [zero_add] using! half_cost.price.smul ((hel_trim hu a j).price y)

lemma sheet_wrap (i a) (hu : Trim u) :
    wrap i 0 a u = (Fan.line i).pack plume
      (fun _ => (Fan.line i).β * Pose.f i) (fun _ => twinSheet a u) := by
  rw [wrap_hat i Tiny.zero.good hu.band, hat, Line.render, Fin.sum_univ_two,
    Line.packOne, Line.packOne, ← Line.pack_add, g_zero]
  congr 1
  funext t y j
  fin_cases j <;> simp [page, twinSheet]

def droplet (i : Side) (a b : Bool) (u v : Screen) (r) :=
  qDens (Flue.rA i) (Flue.rB i) (pairHel a u r) (pairHel b v r)

/-- Negative of the leading optical variation (from equator) divided by `plume`,
for a pair of profiles on ruling `i`. -/
def rime (i : Side) (a b : Bool) (u v : Screen) (t : K) :=
  Flue.eta i • (2⁻¹ : K) • ∑ r, bendArc (droplet i a b u v r) t

lemma bend_eq (f : Screen) (t) :
    bendArc f t = ∫ᶻ y : Y, (|t+y 1| - |y 1|) • f y := by
  rw [bendArc, Puff.arc, Puff.arc, ← integralZ_sub]
  simp only [zero_add, KC.smul_def, KC.ofK_sub, sub_mul]

lemma rime_eq (i a b u v t) :
    rime i a b u v t = Flue.eta i • ∑ j, ∫ᶻ y : Y,
      (|t+y 1| - |y 1|) •
        qDens (Flue.rA i) (Flue.rB i) (twinSheet a u · j) (twinSheet b v · j) y := by
  have e (a u j) : (twinSheet a u · j) = half • pairHel a u j := rfl
  simp only [rime, bend_eq, Finset.smul_sum, droplet, e, qDens_smulK_left, qDens_smulK_right,
    smul_smul, ← sq, half_sq, Pi.smul_apply]
  simp only [← integralZ_smul, smul_smul, mul_assoc,
    mul_comm (2⁻¹ : K) (_-_)]

lemma glint_wrap (i a b) (hu : Trim u) (hv : Trim v)
    (hL : Price 0 L) (ht : Price 0 t) :
    Price pitch (plume⁻¹ •
        (glint L t (wrap i 0 a u) (wrap i 0 b v) - glint L 0 (wrap i 0 a u) (wrap i 0 b v)) +
      rime i a b u v t) := by
  rw [sheet_wrap i a hu, sheet_wrap i b hv, rime_eq]
  exact UnfoldTheory.cusp (l := Fan.line i) pitch_pos plume_pos plume_price hL rfl
    ⟨(time_shadow i.1).price, beta_cost i⟩ (f0_zero i ▸ f0_pos i Tiny.zero.good) (f_cost i)
    (g_zero i ▸ (key_ok i Tiny.zero 0).wind)
    (sheet_band a hu) (sheet_price a hu) (sheet_band b hv) (sheet_price b hv) ht

lemma leg_cost (i) : ExactPrice 0 (Flue.rA i, Flue.rB i) := by
  have t : ExactPrice 0 (Flue.time i) :=
    (time_shadow i.1).exactPrice (book_good.T_ne _)
  have n : ExactPrice 0 (Flue.N i) := (Flue.N_shadow i).exactPrice (Flue.D_pos _).ne'
  have y : ExactPrice 0 (Flue.rB i) := by
    unfold Flue.rB
    fprice [t, n, f_cost i]
    exact mul_ne_zero (f_cost i).ne_zero n.ne_zero
  refine ⟨⟨?_, y.price⟩, fun h => y.low h.snd⟩
  unfold Flue.rA
  fprice [t, n, beta_cost i]

lemma droplet_fit (i a b) (hu : Trim u) (hv : Trim v) (r) :
    Trim (droplet i a b u v r) := by
  have x := hel_trim hu a r
  have y := hel_trim hv b r
  refine ⟨?_, ?_⟩
  · simpa only [zero_add] using! QuadTheory.band_qDens x.band y.band le_rfl
      (by simpa only [neg_zero] using (leg_cost i).price) (leg_cost i).low
  · simpa only [zero_add, mul_zero, sub_zero] using! QuadTheory.price_qDens x.band y.band le_rfl
      (leg_cost i).low x.price y.price

lemma pan {f : Screen} {p} (l : Lifts f) (z : ∀ y, ¬ Price 0 y → f y = 0)
    (cheap : ∀ y, Price 0 y → Price p (f y)) : Price p (∫ᶻ y, f y) := by
  have g (y) : Price p (f y) := by
    by_cases h : Price 0 y
    · exact cheap y h
    rw [z y h]
    exact Price.zero
  simpa using IntegrationTheory.price_volumeZ (p := 0) l g
    (fun y h => by_contradiction fun n => h (z y n))

lemma arc_price (hu : Trim u) (ht : Price 0 t) : Price 0 (Puff.arc u t) := by
  refine pan (((LiftsOn.const t).add (LiftsOn.id.apply 1)).abs.ofK.mul hu.band.lifts)
    (fun y n => ?_) (fun y g => ?_)
  · rw [hu.band.eq_zero (by simpa using n), mul_zero]
  · fprice [ht, show Price 0 (y 1) from g 1, hu.price]

lemma rime_price (i a b) (hu : Trim u) (hv : Trim v) (ht : Price 0 t) :
    Price 0 (rime i a b u v t) := by
  unfold rime
  have h : Price 0 (∑ r, bendArc (droplet i a b u v r) t) :=
    .sum fun r _ => (arc_price (droplet_fit i a b hu hv r) ht).sub
      (arc_price (droplet_fit i a b hu hv r) Price.zero)
  have e : Price 0 (Flue.eta i) := (Flue.eta_shadow i).price
  fprice [e, h]

lemma rime_lifts (i a b) (hu : Trim u) (hv : Trim v) :
    Lifts (rime i a b u v) :=
  (LiftsOn.const _).smul ((LiftsOn.const _).smul (.sum fun r _ =>
    (Puff.arc_lifts (droplet_fit i a b hu hv r).band.integrableZ).sub (.const _)))

/-! ### Torch on list columns

Work with the direct reading `gleam`; this incorporates −i J on the input
when used for `torch`. The small column estimates only need `gleam_price`,
except on spin (amplified phase column), for which the leading term
from `rime` is exactly zero in real part.
-/

def gleam (L t : K) : pins.V →ₗ[K] K where
  toFun z := ∑ i, (glint L t (X i) (list.fore z i)).re
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [fore_add, glint]
    rw [(afOpt_anti (Xsoft i) _ _).add
      (list.fore_nice x i).ess.1 (list.fore_nice y i).ess.1, KC.add_re]
  map_smul' a x := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [fore_ksmul, glint, RingHom.id_apply]
    rw [(afOpt_anti (Xsoft i) _ _).smulK (list.fore_nice x i).ess.1]
    simp

lemma gleam_eq (L t z) : gleam L t (-KC.I • J z) = torch L z t := by
  change (∑ i, (glint L t (X i) (list.fore (-KC.I • J z) i)).re) = _
  simp only [fore_smul, fore_J]
  rfl

variable {z : pins.V} [Pack.PolarTheory]
variable (hL : Price 0 L) (ht : Price 0 t)
include hL ht

lemma gleam_tip (h : list.Cast i z u v) (hu : Trim u) :
    Price pitch (gleam L t z +
      (rime i true false (canvas i) (enter i 0 u) t).re) := by
  have e : wrap i 0 false (enter i 0 u) = plume • list.fore z i := by
    rw [h.fore, ray_eq, smul_inv_smul₀ plume_pos.ne', packet_wrap]
    rfl
  have f (s) : glint L s (X i) (plume • list.fore z i) =
      plume • glint L s (X i) (list.fore z i) :=
    (afOpt_anti (Xsoft i) _ _).smulK (list.fore_nice z i).ess.1 _
  have g := glint_wrap i true false (canvas_trim i) (enter_trim i Tiny.zero.good hu) hL ht
  have x : Fit 0 i 0 true (X i) :=
    stock_packet i ▸ packet_fit i Tiny.zero.good (stock_band i) true
  rw [canvas_wrap, e, f, f, glint_dark x (list.fore_fit i h.thin), smul_zero, sub_zero,
    inv_smul_smul₀ plume_pos.ne'] at g
  change Price pitch ((∑ j, (glint L t (X j) (list.fore z j)).re) + _)
  rw [Fintype.sum_eq_single i]
  · simpa only [KC.add_re] using g.re
  · intro j ne
    rw [(h.solo j ne).1, glint, (afOpt_anti (Xsoft j) _ _).zero, KC.zero_re]

lemma gleam_base (h : list.Cast i z u v) (hz : Price 0 z) :
    Price 0 (gleam L t z) := by
  have hu : Trim u := ⟨h.left, (h.budget hz).1⟩
  simpa using ((gleam_tip hL ht h hu).mono pitch_pos.le).sub
    (rime_price i true false (canvas_trim i) (enter_trim i Tiny.zero.good hu) ht).re

lemma gleam_price {p} (h : Thin z) (hz : Price p z) : Price p (gleam L t z) := by
  obtain ⟨W, rfl, w⟩ := list.staves h hz
  rw [map_sum]
  refine .sum fun i _ => ?_
  obtain ⟨u, v, g⟩ := (w i).1.cast (w i).2.1
  have a := ExactPrice.mon p
  have e := gleam_base hL ht (g.ksmul (mon p)⁻¹)
    (by simpa using a.inv.price.smul (w i).2.2)
  rw [map_smul] at e
  simpa only [add_zero, smul_inv_smul₀ a.ne_zero] using a.price.smul e

omit hL ht

lemma dens_real (i) (hu : Trim u) (y) :
    (qDens (Flue.rA i) (Flue.rB i) u u y).im = 0 := by
  have e := congrArg KC.im (QuadTheory.conj_qDens hu.band.softZ hu.band.softZ
    (leg_cost i).ne_zero y)
  rw [KC.conj_im] at e
  linarith

lemma rime_quiet (i t) (hu : Trim u) (c : K) :
    (rime i true false u (KC.I • c • u) t).re = 0 := by
  have g (r) : ∃ d : K, pairHel false (KC.I • c • u) r =
      KC.I • d • pairHel true u r := by
    fin_cases r
    · exact ⟨c, rfl⟩
    · refine ⟨-c, ?_⟩
      funext y
      simp [pairHel, shade]
  have f (r) : (bendArc (droplet i true false u (KC.I • c • u) r) t).re = 0 := by
    obtain ⟨d, e⟩ := g r
    rw [bend_eq, droplet, e, qDens_smul_right, qDens_smulK_right, KC.conj_I, re_integralZ]
    simp [KC.smul_re, dens_real i (hel_trim hu true r)]
  simp [rime, Fin.sum_univ_two, f]

include hL ht in
lemma gleam_dark (i) :
    Price pitch (gleam L t (KC.I • list.P i)) := by
  have h := (list.cast_P i).smul KC.I
  have p : Price 0 (KC.I • list.P i) := by fprice [list.P_cost i]
  have g := gleam_tip hL ht h ⟨h.left, (h.budget p).1⟩
  have e : enter i 0 (KC.I • half • Pale.seed i) = KC.I • (half/gain i) • canvas i := by
    simp only [canvas, stock, enter, qDil_smul, qDil_smulK, smul_smul,
      div_mul_cancel₀ _ (gain_pos i).ne']
  rwa [e, rime_quiet i t (canvas_trim i), add_zero] at g

include hL ht in
lemma gleam_spin (s) : Shadows (gleam L t (Shuttle.spin list s)) 0 := by
  refine Shadows.zero.keelPrice ?_ (show (0 : ℝ) < 0.2 by norm_num)
  rw [sub_zero]
  cases s with
  | inl i =>
    change Price _ (gleam L t (mon _ • list.R i))
    rw [map_smul]
    exact ((ExactPrice.mon _).price.smul
      (gleam_price hL ht (list.R_thin i) (list.R_cost i))).mono (by norm_num)
  | inr i =>
    change Price _ (gleam L t (KC.I • mon _ • list.P i))
    rw [smul_comm, map_smul]
    exact ((ExactPrice.mon _).price.smul (gleam_dark hL ht i)).mono (by price [])

def ping (i : Side) (d : Gen) :=
  -Reverse.cusp book i.1 * weight i * (Flue.probe i d).re

lemma rime_tip {x} (s : Shadows t x) (i) {d : Gen} (hd : d.Vertical) :
    Shadows (-(rime i true false (canvas i) (pennon i d) t).re)
      (ping i d * erf (x / book.width i.1)) := by
  let z := conj (Flue.probe i d) * ↑(spark i)
  let u := erf (x / book.width i.1)
  have h (r) :
      Shadows (bendArc (droplet i true false (canvas i) (pennon i d) r) t)
        (z * u) := by
    have g := (Flue.focus i).gust_echo (sail_shadow d) (yaw_shadow i d)
      (hel_canvas i r) (hel_pennon i hd r)
    simpa [vane, Real.sqrt_sq (book_good.width_pos i.1).le, erf_zero] using!
      (g.vane s).sub (g.vane Shadows.zero)
  have g := (h 0).add (h 1)
  simp only [rime, KC.smul_re, Fin.sum_univ_two]
  convert ((Flue.eta_shadow i).mul
    (((Shadows.ofNat 2).inv (by norm_num)).mul g.re)).neg using 1
  simp [z, u, ping, ← spark_rate]
  ring

include hL in
lemma gleam_oar {x} (s : Shadows t x) (i) (r : Rib list) :
    Shadows (gleam L t (r.oar i)) (ping i r.gen * erf (x / book.width i.1)) := by
  have hd : r.gen.Vertical := r.parity
  refine (rime_tip s i hd).keelPrice ?_ pitch_pos
  rw [sub_neg_eq_add, ← enter_pennon, r.step]
  exact gleam_tip hL s.price (r.cast i) (spar_fit i hd)

include hL in
lemma gleam_mast {x} (s : Shadows t x) (j) (r : Rib list) :
    Shadows (gleam L t (r.mast j)) (ping (major j) r.gen * erf (x / book.width j)) := by
  have e : ping (minor j) r.gen = 0 := by simp [ping, weight, minor]
  rw [Rib.mast, map_add]
  simpa [e] using! (gleam_oar hL s (major j) r).add (gleam_oar hL s (minor j) r)

def pingZ (j) := ping (major j) .z

lemma ping_ne (j) : pingZ j ≠ 0 := by
  rw [pingZ, ping, Flue.probe_z]
  exact mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr (Reverse.cusp_pos book_good _).ne')
      (Dome.mass_pos j).ne')
    (div_ne_zero (neg_ne_zero.mpr (Flue.Y_ne _)) two_ne_zero)

lemma ping_boost (j) : ping (major j) .boost = pingZ j * book.cross j := by
  rw [pingZ, ping, ping, Flue.probe_z, Flue.probe_boost]
  linear_combination
    -Reverse.cusp book (major j).1 * weight (major j) / 2 * Flue.Y_cross j

/-! ## The potential after removing its equatorial constant. -/

def gapFilm (n) := plume⁻¹ • (berth.V 0 n - (sill : KC))

lemma gap_eval (n) : berth.V 0 n = ↑(WGeo.Prime.stem.pot n) := by
  rw [← base]; rfl

open Pack.PolarTheory in
lemma gap_film : Film gapFilm := by
  have ax (φ z) :
      gapFilm (KS2.longitude φ z) = gapFilm (KS2.longitude 0 z) := by
    have ne : lonSp 0 z ≠ 0 := by
      intro h
      simpa [h] using dot_lonSp 0 z
    have g := dir_spin (KS3.az φ) ne
    rw [spin_az_lonSp, zero_add, dir_lonSp, dir_lonSp] at g
    unfold gapFilm
    rw [g, gap_eval, gap_eval, PrimeLaws.axial_pot]
  refine ⟨(RegularZ.const _).smul (smooth.sub (.const _)), ax, fun z => ?_⟩
  rw [← ax (0 + K.pi) (-z), KS2.longitude_neg]
  unfold gapFilm
  rw [gap_eval, gap_eval, PrimeLaws.pot.even]

open WGeo.Prime (stem) in
lemma berth_air (t) : berth.V 0 (KS2.longitude 0 (plume*t)) =
    -∑ i, glint 0 t (X i) (X i) := by
  have e (n) : stem.pot n = -air stem.X n := by
    rw [Bud.pot, Bud.ρ, PrimeLaws.lam, Skiff.posed.field, compensator, Pi.sub_apply]
    ring
  rw [gap_eval, e, air, sparse, KC.ofK_neg, KC.ofK_sum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change ↑(afOpt 0 (X i) (X i) (basePt t)).re = afOpt 0 (X i) (X i) (basePt t)
    have h := congrArg KC.im (afOpt_conj (Xsoft i) (Xsoft i) 0 (basePt t))
    rw [KC.conj_im] at h
    apply KC.ext <;> simp
    linarith
  · intro w hw
    rw [hw, (afOpt_anti (x := 0) .zero _ _).zero, KC.zero_re]

def hail (y : Y) := ∑ i, rime i true true (canvas i) (canvas i) (y 1)

lemma gap_hail {y} (h : Price 0 y) :
    Price pitch (film gapFilm y - hail y) := by
  have u : (sill : KC) = berth.V 0 (KS2.longitude 0 (plume * 0)) := by rw [mul_zero]; rfl
  have g (i) := glint_wrap i true true (canvas_trim i) (canvas_trim i)
    (L := 0) Price.zero (h 1)
  rw [film, gapFilm, zLat, u, berth_air, berth_air, hail, neg_sub_neg, ← Finset.sum_sub_distrib,
    Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine .sum fun i _ => ?_
  have n := (g i).neg
  rwa [canvas_wrap, neg_add, ← smul_neg, neg_sub, ← sub_eq_add_neg] at n

lemma hail_price {y} (h : Price 0 y) : Price 0 (hail y) :=
  .sum fun i _ => rime_price i true true (canvas_trim i) (canvas_trim i) (h 1)

lemma hail_lifts : Lifts hail :=
  .sum fun i _ => (rime_lifts i true true (canvas_trim i) (canvas_trim i)).comp
    (LiftsOn.id.apply 1) fun _ _ => Set.mem_univ _

lemma gap_price {y} (h : Price 0 y) : Price 0 (film gapFilm y) := by
  simpa using ((gap_hail h).mono pitch_pos.le).add (hail_price h)

def dropHeight (j : Chamber) (i : Side) :=
  weight i * Reverse.cusp book i.1 * (2 * snow (book.width i.1 ^ 2 + yard j) 0)

def headroom (j) := ∑ i, dropHeight j i

lemma headroom_eq (j) :
    weight (major j) * headroom j = book.factor^2 * Reverse.rise book j := by
  rw [headroom, ruling_sum, Reverse.rise, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [dropHeight, weight, minor, major, Dome.mass]
  rw [Flue.link]
  ring

lemma hail_shadow {f : Screen} {j} {x}
    (h : Scarf f (yard j) (gust2 (yard j)) x) :
    Shadows (∫ᶻ y, hail y * f y) (x * ↑(headroom j)) := by
  simp only [hail, Finset.sum_mul, integralZ_sum, headroom, Complex.ofReal_sum, Finset.mul_sum]
  refine .sum fun i _ => ?_
  have g (r) := h.pole ((Flue.focus i).snow (hel_canvas i r) (hel_canvas i r))
  simp only [rime, droplet, Fin.sum_univ_two, KC.smul_def, mul_assoc, integralZ_const_mul_c,
    add_mul, integralZ_add]
  convert (Flue.eta_shadow i).ofK.mul
    (((Shadows.ofNat 2).inv (by norm_num)).ofK.mul ((g 0).add (g 1))) using 1
  rw [dropHeight, ← spark_rate]
  push_cast
  ring

end

open Puff Deck

variable [SidebandTheory] [CLogTheory] [OpticTheory] [UnfoldTheory] [Pack.PolarTheory]

/-! ## Column sums -/

variable {m : Deck} {i : Side} {x : pins.V}

def scrape (r : Rib m) (f : KS2 → KC) (i : Side) (x : pins.V) :=
  vary (push (Gen.go 0 r.gen.twin) (Gen.go 0 r.gen)
    (field f)) (X i) (m.fore x i) (m.rear x i)

lemma downwind (r : Rib m) (b : m.b = false) (h : m.Solo x i) :
    chord m r.yard x = scrape r (berth.V 0) i x := by
  have v := rib_vert r b
  have law {d : Gen} (hd : d.Vertical) : Law (Gen.go 0 d) (Gen.go 0 d.twin) :=
    d.law (by rintro rfl; contradiction) _
  have e {d : Gen} (hd : d.Vertical) (j) : motion j d = Gen.go 0 d (X j) := by
    rcases vertical_cases hd with rfl | rfl | ⟨_, rfl⟩ <;> rfl
  exact h.speak _ (law v) (by simpa only [Gen.twin_twin] using law (twin_vert v))
    (funext fun j => (r.fore_yard j).trans (e v j))
    (funext fun j => (r.rear_yard j).trans (e (twin_vert v) j))

lemma deice (r : Rib m) (i x) :
    scrape r (berth.V 0) i x =
      ↑sill * scrape r 1 i x + ↑plume * scrape r gapFilm i x := by
  have e : berth.V 0 = (sill : KC) • 1 + (plume : KC) • gapFilm := by
    funext n
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      gapFilm]
    rw [← KC.smul_def plume, smul_inv_smul₀ plume_pos.ne', add_sub_cancel]
  simp [e, scrape, vary, push, field_add, field_smul]
  ring

private lemma soft_erg {u : Rad} (h : SoftZ u) : SoftZ (mADens 1 u) := by
  obtain ⟨p, b⟩ := h.bands.exists
  unfold mADens
  simp only [Pi.one_apply, one_smul]
  exact (b.smul_of_right lifts_erg (fun _ => hol_erg.mono (Set.subset_univ _))).softZ

lemma calm (r : Rib m) (b : m.b = false) (i)
    (h : Price pitch x) : Price pitch (scrape r 1 i x) := by
  have u := Xsoft i
  have v := (m.fore_nice x i).ess.1
  have w := (m.rear_nice x i).ess.1
  cases r <;> try contradiction
  case Z =>
    have e := push_zed 1 liftZ
    rw [star_liftZ] at e
    simp only [scrape, Rib.gen, Gen.twin, Gen.go, vary, e, add_zero]
    exact Price.zero
  case B =>
    have p := push_roc liftZ u v (soft_erg v)
    have q := push_roc liftZ w u (soft_erg u)
    rw [star_liftZ] at p q
    have e : scrape Rib.B 1 i x = -KC.I * bell (Rib.Z.oar i) x := by
      rw [Rib.z_row, ← mul_assoc, neg_mul, KC.I_mul_I, neg_neg, one_mul]
      simp only [scrape, Rib.gen, Gen.twin, Gen.go, vary, p, q]
    rw [e]
    fprice [bell_cost (Rib.Z.oar_vertical rfl i) h]
  case Tilt =>
    have p := push_rot (circ false) u v (soft_erg v)
    have q := push_rot (circ false) w u (soft_erg u)
    simp only [star_circ, Bool.not_false] at p q
    simp only [scrape, Rib.gen, Gen.twin, Bool.not_true, Gen.go, vary, p, q, add_zero]
    exact Price.zero

variable {k l : K} {u v : Screen}

def envelope (u v : Screen) : Screen := fun y => conj (u y) * v y

lemma envelope_trim (hu : Trim u) (hv : Trim v) : Trim (envelope u v) where
  band := hu.band.conj.mul hv.band
  price y := by simpa only [add_zero] using! (hu.price y).conj.mul (hv.price y)

def snowload (i : Side) (f : Screen) := ↑(Pose.f i) * ∫ᶻ y, hail y * f y

lemma snowload_add (i u v) : snowload i (u+v) = snowload i u + snowload i v := by
  simp only [snowload, Pi.add_apply, mul_add, integralZ_add]

lemma snowload_price (i) (hu : Trim u) : Price 0 (snowload i u) := by
  have z : Price 0 (∫ᶻ y, hail y * u y) := by
    refine pan (hail_lifts.mul hu.band.lifts) (fun y n => ?_) (fun y h => ?_)
    · rw [hu.band.eq_zero (by simpa using n), mul_zero]
    · fprice [hail_price h, hu.price]
  unfold snowload
  fprice [f_cost i, z]

lemma fare_err (i) (tk : Tiny k) (hv : Trim v) :
    Price pitch (plank • fare i k v - Pose.f i • v) := by
  rw [← sub_add_sub_cancel _ (f0 i k • v), ← sub_smul, ← f0_zero]
  apply Price.add (by simpa using fare_price i tk.good hv.band hv.price)
  exact ((f0_diff i (tk.price.sub Price.zero)).smul hv.price).mono (by linarith [pitch_pos])

lemma laden (i a) (tk : Tiny k) (hu : Trim u) (hv : Trim v) :
    Price pitch (field gapFilm (wrap i k a u) (wrap i k a v) -
      snowload i (envelope u v)) := by
  obtain ⟨w, e⟩ := gap_film.dens i tk.good hv.band a
  rw [field, e, FanTheory.kip2_wrap _ tk.good _ hu.band w,
    kip2_kc, ← integralZ_smul, snowload, ← integralZ_const_mul_c, ← integralZ_sub]
  refine pan ?_ (fun y n => ?_) (fun y h => ?_)
  · exact ((LiftsOn.const _).smul (hu.band.lifts.conj.mul w.lifts)).sub
      ((LiftsOn.const _).mul (hail_lifts.mul (envelope_trim hu hv).band.lifts))
  · simp [envelope, hu.band.eq_zero (x := y) (by simpa using n)]
  · have g := fare_err i tk hv y
    simp only [Pi.sub_apply, Pi.smul_apply] at g
    have e : Price pitch (conj (u y) *
        (film gapFilm y * (plank • fare i k v y - Pose.f i • v y) +
          (film gapFilm y - hail y) * (Pose.f i • v y))) := by
      fprice [hu.price, hv.price, g, f_cost i, gap_price h, gap_hail h]
    convert e using 1
    simp only [KC.smul_def, envelope, Pi.mul_apply]
    ring

lemma heave_wrap (i a) {d : Gen} (v : d.Vertical) (tk : Tiny k) (hu : Trim u) :
    plume • Gen.go 0 d (wrap i k a u) = wrap i (k+d.step) (!a) (heave i k d u) := by
  have w : Gen.go 0 d = Gen.go (Fan.line i).τ d := by
    rcases vertical_cases v with rfl|rfl|⟨_, rfl⟩ <;> rfl
  have e : d.change a = !a := by
    rcases vertical_cases v with rfl|rfl|⟨_, rfl⟩ <;> rfl
  rw [w, (go_wrap i d tk.good (tk.add (.step d)).good hu.band a).2, e,
    heave, wrap_ksmul]

lemma load_left (x y : Rad) :
    ↑plume * field gapFilm x y = field gapFilm (plume • x) y := by
  rw [field, field, kipK_left]

lemma load_right (x y : Rad) :
    ↑plume * field gapFilm x y = field gapFilm x (plume • y) := by
  have e : mADens gapFilm (plume • y) = plume • mADens gapFilm y := by
    funext z
    simp only [mADens_at, Pi.smul_apply]
    rw [smul_comm]
  rw [field, field, e, kipK_right]

def strain (i : Side) (k l : K) (d : Gen) (u v : Screen) :=
  envelope u (heave i l d.twin v) + envelope (heave i k d u) v

lemma trim_add (hu : Trim u) (hv : Trim v) : Trim (u+v) :=
  ⟨hu.band.add hv.band, hu.price.add hv.price⟩

lemma strain_trim (i) {d : Gen} (vd : d.Vertical) (tk : Tiny k) (tl : Tiny l)
    (hu : Trim u) (hv : Trim v) : Trim (strain i k l d u v) :=
  trim_add (envelope_trim hu (heave_trim i (twin_vert vd) tl hv))
    (envelope_trim (heave_trim i vd tk hu) hv)

lemma strain_err (i a) {d : Gen} (vd : d.Vertical) (tk : Tiny k) (tl : Tiny l)
    (hu : Trim u) (hv : Trim v) (e : k + d.step = l) :
    Price pitch
      (↑plume * push (Gen.go 0 d.twin) (Gen.go 0 d) (field gapFilm)
        (wrap i k a u) (wrap i l (!a) v) - snowload i (strain i k l d u v)) := by
  have e' : l + d.twin.step = k := by rw [← e, Gen.twin_step, add_neg_cancel_right]
  rw [strain, snowload_add, push, mul_add, load_right, load_left,
    heave_wrap i _ (twin_vert vd) tl hv, heave_wrap i _ vd tk hu, e, e', Bool.not_not,
    add_sub_add_comm]
  exact (laden i a tk hu (heave_trim i (twin_vert vd) tl hv)).add
    (laden i _ tl (heave_trim i vd tk hu) hv)

structure Livery (m : Deck) (i : Side) (x : pins.V) (u v : Screen) : Prop where
  solo : m.Solo x i
  price : Price 0 x
  first : Trim u
  second : Trim v
  upper : m.fore (plume • x) i = wrap i m.k false u
  lower : m.rear (plume • x) i = wrap i (-m.k) false v

lemma Fitted.livery (h : Fitted m i x) (b : m.b = false) (tk : Tiny m.k) :
    ∃ u v, Livery m i x u v := by
  obtain ⟨u, v, c, tu, tv⟩ := h
  refine ⟨_, _, c.solo, c.cost tu.price tv.price,
    enter_trim i tk.good tu, enter_trim i tk.neg.good tv, ?_, ?_⟩
  · rw [fore_ksmul, c.fore, b, ray_eq, smul_inv_smul₀ plume_pos.ne', packet_wrap]
  · rw [rear_ksmul, c.rear, b, ray_eq, smul_inv_smul₀ plume_pos.ne', packet_wrap]

lemma oar_livery (i) (s : Rib m) (b : m.b = false) :
    Livery m i (s.oar i) (pennon i s.gen) (pennon i s.gen.twin) where
  solo := s.solo i
  price := s.oar_vertical b i
  first := pennon_trim i (rib_vert s b)
  second := pennon_trim i (twin_vert (rib_vert s b))
  upper := by rw [fore_ksmul, s.fore, ← pennon_wrap i (rib_vert s b), s.step]
  lower := by rw [rear_ksmul, s.rear, ← pennon_wrap i (twin_vert (rib_vert s b)),
    Gen.twin_step, s.step]

/-- Pushed angular density for the test `(u,v)`. On a motion test,
limits to a second derivative of the Gaussian, times the two
position displacements. -/
def stress (r : Rib m) (i : Side) (u v : Screen) :=
  strain i 0 m.k r.gen (canvas i) u + strain i (-m.k) 0 r.gen v (canvas i)

lemma Livery.press (h : Livery m i x u v) (r : Rib m) (b : m.b = false) :
    Price pitch (plume • chord m r.yard x - snowload i (stress r i u v)) := by
  rw [KC.smul_def, ← Tap.kR, downwind r b (h.solo.ksmul plume), deice, add_sub_assoc]
  have tk := rib_tiny r
  have vr := rib_vert r b
  apply Price.add
  · have cheap : Price pitch (plume • x) := by fprice [h.price, plume_cost]
    fprice [calm r b i cheap]
  rw [scrape, h.upper, h.lower, ← canvas_wrap, vary, mul_add, stress, snowload_add,
    add_sub_add_comm]
  exact (strain_err i true vr .zero tk (canvas_trim i) h.first
      (by rw [r.step, zero_add])).add
    (strain_err i false vr tk.neg .zero h.second (canvas_trim i) (by rw [r.step, neg_add_cancel]))

lemma Fitted.yard (h : Fitted m i x) (r : Rib m) (b : m.b = false) :
    Price 0 (plume • chord m r.yard x) := by
  have tk := rib_tiny r
  have vr := rib_vert r b
  obtain ⟨u, v, g⟩ := h.livery b tk
  have t : Trim (stress r i u v) :=
    trim_add (strain_trim i vr .zero tk (canvas_trim i) g.first)
      (strain_trim i vr tk.neg .zero g.second (canvas_trim i))
  simpa using ((g.press r b).mono pitch_pos.le).add (snowload_price i t)

lemma Fitted.mast (h : Fitted m i x) (r : Rib m) (b : m.b = false) (j) :
    Price 0 (plume • chord m (r.mast j) x) := by
  have e (j) (n : j ≠ i.1) : Price 0 (plume • chord m (r.mast j) x) := by
    have g := (h.off r b n).conj
    rw [KC.smul_def, map_mul, KC.conj_ofK, Tap.flip] at g
    rw [KC.smul_def]; exact g
  by_cases n : j = i.1
  · subst j
    rw [r.backhaul, smul_sub, Finset.smul_sum]
    exact (h.yard r b).sub (.sum fun _ g => e _ (Finset.mem_erase.mp g).1)
  exact e j n

/-- H energy motion against the free excitation. -/
lemma free_mast (r : Rib m) (b : m.b = false)
    (f : m.Free x) (h : Thin x) (p : Price 0 x) (j) :
    Price pitch ((r.mast j).ip (m.play x)) := by
  obtain ⟨W, e, w⟩ := floating f h p
  have a : Price 0 (plume • chord m (r.mast j) x) := by
    rw [e, Tap.sumR, Finset.smul_sum]
    exact .sum fun i _ => (fitted_float (w i)).mast r b j
  have g := plume_cost.price.smul a
  rw [add_zero, smul_smul, ← sq, chord_def, KC.smul_def,
    show plume^2 = plank from rfl, mul_inv_cancel_left₀ (by
      simpa using plank_cost.ne_zero : (plank : KC) ≠ 0)] at g
  exact g

lemma stress_test (r s : Rib m) (b : m.b = false) (i) :
    Scarf (stress r i (pennon i s.gen) (pennon i s.gen.twin))
      (yard i.1) (gust2 (yard i.1))
      (conj (sail r.gen) * sail s.gen * spark i) := by
  let a := r.gen.twin.move * s.gen.move * ↑(bright i ^ 2)
  have g := canvas_mist i
  have tk := rib_tiny r
  have w := rib_vert r b
  have v := rib_vert s b
  have h := pennon_mist i v
  have k := pennon_mist i (twin_vert v)
  have e := heave_mist (twin_vert w) tk (pennon_trim i v) h
  have l := heave_mist w tk.neg (pennon_trim i (twin_vert v)) k
  refine Mist.push (b := veil i) (s := span i.1) (c := a) ?_ (yard_pos _) (.inr ⟨?_, span_shadow _⟩)
  · convert! ((g.star.mul e).add ((pennon_mist i w).star.mul h)).add
      ((k.star.mul (pennon_mist i (twin_vert w))).add (l.star.mul g)) using 1
    funext y
    have t := pad_push (bright i) (span_ne i.1) r.gen.twin.move (surge i r.gen.twin)
      s.gen.move (surge i s.gen) y
    dsimp only at t
    rw [← twin_move, ← twin_surge, Gen.twin_twin, ← twin_move, ← twin_surge] at t
    dsimp only [a]
    rw [mul_assoc, ← KC.ofK_mul, ← t, add_assoc]
    rfl
  · rw [← twin_sail]
    exact ((sail_shadow _).mul (sail_shadow _)).mul (spark_shadow i).ofK

lemma total_side (r s : Rib m) (b : m.b = false) (i) :
    Shadows (plume • chord m r.yard (s.oar i))
      (conj (sail r.gen) * sail s.gen * ↑(weight i * headroom i.1)) := by
  refine Shadows.keelPrice ?_ ((oar_livery i s b).press r b) pitch_pos
  rw [snowload, ← spark_rate]
  convert (f_shadow i).ofK.mul (hail_shadow (stress_test r s b i)) using 1
  push_cast
  ring

lemma total_mast (r s : Rib m) (b : m.b = false) (j) :
    Shadows (plume • chord m r.yard (s.mast j))
      (conj (sail r.gen) * sail s.gen * ↑(book.factor^2 * Reverse.rise book j)) := by
  rw [s.tap_mast_right, smul_add, ← headroom_eq]
  have g := (total_side r s b (major j)).add (total_side r s b (minor j))
  rw [show weight (minor j) = 0 from rfl, zero_mul, Complex.ofReal_zero, mul_zero, add_zero] at g
  exact g

/-! ## Identifying the finite forms -/

def swellHit (m : Deck) (x y : pins.V) := ↑Dome.swell * x.ip (m.play y)

private lemma swell_up {x y : pins.V} {z : ℂ}
    (h : Shadows (plume • chord m y x) (conj (↑(book.factor^2) * z))) :
    Shadows (swellHit m x y) z := by
  have g := h.conj
  rw [KC.smul_def, map_mul, KC.conj_ofK, Tap.flip, starRingEnd_self_apply] at g
  have n : (↑(book.factor^2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ Dome.factor_pos.ne')
  have e := g.div (((Shadows.real book.factor).pow 2).ofK) n
  rw [mul_div_cancel_left₀ _ n] at e
  convert e using 1
  rw [swellHit, chord_def, Dome.swell, KC.ofK_inv, KC.ofK_mul, plank, KC.ofK_pow, KC.ofK_pow]
  have p := plume_cost.ofK.ne_zero
  field_simp

private lemma spring (r s : Rib m) (b : m.b = false)
    (a : Chamber → Chamber → ℂ) (c : Chamber → ℂ) (i j)
    (off : ∀ k, i ≠ k → Flake.thump (major i) (major k) r.gen s.gen =
      conj (↑(book.factor^2) * a i k))
    (sum : conj (sail s.gen) * sail r.gen * ↑(book.factor^2 * Reverse.rise book i) =
      conj (↑(book.factor^2) * c i)) :
    Shadows (swellHit m (r.mast i) (s.mast j)) (Dome.spring a c i j) := by
  refine Dome.spring_shadow a c i (fun k => swellHit m (r.mast i) (s.mast k))
    (fun k n => swell_up (off k n ▸ off_block r s b n)) ?_ j
  simp only [swellHit, ← Finset.mul_sum]
  rw [← Pins.V.ip_sum, ← m.herm.map_sum]
  exact swell_up (sum ▸ total_mast s r b i)

structure Rig (m : Deck) (M : Type) where
  r : M → Rib m
  j : M → Chamber

open Sum (inl inr)
open Shuttle (Zip)

namespace Rig
variable {M : Type} (g : Rig m M)

def col (i) := (g.r i).mast (g.j i)

def grid := Sum.elim g.col (Shuttle.spin m)

def axis : Rig list Dome.Strut :=
  ⟨Sum.elim (fun _ => .Z) (fun _ => .B), Sum.elim id id⟩

def tilt : Rig shear Chamber := ⟨fun _ => .Tilt, id⟩

lemma tilt_hit (i j) :
    Shadows (swellHit shear (tilt.col i) (tilt.col j))
      ((Dome.tilt Shuttle.snap).energy i j) := by
  unfold Dome.tilt
  apply spring Rib.Tilt Rib.Tilt rfl
  · intro k e
    rw [Rib.gen, Flake.Pairing.thump_tilt e, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, ← Complex.ofReal_mul]
  · have e : conj (sail Rib.Tilt.gen) * sail Rib.Tilt.gen = ↑(2⁻¹ : ℝ) := by
      apply Complex.ext
      · simp [Rib.gen, sail]
        linear_combination Real.sq_sqrt zero_le_two / 4
      · simp [Rib.gen, sail]
    rw [e, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.conj_ofReal]
    congr 1
    ring

lemma tilt_bell (i j) :
    Shadows (bell (tilt.col i) (tilt.col j)) ((Dome.tilt Shuttle.snap).motion i j) := by
  simp only [Dome.tilt, Matrix.diagonal_apply]
  simpa only [Rib.gen, snap_tilt] using! snap_mast Rib.Tilt Rib.Tilt rfl i j

lemma axis_hit (i j) :
    Shadows (swellHit list (axis.col i) (axis.col j))
      ((Dome.axial Shuttle.snap).energy i j) := by
  rcases i with i|i <;> rcases j with j|j
  all_goals
    simp only [Dome.axial, Dome.ridge, col, axis, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, id_eq]
    apply spring _ _ rfl
    · intro k e
      rw [Flake.Pairing.thump_list e]
      simp only [Flake.Pairing.jack, map_mul, Complex.conj_ofReal, Complex.ofReal_mul,
        mul_one, mul_assoc]
    · simp only [Rib.gen, sail, map_mul, map_one, map_zero, mul_zero, zero_mul, one_mul,
        Pi.zero_apply, Complex.conj_ofReal, Complex.ofReal_mul]

lemma axis_bell (i j) :
    Shadows (bell (axis.col i) (axis.col j)) ((Dome.axial Shuttle.snap).motion i j) := by
  rcases i with i|i <;> rcases j with j|j
  · change Shadows _ 0
    simpa only [snap_zero, ite_self] using! snap_mast Rib.Z Rib.Z rfl i j
  · simp only [Dome.axial, Dome.deck, Matrix.fromBlocks_apply₁₂, Matrix.diagonal_apply]
    simpa only [Rib.gen, (snap_link i).1] using! snap_mast Rib.Z Rib.B rfl i j
  · simp only [Dome.axial, Dome.deck, Matrix.fromBlocks_apply₂₁, Matrix.diagonal_apply]
    simpa only [Rib.gen, (snap_link i).2] using! snap_mast Rib.B Rib.Z rfl i j
  · change Shadows _ 0
    simpa only [snap_zero, ite_self] using! snap_mast Rib.B Rib.B rfl i j

variable [Fintype M]

def hoist (t : M → KC) := pins.frame g.grid (Sum.elim t 0)

lemma hoist_eq (t) : g.hoist t = ∑ i, t i • g.col i := by
  simp [hoist, Pins.frame_def, Fintype.sum_sum_type, grid]

lemma chime (b : m.b = false) (t : M → KC) (p : ∀ i, Price 0 (t i)) (j) :
    High (pitch / 2) (bell (g.grid (inr j)) (g.hoist t)) := by
  rw [hoist_eq, Tap.sumR]
  refine (Price.sum (p := 0.62) fun i _ => ?_).high (by price [])
  rw [Tap.sR]
  simpa only [zero_add] using! (p i).mul (Shuttle.spin_mast b (g.r i) j (g.j i))

lemma tests [DecidableEq M] {L} {U : M ⊕ Zip → pins.V}
    (b : m.b = false) (hL : Price 0 L) (gate : m.Gate U)
    {f : Dome.Forms M Zip} (spin_eq : f.spin = Shuttle.snap)
    (hit : ∀ i j, Shadows (swellHit m (g.col i) (g.col j)) (f.energy i j))
    (sig : ∀ i j, Shadows (bell (g.col i) (g.col j)) (f.motion i j))
    {t} (st : Shadows t f.t) (cue : m.Cue (g.hoist t)) :
    f.Tests L m.k g.grid U := by
  have bandEq : Dome.Forms.B L m.k = band L cursor m.k m.b := by rw [b]
  have playEq : Dome.Forms.h m.k = m.play := by unfold play; rw [b]
  have p (i) := (st.apply i).price
  refine
    { good := bandEq ▸ m.good hL
      herm := playEq ▸ m.herm
      ballast := ?_
      narrow := ?_
      scale := ?_
      gate := gate.thin
      motion := fun i j => by rw [playEq]; exact hit i j
      spin := fun i => by simp only [playEq, ← bell_def]; exact Shuttle.spin_speed b i
      gMotion := fun i j => by rw [← bell_def]; exact sig i j
      gSpin := fun i j => by rw [← bell_def]; exact spin_eq ▸ Shuttle.sig_shadow m 0.62 i j
      cross := ?_
      test := ?_
      cycle := ⟨t, st, ?_⟩ }
  · rw [bandEq, playEq]
    exact m.ballast hL (u := Sum.elim t 0) (by
      rintro (i|i)
      · exact p i
      · exact Price.zero) cue
  · rintro (i|i)
    · exact (g.r i).mast_thin (g.j i)
    · exact Shuttle.thin m _ _
  · rintro (i|i)
    · exact ((g.r i).mast_cost (g.j i)).mono (by price [])
    · exact Shuttle.spin_cost m _
  · intro i j
    rw [playEq, ← bell_def]
    refine ⟨Shuttle.dipole_spin b (g.r i) (g.j i) j, ?_⟩
    change High 0 (bell (g.col i) (Shuttle.spin m j))
    rw [← Tap.flip]
    exact ((Shuttle.spin_mast b (g.r i) j (g.j i)).high (by norm_num)).conj
  · intro v ker thin cheap
    rw [playEq]
    have e := gate.free v ker
    refine ⟨gate.negative v ker thin, ?_, fun i =>
      (free_mast (g.r i) b e thin cheap (g.j i)).mono (by price []),
      Shuttle.spin_mixed b e thin cheap⟩
    simp only [← bell_def]
    rintro (i|i)
    · exact (g.r i).mast_bell_cost e cheap (g.j i)
    · change Price 0 (bell (Shuttle.spin m i) v)
      rw [Shuttle.spin, Shuttle.off _ _ e]
      exact Price.zero
  · rw [bandEq, playEq]
    simp only [← bell_def]
    exact ⟨cue.cycle L, cue.cycle 0, cue.isotropic, g.chime b t p⟩

lemma lit {L} {U : Dome.Strut ⊕ Zip → pins.V}
    (hL : Price 0 L) (gate : list.Gate U) :
    Dome.Forms.Lit L axis.grid U (Dome.radial pingZ) where
  real := by
    rintro (i|i)
    · exact (axis.r i).sharp_mast rfl (axis.j i)
    · exact Shuttle.sharp_amp list _ rfl i
  exc := gate.sharp rfl
  view y _ s := by
    refine ⟨gleam L y, gleam_eq L y, fun v h p => ?_, ?_⟩
    · exact ((gleam_price hL s.price h p).high (show (0 : ℝ) < 0.89 by norm_num)).shadows
    rw [Dome.radial_transpose]
    rintro ((i|i)|i)
    · exact gleam_mast hL s i Rib.Z
    · have g := gleam_mast hL s i Rib.B
      rw [Rib.gen, ping_boost] at g
      exact g
    · exact gleam_spin hL s.price i

lemma counted_tilt : Fintype.card (Chamber ⊕ Zip) = shear.count := by
  rw [Fintype.card_sum, Fintype.card_fin, Shuttle.card, count,
    ite_eq_right (show shear.k ≠ 0 from one_ne_zero)]
  omega

lemma counted_axis : Fintype.card (Dome.Strut ⊕ Zip) = list.count := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Shuttle.card, count,
    ite_eq_left (show list.k = 0 from rfl)]
  omega

def rudder : Dome.Strut → KC := Sum.elim (fun _ => 1) 0

lemma rudder_shadow : Shadows rudder (Dome.axial Shuttle.snap).t :=
  .pi (by rintro (i|i); exact Shadows.one; exact Shadows.zero)

lemma cue : list.Cue (axis.hoist rudder) := by
  simp [hoist_eq, rudder, Fintype.sum_sum_type, col, axis]
  exact Rib.cueZ

end Rig

open Rig in
theorem polar
    [TrackTheory] [AlgebraBase] [Reverse.FlipTheory] [BookWidths] : PolarGap := by
  refine Dome.polarGap (S := Zip) (by rw [Shuttle.card]; omega) ?_ ?_
  · intro L hL
    obtain ⟨U, e⟩ := shear.gates counted_tilt
    have cue : shear.Cue (Rig.tilt.hoist 0) := by
      simp [hoist_eq]
      rfl
    exact ⟨_, _, U, Shuttle.snap_det,
      Rig.tilt.tests rfl hL e (f := Dome.tilt Shuttle.snap) rfl tilt_hit tilt_bell
      (.pi fun _ => Shadows.zero) cue⟩
  · intro L hL
    obtain ⟨U, e⟩ := list.gates counted_axis
    exact ⟨_, _, U, pingZ, Shuttle.snap_det,
      axis.tests rfl hL e (f := Dome.axial Shuttle.snap) rfl axis_hit axis_bell rudder_shadow cue,
      ping_ne, lit hL e⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Skiff.Kite.polar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff.Kite
