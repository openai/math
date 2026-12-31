module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static.Rotate

/-!
# Odd response and its secant

Reflecting proof (ADS hmem). Parts:
- Send: Regularity of odd exchange
- Bound: A priori estimate for the odd row
- Drum: Response to the odd force
- Tilt: Secant estimate for response
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped OTame OClear
open ZoomCalc Pack
open scoped ComplexConjugate

/-!
## Send — Regularity of odd exchange

Beyond the spectral gap, we want the stress of the pinned first mode.
Here are estimates for the coupling in this problem. We work at
orders four and six (more than enough for stress and stress secants).
 * We can always estimate at the same order, via averaging and
   the even-order commutator (in `Trap`).
 * With two main species, we can even gain a derivative at acceptable cost.
 * In the case of feedback from the big outer widths to the mains
   we want to see the small width ratio: here we appeal to an elementary
   Taylor approximation instead (constant term absent by parity).
-/

section Send

open scoped Backing
variable [Zoom] {i k : Species} {v : States} {j : ℕ}

/-- Opposite parity to the carrier in vertical reflection.
Horizontal reflection parity still even. -/
structure Crossed (i : Species) (w : Orbital) : Prop where
  horiz : mirror 0 w = w
  vert : mirror 1 w = -(i.parity • w)

section
omit [Zoom]

def BasicOrder (j : ℕ) : Prop := j = 4 ∨ j = 6

theorem BasicOrder.lower (hj : BasicOrder j) : 4 ≤ j := by cases hj <;> omega
theorem BasicOrder.even (hj : BasicOrder j) : Even j := by
  rcases hj with rfl | rfl <;> decide
end

section
variable {w z : Orbital}

theorem Crossed.sub (hw : Crossed i w) (hz : Crossed i z) : Crossed i (w-z) :=
  ⟨by rw [mirror_sub, hw.horiz, hz.horiz], by rw [mirror_sub, hw.vert, hz.vert, smul_sub]; abel⟩

theorem Crossed.real (hw : Crossed i w) (a : K) : Crossed i (a • w) :=
  ⟨by rw [mirror_smul, hw.horiz], by rw [mirror_smul, hw.vert, smul_neg, smul_comm]⟩

variable [Backing]

theorem Crossed.tangent (hw : Crossed i w) (hz : Centered i z) (sw : SoftZ w) (sz : SoftZ z) :
    kip2 z w = 0 := hz.kip_zero sz sw (j := 1) hw.vert

theorem Crossed.off (hw : Crossed i w) (sw : SoftZ w) : kip2 Point.horiz w = 0 := by
  have a : mirror 0 Point.horiz = -Point.horiz := by
    funext y
    have m : Point.Mirror true Point.cart := Point.Apex.peak.mirror true
    simpa [Point.horiz, mirror_apply, axis0] using m.vert (arr2 (y 1) (y 0))
  have e := kip2_mirror 0 horiz_ceil.soft sw
  rw [hw.horiz, a, kip2_neg_left] at e
  exact neg_eq_self.mp e

end

/-- First longitude harmonic with specified parity. -/
structure Line (i : Species) (f : K → Orbital) : Prop where
  gal (ψ) : Ceil (f ψ)
  odd (ψ) : Crossed i (f ψ)
  trig (ψ) : f ψ = K.cos ψ • f 0 + K.sin ψ • f (K.pi/2)

def Lines (v : States) : Prop := ∀ ⦃i⦄, i ∈ active false → Line i (v i)

namespace Lane
variable [Backing] {l : Lane} {U V w z : Orbital}

theorem OK.mean (h : l.OK) (hu : SoftZ U) (hw : SoftZ w) (hz : SoftZ z)
    (t : kip2 z w = 0) (hj : BasicOrder j) {m} (hm : QMeanWeight m) :
    sob j (qMeanTrap [] m 1 l.s l.t w z U) ≲ₖ
      qFee (l.t/l.s) * sob j w * sob j z * sob j U :=
  sob_qMeanError hw hz hu h.s h.t hm (one_pow 2) (soft_qMeanTrap hw hz hu h.s h.t hm.lifts [] 1)
    (by
      intro x hx
      rw [kip2_qMeanTrap hw hz hu h.s h.t hx hm.lifts]
      simp only [qError, t, zero_mul, sub_zero]) j _ _ hj.even le_rfl le_rfl (by
        have := hj.lower
        omega)

theorem OK.kick_bound (h : l.OK) (hu : SoftZ U) (hv : SoftZ V) {a} (g : Duo.Free a V)
    (hj : BasicOrder j) {n : K} (hn : n ^ 2 = 1) :
    SoftZ (l.kick U V n a) ∧
    sob j (l.kick U V n a) ≲ₖ qFee (l.t/l.s) * sob j U * sob j V *
      (sob j a.plus + sob j a.minus) := by
  let m := fun x => (1-K.cos x) • KC.phase (n*l.σ*x)
  have hm : QMeanWeight m := by
    unfold m
    rcases sq_eq_one_iff.mp (show (n*l.σ)^2 = 1 by rw [mul_pow, hn, h.sign, one_mul]) with e|e
    · rw [e]
      simpa using qMeanWeight_cos 1
    · rw [e]
      simpa using qMeanWeight_cos (-1)
  have eq : l.kick U V n a = qMeanTrap [] m 1 l.s l.t a.plus V U +
      qMeanTrap [] m 1 l.s l.t V a.minus U := by
    funext y
    simp only [qMeanTrap, kick, tap, oint, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      logTrapβ_nil, m, mul_assoc, one_mul, ← integralZ_add]
    refine integralZ_congr fun x _ => ?_
    simp only [KC.smul_def]
    ring
  rw [eq]
  have b := soft_qMeanTrap g.plus.soft hv hu h.s h.t hm.lifts [] 1
  have c := soft_qMeanTrap hv g.minus.soft hu h.s h.t hm.lifts [] 1
  refine ⟨soft_add b c, ?_⟩
  have t : kip2 a.minus V = 0 := by rw [← kip2_conj_symm a.minus, g.tangent', map_zero]
  otame [h.mean hu g.plus.soft hv g.tangent hj hm, h.mean hu hv g.minus.soft t hj hm]

theorem OK.regular (h : l.OK) (hu : SoftZ U) (hv : SoftZ V) (cv : Centered k V)
    {f} (g : Line k f) (hj : BasicOrder j) (ψ) :
    sob j (l.send U V f ψ) ≲ₖ qFee (l.t/l.s) * sob j U * sob j V *
      (sob j (f 0) + sob j (f (K.pi/2))) := by
  let a := Duo.encode (f 0) (f (K.pi/2))
  have t θ := (g.odd θ).tangent cv (g.gal θ).soft hv
  have ha : a.Free V := Duo.encode_free (g.gal _) (g.gal _) (t _) (t _)
  obtain ⟨p, b⟩ := h.kick_bound hu hv ha hj (one_pow _)
  obtain ⟨m, c⟩ := h.kick_bound hu hv ha.swap hj (show (-1:K)^2 = 1 by norm_num)
  have e : f = a.wave 1 := by
    funext θ
    rw [Duo.wave_encode, one_mul]
    exact g.trig θ
  nth_rw 1 [e]
  rw [send_wave, kicks, Duo.wave]
  dsimp only [a, Duo.encode, Duo.swap] at p b m c ⊢
  otame [b, c, g.gal 0, g.gal (K.pi/2)]

theorem pot_zero (h : l.OK) (hv : SoftZ V) (hz : SoftZ z) (cv : Centered k V)
    (odd : Crossed k z) (θ) : qPot l.s l.t θ V z 0 = 0 := by
  have q : qPot l.s l.t θ (mirror 1 V) (mirror 1 z) 0 = qPot l.s l.t θ V z 0 := by
    have e : axis 1 0 = 0 := by funext j; fin_cases j <;> simp [axis1]
    simpa only [Function.comp_apply, e] using!
      congrFun (qPot_orth hv hz h.s h.t (orth_axis 1) θ) 0
  rw [cv.mirror1, odd.vert, ← qPotLinear_apply, ← qPotLinear_apply, map_smul,
    LinearMap.smul_apply, map_neg, map_smul, smul_neg, smul_smul, Species.parity_mul,
    one_smul, Pi.neg_apply] at q
  exact neg_eq_self.mp q

theorem OK.tail (h : l.OK) (near : |l.s/l.t| ≤ 1)
    (hu : SoftZ U) (hw : Ceil w) (hz : Ceil z)
    (hj : BasicOrder j) {θ} (e : qPot l.s l.t θ w z 0 = 0) :
    sob j (logTrap l.s l.t θ w z U) ≲ₖ l.s/l.t * sob j w * sob j z * sob (j+1) U := by
  have a := fieldBound_qPot_tail hw.soft hz.soft h.s h.t near 1 le_rfl θ j
  rw [show qTaylor 1 (qPot l.s l.t θ w z) = 0 by
    funext y; simp [qTaylor, iterZ_zero, e], sub_zero, pow_one,
    show max (max j 1) 4 = j by have := hj.lower; omega] at a
  have f := field_qPot (q := 10) (band_ceiling hw) (band_ceiling hz) (by norm_num) h.t
    (by rw [sub_self]; exact h.price) θ
  have d := sob_qAct f hu a θ
  change sob j (logTrap l.s l.t θ w z U) ≲ₖ _ at d
  otame [d]

theorem OK.tap_sum (h : l.OK) (hu : SoftZ U) (hv : SoftZ V) (hz : SoftZ z) (x j) :
    sob j (l.tap U V x (.unison z)) ≲ₖ
      sob j (logTrap l.s l.t (x/2) z V U) + sob j (logTrap l.s l.t (x/2) V z U) :=
  KBound.of_le (sob_nonneg ..) (sob_add_le (soft_logTrapβ hz hv hu h.s h.t [] _)
    (soft_logTrapβ hv hz hu h.s h.t [] _) j)

end Lane

variable [Backing]

theorem Line.clear {f} (g : Line i f) : Clear 10 f := by
  have e : f = fun ψ => K.cos ψ • f 0 + K.sin ψ • f (K.pi/2) := funext g.trig
  rw [e]
  oclear [band_ceiling (g.gal 0), band_ceiling (g.gal (K.pi/2))]

theorem Lane.OK.near {l : Lane} {U V : Orbital} (h : l.OK) (near : |l.s/l.t| ≤ 1)
    (hu : Ceil U) (hv : Ceil V) (cv : Centered k V)
    {f} (g : Line k f) (hj : BasicOrder j) (ψ) :
    ∃ θ, sob j (l.send U V f ψ) ≲ₖ l.s/l.t * sob (j+1) U * sob j V * sob j (f θ) := by
  obtain ⟨x, b⟩ := h.send_sample hu hv g.clear ψ j
  let θ := ψ + l.σ*x
  have z := g.gal θ
  have a := pot_zero h hv.soft z.soft cv (g.odd θ) (x/2)
  have d : qPot l.s l.t (x/2) (f θ) V 0 = 0 := by
    rw [← conj_qPot hv.soft z.soft h.s h.t, a, map_zero]
  refine ⟨θ, ?_⟩
  otame [b, h.tap_sum hu.soft hv.soft z.soft x j,
    h.tail near hu.soft hv z hj a, h.tail near hu.soft z hv hj d]

variable {p : Pairing} {u : States}

namespace Full
variable (h : Full false p u) {M : K}
include h

/-- Suppression at smaller receiving width. -/
theorem send_bound {U V} {f} (hi : i ∈ active false) (hk : k ∈ active false)
    (hu : Ceil U) (hv : Ceil V) (cv : Centered k V)
    (g : Line k f) (hj : BasicOrder j) (size : ∀ θ, sob j (f θ) ≲ₖ[mist] rad p k * M) (ψ) :
    sob j ((lane p i k).send U V f ψ) ≲ₖ[mist] rad p i * M * sob (j+1) U * sob j V := by
  have l := h.lane_ok hi hk
  rcases le_total 1 |rad p i / rad p k| with far|near
  · have a := l.regular hu.soft hv.soft cv g hj ψ
    change _ ≲ₖ qFee (rad p k / rad p i) * _ * _ * _ at a
    otame [a, far, size 0, size (K.pi/2), h.fee hk hi, sob_mono hu.soft (Nat.le_succ j)]
  · obtain ⟨θ, t⟩ := l.near near hu hv cv g hj ψ
    change _ ≲ₖ rad p i / rad p k * _ * _ * _ at t
    otame [t, size θ, h.rad_pos hk]

theorem cross_bound (hi : i ∈ active false) (hk : k ∈ active false)
    (g : Line k (v k)) (hj : BasicOrder j)
    (size : ∀ θ, sob j (v k θ) ≲ₖ[mist] rad p k * M) (ψ) :
    sob j (cross p u v i k ψ) ≲ₖ[mist] rad p i * M := by
  unfold cross
  otame [h.send_bound hi hk (h.gal hi 0) (h.gal hk 0) (h.center hk 0) g hj size ψ,
    h.sob_bound hi (j+1), h.sob_bound hk j]

/-- Even if the receiver is much wider. -/
theorem cross_same_order (hi : i ∈ active false) (hk : k ∈ active false)
    (g : Line k (v k)) (hj : BasicOrder j) (ψ) :
    sob j (cross p u v i k ψ) ≲ₖ[mist] sob j (v k 0) + sob j (v k (K.pi/2)) := by
  have a := (h.lane_ok hi hk).regular (h.soft hi 0) (h.soft hk 0) (h.center hk 0) g hj ψ
  change _ ≲ₖ qFee (rad p k / rad p i) * _ * _ * _ at a
  unfold cross
  otame [a, h.fee hk hi, h.sob_bound hi j, h.sob_bound hk j]

/-- The extra smoothing. -/
theorem gain (hi : i ∈ active false) (hk : k ∈ active false)
    (sim : rad p i ≐ₖ[mist] rad p k) (g : Line k (v k)) (hj : BasicOrder (j+1)) (ψ) :
    ∃ θ, sob (j+1) (cross p u v i k ψ) ≲ₖ[mist] sob j (v k θ) := by
  have l := h.lane_ok hi hk
  obtain ⟨x, e⟩ := l.send_sample (h.gal hi 0) (h.gal hk 0) g.clear ψ (j+1)
  let θ := ψ + (lane p i k).σ*x
  have z := (g.gal θ).soft
  have a := l.tap_sum (h.soft hi 0) (h.soft hk 0) z x (j+1)
  have b := sob_logTrap_gain z (h.soft hk 0) (h.soft hi 0) l.s l.t j j (j+8)
    le_rfl (by omega) (by omega) (x/2)
  have c := sob_logTrap_gain (h.soft hk 0) z (h.soft hi 0) l.s l.t j (j+8) j
    (by omega) le_rfl (by omega) (x/2)
  have w : (1 + |(lane p i k).s/(lane p i k).t|)^j *
      (1 + |K.log (lane p i k).s| + |K.log (lane p i k).t|) ≲ₖ[mist] 1 := by
    dsimp [lane]
    rcases show j = 3 ∨ j = 5 by cases hj <;> omega with rfl|rfl <;>
      otame [sim, h.log_rad hi, h.log_rad hk]
  refine ⟨θ, ?_⟩
  unfold cross
  otame [e, a, b, c, w, h.sob_bound hi (j+8), h.sob_bound hk (j+8)]

end Full

end Send

/-!
## Bound — A priori estimate for the odd row

To compute stress and its secants we estimate the odd first harmonic
at a scale proportional to the width of each carrier. We allow
subpower losses (in halo). We need an actual finite Sobolev estimate,
not an argument on formal asymptotics.
-/

section Bound

open scoped Backing
variable [Zoom] [Backing] {i k : Species} {p : Pairing} {u v : States} {j : ℕ}

/-- Estimate for a solution of the odd row with the given residual size. -/
structure Query (p : Pairing) (u v : States) (g : Pin) (j : ℕ) (R : K) : Prop
    extends Full false p u where
  order : BasicOrder j
  lines : Lines v
  rows {i : Species} : i ∈ active false → ∀ ψ, sob j (row false p u v g i ψ) ≲ₖ[mist] rad p i * R
  moment (m) : p.moment u v m ≲ₖ[mist] R

theorem Full.song_line (h : Full false p u) (s : Lines v) : Song false u v |1| := by
  refine song_of_trig IntK.one (fun _ hi => (s hi).gal) (fun _ hi ψ =>
    ((s hi).odd ψ).tangent (h.center hi 0) ((s hi).gal ψ).soft (h.soft hi 0)) ?_ ?_
  · intro i hi
    exact ⟨_, _, fun ψ => by rw [one_mul]; exact (s hi).trig ψ⟩
  · intro i hi ψ y
    have d : v i (ψ + K.pi) = -v i ψ := by
      rw [(s hi).trig (ψ+_), (s hi).trig ψ]
      simp [K.cos_add, K.sin_add, add_comm]
    have vert := ((s hi).odd ψ).vert
    have e : v i (ψ+K.pi) = i.parity • mirror 1 (v i ψ) := by
      rw [d, vert, smul_neg, smul_smul, i.parity_mul, one_smul]
    rw [e, Pi.smul_apply, mirror_apply, axis1]

omit [Zoom] [Backing] in
theorem split_active (hi : i ∈ active false) : (∃ b, i = .main b) ∨ ∃ o, i = .outer o := by
  rcases active_cases hi with rfl | rfl | ⟨_, o, rfl⟩
  · exact .inl ⟨false, rfl⟩
  · exact .inl ⟨true, rfl⟩
  · exact .inr ⟨o, rfl⟩

theorem interp_drop {w} (hw : SoftZ w) (hj : BasicOrder (j+1)) {M : K}
    (low : knorm2 w ≺ₖ₀[mist] M) (high : sob (j+1) w ≲ₖ[mist] M) :
    sob j w ≺ₖ₀[mist] M := by
  have a := sob_interp hw 0 j 1
  rw [zero_add, pow_one] at a
  rcases show j = 3 ∨ j = 5 by cases hj <;> omega with rfl|rfl
  · change _ ^ 4 ≤ _ at a
    otame [a, low, high]
  · change _ ^ 6 ≤ _ at a
    otame [a, low, high]

variable {M R : K} {g : Pin}

namespace Full
variable (h : Full false p u)
include h

theorem perp_est (hi : i ∈ active false) {z} (sz : SoftZ z) (j) :
    sob j (perp (u i 0) z) ≲ₖ sob j z := by
  unfold perp
  otame [h.soft hi 0, h.norm hi 0, h.sob_bound hi j, norm_weaker sz j]

theorem pin_est (g) (hi : i ∈ active false) (ψ j) :
    ∃ m, sob j (p.pinOp i ψ g (u i 0)) ≲ₖ[mist] rad p i * g m := by
  unfold Pairing.pinOp
  split
  next e =>
    subst i
    obtain ⟨m, _, a⟩ := sum_sob_sample (F := fun k => g k • post p u ψ k)
      Finset.univ_nonempty (fun _ _ => ((h.post_gal ..).smulK _).soft) j
    refine ⟨m, a.up.trans ?_⟩
    have r : rad p .narrow ≐ₖ[mist] 1 := h.rad_main false
    otame [h.post_bound ψ m j, h.post_gal ψ m, r]
  · exact ⟨0, by otame []⟩

theorem crossed_gap {z} (hi : i ∈ active false) (gz : Ceil z) (cz : Crossed i z) (j) :
    sob j z ≲ₖ[mist] sob j (p.diagonal false u i 0 z) := by
  have d := (h.diag_form hi 0).soft gz.soft
  refine KBound.trans (y := sob j (cut (p.diagonal false u i 0 z))) ?_ (by otame [])
  have tan := cz.tangent (h.center hi 0) gz.soft (h.soft hi 0)
  by_cases nc : i.cart = false
  · exact h.elevated hi gz (.all nc _) tan j
  rcases active_cases hi with rfl | rfl | ⟨_, ⟨b, _|_⟩, rfl⟩
  · exact (nc rfl).elim
  · exact (nc rfl).elim
  · exact (nc rfl).elim
  · exact (h.rod_strong b gz tan (cz.off gz.soft) j).up

end Full

structure Sized (p : Pairing) (u v : States) (j : ℕ) (M : K) : Prop extends Full false p u where
  order : BasicOrder j
  lines : Lines v
  size {i : Species} : i ∈ active false → ∀ ψ, sob j (v i ψ) ≲ₖ[mist] rad p i * M

namespace Sized
variable (h : Sized p u v j M)
include h

theorem air : Air false u v := (h.song_line h.lines).toAir

theorem edge (hi : i ∈ active false) (hk : k ∈ active false) (ψ) :
    sob j (share p u v i k ψ) ≲ₖ[mist] mass p k * (rad p i * M) := by
  unfold share
  otame [h.cross_soft h.air hi hk ψ, h.cross_bound hi hk (h.lines hk) h.order (h.size hk) ψ]

theorem from_outer (hi : i ∈ active false) (o ψ) :
    sob j (share p u v i (.outer o) ψ) ≺ₖ₀[mist] rad p i * M := by
  otame [h.edge hi (outer_active o) ψ, h.mass_outer rfl o, mu_mist]

theorem sample (hi : i ∈ active false) (ψ) :
    ∃ k ∈ opp false i.side, sob j (p.exchange false u v i ψ) ≲ₖ sob j (share p u v i k ψ) := by
  rw [h.exchange_eq h.air hi]
  exact sum_sob_sample (opp_ne ..) (fun _ hk => h.share_soft h.air hi (opp_active hk) ψ) j

theorem exchange (hi : i ∈ active false) (ψ) :
    sob j (p.exchange false u v i ψ) ≲ₖ[mist] rad p i * M := by
  obtain ⟨k, o, a⟩ := h.sample hi ψ
  have hk := opp_active o
  otame [a, h.edge hi hk ψ, h.mass_le hk, h.mass_pos hk]

/-- The outer widths respond almost independently. -/
theorem exchange_outer (o ψ) :
    sob j (p.exchange false u v (.outer o) ψ) ≺ₖ₀[mist] rad p (.outer o) * M := by
  have hi := outer_active o
  obtain ⟨k, m, a⟩ := h.sample hi ψ
  have hk := opp_active m
  refine a.up.trans_little ?_
  rcases split_active hk with ⟨b, rfl⟩ | ⟨o', rfl⟩
  · have e := h.cross_same_order hi hk (h.lines hk) h.order ψ
    unfold share
    otame [e, h.cross_soft h.air hi hk ψ, h.size hk 0, h.size hk (K.pi/2),
      h.mass_main b, h.rad_main b, h.rad_outer rfl o, halo_mist]
  · exact h.from_outer hi _ ψ

theorem negligible (low : ∀ b ψ, knorm2 (v (.main b) ψ) ≺ₖ₀[mist] M)
    (hi : i ∈ active false) (ψ) :
    sob j (p.exchange false u v i ψ) ≺ₖ₀[mist] rad p i * M := by
  rcases split_active hi with ⟨b, rfl⟩ | ⟨o, rfl⟩
  · obtain ⟨k, m, a⟩ := h.sample hi ψ
    have hk := opp_active m
    refine a.up.trans_little ?_
    rcases split_active hk with ⟨c, rfl⟩ | ⟨o, rfl⟩
    · obtain _|j := j
      · have := h.order.lower
        omega
      obtain ⟨θ, g⟩ := h.gain hi hk ((h.rad_main b).trans (h.rad_main c).symm)
        (h.lines hk) h.order ψ
      have bnd := h.size hk θ
      change sob (j+1) _ ≲ₖ[mist] _ at bnd
      have d := interp_drop (h.air.gal hk θ).soft (j := j) h.order (low c θ)
        (by otame [bnd, h.rad_main c])
      unfold share
      change sob (j+1) _ ≺ₖ₀[mist] _
      otame [g, d, h.cross_soft h.air hi hk ψ, h.rad_main b, h.mass_main c]
    · exact h.from_outer hi o ψ
  · exact h.exchange_outer o ψ

end Sized

namespace Query
variable (h : Query p u v g j R)
include h

section Bootstrap
variable (s : Sized p u v j M) (pins : ∀ m, g m ≲ₖ[mist] M) (huge : R ≺ₖ[mist] M)
include s pins huge

theorem inner : Inner false p u v |1| g M where
  toFull := h.toFull
  song := h.song_line h.lines
  size t ψ := by
    have hi := main_active false t
    otame [s.size hi ψ, s.rad_main t, norm_weaker (s.air.gal hi ψ).soft j]
  capPin := pins
  rows t ψ := by
    have hi := main_active false t
    have r := h.row_soft s.air hi g ψ
    otame [h.rows hi ψ, h.rad_main t, huge, norm_weaker r j]
  moment m := by otame [h.moment m, huge]
  other _ t o ψ := by
    have hi := main_active false t
    have r := h.share_soft s.air hi (outer_active o) ψ
    otame [norm_weaker r j, s.from_outer hi o ψ, h.rad_main t]

theorem tiny (hi : i ∈ active false) (ψ) :
    sob j (v i ψ) ≺ₖ₀[mist] rad p i * M := by
  have a := h.inner s pins huge
  have e := h.exchange_soft s.air hi ψ
  have b := h.pin_soft i ψ g
  have z := soft_add e b
  have v0 := (s.air.gal hi ψ)
  have w := h.crossed_gap hi v0 ((h.lines hi).odd ψ) j
  have r := h.rows hi ψ
  have eq : p.diagonal false u i 0 (v i ψ) =
      row false p u v g i ψ - perp (u i 0) (p.exchange false u v i ψ + p.pinOp i ψ g (u i 0)) :=
    (add_sub_cancel_right ..).symm
  rw [eq] at w
  obtain ⟨m, c⟩ := h.pin_est g hi ψ j
  otame [w, r, huge, h.row_soft s.air hi g ψ, soft_perp (h.soft hi 0) z,
    h.perp_est hi z j, c, a.pin m, s.negligible a.small hi ψ]

end Bootstrap

theorem bound : Sized p u v j R ∧ ∀ m, g m ≲ₖ[mist] R := by
  let f (i : Species) (ψ : K) := sob j (v i ψ) / rad p i
  have l i (hi : i ∈ active false) : Lifts (f i) := by
    unfold f
    oclear (width := 10) [(h.lines hi).clear, (h.rad_pos hi).ne']
  have pr i (hi : i ∈ active false) : PeriodicAngle (f i) :=
    ((h.song_line h.lines).periodic hi).post fun x => sob j x / rad p i
  have mk M (d : ∀ i ∈ active false, ∀ ψ, f i ψ ≲ₖ[mist] M) : Sized p u v j M :=
    ⟨h.toFull, h.order, h.lines, fun {i} hi ψ => by
      have a := d i hi ψ; unfold f at a
      otame [a, h.rad_pos hi]⟩
  obtain ⟨a, b⟩ := close_sizes (b := mist) (g := g) (R := R) l pr (by
    intro M huge size pins
    have s := mk M size
    refine ⟨fun i hi ψ => ?_, (h.inner s pins huge).pin⟩
    unfold f
    otame [h.tiny s pins huge hi ψ, h.rad_pos hi])
  exact ⟨mk _ a, b⟩

end Query

end Bound

/-!
## Drum — Response to the odd force

Estimates for the response itself, including the leading term at
the outer species (obtained using the same crossed gap).
-/

section Drum

open Point hiding step
open scoped Backing
variable [Zoom] {p : Pairing} {u v : States} {i : Species} {g : Pin} {j : ℕ}

def push (i : Species) (ψ : K) (w : Orbital) : Orbital :=
  (i.σ * K.cos ψ) • yOp 1 w - K.sin ψ • pOp 1 w

structure Beat (p : Pairing) (u v : States) (g : Pin) : Prop extends Full false p u where
  lines : Lines v
  beat {i : Species} : i ∈ active false → ∀ ψ,
    row false p u v g i ψ = rad p i • push i ψ (u i 0)
  moment : p.moment u v = 0

/-- Leading response for outer modes. -/
def lead (o : Outer) (ψ : K) : Orbital :=
  ((Species.outer o).σ * K.cos ψ) • W o.2 - K.sin ψ • KC.I • T o.2

variable {w z : Orbital}

theorem sigma_sq (i : Species) : i.σ ^ 2 = 1 := by
  unfold Species.σ
  cases i.side <;> norm_num

theorem Crossed.csmul (hw : Crossed i w) (c : KC) : Crossed i (c • w) :=
  ⟨by rw [mirror_csmul, hw.horiz],
   by rw [mirror_csmul, hw.vert, smul_neg, smul_comm]⟩

theorem mirror_crossed (o : Outer) (h : Mirror (!o.2) w) : Crossed (.outer o) w :=
  ⟨funext fun y => by rw [mirror_apply, axis0, h.horiz], funext fun y => by
    rw [mirror_apply, axis1, h.vert]
    rcases o with ⟨_, _|_⟩ <;> simp [Species.parity, Species.cart]⟩

variable [Backing]

theorem soft_push (hw : SoftZ w) (i ψ) : SoftZ (push i ψ w) :=
  soft_sub (o_smul _ (soft_yOp _ hw)) (o_smul _ (soft_pOp _ hw))

theorem push_bound (hw : SoftZ w) (i ψ j) :
    sob j (push i ψ w) ≲ₖ sob (j+1) w := by
  unfold push
  otame [sob_yOp 1 hw j, sob_pOp 1 hw j, sigma_sq i, soft_yOp 1 hw, soft_pOp 1 hw]

theorem push_sub (hw : SoftZ w) (hz : SoftZ z) (i ψ) :
    push i ψ (w-z) = push i ψ w - push i ψ z := by
  simp only [push, yOp_sub, pOp_sub _ hw hz, smul_sub]
  abel

theorem push_tangent (hw : SoftZ w) (cw : Centered i w) (ψ) :
    kip2 w (push i ψ w) = 0 := by
  refine cw.kip_zero hw (soft_push hw ..) (j := 1) ?_
  rw [push, mirror_sub, mirror_smul, mirror_smul, mirror_yOp, mirror_pOp _ _ hw, cw.mirror1,
    yOp_smul, pOp_smul _ hw]
  change _ • ((-1:K) • _) - _ • ((-1:K) • _) = -(i.parity • _)
  module

theorem response_lines (h : Response p u v) : Lines v := by
  intro i hi
  obtain ⟨a, b, t⟩ := h.trig i hi
  simp only [one_mul] at t
  refine ⟨fun ψ => gal_ceiling (by norm_num) (by norm_num) (h.wave.band i hi ψ), ?_, ?_⟩
  · intro ψ
    refine ⟨funext fun y => by rw [mirror_apply, axis0, h.even hi], ?_⟩
    have d : v i (ψ+K.pi) = -v i ψ := by simp [t, K.cos_add, K.sin_add, add_comm]
    have e := h.wave.half_mirror hi ψ
    rw [← smul_neg, ← d, e, smul_smul, i.parity_mul, one_smul]
  · intro ψ
    simp [t]

theorem response_beat (h : Full false p u) (r : Response p u v) : ∃ g, Beat p u v g := by
  obtain ⟨g, s⟩ := r.exact_sol
  refine ⟨g, h, response_lines r, fun {i} hi ψ => ?_, s.pin⟩
  have e := s.station i hi ψ
  rw [h.diagonal_const hi, Pairing.oddForce, h.width_eq hi, h.const hi, sub_sub, perp_sub,
    perp_smul] at e
  rw [row, e, sub_add_cancel]
  exact congrArg (_ • ·) (perp_of (push_tangent (h.soft hi 0) (h.center hi 0) ψ))

theorem W_ceil (d) : Ceil (W d) :=
  gal_ceiling le_rfl (by norm_num) (Apex.peak.W_tame d).band

theorem T_ceil (d) : Ceil (T d) :=
  gal_ceiling le_rfl (by norm_num) (Apex.peak.T_tame d).band

theorem lead_ceil (o ψ) : Ceil (lead o ψ) :=
  ((W_ceil _).smulK _).sub (((T_ceil _).smul _).smulK _)

theorem lead_crossed (o ψ) : Crossed (.outer o) (lead o ψ) :=
  ((mirror_crossed o (Apex.peak.W_mirror _)).real _).sub
    (((mirror_crossed o (Apex.peak.T_mirror _)).csmul _).real _)

theorem lead_bound (o ψ j) : sob j (lead o ψ) ≲ₖ 1 := by
  unfold lead
  otame [sigma_sq (.outer o), W_ceil o.2, T_ceil o.2,
    (schwartzCap_iff_sob.mp (Apex.peak.W_tame o.2)).2 j,
    (schwartzCap_iff_sob.mp (Apex.peak.T_tame o.2)).2 j]

theorem lead_equation (o ψ) :
    H (lead o ψ) - energy (seed o.2) • lead o ψ = push (.outer o) ψ (seed o.2) := by
  have hs {w : Orbital} (s : SoftZ w) (c : K) : H (c • w) = c • H w := by
    simpa only [algebraMap_smul] using H_smul s (algebraMap K KC c)
  have w := W_ceil o.2
  have t := T_ceil o.2
  have it := t.smul KC.I
  let e := energy (seed o.2)
  rw [lead, H_sub (w.smulK _).soft (it.smulK _).soft, hs w.soft, hs it.soft, H_smul t.soft,
    smul_sub, sub_sub_sub_comm, smul_comm e, smul_comm e (K.sin ψ), smul_comm e KC.I,
    ← smul_sub, ← smul_sub (K.sin ψ), ← smul_sub KC.I,
    Apex.peak.W_solve, Apex.peak.T_solve, smul_smul KC.I, mul_neg, KC.I_mul_I,
    neg_neg, one_smul]
  rfl

/-- Width-normalized response. -/
def unitBeat (p : Pairing) (v : States) (i : Species) (ψ : K) : Orbital :=
  (rad p i)⁻¹ • v i ψ

namespace Beat
variable (h : Beat p u v g)
include h

theorem query (hj : BasicOrder j) : Query p u v g j 1 where
  toFull := h.toFull
  order := hj
  lines := h.lines
  rows {i} hi ψ := by
    have s := h.soft hi 0
    rw [h.beat hi]
    otame [soft_push s i ψ, push_bound s i ψ j, h.sob_bound hi (j+1)]
  moment m := by rw [h.moment, Pi.zero_apply]; otame []

theorem sized (hj : BasicOrder j) : Sized p u v j 1 := (h.query hj).bound.1

theorem pins (m) : g m ≲ₖ[mist] 1 := (h.query (.inl rfl)).bound.2 m

omit [Backing] in
theorem unit_ceil (hi : i ∈ active false) (ψ) : Ceil (unitBeat p v i ψ) :=
  ((h.lines hi).gal ψ).smulK _

theorem unit_size (hi : i ∈ active false) (ψ) : sob 4 (unitBeat p v i ψ) ≲ₖ[mist] 1 := by
  unfold unitBeat
  otame [(h.lines hi).gal ψ, (h.sized (.inl rfl)).size hi ψ, h.rad_pos hi]

theorem outer_limit (o ψ) : sob 4 (unitBeat p v (.outer o) ψ - lead o ψ) ≺ₖ[mist] 1 := by
  let i := Species.outer o
  have hi : i ∈ active false := outer_active o
  have g0 := (h.lines hi).gal ψ
  refine (h.crossed_gap hi ((h.unit_ceil hi ψ).sub (lead_ceil ..))
    (((h.lines hi).odd ψ).real _ |>.sub (lead_crossed ..)) _).trans_strict ?_
  have f := h.diag_form hi 0
  have r := h.beat hi ψ
  rw [row, Pairing.pinOp, ite_eq_right (show i ≠ .narrow by simp [i]), add_zero] at r
  have w := lead_ceil o ψ
  have t := h.outer_diag o w.soft (show Even 4 by decide)
  rw [lead_equation] at t
  have s := h.soft hi 0
  have e : SoftZ (seed o.2) := i.template_soft
  let y := push i ψ (seed o.2)
  rw [f.linear.map_sub (h.unit_ceil hi ψ).soft w.soft, unitBeat, f.linear.map_real g0.soft,
    eq_sub_of_add_eq r, smul_sub, inv_smul_smul₀ (h.rad_pos hi).ne',
    sub_right_comm, ← sub_sub_sub_cancel_right (push i ψ _) _ y, ← push_sub s e]
  have sz := h.sized (.inl rfl)
  have b := h.exchange_soft sz.air hi ψ
  have a := soft_sub s e
  have d : sob 5 (u i 0 - seed o.2) ≲ₖ mu := (h.up 5).outer rfl o (enough 5)
  otame [d, soft_push a i ψ, push_bound a i ψ 4, t, mu_mist, f.soft w.soft, lead_bound o ψ 4,
    soft_push e i ψ, soft_perp s b, h.perp_est hi b 4, sz.exchange_outer o ψ, h.rad_pos hi]

end Beat

end Drum

/-!
## Tilt — Secant estimate for response

Compare the rows at two different mass assignments. We use the
odd row estimate again. There is room to lose two orders on
the error in the carrier diagonal.
-/

section Tilt

open scoped Backing
variable [Zoom] {p q : Pairing} {u u' v v' : States} {i k : Species} {g g' : Pin} {δ : K}
local notation "N" => Species.narrow

structure Turn (p q : Pairing) (u u' v v' : States) (g g' : Pin) (δ : K) : Prop where
  left : Beat p u v g
  right : Beat q u' v' g'
  move : Move false p q δ
  pin (ψ m) : p.pin ψ m = q.pin ψ m

namespace Lane

theorem difference (l : Lane) (U U' V V' : Orbital) (f ψ) :
    l.send U V f ψ - l.send U' V' f ψ =
      l.send (U-U') V f ψ + l.send U' (V-V') f ψ := by
  simp only [send, tap_sub_u, tap_sub_v, smul_sub, oint_sub, sub_add_sub_cancel]

end Lane

theorem Lines.sub (l : Lines v) (r : Lines v') : Lines (v-v') := fun {i} hi =>
  ⟨fun ψ => ((l hi).gal ψ).sub ((r hi).gal ψ),
    fun ψ => ((l hi).odd ψ).sub ((r hi).odd ψ), fun ψ => by
      simp only [Pi.sub_apply, smul_sub]
      rw [(l hi).trig ψ, (r hi).trig ψ, add_sub_add_comm]⟩

theorem pins_sub (p : Pairing) (u v v' : States) (m) :
    p.moment u (v-v') m = p.moment u v m - p.moment u v' m := by
  simp only [Pairing.moment, Pi.sub_apply, kip2_sub_right, KC.sub_re, mul_sub, integralZ_sub]

theorem row_sub (p : Pairing) (u v v' : States) (g g' : Pin) (i ψ) :
    row false p u (v-v') (g-g') i ψ = row false p u v g i ψ - row false p u v' g' i ψ := by
  have pin : p.pinOp i ψ (g-g') (u i 0) =
      p.pinOp i ψ g (u i 0) - p.pinOp i ψ g' (u i 0) := by
    unfold Pairing.pinOp
    split <;> simp [sub_smul, Finset.sum_sub_distrib]
  simp only [row, pin, Pi.sub_apply, Pairing.diagonal, Pairing.op, Pairing.exchange,
    Pairing.potential_sub_u, Pairing.potential_sub_v, Pairing.potential_sub_w,
    smul_sub, perp_add, perp_sub]
  abel

namespace Turn
variable (t : Turn p q u u' v v' g g' δ)
include t

theorem change_data : Change false p q u u' δ := ⟨t.left.toFull, t.right.toFull, t.move⟩

variable [Backing]

theorem fit (hi : i ∈ active false) (ψ) : sob 4 (v' i ψ) ≲ₖ[mist] rad p i * 1 :=
  t.move.rad hi ▸ (t.right.sized (.inl rfl)).size hi ψ

theorem airs : Air false u v' := (t.left.song_line t.right.lines).toAir
theorem airs' : Air false u' v' := (t.right.song_line t.right.lines).toAir

theorem cross_diff (hi : i ∈ active false) (hk : k ∈ active false) (ψ) :
    sob 4 (cross p u v' i k ψ - cross q u' v' i k ψ) ≲ₖ[mist] rad p i * δ := by
  unfold cross
  rw [show lane q i k = lane p i k by simp [lane, t.move.rad hi, t.move.rad hk], Lane.difference]
  have a := t.right.gal hi 0
  have d := (t.left.gal hi 0).sub a
  have b := t.left.gal hk 0
  have e := b.sub (t.right.gal hk 0)
  have l := t.left.lane_ok hi hk
  have c := t.left.center hk 0
  have f := t.right.lines hk
  have h4 : BasicOrder 4 := .inl rfl
  have bound1 := t.left.send_bound hi hk d b c f h4 (t.fit hk) ψ
  have bound2 := t.left.send_bound hi hk a e (c.sub (t.right.center hk 0)) f h4 (t.fit hk) ψ
  norm_num only [Nat.reduceAdd] at bound1 bound2
  otame [l.soft_send d b f.clear ψ, l.soft_send a e f.clear ψ, bound1, bound2,
    t.right.sob_bound hi 5, t.left.sob_bound hk 4, t.change_data.state hi 5,
    t.change_data.state hk 4]

theorem share_diff (hi : i ∈ active false) (hk : k ∈ active false) (ψ) :
    sob 4 (share p u v' i k ψ - share q u' v' i k ψ) ≲ₖ[mist] rad p i * δ := by
  unfold share
  rw [← sub_add_sub_cancel _ (mass q k • cross p u v' i k ψ), ← sub_smul, ← smul_sub]
  otame [t.left.cross_soft t.airs hi hk ψ, t.right.cross_soft t.airs' hi hk ψ, t.move.mass hk,
    t.left.cross_bound hi hk (t.right.lines hk) (.inl rfl) (t.fit hk) ψ,
    t.cross_diff hi hk ψ, t.right.mass_le hk, t.right.mass_pos hk]

theorem exchange_diff (hi : i ∈ active false) (ψ) :
    sob 4 (p.exchange false u v' i ψ - q.exchange false u' v' i ψ) ≲ₖ[mist] rad p i * δ := by
  rw [t.left.exchange_eq t.airs hi, t.right.exchange_eq t.airs' hi, ← Finset.sum_sub_distrib]
  obtain ⟨_, hk, a⟩ := sum_sob_sample (opp_ne false i.side) (fun _ hk =>
    soft_sub (t.left.share_soft t.airs hi (opp_active hk) ψ)
      (t.right.share_soft t.airs' hi (opp_active hk) ψ)) 4
  exact a.up.trans (t.share_diff hi (opp_active hk) ψ)

theorem post_diff (ψ m) : sob 4 (post p u ψ m - post q u' ψ m) ≲ₖ[mist] δ := by
  have i := narrow_active false
  have a := t.left.soft i 0
  have b := t.right.soft i 0
  rw [post, post, ← t.pin ψ m, Pairing.pin, ← pinLead_sub _ _ _ ψ m a b]
  exact (t.left.pin_bound (soft_sub a b) ψ m 4).trans (t.change_data.state i 5)

theorem pin_diff (i ψ) :
    sob 4 (p.pinOp i ψ g' (u i 0) - q.pinOp i ψ g' (u' i 0)) ≲ₖ[mist] rad p i * δ := by
  unfold Pairing.pinOp
  split
  next e =>
    subst i
    rw [← Finset.sum_sub_distrib]
    simp only [← smul_sub]
    have s m := (t.left.post_gal ψ m).sub (t.right.post_gal ψ m)
    obtain ⟨m, _, b⟩ := sum_sob_sample Finset.univ_nonempty
      (fun m _ => ((s m).smulK (g' m)).soft) 4
    refine b.up.trans ?_
    have r : rad p N ≐ₖ[mist] 1 := t.left.rad_main false
    otame [s m, t.right.pins m, t.post_diff ψ m, r]
  · rw [sub_self]; otame []

theorem perp_diff (hi : i ∈ active false) {z z'} (s : SoftZ z) (s' : SoftZ z')
    (size : sob 4 z' ≲ₖ[mist] rad q i) (diff : sob 4 (z-z') ≲ₖ[mist] rad p i * δ) :
    sob 4 (perp (u i 0) z - perp (u' i 0) z') ≲ₖ[mist] rad p i * δ := by
  let U := u i 0
  let V := u' i 0
  rw [← sub_add_sub_cancel _ (perp U z'), ← perp_sub]
  have e : perp U z' - perp V z' = -(kip2 (U-V) z' • U + kip2 V z' • (U-V)) := by
    rw [perp, perp, kip2_sub_left, sub_smul, smul_sub]; abel
  rw [e, ← sub_eq_add_neg]
  have a := t.left.soft hi 0
  have b := t.right.soft hi 0
  otame [t.left.perp_est hi (soft_sub s s') 4, soft_perp a (soft_sub s s'), diff,
    t.change_data.state hi 4, t.change_data.state hi 0, t.left.sob_bound hi 4,
    t.right.norm hi 0, norm_weaker s' 4, size, t.move.rad hi]

theorem row_diff (hi : i ∈ active false) (ψ) :
    sob 4 (row false p u v' g' i ψ - row false q u' v' g' i ψ) ≲ₖ[mist] rad p i * δ := by
  have a := t.left.exchange_soft t.airs hi ψ
  have c := t.left.pin_soft i ψ g'
  have b := t.right.exchange_soft t.airs' hi ψ
  have d := t.right.pin_soft i ψ g'
  obtain ⟨m, e⟩ := t.right.pin_est g' hi ψ 4
  have pc := soft_add a c
  have pd := soft_add b d
  have w := t.perp_diff hi pc pd (by
    otame [e, t.right.pins m, (t.right.sized (.inl rfl)).exchange hi ψ]) (by
      rw [add_sub_add_comm]; otame [t.exchange_diff hi ψ, t.pin_diff i ψ])
  have z := (t.airs.gal hi ψ).soft
  have dd := (t.change_data.delta (by decide) (j := 4) le_rfl).diagonal hi z
  norm_num only [Nat.reduceAdd] at dd
  rw [row, row, add_sub_add_comm]
  otame [w, dd, t.move.rad hi, (t.left.diag_form hi 0).soft z, (t.right.diag_form hi 0).soft z,
    soft_perp (t.left.soft hi 0) pc, soft_perp (t.right.soft hi 0) pd,
    (t.right.sized (.inr rfl)).size hi ψ]

theorem rows (hi : i ∈ active false) (ψ) :
    sob 4 (row false p u (v-v') (g-g') i ψ) ≲ₖ[mist] rad p i * δ := by
  let rhs := rad p i • push i ψ (u i 0 - u' i 0)
  have a := t.left.soft hi 0
  have b := t.right.soft hi 0
  have eq : row false p u v g i ψ - row false q u' v' g' i ψ = rhs := by
    unfold rhs
    rw [t.left.beat hi, t.right.beat hi, push_sub a b, t.move.rad hi, smul_sub]
  rw [row_sub, ← sub_sub_sub_cancel_right _ _ (row false q u' v' g' i ψ), eq]
  unfold rhs
  have pb := push_bound (soft_sub a b) i ψ 4
  otame [t.row_diff hi ψ, t.left.row_soft t.airs hi g' ψ, t.right.row_soft t.airs' hi g' ψ,
    soft_push (soft_sub a b) i ψ, pb, t.change_data.state hi (4+1)]

end Turn

variable [Backing]

theorem circle_bound {f : K → K} {b : Ultra.Budget} (lf : Lifts f) {d : K}
    (h : ∀ x, f x ≲ₖ[b] d) : integralZ circleZ f ≲ₖ[b] d :=
  not_kstrict.mp fun no => by
    have z := circle_little lf fun x => ((h x).trans_strict no).little
    otame [z, no]

omit [Backing] in
theorem Full.moment_post (h : Full false p u) (v m) :
    p.moment u v m = mass p N * 2 *
      ∫ᶻ ψ, (kip2 (post p u ψ m) (v N ψ)).re ∂circleZ := by
  have i := narrow_active false
  rw [Pairing.moment, ← integralZ_const_mul]
  exact integralZ_congr fun ψ _ => by rw [h.mass_eq i, h.const i, post, mul_assoc]

namespace Turn
variable (t : Turn p q u u' v v' g g' δ)
include t

theorem moment (m) : p.moment u (v-v') m ≲ₖ[mist] δ := by
  have e := t.right.moment_post v' m
  rw [t.right.moment, Pi.zero_apply] at e
  have i := narrow_active false
  have z := (mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero (t.right.mass_pos i).ne' two_ne_zero)
  rw [pins_sub, t.left.moment, Pi.zero_apply, t.left.moment_post, zero_sub]
  nth_rw 1 [← sub_zero (integralZ _ _), ← z, ← integralZ_sub]
  simp only [← KC.sub_re, ← kip2_sub_left]
  have l : Lifts (fun x => (kip2 (post p u x m - post q u' x m) (v' N x)).re) := by
    oclear (width := 10) [t.left.post_clear m, t.right.post_clear m, t.airs.clear i]
    norm_num
  have r : rad p N ≐ₖ[mist] 1 := t.left.rad_main false
  have d := circle_bound (b := mist) (d := δ) l (by
    intro x
    have a := ((t.left.post_gal x m).sub (t.right.post_gal x m)).soft
    have v0 := (t.airs.gal i x).soft
    otame [t.post_diff x m, r, norm_weaker a 4, norm_weaker v0 4, t.fit i x])
  otame [d, t.left.m_narrow]

theorem query : Query p u (v-v') (g-g') 4 δ :=
  ⟨t.left.toFull, .inl rfl, t.left.lines.sub t.right.lines, t.rows, t.moment⟩

theorem secant (hi : i ∈ active false) (ψ) :
    sob 4 (unitBeat p v i ψ - unitBeat q v' i ψ) ≲ₖ[mist] δ := by
  rw [unitBeat, unitBeat, ← t.move.rad hi, ← smul_sub]
  change sob 4 (_ • (v-v') i ψ) ≲ₖ[mist] δ
  otame [t.query.bound.1.size hi ψ, (t.query.lines hi).gal ψ, t.left.rad_pos hi]

end Turn

end Tilt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static
