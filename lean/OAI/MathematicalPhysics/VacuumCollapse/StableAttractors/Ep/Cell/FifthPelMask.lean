module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPelInstall
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPelInstall -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamEdgeZone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI

-- internal

/-!
# Activation mask (Beam)

* Within supply (including legs), division off.
* Bus: division on near interaction center, off at cuts and along legs.
* Send: division on, except it only fades in during approach along a foreign
  track, to match the mask on the previous leg.

In particular masks agree on overlap.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false

open scoped Accelerate

open scoped EvRW Price VDom

open Fifth

variable [Epoch]

section

variable [Cur] {c : Cell}

theorem elMask_shift (c : Cell) (n : ℤ) (x : X 4) :
    (c.shift n).elMask (x + X.cons (mark n) 0) = c.elMask x := /-impl-/ by
  have he : sees (c.shift n) (x + X.cons (mark n) 0) ↔ sees c x := by
    simp only [sees, aperture_shift]; rfl
  simp only [elMask, activation, pulse, clock_shift, center_shift, add_sub_add_right_eq_sub]
  rw [he]
  rfl

theorem elMask_supply (h : c.zone.Supply) :
    c.elMask = 0 := /-impl-/ by
  funext x
  rcases h with h|h <;> simp [elMask, activation, h, stamp, profile]

theorem elMask_send_leg {i : Bool} (h : c.zone = .send i) (hl : c.leg ≠ none) :
    c.elMask = 1 := /-impl-/ by
  funext x
  simp [elMask, activation, h, hl, stamp]

end

variable [BeamOK] {c d : ℋ Cell} {p : ℋ Port} {x : ℋ (X 4)} {i : ℋ Bool}

-- begin internal

open scoped ContDiff Topology

section
omit [BeamOK] [Epoch]

private lemma rising_one {t : ℝ} (h : -0.3 ≤ t) : rising t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by norm_num)).mpr (by linarith only [h]))

private lemma rising_zero {t : ℝ} (h : t ≤ -0.6) : rising t = 0 :=
  Real.smoothTransition.zero_of_nonpos ((div_le_iff₀ (by norm_num)).mpr (by linarith only [h]))

private lemma rising_c : ContDiff ℝ ∞ rising :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private lemma booth_c : ContDiff ℝ ∞ booth :=
  rising_c.mul (rising_c.comp contDiff_id.neg)

private lemma profile_c (z : Zone) (P : Prop) : ContDiff ℝ ∞ (profile z P) := by
  cases z
  · exact contDiff_const
  · exact contDiff_const
  · exact booth_c
  · simp only [profile]
    split
    · exact rising_c
    · exact contDiff_const

private lemma send_on {P : Prop} {i : Bool} {t : ℝ} (h : P → -0.3 ≤ t) :
    profile (.send i) P t = 1 := by
  by_cases hp : P
  · simp [profile, hp, rising_one (h hp)]
  · simp [profile, hp]

end

private lemma centered (hl : Ev (c.leg = none)) (hx : (view c).has x)
    (hb : K.Bd (-0.999*a) (x - c.loc)) :
    Ev (|pulse c x| ≤ 0.3) := by
  have : Ladder := inferInstance
  have ht' := clock_loc hl hx (by price) (by price) hb
  evt [narrower ht' (by price) cut_mag.2 (Ev.all cut_pos) (show 0 < 0.3 by norm_num)] with hi
  rwa [pulse, abs_div, abs_of_pos cut_pos, div_le_iff₀ cut_pos]

private lemma two_tracks (hl : Ev (c.leg = none)) (hp : Ev (c.Has p)) (hx : Near c p x)
    {q : ℋ Port} (hq : Ev (c.Has q)) (hx' : Ev (c.Aperture q 1 x)) (hne : Ev (p ≠ q)) :
    Ev (|pulse c x| ≤ 0.3) := by
  have : Ladder := inferInstance
  have hlabels : K.Bd (-0.9994*a) ((c.tube q).labels x) := by
    have hw : Ev (‖(c.tube q).labels x‖ ≤ 1 * clearWidth) := by
      evt [hx']; exact hx'.2.1
    vdom [hw, clear_mag]
  have hv := hx.view hp
  have hc := (SceneOK.bounds (ok_of_has hp)).proximity hl (view_loc hl hv)
    hp hq hne (by price) hx.opening.bd hlabels
  exact centered hl hv (hc.mono (by price))

/-- Each track in an interaction has the advertised profile. If it is
not foreign but near a foreign track, we're in the center plateau and
both profiles agree. -/
private lemma track (hl : Ev (c.leg = none)) (hp : Ev (c.Has p)) (hx : Near c p x) :
    Ev (c.elMask x = profile c.zone ((flight p 0).zone ≠ c.zone) (pulse c x)) := by
  by_cases h : Ev ((flight p 0).zone ≠ c.zone)
  · evt [hl, hp, h, hx.aperture le_rfl] with hl' hp' h' ha
    have hs : sees c x := ⟨p, hp', ha, h'⟩
    rw [elMask, activation, ite_eq_left hl', eq_true hs, eq_true h']
  have hn := Ev.not_iff.mpr h
  by_cases hs : Ev (sees c x)
  · simp only [sees, Ev.exists_iff, Ev.and_iff] at hs
    obtain ⟨q, hq, hx', hqz⟩ := hs
    have hne : Ev (p ≠ q) := by evt [hn, hqz]; intro he; exact hn (he.symm ▸ hqz)
    evt [hl, two_tracks hl hp hx hq hx' hne] with hl' h'
    rw [elMask, activation, ite_eq_left hl']
    cases c.zone
    case send =>
      rw [send_on (fun _ => (abs_le.mp h').1), send_on (fun _ => (abs_le.mp h').1)]
    all_goals rfl
  · evt [hl, hn, Ev.not_iff.mpr hs] with hl' hn' hs'
    rw [elMask, activation, ite_eq_left hl', eq_false hs', eq_false hn']

private lemma track_germ (hp : Ev (c.Has p)) (hx : Near c p x)
    {P : ℋ (X 4 → Prop)} (h : ∀ y : ℋ (X 4), Near c p y → Ev (P y)) :
    Ev (∀ᶠ y in 𝓝 x, P y) :=
  Scale.monad_nhds fun y hy => h y (hx.ball hp (hy _))

private lemma pulse_drift (hl : Ev (c.leg = none)) (hp : Ev (c.Has p)) (hx : Near c p x) :
    K.g.Drift ⊤ (pulse c) x (fun _ => K.val ^ z) 1 := by
  have hin := hx.inside hp
  have ht := ((clear hp).sound hin.here).back_drift.apply 0
  evrw [hin.eq] at ht
  have hc : K.Wander z (-z) c.clock x :=
    ht.congr (track_germ hp hx fun y hy => by
      evt [view_clock hl (hy.view hp) hp] with he; exact he.symm)
  have hw : K.Bd (0.998*a) ((cutWidth : ℝ)⁻¹) := cut_mag.inv.bd.mono (by price)
  have h := (hc.sub (Gauge.Drift.const c.center)).ksmul hw
  unfold pulse
  simp only [div_eq_inv_mul]
  have : Ladder := inferInstance
  exact h.mono (by vdom)

private lemma pulse_safe (hl : Ev (c.leg = none)) (hp : Ev (c.Has p)) (hx : Near c p x) :
    K.g.Safe (Set.Icc (-2) 2) (pulse c x) := by
  refine Gauge.Safe.of_compact isCompact_Icc ?_
  evt [hl, hx.window.during le_rfl, view_clock hl (hx.view hp) hp] with hn hd hc
  rw [During, hc, lo, ite_eq_left hn, hi, hn] at hd
  rw [Set.mem_Icc, pulse, le_div_iff₀ cut_pos, div_le_iff₀ cut_pos]
  constructor <;> linarith only [hd, cut_pos]

-- end internal

/-- Smooth on each view with needed cap despite the tests in the definition:
on tracks we have profiles as germs, so it suffices to bound derivatives
of the normalized interaction time. -/
theorem elMask_band (c : ℋ Cell) :
    (view c).Band 0 z 0 c.elMask := /-impl-/ by
  refine View.Band.of_sym fun x hx => ?_
  change K.g.Sym _ _ _ _ (1 * K.val ^ (0:ℝ))
  simp only [Real.rpow_zero, one_mul]
  let : Fintype Zone :=
    ⟨{.bank, .dac, .bus, .send true, .send false}, by
      rintro (_|_|_|(_|_)) <;> simp⟩
  obtain ⟨z₀, hz⟩ := Ev.exists_const c.zone
  by_cases hl : Ev (c.leg = none)
  · obtain ⟨p, hp, hx⟩ := hx
    obtain ⟨v, hv⟩ := Ev.exists_const ((flight p 0).zone)
    exact ((pulse_drift hl hp hx).smooth
      (fun _ _ => (profile_c z₀ (v ≠ z₀)).contDiffAt) (pulse_safe hl hp hx)).congr
      (track_germ hp hx fun _ hy => by
        evt [track hl hp hy, hz, hv] with h hz hv
        simpa only [hz, hv] using h)
  · refine (Gauge.Sym.const (show K.g.Dom (stamp z₀) 1 by vdom)).congr ?_
    evt [Ev.not_iff.mpr hl, hz] with hn hz
    exact Filter.Eventually.of_forall fun _ => by rw [elMask, activation, ite_eq_right hn, hz]

/-- Full in a halo slightly larger than aperture width. -/
theorem elMask_bus_center (h : Ev (c.zone = .bus)) (hl : Ev (c.leg = none))
    (hx : (view c).has x) (hc : K.Bd (-0.999 * a) (x - c.loc)) :
    Ev (c.elMask x = 1) := /-impl-/ by
  evt [h, hl, centered hl hx hc] with hb hl' ht
  rw [elMask, activation, ite_eq_left hl', hb, profile, booth, rising_one (abs_le.mp ht).1,
    rising_one (neg_le_neg (abs_le.mp ht).2), mul_one]

theorem elMask_send_center (h : Ev (c.zone = .send i)) (hl : Ev (c.leg = none))
    (hx : (view c).has x) (hc : K.Bd (-0.999 * a) (x - c.loc)) :
    Ev (c.elMask x = 1) := /-impl-/ by
  evt [h, hl, centered hl hx hc] with hs hl' ht
  rw [elMask, activation, ite_eq_left hl', hs, send_on (fun _ => (abs_le.mp ht).1)]

/-- Active in senders; only early on a foreign track of an interaction
may the mask be other than one. -/
theorem elMask_send (h : Ev (c.zone = .send i)) (hx : (view c).has x)
    (hold : Ev (c.leg = none) → ∀ p : ℋ Port, Ev (c.Has p) →
      Ev ((flight p 0).zone ≠ c.zone) → ¬ EarlyOn c p x) :
    Ev (c.elMask x = 1) := /-impl-/ by
  by_cases hl : Ev (c.leg = none)
  swap
  · evt [h, Ev.not_iff.mpr hl] with hz hn; rw [elMask_send_leg hz hn]; rfl
  obtain ⟨p, hp, hx⟩ := hx
  have ht : Ev ((flight p 0).zone ≠ c.zone → -0.3 ≤ pulse c x) := by
    apply Ev.imp_iff.mpr
    intro hf
    by_contra hn
    refine hold hl p hp hf ⟨hx, 0.3, by norm_num, ?_⟩
    evt [Ev.not_iff.mpr hn] with he
    have hw := (div_le_iff₀ cut_pos).mp (le_of_not_ge he)
    linarith only [hw]
  evt [h, ht, track hl hp hx] with hs ht he
  rw [he]
  rw [hs] at ht ⊢
  exact send_on ht

-- begin internal

/-! ## Overlap: on precisely between same-sender cells -/

section
omit [BeamOK] [Epoch]

private def stamp2 (z z' : Zone) := if z = z' then stamp z else 0

private lemma stamp_swap (z z' : Zone) : stamp2 z z' = stamp2 z' z := by
  by_cases h : z = z'
  · rw [h]
  simp [stamp2, h, Ne.symm h]

private lemma stamp_forward {z z' : Zone} (h : z.To z') :
    stamp2 z z' = stamp z := by
  unfold stamp2
  split
  · rfl
  rename_i he
  cases z
  case send => exact (he (Eq.symm h)).elim
  all_goals rfl

private lemma upper (z : Zone) (P : Prop) {t : ℝ} (ht : 0.6 ≤ t) :
    profile z P t = stamp z := by
  cases z
  case send => exact send_on fun _ => le_trans (by norm_num) ht
  case bus =>
    rw [profile, booth, rising_zero (neg_le_neg ht), mul_zero]
    rfl
  all_goals rfl

private lemma lower (z z' : Zone) {t : ℝ} (ht : t ≤ -0.6) :
    profile z (z' ≠ z) t = stamp2 z z' := by
  cases z
  case send i =>
    rw [profile, stamp2, stamp]
    by_cases h : z' = .send i
    · rw [ite_eq_right (not_not.mpr h), ite_eq_left h.symm]
    · rw [ite_eq_left h, rising_zero ht, ite_eq_right (Ne.symm h)]
  case bus => simp [profile, booth, stamp2, stamp, rising_zero ht]
  all_goals simp [profile, stamp2, stamp]

end

omit [BeamOK] in
private lemma stamp_leg [Cur] {c : Cell} (h : c.leg ≠ none) (x : X 4) :
    c.elMask x = stamp c.zone := ite_eq_right h

/-- Agreement across an edge. On the interaction side, late or early
profile; on the leg, constant stamp. The early case is the only one
where zones might differ; that case uses edge discipline. -/
private lemma forward
    (hp : Ev (c.Has p)) (hp' : Ev (d.Has p))
    (hx : Near c p x) (hy : Near d p x)
    (he : Ev (¬ c.Exits ∧ c.next (c.slot p) = d)) :
    Ev (c.elMask x = stamp2 c.zone d.zone ∧ d.elMask x = stamp2 d.zone c.zone) := by
  have he' : Ev (Edge c (c.slot p) d (c.nextSlot (c.slot p))) := by
    evt [hp, he, cellNet] with hp0 h0 net
    rw [← h0.2]
    exact hp0.ok.forward h0.1 hp0.slot
  have hz := edge_zone he'
  have hc : Ev (c.hi = d.lo ∧ c.tube p = d.tube p) := by
    evt [hp, he', cellNet] with hp0 h0 net
    have h := h0.tube
    rw [← h0.port, hp0.port] at h
    exact ⟨h0.hi, h⟩
  by_cases hl : Ev (c.leg = none)
  · have ht := view_clock hl (hx.view hp) hp
    have hd := hy.window.during le_rfl
    evt [hc, hl, he, he', ht, hd]
    rw [During, ← hc.1, ← hc.2, ht, hi, hl] at hd
    have hlate : 0.6 ≤ pulse c x := (le_div_iff₀ cut_pos).mpr (by linarith only [hd, cut_pos])
    have hz' : d.zone = c.zone := by rw [← he.2, next, hl]; rfl
    rw [stamp_leg (he'.alternating.mp hl), elMask, activation, ite_eq_left hl, upper _ _ hlate,
      hz', stamp2, ite_eq_left rfl]
    exact ⟨rfl, rfl⟩
  · have hcleg := Ev.not_iff.mpr hl
    have hdleg : Ev (d.leg = none) := by
      evt [hcleg, he']
      exact not_not.mp (mt he'.alternating.mpr hcleg)
    have ht := view_clock hdleg (hy.view hp') hp'
    have hd := hx.window.during le_rfl
    have hmask := track hdleg hp' hy
    evt [hc, hdleg, ht, hd, he, hp, hz, hcleg, hmask]
    have hb := hd.2
    rw [hc.2, hc.1, ht, lo, ite_eq_left hdleg] at hb
    have hearly : pulse d x ≤ -0.6 := (div_le_iff₀ cut_pos).mpr (by linarith only [hb, cut_pos])
    obtain ⟨hflight, _⟩ := flight_of_leg (hp.leg hcleg) he.1
    have hzone : (flight p 0).zone = c.zone := by rw [hflight]; rfl
    exact ⟨(stamp_leg hcleg x).trans (stamp_forward hz).symm,
      by rw [hmask, hzone]; exact lower _ _ hearly⟩

private lemma at_overlap (hc : (view c).has x) (hd : (view d).has x)
    (hne : Ev (c ≠ d)) :
    Ev (c.elMask x = stamp2 c.zone d.zone) := by
  obtain ⟨p, hp, hx⟩ := hc
  obtain ⟨q, hq, hy⟩ := hd
  have h := SceneOK.overlap (ok_of_has hp) (ok_of_has hq) hne hp hq
    (hx.aperture (by norm_num)) (hy.aperture (by norm_num))
  obtain ⟨hpq, he⟩ := Ev.and_iff.mp h
  unfold Near at hy
  evrw [← hpq] at hq
  evrw [← hpq] at hy
  evrw [← hpq] at he
  rcases Ev.or_iff.mp he with he|he
  · exact (Ev.and_iff.mp (forward hp hq hx hy he)).1
  · exact (Ev.and_iff.mp (forward hq hp hy hx he)).2

-- end internal

theorem elMask_overlap (hc : (view c).has x) (hd : (view d).has x) :
    Ev (c.elMask x = d.elMask x) := /-impl-/ by
  by_cases he : Ev (c = d)
  · evt [he]; rw [he]
  have hne := Ev.not_iff.mpr he
  evt [at_overlap hc hd hne, at_overlap hd hc (by evt [hne]; exact Ne.symm hne)]
    with h1 h2
  rw [h1, h2, stamp_swap]

theorem elMask_overlap_zero (hc : (view c).has x) (hd : (view d).has x)
    (hne : Ev (c ≠ d))
    (hoff : Ev (c.zone = d.zone → ∀ i, c.zone ≠ .send i)) :
    Ev (c.elMask x = 0) := /-impl-/ by
  evt [at_overlap hc hd hne, hoff] with hm hoff'
  rw [hm, stamp2]
  split
  · rename_i he
    have h := hoff' he
    cases hz : c.zone
    case send i => exact (h i hz).elim
    all_goals rfl
  · rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
