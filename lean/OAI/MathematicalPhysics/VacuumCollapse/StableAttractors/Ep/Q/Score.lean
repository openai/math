module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Field
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamSeries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll

/-!
# Launch by Fourier series

Internal file.

Here we make the music (`song`) for either launch of a session. We
start with its payload. Take the associated field on the slice,
cut off to the flight tube, demodulate at the central momentum.
Periodize this compactly supported envelope and encode by Fourier
series, truncated; shift frequencies back up. The result is `song`.

* `Cell.zone`, `.core`: within symbol analysis zone (`Aim`) at launch.
* `Music`: Fourier estimates. `Score.valid`: valid song.
* `Score.Tab.inner`, `.outer`: to apply a good symbol (`Tab`) to
  the song (`play`), we can instead, up to negligible error,
  simply apply that symbol (via `T`) to the payload. Proof by
  stencil plane law and locality.

Thus the Cauchy matching problem will admit a simple symbolic solution
(`Render`). The truncation to Fourier modes is used only at launch:
we do *not* bandlimit a solution throughout flight.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

set_option autoImplicit false

open scoped Price VDom

open Set PS Packet ER Fifth
open scoped Matrix.Norms.Elementwise
open scoped Accelerate FastAdditive FastComplex EstAuto MatrixEst MatrixEntries Auto

attribute [-instance] instTopologicalSpaceMatrix

open Filter Topology

variable [Epoch]

variable {P : Probe} {prev : Bool} {x k : ℋ (X 3)} {w : ℋ Z3}
variable {ι : Type} [Fintype ι] {m n : ℝ}

/-! ## Budgets at launch -/

@[price_unfold] def capH := 0.001*α * q

section
variable [Ladder] [Ground]

omit [Ground] in
lemma retune {ξ : ℋ (X 3)} (hb : K.Bd q ξ)
    (hl : K.Lo q (-ξ 0)) (hk : K.Bd (-kCost) (k - ξ)) :
    Ev (-k 0 / -ξ 0 ∈ Icc (0.79 : ℝ) 1.21) ∧ K.Bd (-capH) (Aim.dir k - Aim.dir ξ) := by
  have hd : K.Bd (-kCost) (k 0 - ξ 0) := hk.coord 0
  have he : K.Lo q (-k 0) := by vdom [hd, hl]
  have d : K.Bd (-kCost - q) (-k 0 / -ξ 0 - 1) := by
    apply (hd.neg.div hl).congr
    evt [hl.ne_zero] with h
    rw [div_sub_one h, neg_sub_neg, neg_sub]
  constructor
  · simp only [mem_Icc]
    vdom [d]
  · apply Scale.Bd.congr (x := (-k 0)⁻¹ • ((k - ξ) - (-k 0 / -ξ 0 - 1) • ξ))
    · estonly [he, hk, d, hb]
    evt [he.ne_zero] with h
    rw [sub_smul, one_smul, sub_sub_sub_cancel_right, smul_sub, smul_smul, ← mul_div_assoc,
      inv_mul_cancel₀ h, one_div]
    rfl

lemma aim_band (hk : K.Bd (-kCost) (k - (aimQ P prev).ξ)) :
    Aim.Band (aimQ P prev) .Q k := by
  have aim := aims P prev
  have hb := ((launch P prev).safe.reg.center_mag (launch P prev).toLevel).1
  obtain ⟨r, b⟩ := retune hb aim.mag.2 hk
  exact ⟨r, b⟩

omit [Ladder] in
lemma center_small (P : Probe) (prev : Bool) :
    K.Bd (-(10*l)) ((route P).center (timeQ prev)).1 :=
  (aims P prev).where_.bd

lemma Cell.small (hw : Cell P (timeQ prev) w) : K.Bd (-0.8*l) w.1 := by
  vdom [hw.x, center_small P prev]

lemma Cell.zone (hw : Cell P (timeQ prev) w) : Aim.Zone (aimQ P prev) .Q w :=
  ⟨hw.small, aim_band hw.k⟩

lemma Cell.core (hw : Cell P (timeQ prev) w) : Aim.Core (aimQ P prev) .Q w :=
  ⟨hw.x.mono (by change _ ≤ _ * capH; price), hw.zone.2⟩

omit [Ground] in
lemma cap_le_costs (i : Fin 3 ⊕ Fin 3) : Tint.Q.cap i ≤ costs i := by
  cases i
  · change capH ≤ xCost; price
  · change capH - q ≤ kCost; price

end

/-! ## Small supported Fourier series -/

namespace Music
open scoped Est

open Torus
open scoped Real

/- If supported in unit ball, periodic extension agrees on
a margin beyond the fundamental cube. So we have estimates everywhere. -/

omit [Epoch] in
lemma on_home {f : X 3 → ℂ} (hf : ∀ x, 1 < ‖x‖ → f x = 0)
    (x : X 3) (hx : ‖x‖ < π + 1) : roll f x = f x := by
  rw [roll, tsum_eq_single 0, step_zero, add_zero]
  intro k hk
  apply hf
  have := norm_add_le (-x) (x + step k)
  rw [neg_add_cancel_left, norm_neg] at this
  linarith only [this, hx, norm_step_ge hk, Real.two_le_pi]

omit [Epoch] in
lemma roll_sym {f : ℋ (X 3 → ℂ)} (hf : Ev (∀ x, 1 < ‖x‖ → f x = 0))
    (hs : ∀ x : ℋ (X 3), K.Sym n m f x) (x : ℋ (X 3)) :
    K.Sym n m (roll f) x := by
  let k : ℋ (Torus.Z 3) := (existsUnique_cube x).choose
  have he : Ev ((fun y => f (y + step k)) =ᶠ[𝓝 x] roll f) := by
    evt [hf]
    have hk : ‖x + step k‖ < π + 1 :=
      (norm_le_of_mem_cube (existsUnique_cube x).choose_spec.1).trans_lt (by linarith only)
    filter_upwards [((continuous_id.add continuous_const).norm.continuousAt).eventually
      (gt_mem_nhds hk)] with y hy
    exact (on_home hf _ hy).symm.trans (per_roll _ _ k)
  exact (hs _).translate.congr (he.mono (fun e => e.symm))

@[price_unfold] def rate := 0.61*q
@[price_unfold] def spare := 0.01*q
abbrev Pitch := Torus.Z 3

lemma mode [Cur] (σ : Pitch) : σ ∈ Route.modes ↔ wt σ ≤ K.val ^ lens :=
  Finite.mem_toFinset _

lemma lat_bd {σ : ℋ Pitch} (h : Ev (σ ∈ Route.modes)) :
    K.Bd lens (lat σ) := by
  have h' : Ev (‖lat σ‖ ≤ K.val ^ lens) := by
    evt [h]
    rw [norm_lat]
    exact (norm_le_wt _).trans ((mode _).mp h)
  vdom [h']

variable [Ladder]

lemma card_bd : K.Bd 100 (Nat.cast (R := ℝ) Route.modes.card) := by
  have he : Ev ((Route.modes.card : ℝ) ∈ Icc 0 ((3 * K.val ^ lens) ^ 3)) := Ev.all
    ⟨Nat.cast_nonneg _, card_wt (Real.rpow_nonneg K.pos.le _) _ (fun _ => (mode _).mp)⟩
  have h : K.Bd 100 ((3 * K.val ^ lens) ^ 3) := by est
  vdom [he, h]

lemma enough : Ev (∀ σ : Pitch, ‖σ‖ ≤ K.val ^ spare * K.val ^ rate → σ ∈ Route.modes) := by
  have he : Ev ((↑(3 : ℕ) + 1 : ℝ) * (1 + K.val ^ spare * K.val ^ rate) ≤ K.val ^ lens) := by vdom
  evt [he]
  intro σ h
  exact (mode _).mpr ((wt_le_norm σ).trans (le_trans (by gcongr) he))

/-- Compact envelope of cost 1 and spatial slope `.61q`. -/
structure Tune (f : ℋ (X 3 → ℂ)) : Prop where
  home : Ev (∀ x, 1 < ‖x‖ → f x = 0)
  reg (x : ℋ (X 3)) : K.Sym rate 1 f x

variable {f : ℋ (X 3 → ℂ)}

omit [Ladder] in
lemma Tune.fc (h : Tune f) (σ : ℋ Pitch) : K.Bd 1 (fc (roll f) σ) := by
  apply Scale.Bd.of_dom
  simpa only [pow_zero, inv_one, mul_one] using dom_fc_decay _
    (Ev.all (fun _ => Real.rpow_pos_of_pos K.pos _))
    (Ev.all (per_roll _)) (roll_sym h.home h.reg) σ 0

/-- Through cutoff at `.63q`, series already accurate on launch patch.
Use rapid tail estimate with spare exponent of frequency `.01q`. -/
lemma Tune.series (h : Tune f) (hx : K.Bd (-0.8*l) x) :
    K.Negl (f x - ∑ σ ∈ Route.modes, Torus.wave (lat σ) x * Torus.fc (roll f) σ) := by
  have he : Ev (roll f x = f x) := by
    evt [h.home, show Ev (‖x‖ < 1) by vdom [hx]] with u y
    exact on_home u _ (by linarith only [y, Real.pi_pos])
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 + 3*rate - b) / spare)
  have hp := (div_lt_iff₀ (by price : 0 < spare)).mp hn
  have z := Torus.sym_tail (K.val ^ rate) (by vdom) (Ev.all (per_roll _))
    (roll_sym h.home h.reg) _ (Ev.all (Real.rpow_pos_of_pos K.pos _)) enough x n
  refine (Scale.Bd.of_dom (z.val.trans ?_)).congr (he.mono (fun e => congrArg (· - _) e))
  apply Scale.Bd.dom
  estonly [hp]

end Music

/-! ## The encoded envelope -/

namespace Score

section
variable [Cur] (P : Probe) (prev : Bool)

abbrev t := timeQ
abbrev ξ := (aimQ P prev).ξ
abbrev amp := ((route P).amplitude (t prev) : ℂ)
abbrev label := (route P).label (t prev)

/-- The envelope, already clipped and demodulated. -/
abbrev sheet := (route P).envelope (t prev) (payload P prev)

/-- The clipped payload. -/
def covered : PlaneV (Fin 2) := fun y => clip y • payload P prev y

lemma sheet_eq : sheet P prev = fun x =>
    amp P prev • osc ((route P).phi (X.cons (t prev) x) - x ⬝ᵥ ξ P prev) •
    covered P prev (label P prev x) := by
  funext x
  rw [Route.phi, Route.here, X.tail_cons, X.cons_zero]
  unfold sheet Route.envelope Route.out covered
  dsimp only
  rw [smul_smul (amp P prev), smul_comm (amp P prev * _),
    smul_smul, mul_comm (osc _), mul_assoc, osc_add]
  rfl

lemma sheet_fixed (w : Z3) : sheet P prev w.1 =
    (route P).fixed (t prev) (amp P prev) (ξ P prev) (covered P prev) w := by
  simp only [sheet_eq, Route.phi, Route.here, X.tail_cons, X.cons_zero,
    smul_smul, Route.fixed]

end

open Music
variable [Ladder]

lemma outside (h : ¬ Y.has (label P prev x)) : Ev (sheet P prev =ᶠ[𝓝 x] 0) := by
  evt [clip_outer h] with e
  have : ContinuousAt (label P prev) x := (Route.deriv_label ..).continuousAt
  filter_upwards [this.eventually e] with y hy
  change clip (label P prev y) = 0 at hy
  simp only [sheet_eq, covered, hy, zero_smul, smul_zero, Pi.zero_apply]

variable [Ground]

lemma amp_bd (P : Probe) (prev : Bool) : K.Bd 1 (amp P prev) :=
  (launch P prev).amplitude.kval.ofReal.mono (by price)

lemma covered_on (P : Probe) (prev : Bool) : Y.On 0 (covered P prev) := by
  intro y hy
  unfold covered
  estonly [clip_sym y, payload_on P prev y hy]

lemma right (P : Probe) (prev : Bool) (x : ℋ (X 3)) :
    Ev ((route P).x (t prev, label P prev x) = x) :=
  (launch P prev).safe.ok.mono (fun e => e.right _)

lemma reg (P : Probe) (prev : Bool) (x : ℋ (X 3)) : K.Sym rate 1 (sheet P prev) x := by
  by_cases h : Y.has (label P prev x)
  · simp only [sheet_eq]
    have c := (covered_on P prev).slow (launch P prev).safe h
    have ph := asym_base ((launch P prev).safe.phase h).envelope (right P prev x)
    have ha : K.Sym rate 1 (fun _ => amp P prev) x :=
      Gauge.Sym.const (amp_bd P prev).dom
    exact (ha.ksmul (ph.ksmul₀ (c.kcost (by price)))).kmono (by norm_num)
  · exact Gauge.Sym.zero.congr (outside h)

lemma tune (P : Probe) (prev : Bool) (i : Fin 2) : Tune (fun x => sheet P prev x i) where
  reg x := (reg P prev x).apply i
  home := by
    apply Ev.forall_iff.mpr
    intro x
    by_cases h : Y.has (label P prev x)
    · have hx := ((launch P prev).safe.cell h).small.congr (right P prev x)
      have he : Ev (‖x‖ ≤ 1) := by vdom [hx]
      exact he.mono (fun le lt => (not_lt_of_ge le lt).elim)
    · evt [outside h] with e
      rw [e.eq_of_nhds]
      exact fun _ => rfl

def note [Cur] (P : Probe) (prev : Bool) (σ : Pitch) :=
  (route P).note (t prev) (payload P prev) σ

lemma note_bd (P : Probe) (prev : Bool) (σ : ℋ Pitch) :
    K.Bd 1 (note P prev σ).2 :=
  Scale.Bd.pi (fun i => (tune P prev i).fc _)

lemma mem (n : ℋ Note) (hn : Ev (n ∈ song P prev)) :
    Aim.Band (aimQ P prev) .Q n.1 ∧ K.Bd 100 n.2 := by
  have he : Ev (∃ σ, σ ∈ Route.modes ∧ note P prev σ = n) :=
    hn.mono (fun h => Multiset.mem_map.mp h)
  obtain ⟨σ, e⟩ := Ev.exists_iff.mp he
  refine ⟨aim_band ?_, ((note_bd P prev σ).mono (by norm_num)).congr
    (e.mono (fun h => congrArg Prod.snd h.2))⟩
  apply ((lat_bd (e.mono (·.1))).mono (by price)).congr
  evt [e]
  rw [← e.2]
  exact (add_sub_cancel_left _ _).symm

/-- Song valid by frequency cut, mode count and Fourier coefficient estimates. -/
theorem valid (P : Probe) (prev : Bool) : Song.Valid (song P prev) (aimQ P prev) .Q where
  card := by simpa only [song, Route.encode, Multiset.card_map] using! card_bd
  band n h := (mem n h).1
  bound n h := (mem n h).2

/-! ## Song playback -/

lemma covered_close (P : Probe) (prev : Bool) : Silent Y (covered P prev - payload P prev) :=
  fun y hy => clip_close hy (payload_silent P prev y)

/-- A symbol to be played against the score. -/
def Tab (P : Probe) (prev : Bool) (m : ℝ) (a : ℋ (Sym3 ι (Fin 2))) : Prop :=
  ∀ w : ℋ Z3, Aim.Zone (aimQ P prev) .Q w → K.ASym Tint.Q.cap m a w

variable {a : ℋ (Sym3 ι (Fin 2))}

lemma Tab.stamp (h : Tab P prev m a) : Stamp P (t prev) m a :=
  fun _ hw => asym_mono (h _ hw.zone) cap_le_costs le_rfl

lemma box_zone (hx : K.Bd (-0.8*l) x) (hw : plan.inBox 0 (x, ξ P prev) w) :
    Aim.Zone (aimQ P prev) .Q w := by
  refine ⟨?_, aim_band (hw.snd.mono (by plan_price))⟩
  have : K.Bd (-0.8*l) (w.1 - x) := hw.fst.mono (by plan_price)
  vdom [hx, this]

lemma Tab.sheet_S (h : Tab P prev m a) (hx : K.Bd (-0.8*l) x) :
    plan.S 0 a (x, ξ P prev) xCost kCost m := by
  intro w hw
  have hh := asym_mono (h w (box_zone hx hw)) cap_le_costs le_rfl
  unfold Scale.ASym costs at hh
  rw [pair_pow] at hh
  exact hh

section
variable [Cur] (P : Probe) (prev : Bool)

def tunePlane (σ : Pitch) (w : Z3) :=
  plane (Torus.lat σ) w • (note P prev σ).2

def heard (a : Sym3 ι (Fin 2)) (σ : Pitch) (x : X 3) :=
  osc (x ⬝ᵥ Torus.lat σ) • (a (x, (note P prev σ).1)).mulVec (note P prev σ).2

/-- Apply the symbol by stencil, at fixed carrier. -/
def sample (a : Sym3 ι (Fin 2)) (x : X 3) :=
  plan.prod 1 a (fun w => sheet P prev w.1) (x, ξ P prev)

/-- Then remodulate. -/
def melody (a : Sym3 ι (Fin 2)) (x : X 3) :=
  osc (x ⬝ᵥ ξ P prev) • sample P prev a x

omit [Ladder] [Ground] [Fintype ι] in
lemma play (a : Sym3 ι (Fin 2)) (x : X 3) :
    (song P prev).play a x = osc (x ⬝ᵥ ξ P prev) • ∑ σ ∈ Route.modes, heard P prev a σ x := by
  rw [Song.play, song, Route.encode, Multiset.map_map, Finset.smul_sum]
  let step (σ : Pitch) :=
    osc (x ⬝ᵥ (note P prev σ).1) • (a (x, (note P prev σ).1)).mulVec (note P prev σ).2
  change ∑ σ ∈ Route.modes, step σ = _
  apply Finset.sum_congr rfl
  intro σ _
  rw [heard, smul_smul, osc_add, ← dotProduct_add]
  rfl

end

lemma series (P : Probe) (prev : Bool) (w : ℋ Z3) (hx : K.Bd (-0.8*l) w.1) :
    K.Negl (sheet P prev w.1 - ∑ σ ∈ Route.modes, tunePlane P prev σ w) := by
  intro m
  apply Scale.Bd.pi
  intro i
  apply ((tune P prev i).series hx m).congr
  apply Ev.all
  intro _
  rw [Pi.sub_apply, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Torus.wave, dotProduct_comm]
  rfl

namespace Tab
variable (h : Tab P prev m a) (hx : K.Bd (-0.8*l) x)
include h hx

lemma heard_correct {σ : ℋ Pitch} (hσ : Ev (σ ∈ Route.modes)) :
    K.Negl (plan.prod 1 a (tunePlane P prev σ) (x, ξ P prev) - heard P prev a σ x) := by
  simpa only [one_smul] using! (h.sheet_S hx).plane unit_small (by plan_price)
    (lat_bd hσ) (by plan_price) (note_bd P prev σ).modt

lemma sample_sum :
    K.Negl (sample P prev a x -
      ∑ σ ∈ Route.modes, plan.prod 1 a (tunePlane P prev σ) (x, ξ P prev)) := by
  simp only [← Plan.prod_sum_right]
  exact prod_congr_right (h.sheet_S hx) (fun _ hr => series _ _ _ (box_zone hx hr).1)

/-- Stencil meaning of playback: the result `melody` gives the playback up
to negligible. Indeed apply to the sheet's Fourier series and use plane
law (`heard_correct`) on each component. -/
lemma song_correct : K.Negl (melody P prev a x - (song P prev).play a x) := by
  simp only [melody, play]
  apply (Auto.osc_bd _).modt.smul_negl_sub
  apply (h.sample_sum hx).trans
  simp only [← Finset.sum_sub_distrib]
  exact Scale.Negl.hsum card_bd.modt (fun _ hσ => h.heard_correct hx hσ)

/-- Off tube the stencil product vanishes (support). -/
lemma outer (hout : ¬ Y.has (label P prev x)) : K.Negl ((song P prev).play a x) := by
  have silent (w : ℋ Z3) (hw : plan.inBox 0 (x, ξ P prev) w) :
      K.Negl (sheet P prev w.1 - 0) := by
    have hd : ¬ Y.has (label P prev w.1) := by
      intro hy
      apply hout
      refine (launch P prev).safe.label_near hy ?_
      apply (hw.fst.mono (by plan_price)).neg.congr
      evt [right P prev w.1] with e
      rw [e, neg_sub]
    exact Scale.Negl.zero.congr ((outside hd).mono (fun e => by rw [e.eq_of_nhds]; simp))
  have hs : K.Negl (sample P prev a x) := by
    simpa only [Plan.prod_zero_right, sub_zero] using! prod_congr_right
      (f := fun w => sheet P prev w.1) (g := fun _ => 0) (h.sheet_S hx)
      (fun _ hr => silent _ hr)
  have hm : K.Negl (melody P prev a x) := (Auto.osc_bd _).modt.smul_negl hs
  vdom [hm, h.song_correct hx]

end Tab

/-- Inside tube translate stencil at fixed carrier to action on profile. -/
lemma through (hy : Y.has (label P prev x)) (h : Tab P prev m a) :
    K.Negl (melody P prev a x -
      (route P).out (t prev) ((route P).T (t prev) a (covered P prev)) x) := by
  have st := (launch P prev).safe
  have hk := (st.phase hy).close
  have e := (covered_on P prev).fixed (k := ξ P prev) h.stamp st hy
    (hk.mono (by price)) (amp_bd P prev).modt
  refine ((Auto.osc_bd (x ⬝ᵥ ξ P prev)).modt.smul_negl_sub e).congr ?_
  evt []
  simp only [melody, sample, sheet_fixed, Route.fixed, Route.out]
  rw [smul_smul (osc _) (_ * _), mul_left_comm (osc _), osc_add, add_sub_cancel]
  rfl

/-- Thus we can apply symbol `a` directly to the profile (`u` agrees up to
negligible with action on payload) and then take associated field. -/
lemma Tab.inner {u : ℋ (PlaneV ι)} (h : Tab P prev m a)
    (hx : K.Bd (-0.8*l) x) (hy : Y.has (label P prev x))
    (he : Silent Y (u - (route P).T (t prev) a (payload P prev))) :
    K.Negl ((route P).out (t prev) u x - (song P prev).play a x) := by
  have ec := (covered_close P prev).T h.stamp.bound (launch P prev).safe _ hy
  simp only [Route.T_sub, Pi.sub_apply] at ec
  have eu : K.Negl (u (label P prev x) -
      (route P).T (t prev) a (covered P prev) (label P prev x)) :=
    Scale.Negl.trans (he _ hy) ec.symm
  refine Scale.Negl.trans ?_ ((through hy h).symm.trans (h.song_correct hx))
  exact ((amp_bd P prev).mul (Auto.osc_bd _)).modt.smul_negl_sub eu

end Score

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q
