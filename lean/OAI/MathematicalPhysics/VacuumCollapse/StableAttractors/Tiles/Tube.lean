module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Rows

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymLength
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.GeoAtlasAppendEquiv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fold
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Glaze
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice

/-!
# Propagated test symbols on phase tubes

Here we build a positive symbol detecting
an arbitrary set of terminal tiles, transported along short Hamiltonian
segments. This is our energy test; for its quantization, use in the
energy estimate and consequences for tile propagation see Broadcast.

* Background: Paths (zone, triangular blocks and pricing hypotheses);
  Short (ray geometry and symbol bounds); Station (tiles);
  Rows (pointwise geometry and tones).
* Set up: get the `Board` facts from `Mild` and `Frame.Good`.
  `Sight`: choose sign, block, target set. Use `Clear` (targets in seam mask).
* Test pattern: on a tube around targets, glaze the terminal block
  energy (`label`; `majorize`, `upper`). Periodize.
* Propagate: pull back the pattern in phase, conjugating by the appropriate
  sign transport with a terminal frequency weight. Main def `Sight.test`.
* Consequences: `transported`, symbol estimates (`test_sym`), vanishing
  off slightly larger tube (even locally across tile width: `quiet`),
  quantitative positivity within the tube (`test_strict`).
* Endpoint pricing: `target` (dominates mass matrix at terminal
  targets), `real_price` (fits offered price on incoming tiles).

## Spectral and endpoint estimates
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance Price

open Fourth.Ultra Wave.Semi Filter Topology
open Ray (freq)
open scoped Real Matrix Matrix.Norms.Elementwise
attribute [local instance 2000] StableAttractors.Tiles.matSpace

variable {k : Scale} {v : ℝ} {ι : Type} [Fintype ι]
local notation "P[" x "]" => (v ^ (x : ℝ))
local notation "K[" x "]" => (k.val ^ (x : ℝ))

/-! ### Encoding -/

def code (z : Phase) : X 7 :=
  X.consEquiv 6 (lf z, X.appendEquiv 3 3 (Ray.dir z))

lemma code_dist (z w : Phase) : dist (code z) (code w) = gap z w := by
  rw [code, code, LinearIsometryEquiv.dist_map, Prod.dist_eq]
  dsimp only
  rw [LinearIsometryEquiv.dist_map, Real.dist_eq, max_comm]
  rfl

structure Spectral {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
    (g : Gauge) (f : ℋ (E → Phase)) (x : ℋ E) (c : ℋ (I → ℝ)) : Prop where
  pos : Ev (0 < freq (f x))
  position : g.Drift ⊤ (fun y => (f y).1) x c 1
  freqVec : g.Drift ⊤ (fun y => (f y).2) x c (freq (f x))

section Spectral
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
  {g : Gauge} {x : ℋ E} {c : ℋ (I → ℝ)} {f : ℋ (E → Phase)}

lemma Spectral.vec (h : Spectral g f x c) :
    g.Sym ⊤ (fun y => (f y).2) x c (freq (f x)) :=
  h.freqVec.sym (.of_le (Ev.all ((norm_le_len _).trans (le_abs_self _))))

lemma Spectral.rate (h : Spectral g f x c) :
    g.Sym ⊤ (fun y => freq (f y)) x c (freq (f x)) :=
  h.freqVec.length .refl h.pos

lemma Spectral.descriptor (h : Spectral g f x c) :
    g.Drift ⊤ (fun y => code (f y)) x c 1 := by
  have p := h.pos.mono fun h => h.ne'
  have v : g.Sym ⊤ (fun y => (freq (f y))⁻¹ • (f y).2) x c 1 :=
    ((h.rate.inv (by dominance only) p).smul h.vec).mono (by dominance only)
  exact ((h.rate.drift.log .refl p).prodMk
    ((h.position.prodMk v.drift).clm
      (X.appendEquiv 3 3).toLinearIsometry.toContinuousLinearMap)).clm
      (X.consEquiv 6).toLinearIsometry.toContinuousLinearMap

lemma to_spectral {r : ℋ ℝ}
    (h : g.Drift ⊤ (fun y => Ray.dil r⁻¹ (f y)) x c 1)
    (hr : Ev (r ≠ 0)) (hp : Ev (0 < freq (f x))) (hd : g.Dom r (freq (f x))) :
    Spectral g f x c := by
  refine ⟨hp, h.fst, ((dscale h.snd r).mono (by dominance only [hd])).congr ?_⟩
  evt [hr] with hr
  exact Eventually.of_forall fun _ => (smul_inv_smul₀ hr _).symm

end Spectral

section
variable [DecidableEq ι]

lemma short_cost {T t : ℋ ℝ} (h : Ev (Short k.val T t)) :
    k.Bd (-1) (T-t) := by
  unfold Short at h
  dominance only [h]

lemma Stride.ratio {v : ℝ} {s : Setup ι} (hs : Stride v s)
    (hv : v ^ (-0.9:ℝ) ≤ 1/2)
    (e : Bool) {x : Node} {T : ℝ} (h : Short v T x.1) (hz : 0 < freq x.2) :
    freq x.2 / 2 ≤ freq (endpoint s e T x) ∧ freq (endpoint s e T x) ≤ 2 * freq x.2 := by
  unfold endpoint
  price only [hv, hz, (hs.step e _ _ _ hz (le_of_lt h)).2.1]

variable {s : ℋ (Setup ι)} {x : ℋ Node} {T : ℋ ℝ}

lemma input_spec (hz : Ev (0 < freq x.2)) :
    Spectral k.g (fun y => y.2) x (fineCap K[0.006] (freq x.2)) := by
  have p := hz.mono fun h => h.ne'
  refine to_spectral ?_ p hz .refl
  exact (compressed p (by dominance only)).snd.mono (by dominance only)

lemma end_ratio (hs : Mild k δ s) (e : Bool)
    (h : Ev (Short k.val T x.1)) (hz : Ev (0 < freq x.2)) :
    Ev (freq x.2 / 2 ≤ freq (endpoint s e T x)) ∧
      Ev (freq (endpoint s e T x) ≤ 2 * freq x.2) := by
  have sm : Ev (K[-0.9] ≤ 1/2) := by dominance only
  apply Ev.and_iff.mp
  evt [stride hs, sm, h, hz] with hs sm h hz
  exact hs.ratio sm e h hz

lemma end_spec (hs : Mild k δ s) (e : Bool)
    (h : Ev (Short k.val T x.1)) (hz : Ev (0 < freq x.2)) :
    Spectral k.g (endpoint s e T) x (fineCap K[0.006] (freq x.2)) := by
  have r := (end_ratio hs e h hz).1
  refine to_spectral (short_flight hs e hz (short_cost h)).1.fst
    (hz.mono fun h => h.ne') ?_ (by dominance only [hz, r])
  evt [hz, r] with hz r
  price only [hz, r]

lemma transfer_sym (hs : Mild k δ s) (e : Bool)
    (h : Ev (Short k.val T x.1)) (hz : Ev (0 < freq x.2)) :
    k.g.Sym ⊤ (fun y => transfer s e y.1 T y.2) x (fineCap K[0.006] (freq x.2)) 1 := by
  obtain ⟨a, b⟩ := short_flight hs e hz (short_cost h)
  refine a.snd.sym ?_
  have w : k.g.Dom (transfer s e x.1 T x.2 - 1) K[-0.99] :=
    b.dom.clm (.snd ..)
  change k.g.Dom (transfer s e x.1 T x.2) 1
  dominance only [w]

lemma end_slow (hs : Mild k δ s) (e : Bool)
    {t : ℋ ℝ} (h : Ev (Short k.val T t)) (p : ℋ (X 3)) (hp : Ev (0 < len p)) :
    Ev (Slow k.val (fun y => code (endpoint s e T (t, y, p)))) := by
  apply slow
  intro y
  have f := (end_spec hs e (x := (t, y, p)) h hp).descriptor
  have d : k.g.Drift ⊤ (fun x => x) y (fun _ => K[0.006]) K[-0.006] :=
    drift_id fun _ => by dominance only
  have fit : k.g.Fits ⊤ (fun x => (t, x, p)) y (fun _ => K[0.006])
      (fineCap K[0.006] (len p)) :=
    .prodMk (.const t) (.prodMk (d.fits (fun _ => by dominance only)) (.const p))
  exact (fit.postDrift f).mono (by dominance only)

end

/-! ## Tone and transport

For half-density amplitudes at high frequency, displacement `transfer`
conjugates to sign transport `signal` via a scalar `anchor`: multiply
displacements by the half-gap and the level weight (up to constant).
With the symbol formulas in Wave.Transport, here `signal_deriv` verifies the instantaneous
generator in terms of the Riccati symbol `beta`.

Further, we want to measure final energy with a scalar weight:
multiply final sign amplitudes by (end frequency)ⁿ / (end anchor)
so the block estimate as applied to displacements will incur exactly a
frequency ratio power. Thus the gain from an intermediate sign amplitude
to the final weighted one is tone times displacement transport, where
`tone` = (end frequency)ⁿ / (current anchor).
-/

section
variable {s : Setup ι}

lemma Large.base_pos (hv : Large v) : 0 < base v :=
  Real.rpow_pos_of_pos hv.pos _

lemma Large.lam_pos (hv : Large v) (z) : 0 < lam v z := Torus.brR_pos hv.base_pos _

lemma High.freq_pos {z} (h : High v z) (hv : Large v) : 0 < freq z :=
  (mul_pos (by norm_num) hv.base_pos).trans_le h

lemma Calm.gap_pos (h : Calm s) {x : Node} (hx : 0 < freq x.2) :
    0 < semigap v s x ∧
      0 < ((eqn s).prin (Ray.event x.1 x.2)).quad x.2.2 ∧
      ((eqn s).prin (Ray.event x.1 x.2)).quad x.2.2 ≤ semigap v s x ^ 2 := by
  have hp := (h.good (Ray.event x.1 x.2) (Set.mem_univ _)).2 _ (Ray.freq_pos.mp hx)
  have hm : 0 ≤ Wave.Ric.mass (base v) x.2.2 :=
    mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _)
  dsimp [semigap, Wave.Ric.gap]
  exact ⟨Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg hp hm), hp,
    (le_add_of_nonneg_right hm).trans (Real.sq_sqrt (add_nonneg hp.le hm)).ge⟩

lemma Calm.anchor_pos (h : Calm s) (hv : Large v) (n : ℕ) {x : Node} (hx : 0 < freq x.2) :
    0 < anchor v n s x :=
  mul_pos (h.gap_pos hx).1 (Real.rpow_pos_of_pos (hv.lam_pos _) _)

end

section
variable {s : ℋ (Setup ι)} {x : ℋ Node}

lemma lam_freq {z : ℋ Phase} (hz : Ev (High k.val z)) :
    Ev (0 < freq z) ∧ Ev (freq z ≤ lam k.val z) ∧ Ev (lam k.val z ≤ 2 * freq z) := by
  rw [← Ev.and_iff, ← Ev.and_iff]
  evt [hz, large k] with hz hv
  refine ⟨hz.freq_pos hv, Torus.len_le_brR .., (Torus.brR_le ..).trans ?_⟩
  change |base k.val| + freq z ≤ _
  unfold High at hz
  price only [hz, hv.base_pos]

lemma semigap_dom (hs : Mild k δ s) (hx : Ev (High k.val x.2)) :
    Ev (0 < semigap k.val s x) ∧
      k.g.Dom (semigap k.val s x) (K[0.001] * freq x.2) ∧
      k.g.Dom (freq x.2) (K[0.001] * semigap k.val s x) := by
  let q : ℋ ℝ := ((eqn s).prin (Ray.event x.1 x.2)).quad x.2.2
  have h : Ev (0 < semigap k.val s x ∧ 0 < q ∧ q ≤ semigap k.val s x ^ 2) := by
    evt [(backdrop hs).reg, hx, large k] with h hx hv
    exact Calm.gap_pos h (hx.freq_pos hv)
  obtain ⟨a, b⟩ := Ev.and_iff.mp h
  obtain ⟨b, c⟩ := Ev.and_iff.mp b
  refine ⟨a, ?_, ?_⟩
  · have d : k.g.Dom (semigap k.val s x) (K[0.001] * lam k.val x.2) :=
      ((backdrop hs).gap_sym x.1 x.2).val
    obtain ⟨p, l, r⟩ := lam_freq hx
    dominance only [p, l, r, d]
  · have d : k.g.Dom (‖x.2.2‖^2) (K[1 / 10^7] * q) := (backdrop hs).gap _ _

    have lb : Ev (|freq x.2| ≤ Real.sqrt (Fintype.card (Fin 3)) * ‖x.2.2‖) :=
      Ev.all (by intro; rw [abs_of_nonneg (show 0 ≤ freq x.2 from len_nonneg _)]; exact len_le _)
    dominance only [d, b, c, lb]

lemma semigap_sym (hs : Mild k δ s) (hx : Ev (High k.val x.2)) :
    k.g.Sym ⊤ (semigap k.val s) x (fineCap K[0.006] (freq x.2)) (semigap k.val s x) := by
  have g : k.g.Drift ⊤ (semigap k.val s) x
      (fineCap K[0.001] (lam k.val x.2)) (K[0.001] * lam k.val x.2) :=
    ((backdrop hs).gap_sym x.1 x.2).drift
  obtain ⟨p, l, r⟩ := lam_freq hx
  refine (g.reprice ?_ ?_).sym .refl <;> rintro (_|_|_) <;> dsimp [fineCap]
  all_goals dominance only [p, l, r, (semigap_dom hs hx).2.2]

lemma lam_sym (hx : Ev (High k.val x.2)) :
    k.g.Sym ⊤ (fun y => lam k.val y.2) x (fineCap K[0.006] (freq x.2)) (lam k.val x.2) := by
  obtain ⟨p, l, -⟩ := lam_freq hx
  have b : k.g.Dom (base k.val) (freq x.2) :=
    .of_le (by
      evt [hx, large k] with hx hv
      unfold High at hx
      price only [hx, hv.base_pos])
  have h := ((Gauge.Sym.const b).prodMk (input_spec (k := k) p).vec).clm
    (X.consEquiv 3).toLinearIsometry.toContinuousLinearMap
  simp only [lam, Torus.brR_cons]
  apply h.drift.length
  · simpa only [lam, Torus.brR_cons] using! (show k.g.Dom (freq x.2) (lam k.val x.2) by dominance only [p, l])
  · evt [large k] with hv
    simpa only [lam, Torus.brR_cons] using! hv.lam_pos x.2

lemma anchor_sym (hs : Mild k δ s) (n : ℕ) (hx : Ev (High k.val x.2)) :
    k.g.Sym ⊤ (anchor k.val n s) x (fineCap K[0.006] (freq x.2)) (anchor k.val n s x) :=
  (semigap_sym hs hx).mul ((lam_sym hx).drift.rpow .refl
    ((large k).mono fun h => h.lam_pos _) _)

variable [DecidableEq ι] {T : ℋ ℝ}

/-- On the high band, for a short time, the discrepancy between
the price frequency factor and the anchor is elliptic order zero. -/
lemma tone_est (hs : Mild k δ s) (n : ℕ) (e : Bool) (ht : Ev (Short k.val T x.1))
    (hx : Ev (High k.val x.2)) :
    k.g.Sym ⊤ (fun y => tone k.val n s y (endpoint s e T y)) x
        (fineCap K[0.006] (freq x.2)) K[0.001] ∧
      Ev (tone k.val n s x (endpoint s e T x) ∈ Set.Icc K[-0.01] K[0.01]) := by
  obtain ⟨p, l, r⟩ := lam_freq hx
  have f := end_spec hs e ht p
  obtain ⟨a, b⟩ := end_ratio hs e ht p
  obtain ⟨g, t, u⟩ := semigap_dom hs hx
  have ua : Ev (anchor k.val n s x ≠ 0) := by
    evt [(backdrop hs).reg, p, large k] with h p hv
    exact (Calm.anchor_pos h hv n p).ne'
  have hf := f.rate.drift.rpow .refl f.pos (n : ℝ)
  refine ⟨(hf.div (anchor_sym hs n hx) (by dominance only) ua).mono ?_, ?_⟩
  · unfold anchor shiftLevel
    dominance only [p, l, r, a, b, g, u]
  simp only [Set.mem_Icc]
  unfold tone anchor shiftLevel
  exact Ev.and (by dominance only [p, l, r, a, g, t]) (by dominance only [p, l, r, a, b, g, u])

end

/-! ### Ray derivative of the anchor -/

section
variable [DecidableEq ι]
@[expose] public def pitch (v : ℝ) (s : Setup ι) (e : Bool) := Wave.Ric.p (base v) (eqn s) e

@[expose] public def beta (v : ℝ) (n : ℕ) (s : Setup ι) (e : Bool) :=
  Wave.Ric.beta (base v) (eqn s) (shiftLevel n) e

variable {n : ℕ} {s : Setup ι} {e : Bool} {x : Node}

omit [DecidableEq ι] in
lemma High.pitch_agree (hv : Large v) (hx : High v x.2) :
    Ray.hamil (pitch v s e x.1) x.2 = wind s e x := by
  have p : 2 * base v < freq x.2 :=
    lt_of_lt_of_le (by price only [hv.base_pos]) hx
  have h : pitch v s e x.1 =ᶠ[𝓝 x.2] Wave.ham (eqn s).prin e x.1 := by
    filter_upwards [(Ray.freq_reg (Ray.freq_pos.mp (hx.freq_pos hv))).continuousAt.eventually
      (lt_mem_nhds p)] with z hz
    exact Wave.Ric.p_high hv.base_pos hz
  exact Prod.ext (funext (fun i => pd_congr (Sum.inr i) h))
    (funext (fun i => congrArg Neg.neg (pd_congr (Sum.inl i) h)))

lemma lam_deriv (hv : Large v) {t : ℝ} {z : ℝ → Phase} {d}
    (h : HasDerivAt z d t) :
    HasDerivAt (fun r => lam v (z r)) ((z t).2 ⬝ᵥ d.2 / lam v (z t)) t := by
  have hc : HasDerivAt (fun r => X.cons (base v) (z r).2) (X.cons 0 d.2) t :=
    (X.consEquiv 3).toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (show HasDerivAt (fun r => (base v, (z r).2)) (0, d.2) t from
        ((hasDerivAt_const t _).prodMk h.snd))
  have p := hv.lam_pos (z t)
  simp only [lam, Torus.brR_cons] at p ⊢
  have d₁ := len_pos.mp p
  have h := (differentiableAt_len d₁).hasFDerivAt.comp_hasDerivAt t hc
  rwa [fderiv_len d₁, X.dot_cons, mul_zero, zero_add] at h

lemma pow_deriv {f : ℝ → ℝ} (hp : ∀ r, 0 < f r) {t d} (h : HasDerivAt f d t) (j : ℝ) :
    HasDerivAt (fun r => f r ^ j) (f t ^ j * (d/f t * j)) t := by
  simp only [Real.rpow_def_of_pos (hp _)]
  exact ((h.log (hp t).ne').mul_const j).exp

def traceRay (s : Setup ι) (e : Bool) (x : Node) (r : ℝ) : Node :=
  (r, flow s e x.1 r x.2)

omit [DecidableEq ι] in
lemma trace_self : traceRay s e x x.1 = x :=
  Prod.ext rfl (Wave.traj_self ..)

omit [DecidableEq ι] in
lemma trace_deriv (hs : Calm s) (hx : 0 < freq x.2) :
    HasDerivAt (traceRay s e x) (1, wind s e x) x.1 := by
  have d := (hs.track hx e x.1 x.1).toRayPath.deriv
  rw [Wave.traj_self] at d
  exact (hasDerivAt_id' x.1).prodMk d

lemma anchor_deriv (hv : Large v) (hs : Calm s)
    (ht : DifferentiableAt ℝ (semigap v s) x)
    (hx : High v x.2) (e : Bool) :
    ∃ a : ℝ,
      beta v n s e x.1 x.2 = Wave.bmat (eqn s) e x.1 x.2 + a • 1 ∧
      HasDerivAt (anchor v n s ∘ traceRay s e x) (anchor v n s x * a) x.1 := by
  have hz := hx.freq_pos hv
  have tr := hs.track hz e x.1 x.1
  have c := tr.c2 _ Set.left_mem_uIcc
  rw [Wave.traj_self] at c
  have c1 : CAt 1 _ _ := c.lower (by norm_num)
  have hg := hs.good (Ray.event x.1 x.2) (Set.mem_univ _)
  have hH : 2 * base v < freq x.2 :=
    lt_of_lt_of_le (by price only [hv.base_pos]) hx
  let R := traceRay s e x
  let w := wind s e x
  let d := fderiv ℝ (semigap v s) x (1, w)
  let m := x.2.2 ⬝ᵥ w.2
  let L := lam v x.2
  have hw : Ray.hamil (Wave.Ric.p (base v) (eqn s) e x.1) x.2 = w :=
    hx.pitch_agree hv
  refine ⟨d / semigap v s x + shiftLevel n * (m / L ^ 2), ?_, ?_⟩
  · rw [beta, Wave.Ric.beta_eq c1 hg hv.base_pos, Wave.Ric.B_high c1 hg hv.base_pos hH,
      Wave.Ric.brRate, hw]
    rfl
  have r : R x.1 = x := trace_self
  have dr : HasDerivAt R (1, w) x.1 := trace_deriv hs hz
  have dg : HasDerivAt (fun t => semigap v s (R t)) d x.1 :=
    (show HasFDerivAt (semigap v s) (fderiv ℝ (semigap v s) x) (R x.1) from
      r.symm ▸ ht.hasFDerivAt).comp_hasDerivAt _ dr
  have dt := pow_deriv (fun _ => hv.lam_pos _) (lam_deriv hv
    (show HasDerivAt (fun t => (R t).2) w x.1 from dr.snd)) (shiftLevel n)
  have D := dg.mul dt
  rw [r] at D
  refine D.congr_deriv ?_

  unfold anchor m L
  rw [mul_add, mul_right_comm (semigap v s x) _ (d / semigap v s x),
    mul_div_cancel₀ _ (hs.gap_pos hz).1.ne']
  ring

def signal (v : ℝ) (n : ℕ) (s : Setup ι) (e : Bool) (x : Node) (t : ℝ) :=
  (anchor v n s (traceRay s e x t) / anchor v n s x) • transfer s e x.1 t x.2

lemma signal_start (hv : Large v) (hs : Calm s) (hz : 0 < freq x.2) :
    signal v n s e x x.1 = 1 := by
  rw [signal, trace_self, div_self (hs.anchor_pos hv n hz).ne', one_smul, transfer,
    Wave.transport_self]

lemma signal_deriv (hv : Large v) (hs : Calm s)
    (ht : DifferentiableAt ℝ (semigap v s) x)
    (hx : High v x.2) :
    HasDerivAt (signal v n s e x) (beta v n s e x.1 x.2) x.1 := by
  have hz := hx.freq_pos hv
  obtain ⟨a, b, d⟩ := anchor_deriv (n := n) hv hs ht hx e
  have d' := ((d.div_const (anchor v n s x)).smul
    (hs.track hz e x.1 x.1).transport_deriv)
  simp only [Function.comp_apply, trace_self, Wave.transport_self, Wave.traj_self,
    mul_one, div_self (hs.anchor_pos hv n hz).ne', one_smul,
    mul_div_cancel_left₀ _ (hs.anchor_pos hv n hz).ne'] at d'
  rw [b]
  exact d'

omit [DecidableEq ι] in
lemma anchor_per (hs : Calm s) (m : Torus.Z 3) :
    anchor v n s (x.1, x.2.1 + Torus.step m, x.2.2) = anchor v n s x := by
  have hp : (eqn s).prin (Ray.event x.1 (x.2.1 + Torus.step m, x.2.2))
      = (eqn s).prin (Ray.event x.1 x.2) :=
    congrArg (fun c : Wave.Coeff ι => c.p) (hs.per x.1 (Set.mem_univ _) x.2.1 m)
  dsimp [anchor, semigap, Wave.Ric.gap]
  rw [hp]
  rfl

end

/-! ## Passing to pointwise facts -/

section
variable [DecidableEq ι]

lemma weather {s : ℋ (Setup ι)} (hs : Mild k δ s) : Ev (Weather k.val s) := by
  have hi := freq_of_tile (k := k) (x := 19000000) (y := 20000000)
    (by norm_num) (by norm_num)
  evt [stride hs, large k, hs.fits, quiet_slow hs.outlet, quiet_slow hs.inlet, hi]
    with a b c d e f
  exact ⟨a, b, c, d, e, fun h => f _ h.2⟩

public lemma board {s : ℋ (Setup ι)} {F : ℋ (Frame ι)}
    (hs : Mild k δ s) (hf : Ev (F.Good k.val s)) (n : ℕ) :
    Ev (Board k.val n s F) := by
  have b : Ev (∀ e T x, Short k.val T x.1 → High k.val x.2 →
      tone k.val n s x (endpoint s e T x) ∈ Set.Icc K[-0.01] K[0.01]) := by
    refine Ev.forall_finite.mpr fun e => ?_
    simp only [Ev.forall_iff, Ev.imp_iff]
    exact fun _ _ ht hx => (tone_est hs n e ht hx).2
  evt [weather hs, hf, mv_cost k ι, b] with w f m b
  exact ⟨w, f, m, b⟩

end

/-!
## Terminal test pattern

Smooth out the frame weight over a tube around specified output tiles.
We add a tiny identity matrix to ensure joint strict coercivity within
the tube and to dominate blending errors. Smaller smoothing radius than
tube radius. In compressed coordinates.
-/

lemma qval_add (M N : MatR ι) (u) : qval (M+N) u = qval M u + qval N u := by
  rw [qval, Matrix.add_mulVec, dotProduct_add]
  rfl

def evalQ (u : ι → ℝ) : MatR ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun M => qval M u, fun _ _ => qval_add ..⟩, fun _ _ => qval_smul ..⟩

lemma qval_sub (M N : MatR ι) (u) : qval (M-N) u = qval M u - qval N u :=
  map_sub (evalQ u) ..

lemma qval_zero (u : ι → ℝ) : qval 0 u = 0 :=
  map_zero (evalQ u)

variable [DecidableEq ι]

lemma qval_one (u : ι → ℝ) : qval 1 u = len u^2 := by
  rw [qval, Matrix.one_mulVec, len_sq_dot]

omit [DecidableEq ι] in
lemma qval_conj (M T : MatR ι) (u) :
    qval (Tᵀ * M * T) u = qval M (T *ᵥ u) := by
  rw [qval, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  rfl

variable {n : ℕ}

@[expose] public def Radius (v r : ℝ) := v ^ (-1600:ℝ) ≤ r ∧ r ≤ v ^ (-1300:ℝ)

/-- Settings for a test symbol. -/
public structure Sight (ι : Type) [Fintype ι] (v : ℝ) (n : ℕ) (e : Bool) where
  s : Setup ι
  F : Frame ι
  b : Block
  T : ℝ
  targets : Set (Index v)

section
variable {r : ℝ} {e : Bool}

public lemma Radius.pos (hr : Radius v r) (hv : Large v) : 0 < r :=
  (Real.rpow_pos_of_pos hv.pos _).trans_le hr.1

lemma Radius.three (hr : Radius v r) (hv : Large v) : 3*r ≤ P[-1200] := by
  price +logs only [hr.pos hv, hr.2, hv.1, hv.num 3]

namespace Sight
variable (S : Sight ι v n e)

@[expose] public def Near (r : ℝ) (z : Phase) :=
  ∃ i ∈ S.targets, gap z (spot i) ≤ r

def form := S.F.form e S.b S.T

def label (z : Phase) : MatR ι :=
  blockWeight v S.b • S.form z + P[-300] • 1

open Classical in
/-- Label from any target within 2r in compressed coordinates. -/
def raw (r : ℝ) (x : X 7) : MatR ι :=
  if h : ∃ i ∈ S.targets, dist x (code (spot i)) ≤ 2*r
  then S.label (spot h.choose)
  else 0

def glaze (r : ℝ) := Glaze.blend P[-1700] Set.univ (S.raw r)
def color (r : ℝ) (z : Phase) := S.glaze r (code z)

public structure Clear : Prop extends Board v n S.s S.F where
  targets : S.targets ⊆ keep v S.s S.T

lemma label_q (z : Phase) (u) :
    qval (S.label z) u =
      blockWeight v S.b * qval (S.form z) u + P[-300] * len u^2 := by
  rw [label, qval_add, qval_smul, qval_smul, qval_one]

namespace Clear
variable {S} (h : S.Clear)
include h

public lemma legal {i} (hi : i ∈ S.targets) : GoodAt v S.s S.T (spot i) := h.good (h.targets hi)

lemma positive {z} (hz : GoodAt v S.s S.T z) (u) :
    0 ≤ blockWeight v S.b * qval (S.form z) u :=
  mul_nonneg (zero_le_one.trans (h.large.block _).1) ((h.frame.forms e _ _ hz S.b).2.2 u)

lemma label_bd {i} (hi : i ∈ S.targets) : ‖S.label (spot i)‖ ≤ P[202] := by
  have hv := h.large
  have hp := hv.pos
  have bd : ‖S.form (spot i)‖ ≤ v := (h.frame.forms e _ _ (h.legal hi) S.b).1
  have b : |blockWeight v S.b| ≤ P[200] := by price only [hv.block S.b]
  refine (norm_add_le _ _).trans ?_
  have idn : ‖(1 : MatR ι)‖ ≤ v := by
    refine (Matrix.norm_le_iff zero_le_one |>.mpr ?_).trans hv.1.le
    intro i j
    rw [Matrix.one_apply]
    split <;> simp
  rw [norm_smul, norm_smul]
  refine (add_le_add (mul_le_mul b bd (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left idn (norm_nonneg _))).trans ?_
  have a : 2 * (P[200] * v) ≤ P[202] := by price +logs only [hv.1, hv.num 2]
  have c : ‖P[-300]‖ * v ≤ P[200] * v := by price +logs only [hv.1]
  price! only [a, c]

lemma raw_bd (r) (x) : ‖S.raw r x‖ ≤ P[202] := by
  unfold raw
  split
  · rename_i w
    exact h.label_bd w.choose_spec.1
  · rw [norm_zero]
    exact Real.rpow_nonneg h.large.pos.le _

lemma color_bd (r) (z) : ‖S.color r z‖ ≤ P[202] :=
  Glaze.blend_norm_le (Real.rpow_pos_of_pos h.large.pos _)
    (Real.rpow_nonneg h.large.pos.le _) (fun _ _ => h.raw_bd _ _) _

/-- The glazed value is in the local closed convex hull. We'll use:
* symmetry survives;
* zero beyond 3r;
* lower bounds within r;
* where the frame estimates apply, we can shift the comparison
  to the evaluation point (tube narrower than continuity radius).
-/
lemma hull {A : Set (MatR ι)} (hr : Radius v r) (z : Phase)
    (ha : Convex ℝ A) (hc : IsClosed A)
    (off : ¬S.Near r z → 0 ∈ A)
    (on : ∀ i ∈ S.targets, gap z (spot i) ≤ 3*r → S.label (spot i) ∈ A) :
    S.color r z ∈ A := by
  refine closedConvexHull_min ?_ ha hc (Glaze.blend_mem
    (Real.rpow_pos_of_pos h.large.pos _) (fun _ _ => h.raw_bd _ _) (Set.mem_univ _))
  rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
  have d : dist x (code z) ≤ r :=
    (Metric.mem_ball.mp hx).le.trans
      ((Real.rpow_le_rpow_of_exponent_le h.large.1.le (by norm_num)).trans hr.1)
  dsimp only [raw]
  split
  · rename_i w
    apply on w.choose w.choose_spec.1
    rw [← code_dist]
    exact (dist_triangle _ x _).trans
      ((add_le_add (by rwa [dist_comm]) w.choose_spec.2).trans
        (show r + 2 * r ≤ 3 * r by price only))
  · rename_i nw
    apply off
    rintro ⟨i, hi, g⟩
    rw [← code_dist] at g
    exact nw ⟨i, hi, (dist_triangle _ (code z) _).trans
      ((add_le_add d g).trans (by price only))⟩

lemma symm (hr : Radius v r) (z : Phase) :
    (S.color r z)ᵀ = S.color r z := by
  refine h.hull (A := {M | Mᵀ = M}) hr z ?_ ?_ (fun _ => rfl) ?_
  · intro M hm N hn a b _ _ _
    simp only [Set.mem_ofPred_eq] at hm hn ⊢
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, hm, hn]
  · exact isClosed_eq continuous_id.matrix_transpose continuous_id
  · intro i hi _
    have g : (S.form (spot i))ᵀ = S.form (spot i) := (h.frame.forms e _ _ (h.legal hi) S.b).2.1
    simp only [Set.mem_ofPred_eq, label, Matrix.transpose_add, Matrix.transpose_smul, g,
      Matrix.transpose_one]

lemma support (hr : Radius v r) {z : Phase} (hz : S.color r z ≠ 0) : S.Near (3*r) z := by
  by_contra hno
  exact hz (h.hull hr z (convex_singleton (0:MatR ι)) isClosed_singleton
    (fun _ => rfl) (fun i hi g => (hno ⟨i, hi, g⟩).elim))

lemma floor (hr : Radius v r) (z : Phase) (u) (c : ℝ)
    (off : ¬S.Near r z → c ≤ 0)
    (on : ∀ i ∈ S.targets, gap z (spot i) ≤ 3*r → c ≤ qval (S.label (spot i)) u) :
    c ≤ qval (S.color r z) u :=
  h.hull hr z (convex_halfSpace_ge (evalQ u).isLinear c)
    (isClosed_le continuous_const (evalQ u).continuous)
    (fun hz => (off hz).trans (map_zero (evalQ u)).ge) on

lemma strict (hr : Radius v r) {z : Phase} (hz : S.Near r z) (u) :
    P[-300] * len u ^ 2 ≤ qval (S.color r z) u := by
  refine h.floor hr z _ _ (fun h => (h hz).elim) (fun i hi _ => ?_)
  rw [label_q]
  exact le_add_of_nonneg_left (h.positive (h.legal hi) u)

lemma nonneg (hr : Radius v r) (z : Phase) (u) : 0 ≤ qval (S.color r z) u := by
  refine h.floor hr z _ _ (fun _ => le_rfl) (fun i hi _ => ?_)
  rw [label_q]
  exact add_nonneg (h.positive (h.legal hi) u)
    (mul_nonneg (Real.rpow_nonneg h.large.pos.le _) (sq_nonneg _))

lemma shift_bd (hr : Radius v r) {z : Phase} (hz : GoodAt v S.s S.T z)
    {i} (hi : i ∈ S.targets) (g : gap z (spot i) ≤ 3*r) (u) :
    blockWeight v S.b * qval (S.form z) u ≤ qval (S.label (spot i)) u ∧
    qval (S.label (spot i)) u ≤ blockWeight v S.b * qval (S.form z) u + P[-290] * len u ^ 2 := by
  have hv := h.large
  have p := hv.pos
  have f : ‖S.form z - S.form (spot i)‖ ≤ P[-1000] :=
    h.frame.close e _ _ _ hz (h.legal hi) (g.trans (hr.three hv)) S.b
  have d : |blockWeight v S.b * qval (S.form z - S.form (spot i)) u| ≤ P[-300] * len u ^ 2 := by
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans (hv.block _).1)]
    refine (mul_le_mul (hv.block _).2 (h.qval_bound _ _) (abs_nonneg _) (by positivity)).trans ?_
    price! +logs only [f, hv.1]
  rw [qval_sub] at d
  rw [label_q]
  have a : 2 * (P[-300] * len u ^ 2) ≤ P[-290] * len u ^ 2 := by
    price +logs only [hv.1, hv.num 2]
  price only [d, a]

lemma majorize (hr : Radius v r) {i} (hi : i ∈ S.targets) (u) :
    blockWeight v S.b * qval (S.form (spot i)) u ≤ qval (S.color r (spot i)) u := by
  refine h.floor hr _ _ _ ?_ (fun _ hj g => (h.shift_bd hr (h.legal hi) hj g u).1)
  intro hn
  exact (hn ⟨i, hi, by rw [← code_dist, dist_self]; exact (hr.pos h.large).le⟩).elim

lemma upper (hr : Radius v r) {z : Phase} (hz : GoodAt v S.s S.T z) (u) :
    qval (S.color r z) u ≤ blockWeight v S.b * qval (S.form z) u + P[-290] * len u ^ 2 := by
  refine h.hull hr z (convex_halfSpace_le (evalQ u).isLinear _)
    (isClosed_le (evalQ u).continuous continuous_const) ?_ (fun i hi g => (h.shift_bd hr hz hi g u).2)
  exact fun _ => (map_zero (evalQ u)).le.trans (add_nonneg (h.positive hz u)
    (mul_nonneg (Real.rpow_nonneg h.large.pos.le _) (sq_nonneg _)))

/-! ### Support and periodization

Within central cell no change, because of support margin. -/

lemma interior (hr : Radius v r) {z} (hz : S.color r z ≠ 0) :
    ‖z.1‖ < π - margin v / 2 := by
  obtain ⟨i, hi, g⟩ := h.support hr hz
  have m : 3*r < margin v / 2 :=
    (hr.three h.large).trans_lt (by unfold margin; price +logs only [h.large.1, h.large.num 2])
  have a : dist z.1 (spot i).1 < margin v / 2 :=
    (show dist z.1 (spot i).1 ≤ gap z (spot i) from
      le_trans (le_max_left _ _) (le_max_left _ _)).trans_lt (g.trans_lt m)
  rw [dist_eq_norm] at a
  price! only [a, norm_sub_norm_le z.1 (spot i).1, h.central (h.targets hi)]

lemma near_high {z} (hz : 0 < freq z) (hne : S.Near 1 z) :
    P[18000000] ≤ freq z := by
  obtain ⟨i, hi, g⟩ := hne
  have d : lf (spot i) ≤ lf z + 1 := by
    unfold gap at g
    price only [g]
  have hn := (h.legal hi).1
  have a : P[19000000] ≤ freq z * 4 := by
    calc
      _ ≤ freq (spot i) := h.high (h.targets hi)
      _ = _ := (Real.exp_log hn).symm
      _ ≤ _ := Real.exp_le_exp.mpr d
      _ ≤ _ := by
        rw [Real.exp_add, lf, Real.exp_log hz]
        apply mul_le_mul_of_nonneg_left _ hz.le
        price +logs only [exp_bound (le_refl (1/2)), show (4:ℝ) = 2^2 by norm_num]
  price +logs only [a, hz, h.large.1, h.large.num 4]

end Clear

omit [DecidableEq ι] in
lemma Near.mono {S : Sight ι v n e} {q z} (h : S.Near r z) (hr : r ≤ q) : S.Near q z := by
  obtain ⟨i, hi, g⟩ := h
  exact ⟨i, hi, g.trans hr⟩

open Torus

/-- Periodic test pattern. -/
def pattern (r : ℝ) (z : Phase) := S.color r (Fold.rep z.1, z.2)

lemma periodic (r) (x ξ) (j : Z 3) :
    S.pattern r (x + step j, ξ) = S.pattern r (x, ξ) := by
  simp only [pattern, Fold.per_rep x j]

namespace Clear
variable {S} (h : S.Clear)
include h

lemma padding : 0 < margin v / 2 := half_pos (Real.rpow_pos_of_pos h.large.pos _)

lemma unroll (hr : Radius v r) {z : Phase} (hz : ‖z.1‖ < π + margin v / 2) :
    S.pattern r z = S.color r z := by
  refine Fold.comp_rep_eq (c := 0) (f := fun y => S.color r (y, z.2)) h.padding ?_ hz.le
  exact fun _ hy => by_contra fun g => (h.interior hr g).not_ge hy.1

lemma germ (hr : Radius v r) (z : Phase) :
    S.pattern r =ᶠ[𝓝 z] fun y => S.color r (y.1 + step (Fold.wind z.1), y.2) := by
  have hz : ‖z.1 + step (Fold.wind z.1)‖ < π + margin v / 2 :=
    (norm_le_of_mem_cube (Fold.rep_mem z.1)).trans_lt (lt_add_of_pos_right _ h.padding)
  have c : Continuous (fun y : Phase => ‖y.1 + step (Fold.wind z.1)‖) := by fun_prop
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds hz)] with y hy
  exact (S.periodic r y.1 y.2 (Fold.wind z.1)).symm.trans (h.unroll hr hy)

lemma high_band (hr : Radius v r) {z} (hz : 0 < freq z) (hn : S.pattern r z ≠ 0) :
    P[18000000] ≤ freq z :=
  h.near_high (z := (Fold.rep z.1, z.2)) hz
    ((h.support hr hn).mono ((hr.three h.large).trans (by price +logs only [h.large.1])))
end Clear
end Sight
end

namespace Sight

variable {e : Bool} {S : ℋ (Sight ι k.val n e)} {r : ℋ ℝ}

lemma glaze_sym (h : Ev S.Clear) (x : ℋ (X 7)) :
    k.g.Sym ⊤ (S.glaze r) x (fun _ => K[-1700]⁻¹) K[202] := by
  apply Glaze.blend_sym _ (Ev.all (Real.rpow_pos_of_pos k.pos _)) _
  intro y _
  exact .of_le (h.mono fun h => (h.raw_bd _ _).trans (le_abs_self _))

lemma pattern_sym (hs : Mild k δ S.s) (h : Ev S.Clear)
    (hr : Ev (Radius k.val r)) (x : ℋ Node)
    (ht : Ev (Short k.val S.T x.1)) (hz : Ev (0 < freq x.2)) :
    k.g.Sym ⊤ (fun y => S.pattern r (endpoint S.s e S.T y))
      x (fineCap K[1800] (freq x.2)) K[202] := by
  let f : ℋ (Node → Phase) := endpoint S.s e S.T
  have spec : Spectral k.g f x (fineCap K[0.006] (freq x.2)) :=
    end_spec hs e ht hz
  let offset := fun [Cur] => Torus.step (Torus.Fold.wind (f x).1)
  have smooth : Ev (ContinuousAt f x) :=
    (spec.position.uc.prod spec.freqVec.uc).continuous
  have si : Spectral k.g (fun y => ((f y).1 + offset, (f y).2)) x
      (fineCap K[0.006] (freq x.2)) :=
    ⟨spec.pos, spec.position.add (.const _), spec.freqVec⟩
  have fit : k.g.Fits ⊤ (fun y => code ((f y).1 + offset, (f y).2)) x
      (fineCap K[1800] (freq x.2)) (fun _ => K[-1700]⁻¹) := by
    refine (si.descriptor.reprice (t := K[-1700]) ?_ ?_).fits (fun _ => by dominance only)
    all_goals rintro (_|_|_) <;> dsimp [fineCap] <;> dominance only
  refine (fit.postSym (glaze_sym (r := r) h _)).congr ?_
  evt [h, hr, smooth] with h hr c
  exact c.eventually (h.germ hr (f x))

end Sight

/-! ## Propagated test -/

namespace Sight
variable {e : Bool}

section
variable {r : ℝ} (S : Sight ι v n e)

public abbrev endpt := endpoint S.s e S.T
abbrev matrix (x : Node) := transfer S.s e x.1 S.T x.2
abbrev toneAt (x : Node) := tone v n S.s x (S.endpt x)

def gain (x : Node) := S.toneAt x • S.matrix x

open Classical in
/-- Test symbol on a propagation step. -/
public def test (r : ℝ) (x : Node) : MatR ι :=
  if 0 < freq x.2 then
    (S.gain x)ᵀ * S.pattern r (S.endpt x) * S.gain x
  else 0

variable {x : Node}

lemma test_high (hx : 0 < freq x.2) :
    S.test r x = (S.gain x)ᵀ * S.pattern r (S.endpt x) * S.gain x :=
  ite_eq_left hx

variable {S}
namespace Clear
variable (h : S.Clear)
include h

lemma end_pos (hx : 0 < freq x.2) : 0 < freq (S.endpt x) :=
  Ray.freq_pos.mpr (h.calm.track hx e x.1 S.T).toRayPath.end_ne

/-- Invariance in sign evolution. -/
lemma invariant (hx : 0 < freq x.2) (t : ℝ) :
    let U := signal v n S.s e x t
    Uᵀ * S.test r (traceRay S.s e x t) * U = S.test r x := by
  intro U
  let y := traceRay S.s e x t
  have tr := h.calm.track hx e x.1 t
  have tt := h.calm.track hx e x.1 S.T
  have hy : 0 < freq y.2 := Ray.freq_pos.mpr tr.toRayPath.end_ne
  have z : S.endpt y = S.endpt x := tr.toRayPath.traj_change tt.toRayPath
  have g : S.gain y * U = S.gain x := by
    have m : S.matrix y * transfer S.s e x.1 t x.2 = S.matrix x :=
      tr.transport_change tt
    change (_ • S.matrix y) * ((anchor v n S.s y / _) • transfer S.s e x.1 t x.2) = _
    rw [smul_mul_assoc, mul_smul_comm, m, smul_smul, gain]
    unfold toneAt tone
    rw [z, div_mul_div_cancel₀ (h.calm.anchor_pos h.large n hy).ne']
  change _ * S.test r y * _ = _
  rw [test_high S hy, test_high S hx, z, ← g, Matrix.transpose_mul]
  simp only [mul_assoc]

public lemma test_per (t : ℝ) (ξ : X 3) :
    Torus.Per (fun y => S.test r (t, y, ξ)) := by
  intro p m
  let x : Node := (t, p, ξ)
  let y : Node := (t, p + Torus.step m, ξ)
  by_cases hz : 0 < freq x.2
  · have tr := h.calm.periodic (s := t) (t := S.T) le_top (Set.subset_univ _)
      (Ray.freq_pos.mp hz) e m
    have z : S.endpt y = ((S.endpt x).1 + Torus.step m, (S.endpt x).2) := tr.1
    have g : S.gain y = S.gain x := by
      have ma : S.matrix y = S.matrix x := tr.2.1
      unfold gain toneAt tone
      have p : anchor v n S.s y = anchor v n S.s x := anchor_per (x := x) h.calm m
      rw [z, p, ma]
      rfl
    change S.test r y = S.test r x
    rw [S.test_high (x := y) hz, S.test_high hz, z, g, S.periodic]
  · exact (ite_eq_right hz).trans (ite_eq_right hz).symm
end Clear
end
end Sight

def transL : MatR ι →L[ℝ] MatR ι :=
  (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap.toContinuousLinearMap

lemma mul_deriv {A B : ℝ → MatR ι} {a b : MatR ι} {t : ℝ}
    (ha : HasDerivAt A a t) (hb : HasDerivAt B b t) :
    HasDerivAt (fun r => A r * B r) (a * B t + A t * b) t := by
  rw [add_comm]
  exact ((mulL (ι := ι)).isBoundedBilinearMap.hasFDerivAt _).comp_hasDerivAt _
    (show HasDerivAt (fun x => (A x, B x)) (a, b) t from ha.prodMk hb)

lemma conj_deriv {A B : ℝ → MatR ι} {a b c : MatR ι} {t : ℝ}
    (ha : HasDerivAt A a t) (hb : HasDerivAt B b t) (h : A t = 1)
    (const : ∀ r, (A r)ᵀ * B r * A r = c) :
    b + (aᵀ * B t + B t * a) = 0 := by
  have ht : HasDerivAt (fun r => (A r)ᵀ) aᵀ t :=
    (transL (ι := ι)).hasFDerivAt.comp_hasDerivAt t ha
  have d := mul_deriv (mul_deriv ht hb) ha
  rw [show (fun r => (A r)ᵀ * B r * A r) = (fun _ => c) from funext const,
    h, Matrix.transpose_one, one_mul, mul_one, one_mul] at d
  rw [← add_assoc, add_comm b]
  exact d.unique (hasDerivAt_const ..)

namespace Sight
variable {e : Bool}

section
variable {r : ℝ}

/-- Test tube at tile centers. No periodization needed. -/
@[expose] public def tube (S : Sight ι v n e) (t q : ℝ) : Set (Index v) :=
  {i | 0 < freq (spot i) ∧ S.Near q (S.endpt (t, spot i))}

omit [DecidableEq ι] in
public lemma tube_mono (S : Sight ι v n e) (t : ℝ) {a b} (h : a ≤ b) :
    S.tube t a ⊆ S.tube t b :=
  fun _ hi => ⟨hi.1, hi.2.mono h⟩

omit [DecidableEq ι] in
lemma near_gap {S : Sight ι v n e} {z w : Phase} {a b : ℝ}
    (hn : S.Near a z) (h : gap z w + a ≤ b) : S.Near b w := by
  obtain ⟨i, hi, g⟩ := hn
  refine ⟨i, hi, ?_⟩
  rw [← code_dist] at g h ⊢
  rw [dist_comm] at h
  exact (dist_triangle (code w) (code z) (code (spot i))).trans
    ((add_le_add (le_refl (dist (code w) (code z))) g).trans h)

namespace Clear
variable {S : Sight ι v n e} {x : Node} (h : S.Clear)
include h

/-! ### Support

At short times (ballistic step length with some wiggle room),
positive-frequency phase points in the tube are high. Thus the test
is identically zero through low frequencies, resolving the singularity
at zero.

At tile centers we can define the tube without periodization: the
endpoints stay central enough to unroll the target pattern.

Crucially we get vanishing on the entire tile width away from
a slightly enlarged tube: `quiet`. -/

lemma ratio_ok (ht : Short v S.T x.1) (hx : 0 < freq x.2) :
    freq x.2 / 2 ≤ freq (S.endpt x) ∧ freq (S.endpt x) ≤ 2 * freq x.2 :=
  h.ratio (by price +logs only [h.large.1, h.large.num 2]) e ht hx

lemma tube_high {t i} (ht : Short v S.T t) (hr : r ≤ 1) (hi : i ∈ S.tube t r) :
    High v (spot i) := by
  have g := (h.near_high (h.end_pos (x := (t, spot i)) hi.1) (hi.2.mono hr)).trans
    (h.ratio_ok (x := (t, spot i)) ht hi.1).2
  dsimp only at g
  unfold High base
  price +logs only [g, h.large.1, h.large.num 2, h.large.num 3, hi.1]

lemma test_support (ht : Short v S.T x.1) (hr : Radius v r) (hx : S.test r x ≠ 0) :
    P[17000000] ≤ freq x.2 ∧ S.pattern r (S.endpt x) ≠ 0 := by
  rw [test] at hx
  split at hx
  · rename_i hp
    have hn : S.pattern r (S.endpt x) ≠ 0 :=
      fun f => hx (by rw [f, mul_zero, zero_mul])
    have g := (h.high_band hr (h.end_pos hp) hn).trans (h.ratio_ok ht hp).2
    exact ⟨by price +logs only [g, hp, h.large.1, h.large.num 2], hn⟩
  · exact (hx rfl).elim

omit [DecidableEq ι] h in
lemma cont_freq : Continuous (fun x : Node => freq x.2) := by
  unfold Ray.freq
  simp only [len_eq]
  fun_prop

public lemma low (ht : Short v S.T x.1) (hr : Radius v r) (hx : freq x.2 ≤ 3 * base v) :
    S.test r =ᶠ[𝓝 x] fun _ => 0 := by
  have lo : freq x.2 < P[17000000] :=
    hx.trans_lt (by unfold base; price +logs only [h.large.1, h.large.num 3])
  have d : Continuous (fun x : Node => |S.T - x.1|) := by fun_prop
  filter_upwards [cont_freq.continuousAt.eventually (gt_mem_nhds lo),
    d.continuousAt.eventually (gt_mem_nhds ht)] with y l s
  by_contra ne
  exact not_le.mpr l (h.test_support s hr ne).1

lemma central_end (ht : Short v S.T x.1) (hx : 0 < freq x.2)
    (hn : ‖x.2.1‖ < π + P[-0.9]) :
    ‖(S.endpt x).1‖ < π + margin v / 2 := by
  have m : ‖(S.endpt x).1 - x.2.1‖ ≤ P[-0.9] :=
    (h.step e _ _ _ hx (le_of_lt ht)).1
  have b : 2 * P[-0.9] ≤ margin v / 2 := by
    unfold margin
    price +logs only [h.large.1, h.large.num 2]
  price! only [hn, m, b, norm_sub_norm_le (S.endpt x).1 x.2.1]

lemma unroll_spot (hr : Radius v r) {t} {i : Index v} (ht : Short v S.T t)
    (hp : 0 < freq (spot i)) :
    S.pattern r (S.endpt (t, spot i)) = S.color r (S.endpt (t, spot i)) :=
  h.unroll hr (h.central_end (x := (t, spot i)) ht hp ((spot_norm i).trans_lt
    (lt_add_of_pos_right _ (Real.rpow_pos_of_pos h.large.pos _))))

lemma quiet (hr : Radius v r) {t} (ht : Short v S.T t)
    {i : Index v} (hi : i ∉ S.tube t (4*r))
    {a : X 3} (ha : a ∈ (mesh v).box (spot i).1 2)
    (lip : 0 < freq (spot i) → Slow v (fun y => code (S.endpt (t, y, (spot i).2))))
    (cont : 0 < freq (spot i) →
      ContinuousAt (fun y => code (S.endpt y)) (t, a, (spot i).2)) :
    S.test r =ᶠ[𝓝 (t, a, (spot i).2)] fun _ => 0 := by
  let z := S.endpt (t, spot i)
  let x : Node := (t, a, (spot i).2)
  change _ =ᶠ[𝓝 x] _
  by_cases low : freq x.2 ≤ 3 * base v
  · exact h.low (x := x) ht hr low
  have hp : 0 < freq (spot i) :=
    (mul_pos (by norm_num) h.large.base_pos).trans (lt_of_not_ge low)
  have c : ‖x.2.1‖ < π + P[-0.9] := by
    have l : ‖a - (spot i).1‖ < P[-0.9] :=
      (h.large.box ha).trans_lt
        (Real.rpow_lt_rpow_of_exponent_lt h.large.1 (by norm_num))
    change ‖a‖ < _
    price! only [l, norm_sub_norm_le a (spot i).1, spot_norm i]
  have d : dist (code (S.endpt x)) (code z) < r := by
    rw [dist_eq_norm]
    exact (lip hp a (spot i).1).trans_lt (by price! +logs only [h.large.box ha, h.large.1, hr.1])
  have t₁ : ∀ᶠ y in 𝓝 x, Short v S.T y.1 :=
    ((continuousAt_const.sub continuousAt_fst).abs).eventually (gt_mem_nhds ht)

  filter_upwards [t₁, continuousAt_snd.fst.norm.eventually (gt_mem_nhds c),
    ((cont hp).dist continuousAt_const).eventually (gt_mem_nhds d)] with y ht hc hd
  have g : gap (S.endpt y) z < r := by rw [← code_dist]; exact hd
  by_contra hn
  obtain ⟨p, q⟩ := h.test_support ht hr hn
  have yp := (Real.rpow_pos_of_pos h.large.pos _).trans_le p
  rw [h.unroll hr (h.central_end ht yp hc)] at q
  refine hi ⟨hp, near_gap (w := z) (h.support hr q) ?_⟩
  price only [g]

-- Differentiate invariant on high band; elsewhere simply use vanishing.

lemma transported (hr : Radius v r) (ht : Short v S.T x.1)
    (dg : DifferentiableAt ℝ (semigap v S.s) x)
    (diff : DifferentiableAt ℝ (S.test r) x) :
    let b := beta v n S.s e x.1 x.2
    let m := S.test r x
    fderiv ℝ (S.test r) x (1, Ray.hamil (pitch v S.s e x.1) x.2) +
      (bᵀ * m + m * b) = 0 := by
  dsimp only
  by_cases hh : High v x.2
  · rw [hh.pitch_agree h.large]
    have hp := hh.freq_pos h.large
    have d : HasFDerivAt (S.test r) (fderiv ℝ (S.test r) x) (traceRay S.s e x x.1) := by
      rw [trace_self]
      exact diff.hasFDerivAt
    have m := conj_deriv (signal_deriv (e := e) h.large h.calm dg hh)
      (d.comp_hasDerivAt _ (trace_deriv h.calm hp))
      (signal_start h.large h.calm hp) (h.invariant hp)
    simpa only [Function.comp_apply, trace_self] using! m
  · have g := h.low (n := n) ht hr (le_of_not_ge hh)
    rw [g.eq_of_nhds, g.fderiv_eq]
    simp

/-! ### Positivity -/

public lemma test_symm (hr : Radius v r) :
    (S.test r x)ᵀ = S.test r x := by
  unfold test
  split
  · have d : (S.pattern r (S.endpt x))ᵀ = S.pattern r (S.endpt x) := h.symm hr _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, d, mul_assoc]
  · rfl

public lemma test_nonneg (hr : Radius v r) (u) : 0 ≤ qval (S.test r x) u := by
  unfold test
  split
  · rw [qval_conj]
    exact h.nonneg hr _ _
  · rw [qval_zero]

lemma test_q (hr : Radius v r) {t} {i : Index v}
    (ht : Short v S.T t) (hp : 0 < freq (spot i)) (u) :
    qval (S.test r (t, spot i)) u =
      S.toneAt (t, spot i)^2 * qval (S.color r (S.endpt (t, spot i)))
        (S.matrix (t, spot i) *ᵥ u) := by
  rw [S.test_high (x := (t, spot i)) hp, h.unroll_spot hr ht hp,
    gain, Matrix.transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    qval_smul, qval_smul, qval_conj, sq, mul_assoc]

public lemma test_out (hr : Radius v r) {t i}
    (ht : Short v S.T t) (hi : i ∉ S.tube t (3*r)) :
    S.test r (t, spot i) = 0 := by
  by_contra hn
  obtain ⟨p, q⟩ := h.test_support (x := (t, spot i)) ht hr hn
  have hp := (Real.rpow_pos_of_pos h.large.pos _).trans_le p
  rw [h.unroll_spot hr ht hp] at q
  exact hi ⟨hp, h.support hr q⟩

lemma amp_bounds (ht : Short v S.T x.1) (hp : 0 < freq x.2) (u) :
    P[-0.02] * len u ≤ len (S.matrix x *ᵥ u) ∧
      len (S.matrix x *ᵥ u) ≤ P[0.02] * len u := by
  have upper (a b z w) (hz : 0 < freq z) (ht : |b-a| ≤ 4/v) :
      len (transfer S.s e a b z *ᵥ w) ≤ P[0.02] * len w := by
    refine (h.mv _ w).trans ?_
    rw [show (0.02:ℝ) = 0.01+0.01 by norm_num, Real.rpow_add h.large.pos]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h.step _ _ _ _ hz ht).2.2 (Real.rpow_nonneg h.large.pos.le _)) (len_nonneg _)
  refine ⟨?_, upper _ _ _ _ hp (le_of_lt ht)⟩
  have b := upper S.T x.1 _ (S.matrix x *ᵥ u) (h.end_pos hp)
    (by rw [abs_sub_comm]; exact le_of_lt ht)
  have sym : transfer S.s e S.T x.1 (S.endpt x) * S.matrix x = 1 :=
    (h.calm.track hp e x.1 S.T).transport_symm
  rw [Matrix.mulVec_mulVec, sym, Matrix.one_mulVec] at b
  rw [Real.rpow_neg h.large.pos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos h.large.pos _)]
  exact b

public lemma test_strict (hr : Radius v r) {t i}
    (ht : Short v S.T t) (hi : i ∈ S.tube t r) (u) :
    P[-301] * len u ^ 2 ≤ qval (S.test r (t, spot i)) u := by
  rw [h.test_q hr ht hi.1]
  have high := h.tube_high ht (hr.2.trans (by price +logs only [h.large.1])) hi
  have a := (h.amp_bounds (x := (t, spot i)) ht hi.1 u).1
  have b : P[-0.01] ≤ S.toneAt (t, spot i) := (h.bounds e _ (t, spot i) ht high).1
  have c := h.strict hr hi.2 (S.matrix (t, spot i) *ᵥ u)
  price! +logs only [h.large.1, len_nonneg u, a, b, c]

public lemma test_upper (hr : Radius v r) {t}
    (ht : Short v S.T t) (i : Index v) (u) :
    qval (S.test r (t, spot i)) u ≤ P[203] * len u ^ 2 := by
  by_cases hi : i ∈ S.tube t (3*r)
  · rw [h.test_q hr ht hi.1]
    have high := h.tube_high ht
      ((hr.three h.large).trans (by price +logs only [h.large.1])) hi
    let z := S.endpt (t, spot i)
    let w := S.matrix (t, spot i) *ᵥ u
    have a : len w ≤ P[0.02] * len u :=
      (h.amp_bounds (x := (t, spot i)) ht hi.1 u).2
    have b : P[-0.01] ≤ S.toneAt (t, spot i) ∧ S.toneAt (t, spot i) ≤ P[0.01] :=
      h.bounds e _ (t, spot i) ht high
    have c := (le_abs_self _).trans (h.qval_bound (S.color r z) w)
    change _ * qval (S.color r z) w ≤ _
    price +logs only [h.large.1, len_nonneg u, len_nonneg w, a, b, c, h.color_bd r z]
  · rw [h.test_out hr ht hi, qval_zero]
    exact mul_nonneg (Real.rpow_nonneg h.large.pos.le _) (sq_nonneg _)

end Clear
end

section
variable {S : ℋ (Sight ι k.val n e)} {r : ℋ ℝ}
  (hs : Mild k δ S.s) (h : Ev S.Clear) (hr : Ev (Radius k.val r))
  {x : ℋ Node} (ht : Ev (Short k.val S.T x.1))
include hs h hr

public lemma quiet {t : ℋ ℝ} (ht : Ev (Short k.val S.T t)) (i : ℋ (Index k.val))
    (hi : Ev (i ∉ S.tube t (4*r)))
    (a : ℋ (X 3)) (ha : Ev (a ∈ (mesh k.val).box (spot i).1 2)) :
    Ev (S.test r =ᶠ[𝓝 (t, a, (spot i).2)] fun _ => 0) := by
  have c : Ev (0 < freq (spot i) →
      ContinuousAt (fun y => code (S.endpt y)) (t, a, (spot i).2)) :=
    Ev.imp_iff.mpr fun hp =>
      (end_spec hs e (x := (t, a, (spot i).2)) ht hp).descriptor.uc.continuous
  have l : Ev (0 < freq (spot i) →
      Slow k.val (fun y => code (S.endpt (t, y, (spot i).2)))) :=
    Ev.imp_iff.mpr (end_slow hs e ht (spot i).2)
  evt [h, hr, ht, hi, ha, c, l] with h hr ht hi ha c l
  exact h.quiet hr ht hi ha l c

include ht

lemma test_sym_high (hx : Ev (High k.val x.2)) :
    k.g.Sym ⊤ (S.test r) x (fineCap K[1800] (freq x.2)) K[203] := by
  have hp := (lam_freq hx).1
  have t : k.g.Sym ⊤ S.toneAt x (fineCap K[0.006] (freq x.2)) K[0.001] :=
    (tone_est hs n e ht hx).1
  have g : k.g.Sym ⊤ S.gain x (fineCap K[1800] (freq x.2)) K[0.001] := by
    refine ((t.smul (transfer_sym hs e ht hp)).mono (by dominance only)).cost ?_
    rintro (_|_|_) <;> dsimp [fineCap] <;> dominance only
  have p := pattern_sym hs h hr x ht hp
  refine ((((g.clm transL).bilinear p mulL).bilinear g mulL).mono
    (by dominance only)).congr ?_
  evt [hp] with hp
  filter_upwards [Clear.cont_freq.continuousAt.eventually (lt_mem_nhds hp)] with y hy
  exact S.test_high hy

public lemma test_sym :
    k.g.Sym ⊤ (S.test r) x (fineCap K[1800] (lam k.val x.2)) K[203] := by
  by_cases hh : Ev (High k.val x.2)
  · refine (test_sym_high hs h hr ht hh).cost ?_
    obtain ⟨p, l, u⟩ := lam_freq hh
    rintro (_|_|_) <;> dsimp [fineCap] <;> dominance only [p, l, u]
  · refine Gauge.Sym.zero.congr ?_
    evt [h, hr, ht, Ev.not_iff.mpr hh] with h hr ht hn
    exact h.low ht hr (le_of_not_ge hn)

public lemma transported :
    Ev (let b := beta k.val n S.s e x.1 x.2
        let m := S.test r x
        fderiv ℝ (S.test r) x (1, Ray.hamil (pitch k.val S.s e x.1) x.2) +
          (bᵀ * m + m * b) = 0) := by
  have dg : Ev (DifferentiableAt ℝ (semigap k.val S.s) x) :=
    ((backdrop hs).gap_sym x.1 x.2).uc.diff le_top
  evt [h, hr, ht, dg, (test_sym hs h hr ht).uc.diff le_top] with h hr ht dg diff
  exact h.transported hr ht dg diff

end
end Sight

/-! ## Pricing the test on kept tiles -/

namespace Desk.ShortAt

variable {d : Desk ι v} {a T : ℝ} {i : Index v} (h : d.ShortAt a T i) (e : Bool) (b : Block)
include h

variable (u : ι → ℝ)

local notation "R'" => (d.toneThere a T e i)
local notation "total" => (∑ c, qval (d.coin a e i c) u)

/-- Strictly triangular terms. Absorb by the relative block weight. -/
lemma cross_tri :
    R'^2 * (blockWeight v b * (P[4] * ∑ c,
      if b < c then qval (d.F.form e c a (spot i)) u else 0)) ≤ (P[-40]/4) * total := by
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  split
  next hc =>
    have rel : blockWeight v b ≤ P[-100] * blockWeight v c := by
      have l : b.val + 1 ≤ c.val := hc
      unfold blockWeight
      price +logs only [l, h.ready.large.1]
    rw [Desk.coin, qval_smul]
    simp only [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (h.ready.pos h.kept e c u)
    price +logs only [rel, h.ready.large.1, h.bound e, h.ready.here_bound h.kept,
      h.ready.large.block b, h.ready.large.num 4]
  next =>
    simp only [mul_zero]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg h.ready.large.pos.le _) (by norm_num))
      (h.ready.coin_nn h.kept e c u)

/-- Small non-triangular and fee terms. Absorb using coverage. -/
lemma fine (w : ι → ℝ) (g : len w ≤ P[0.02] * len u) :
    R'^2 * (blockWeight v b * (P[-1000] * len u ^ 2)) +
      R'^2 * (P[-290] * len w ^ 2) + P[-5000] * len u ^ 2 ≤ 3 * ((P[-40]/4) * total) := by
  have f : len u ^ 2 ≤ P[3] * total := h.ready.cover h.kept e u
  rw [show (3:ℝ) = 1+1+1 by norm_num, add_mul, add_mul, one_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_ <;>
    price +logs only [g, f, len_nonneg u, len_nonneg w, h.bound e,
      h.ready.large.block b, h.ready.large.1, h.ready.large.num 4]

end Desk.ShortAt

namespace Sight
variable {e : Bool}

public abbrev desk (S : Sight ι v n e) : Desk ι v := ⟨n, S.s, S.F⟩

namespace Clear
variable {S : Sight ι v n e} {r : ℝ} (h : S.Clear) (hr : Radius v r)
include h hr

/-- At terminal time, test dominates mass matrix on targets. -/
public lemma target {j} (hj : j ∈ S.targets) (u) :
    qval (S.desk.coin S.T e j S.b) u ≤ qval (S.test r (S.T, spot j)) u := by
  have hp := (h.legal hj).1
  have endpt : S.endpt (S.T, spot j) = spot j := Wave.traj_self ..
  have mat : S.matrix (S.T, spot j) = 1 := Wave.transport_self ..
  rw [h.test_q hr (h.large.short S.T) hp, Sight.toneAt, endpt,
    mat, Matrix.one_mulVec, Desk.coin, qval_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.majorize hr hj u) (sq_nonneg _)

/-- The test on a kept input tile (even after adding a local error fee)
fits the pricing bound: diagonal fare and only tiny cross payments.
Use `Tri`, with larger blocks more expensive, to absorb strictly triangular
terms; all other errors fit as well by the coverage bound. -/
public lemma real_price {a : ℝ} {i} (s : S.desk.ShortAt a S.T i) (u) :
    qval (S.test r (a, spot i)) u + P[-5000] * len u ^ 2 ≤
      S.desk.fare a S.T e S.b i * qval (S.desk.coin a e i S.b) u +
        P[-40] * ∑ c, qval (S.desk.coin a e i c) u := by
  have flight := s.flight e
  let diag := Real.exp (S.desk.gain a S.T e S.b i)
  let Q := fun c => qval (S.desk.F.form e c a (spot i)) u
  let w := S.matrix (a, spot i) *ᵥ u

  have tri : qval (S.form (S.desk.dest a S.T e i)) w ≤
      diag * Q S.b + P[4] * (∑ c, if S.b < c then Q c else 0) + P[-1000] * len u ^ 2 := by
    rw [len_sq_dot]
    exact (h.frame.step e S.b a S.T (spot i) flight).2 u
  have eqn : S.desk.toneThere a S.T e i ^ 2 * (blockWeight v S.b * (diag * Q S.b)) =
      S.desk.fare a S.T e S.b i * qval (S.desk.coin a e i S.b) u := by
    rw [Desk.fare, Real.exp_add, s.tone_sq, Desk.coin, qval_smul]
    unfold diag Q
    ring

  rw [h.test_q hr s.short flight.start.1]
  have wb := zero_le_one.trans (h.large.block S.b).1
  have main := mul_le_mul_of_nonneg_left
    ((h.upper hr (s.legal e) w).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left tri wb) _))
    (sq_nonneg (S.desk.toneThere a S.T e i))
  refine (add_le_add_left main _).trans ?_
  simp only [mul_add]
  rw [eqn]
  have small := s.fine e S.b u w
    (h.amp_bounds (x := (a, spot i)) s.short flight.start.1 u).2
  unfold Q
  price only [s.cross_tri e S.b u, small]

end Clear
end Sight

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles
