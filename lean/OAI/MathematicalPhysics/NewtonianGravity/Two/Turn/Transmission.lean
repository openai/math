module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.LinearSpec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Transmission.Angle
import OAI.MathematicalPhysics.NewtonianGravity.Two.Hyp.Hyperbolic
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Turn

open Real Filter
open scoped Topology ComplexConjugate

namespace Transmission

open OAI.MathematicalPhysics.NewtonianGravity.Two.Hyp

variable {ν : ℝ}

/-! ## Intertwiner -/

/-- Darboux swap: changes v to -v in `gen`. -/
private def swap (k : ℝ) (x : Pair) : Pair :=
  (2*x.2, k*x.1)

/-- Extract a planar bend solution. -/
private def bend (ν v s : ℝ) (l e : Pair) : Pair :=
  (-2*s*v*l.1 + 4*s*l.2 + (3*ν+1-2*s^(2 : ℕ))*e.1 - 2*v*e.2,
   s*ν*l.1 + 4*s*v*l.2 + v*ν*e.1 + (3*ν-2+4*s^(2 : ℕ))*e.2)

/-- Extract a longitudinal solution. -/
private def axial (ν v s : ℝ) (l e : Pair) : Pair :=
  ((6*ν^(2 : ℕ)-ν+1+2*(ν-1)*s^(2 : ℕ))*l.1 + 2*(5*ν+1)*v*l.2
    - 2*(ν-1)*s*v*e.1 + 4*(2*ν+1)*s*e.2,
   2*ν*(5*ν+1)*v*l.1 + 2*(3*ν^(2 : ℕ)+7*ν+2-4*(2*ν+1)*s^(2 : ℕ))*l.2
    + 2*ν*(ν-1)*s*e.1 + 8*(2*ν+1)*s*v*e.2)

private def toRec (ν v s : ℝ) (z : State) : State :=
  ((swap (-ν) (bend ν v s z.2 z.1.1), swap (-ν) z.1.2),
   swap (2*ν) (axial ν v s z.2 z.1.1))

private def transform (ν : ℝ) (z : ℝ → State) (t : ℝ) : State :=
  toRec ν (tanh t) (cosh t)⁻¹ (z t)

private theorem intertwine {z : ℝ → State} (hz : OnTurn ν z) :
    OnRecollapse ν (transform ν z) := by
  intro t
  unfold transform toRec bend axial swap
  cd [hz t, hasDerivAt_tanh t, hasDerivAt_sech t]
  unfold rhs gen
  vector [tanh_sq_add_sech_sq t]

private def area (x y : Pair) : ℝ :=
  x.1*y.2 - x.2*y.1

private theorem areas {v s : ℝ} (h : v^(2 : ℕ) + s^(2 : ℕ) = 1) (ν : ℝ) (l e l' e' : Pair) :
    area (axial ν v s l e) (axial ν v s l' e')
      + (2*(ν-1)*(2*ν+1))*area (bend ν v s l e) (bend ν v s l' e') =
    (2*(ν-1)*(2*ν+1))*(9*ν^(2 : ℕ)-ν-2) * (area l l' + area e e') := by
  unfold area axial bend
  vector [h]

private theorem toRec_eq_zero {v s : ℝ} (hν : 11/8 ≤ ν) (h : v^(2 : ℕ) + s^(2 : ℕ) = 1)
    {z : State} (hz : toRec ν v s z = 0) : z = 0 := by
  have hp : (2*(ν-1)*(2*ν+1))*(9*ν^(2 : ℕ)-ν-2) ≠ 0 := by est [hν]
  have hn : ν ≠ 0 := by est [hν]
  unfold toRec swap at hz
  have hb : bend ν v s z.2 z.1.1 = 0 := by vector [hz, hn]
  have ha : axial ν v s z.2 z.1.1 = 0 := by vector [hz, hn]
  have hr (x y) : area z.2 x + area z.1.1 y = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hp
    rw [← areas h, hb, ha]
    unfold area
    vector
  unfold area at hr
  vector [hr (1,0) 0, hr (0,1) 0, hr 0 (1,0), hr 0 (0,1), hz, hn]

private theorem freq_sq (hν : 11/8 ≤ ν) :
    freq ν ^ (2 : ℕ) = 2*ν - 9/4 := Real.sq_sqrt (by est [hν])

private theorem freq_pos (hν : 11/8 ≤ ν) :
    0 < freq ν := Real.sqrt_pos.mpr (by est [hν])

/-- Multiplier on bending waves, converting from the planar equation to the
vertical one. In terms of the manuscript's m this is -2 conj(m). -/
private def shift (ν : ℝ) : ℂ := ⟨3*ν - 1/2, -freq ν⟩

/-- Multiplier from swapping the mode. -/
private def dar (ν : ℝ) : ℂ := ⟨3/2, -freq ν⟩

private theorem bend_end (hν : 11/8 ≤ ν) (s : Side) (e : Pair) :
    encode ν s (bend ν (s.time 1) 0 0 e) = shift ν * encode ν s e := by
  cases s <;>
    dsimp only [encode, Side.time_future, Side.time_past, bend, shift] <;>
    vector [freq_sq hν, freq_pos hν]

private theorem swap_end (hν : 11/8 ≤ ν) (s : Side) (x : Pair) :
    encode ν s.flip (swap (-ν) x) =
      s.time 1 * dar ν * conj (encode ν s x) := by
  cases s <;>
    dsimp only [encode, Side.flip, Side.time_future, Side.time_past, swap, dar] <;>
    vector [freq_sq hν, freq_pos hν]

private theorem toRec_continuous (ν : ℝ) :
    Continuous (fun p : ℝ × ℝ × State => toRec ν p.1 p.2.1 p.2.2) := by
  apply ContDiff.continuous (𝕜 := ℝ) (n := 0)
  unfold toRec swap bend axial
  cd

private def eastDar (ν : ℝ) : ℂ := dar ν * conj (shift ν)

private def recode (ν d : ℝ) (s : Side) (ζ ξ : ℂ) : ℂ :=
  s.time 1 * ζ * wave ν d * conj ξ

private theorem sample_transform (hν : 11/8 ≤ ν) {d L : ℝ} {z : ℝ → State}
    {s : Side} {x : ℂ × ℂ} (hs : Sample ν z s s (d-L) L x) :
    Sample ν (transform ν z) s.flip s (d-L) (d-L)
      (recode ν d s (eastDar ν) x.1, recode ν d s (dar ν) x.2) := by
  obtain ⟨t, ht, hwave, w, hw, he, hn⟩ := hs
  let r := toRec ν (s.time 1) 0 (w, 0)
  refine ⟨t, ht, hwave, r.1, ?_, ?_, ?_⟩
  · have hv : Tendsto (fun n => tanh (s.time (t n))) atTop (𝓝 (s.time 1)) := by
      cases s with
      | future => exact tendsto_tanh_atTop.comp ht
      | past => exact tendsto_tanh_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
    have hu : Tendsto (fun n => cosh (s.time (t n))) atTop atTop := by
      cases s with
      | future => exact tendsto_cosh_atTop.comp ht
      | past => exact tendsto_cosh_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
    have hr : r.2 = 0 := by
      dsimp only [r, toRec, swap, axial]
      vector
    rw [← hr]
    have ht' := hv.prodMk_nhds (hu.inv_tendsto_atTop.prodMk_nhds hw)
    have h := ((toRec_continuous ν).tendsto _).comp ht'
    exact h
  · dsimp only [r, toRec, recode, eastDar]
    rw [swap_end hν, bend_end hν, he, neg_sub, sub_eq_add_neg, wave_add, wave_neg, wave_neg]
    vector [wave_unit ν d]
  · dsimp only [r, toRec, recode]
    rw [swap_end hν, hn, neg_sub, sub_eq_add_neg, wave_add, wave_neg, wave_neg]
    vector [wave_unit ν d]

/-! ## Recollapse -/

private def Mode (k : ℝ) (x : ℝ → Pair) : Prop :=
  ∀ t, HasDerivAt x (gen k (-tanh t) (x t)) t

private theorem split {z : ℝ → State} (hz : OnRecollapse ν z) :
    Mode (-ν) (fun t => (z t).1.1) ∧ Mode (-ν) (fun t => (z t).1.2) ∧
    Mode (2*ν) (fun t => (z t).2) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro t <;> cd [hz t] <;> unfold rhs <;> vector

variable {x : ℝ → Pair} {t u : ℕ → ℝ}

/-- Longitudinal recollapse: monotonicity excludes nonzero solutions
tending to zero at both ends. -/
private theorem axial_zero (hν : 11/8 ≤ ν) (hx : Mode (2*ν) x)
    (ht : Tendsto t atTop atBot) (hu : Tendsto u atTop atTop)
    (hxt : Tendsto (fun n => x (t n)) atTop (𝓝 0))
    (hxu : Tendsto (fun n => x (u n)) atTop (𝓝 0)) (a : ℝ) :
    x a = 0 := by
  let f (a : ℝ) := (x a).1 * (x a).2
  have hd (a) : HasDerivAt f (2*ν*(x a).1^(2 : ℕ) + 2*(x a).2^(2 : ℕ)) a := by
    unfold f
    cd [hx a]
    unfold gen
    vector
  have hm := monotone_of_hasDerivAt_nonneg hd (fun a => by
    dsimp only [Pi.zero_apply]; est [hν])
  have he : f = fun _ => (0 : Pair).1 * (0 : Pair).2 := by
    funext b
    exact le_antisymm
      (ge_of_tendsto (hxu.fst_nhds.mul hxu.snd_nhds)
        ((hu.eventually (eventually_ge_atTop b)).mono fun _ h => hm h))
      (le_of_tendsto (hxt.fst_nhds.mul hxt.snd_nhds)
        ((ht.eventually (eventually_le_atBot b)).mono fun _ h => hm h))
  have h := (hd a).deriv
  rw [he, deriv_const] at h
  apply Prod.ext <;> dsimp only [Prod.fst_zero, Prod.snd_zero] <;> est [hν, h]

private def vel (v : ℝ) (y : Pair) : ℝ := 3/2 * v * y.1 + 2 * y.2

private theorem pt (hν : 11/8 ≤ ν) (hx : Mode (-ν) x) :
    PT ν (1/2) (fun t => (x t).1) (fun t => vel (tanh t) (x t)) := by
  unfold vel
  constructor
  · intro t
    cd [hx t]
    unfold gen
    vector
  · intro t
    cd [hx t, hasDerivAt_tanh t]
    unfold gen potential
    vector [freq_sq hν, tanh_sq_add_sech_sq t]

private theorem read_signal {l : Filter ℝ} {ζ : ℂ} {y : Pair} {ψ v : ℝ}
    (h : Tendsto (signal ν (fun t => (x t).1) (fun t => vel (tanh t) (x t))) l (𝓝 ζ))
    (ht : Tendsto t atTop l) (hw : Tendsto (fun n => wave ν (t n)) atTop (𝓝 (wave ν ψ)))
    (hv : Tendsto tanh l (𝓝 v)) (hx : Tendsto (fun n => x (t n)) atTop (𝓝 y)) :
    ζ = conj (wave ν ψ) * code ν y.1 (vel v y) := by
  have hk : Tendsto (fun n => vel (tanh (t n)) (x (t n))) atTop (𝓝 (vel v y)) :=
    (((hv.comp ht).const_mul (3/2)).mul hx.fst_nhds).add (hx.snd_nhds.const_mul 2)
  have hc := (tendsto_conj hw).mul
    (hx.fst_nhds.ofReal.add (hk.ofReal.const_mul (iw ν)⁻¹))
  exact tendsto_nhds_unique (h.comp ht) hc

variable {c : ℝ} {α : ℂ}

private theorem bending (hν : 11/8 ≤ ν)
    (h : Scatters ν (1/2) α (-c * Complex.I))
    {L : ℝ} (ht : Tendsto t atTop atBot) (hu : Tendsto u atTop atTop)
    (hwt : Tendsto (fun n => wave ν (t n)) atTop (𝓝 (wave ν (-L))))
    (hwu : Tendsto (fun n => wave ν (u n)) atTop (𝓝 (wave ν L)))
    (hx : Mode (-ν) x) {p q : Pair}
    (htp : Tendsto (fun n => x (t n)) atTop (𝓝 p))
    (huq : Tendsto (fun n => x (u n)) atTop (𝓝 q))
    {ξ η : ℂ}
    (hp : encode ν .future p = wave ν (-L) * ξ)
    (hq : encode ν .past q = wave ν (-L) * η) :
    η = skew c (conj α) ξ ∧ (ξ = 0 → ∀ a, x a = 0) := by
  obtain ⟨ζ, hm, hp', hz⟩ := h.limits (pt hν hx)
  -- Negative end: the wave amplitude is ξ.
  have he : ζ = ξ := by
    rw [read_signal hm ht hwt tendsto_tanh_atBot htp,
      show code ν p.1 (vel (-1) p) = encode ν .future p by
        dsimp only [code, iw, vel, encode, Side.time_future]; vector,
      hp]
    vector [wave_unit ν (-L)]
  subst ζ
  constructor
  · -- Positive end: the amplitude is conjugate η.
    have he := read_signal hp' hu hwu tendsto_tanh_atTop huq
    rw [show code ν q.1 (vel 1 q) = conj (encode ν .past q) by
        dsimp only [code, iw, vel, encode, Side.time_past]; vector,
      hq, wave_neg] at he
    unfold skew
    vector [he, wave_unit ν L]
  · intro hξ a
    obtain ⟨h₁, h₂⟩ := hz hξ a
    unfold vel at h₂
    vector [h₁, h₂]

private theorem rec_transfer (hν : 11/8 ≤ ν) (h : Scatters ν (1/2) α (-c * Complex.I))
    {z : ℝ → State} (hz : OnRecollapse ν z) {L : ℝ} {ξ η : ℂ × ℂ}
    (hξ : Sample ν z .future .past L L ξ) (hη : Sample ν z .past .future L L η) :
    η.1 = skew c (conj α) ξ.1 ∧
    η.2 = skew c (conj α) ξ.2 ∧
    (ξ = 0 → z = 0) := by
  obtain ⟨t, ht, hwt, p, hp, hpe, hpn⟩ := hξ
  obtain ⟨u, hu, hwu, q, hq, hqe, hqn⟩ := hη
  have hm : Tendsto (fun n => -t n) atTop atBot := tendsto_neg_atTop_atBot.comp ht
  have hw : Tendsto (fun n => wave ν (-t n)) atTop (𝓝 (wave ν (-L))) := by
    simp only [wave_neg]
    exact tendsto_conj hwt
  obtain ⟨he, hn, hl⟩ := split hz
  obtain ⟨ee, ze⟩ := bending hν h hm hu hw hwu he
    hp.fst_nhds.fst_nhds hq.fst_nhds.fst_nhds hpe hqe
  obtain ⟨en, zn⟩ := bending hν h hm hu hw hwu hn
    hp.fst_nhds.snd_nhds hq.fst_nhds.snd_nhds hpn hqn
  refine ⟨ee, en, ?_⟩
  rintro rfl
  funext a
  exact Prod.ext (Prod.ext (ze rfl a) (zn rfl a))
    (axial_zero hν hl hm hu hp.snd_nhds hq.snd_nhds a)

/-! ## Turn transfer via the intertwiner -/

private def twisted (α ζ : ℂ) : ℂ := -(ζ / conj ζ) * α

private theorem mag_twisted (h : Mag c (conj α)) {ζ : ℂ} (hζ : ζ ≠ 0) :
    Mag c (twisted α ζ) := by
  unfold Mag at *
  unfold twisted
  vector [hζ, h]

private theorem via_rec {d : ℝ} {ξ η ζ : ℂ} (hζ : ζ ≠ 0)
    (h : recode ν d .future ζ η = skew c (conj α) (recode ν d .past ζ ξ)) :
    η = skew c (spin ν (twisted α ζ) d) ξ := by
  dsimp only [spin, skew, twisted, recode, Side.time_future, Side.time_past] at h ⊢
  vector [hζ, h, wave_unit ν d]

private theorem transport (hν : 11/8 ≤ ν) (hc : c ∈ Set.Ioo 0 1)
    (h : Scatters ν (1/2) α (-c * Complex.I)) :
    Transport ν c (conj α) (twisted α (eastDar ν)) (twisted α (dar ν)) := by
  have hs : 0 < (shift ν).re := by
    change 0 < 3*ν - 1/2
    est [hν]
  have hm := Complex.ne_zero_of_re_pos hs
  have hn : dar ν ≠ 0 := Complex.ne_zero_of_re_pos (show (0 : ℝ) < 3/2 by est)
  have he : eastDar ν ≠ 0 := mul_ne_zero hn ((map_ne_zero _).mpr hm)
  have ha : Mag c (conj α) := by
    unfold Mag
    vector [h.det]
  refine ⟨freq_pos hν, hc, ha, mag_twisted ha he, mag_twisted ha hn, ?_, ?_, ?_⟩
  · refine ⟨shift ν, hs, neg_lt_zero.mpr (freq_pos hν), ?_⟩
    unfold twisted eastDar
    vector [hm]
  · intro d L z hz y hy
    obtain ⟨te, tn, tz⟩ := rec_transfer hν h (intertwine hz)
      (sample_transform hν (hy .past)) (sample_transform hν (hy .future))
    refine ⟨via_rec he te, via_rec hn tn, fun hy0 => ?_⟩
    have heq := tz (by rw [hy0]; unfold recode; vector)
    funext t
    exact toRec_eq_zero hν (tanh_sq_add_sech_sq t) (congrFun heq t)
  · intro L z hz y hy
    exact rec_transfer hν h hz (hy .future) (hy .past)

private theorem exists_transport (ν : ℝ) (hν : 11/8 ≤ ν) :
    ∃ c H E N, Transport ν c H E N := by
  have hw := freq_pos hν
  have hp : 1 ≤ π * freq ν := by
    have : 1/2 ≤ freq ν := by est [hw, hν, freq_sq hν]
    est [this, two_le_pi]
  have hs := hp.trans_lt (self_lt_sinh_iff.mpr (one_pos.trans_le hp))
  have hc : 1 / sinh (π * freq ν) ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> est [hs]
  obtain ⟨α, h⟩ := scattering hw (1/2)
  rw [reflCoeff, mul_one_div, sin_pi_div_two] at h
  exact ⟨_, _, _, _, transport hν hc h⟩

end Transmission

/-- Euler turn and recollapse transmission, with preferred spin phase. -/
public theorem linearSpec : LinearSpec :=
  Transmission.linearSpec_of_transport Transmission.exists_transport

end OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
