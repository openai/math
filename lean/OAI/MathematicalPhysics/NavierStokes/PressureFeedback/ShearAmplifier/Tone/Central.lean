module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Tone
public import OAI.Analysis.AsymptoticField.Flow.Peano
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Stable
import OAI.Analysis.AsymptoticField.Flow.Linear
import OAI.Analysis.NormEstimates.Absorption

/-!
# Fundamental grazing

Final energy estimate for Paper III's two-edge center system.
In the core (|v| ≤ cut) coupling and detuning have, to high
accuracy, ratio 1 : v². Use the **reciprocal tilt** compared to
the elliptic estimate, i.e., tilt by v². This yields the sharp
upper log-price. The same energy occurs directly in the derivative
of `im`, giving the matching lower bound, no phase diagonalization
needed.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ShearAmplifier

open Analysis.AsymptoticField Set
open Energy Grazing
open scoped FastCol Estimates

variable [Scale] [p : Params]

namespace Tone

variable {d : Tone}

/-! ## Clock -/

lemma ni_v (f) {I} : NearlyInternalOn (v f) I :=
  (NearlyInternalOn.const _).mul (NearlyInternalOn.id.sub (.const _))

lemma d_v (f t) : HasDerivAt (v f) speed t := by
  simpa using! (((hasDerivAt_id' t).sub_const f).const_mul speed)

lemma ni_prog (f) {I} : NearlyInternalOn (progress f) I :=
  have j := (NearlyInternalOn.const cut).min ((NearlyInternalOn.const (-cut)).max (ni_v f (I := I)))
  ((ni_intervalIntegral_right ni_density (-cut)).comp j (mapsTo_univ ..)).div (.const area)
    (fun _ _ => area_pos.ne')

lemma d_prog {f I t} (h : ∀ x ∈ I, |v f x| ≤ cut) (ht : t ∈ I) :
    HasDerivWithinAt (progress f) (density (v f t) * speed / area) I t := by
  have d := ((hasDerivAt_intervalIntegral ni_density (-cut) _).comp t (d_v f t)).div_const area
  refine d.hasDerivWithinAt.congr_of_mem (fun x hx => ?_) ht
  rw [progress, max_eq_right (abs_le.mp (h x hx)).1, min_eq_right (abs_le.mp (h x hx)).2]
  rfl

lemma cal (lo : d.m = 1) {x y e} (l : x ≤ y) (h : |e * lip| ≤ 1000000) :
    let q := (2 * (Λ * progress d.f.time y) - 2 * (Λ * progress d.f.time x)) + e
    ExpOK q ∧ ‖cexp q‖ = d.cost x y ^ 2 := by
  let f := d.f.time
  let b := 2 * (Λ * progress f y) - 2 * (Λ * progress f x)
  have ok t : ExpOK (2 * (Λ * progress f t)) := by
    rw [two_mul]; exact (logRise_expOK ..).add (logRise_expOK ..)
  have ex t : cexp (2 * (Λ * progress f t)) = rise f t ^ 2 := by
    rw [two_mul, cexp_add (logRise_expOK ..) (logRise_expOK ..), rise, sq]
  have ob : ExpOK b := (ok y).mono (sub_le_self _ (mul_nonneg zero_le_two
    (mul_nonneg Λ_pos.le (progress_nonneg ..))))
  have eq : cexp b * rise f x ^ 2 = rise f y ^ 2 := by
    rw [← ex, ← cexp_add ob (ok x)]
    rw [show b + 2 * (Λ * progress f x) = _ from sub_add_cancel .., ex]
  have p := subcost (abs_le.mp h).2
  have n := subcost (x := -e) (by rw [neg_mul]; tiny_linarith [(abs_le.mp h).1])
  have en : cexp e * cexp (-e) = 1 := by rw [← cexp_add p.1 n.1]; simp
  refine ⟨ob.add p.1, ?_⟩
  simp only [cost, max_eq_right l, min_eq_left l, boost, ite_eq_left lo]
  rw [cexp_add ob p.1]
  trop [congrArg norm eq, p.2, n.2, congrArg norm en]

/-! ## Pointwise model -/

lemma tilt_allowed {x} (hx : |x| ≤ cut) : |x ^ 2| ≤ cut := by
  rw [abs_pow, sq]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hx.trans cut_lt_one.le)).trans hx

lemma density_sq {x} (hx : |x| ≤ cut) : density x ^ 2 = 1 - (x ^ 2) ^ 2 := by
  rw [sq_density hx, ←pow_mul]

structure Core (x g p χ : 𝓡) : Prop where
  core : |x| ≤ cut
  taper : χ ∈ Icc 0 1
  g_eq : ‖g - χ * power‖ < ‖speed‖
  p_eq : ‖p - χ * power * x ^ 2‖ < ‖speed‖

namespace Core

variable {x g k χ : 𝓡}

lemma upper (h : Core x g k χ) :
    Priced (x ^ 2) (2 * x * speed) (g - x ^ 2 * k)
      (power * density x + 3 / lip * speed) := by
  have cut := tilt_allowed h.core
  have hd : 0 ≤ density x := csqrt_nonneg _
  refine Priced.main (H := χ * power * density x) cut (density_sq h.core)
    (Priced.coarse cut ?_)
  have fee := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left power_pos.le h.taper.2) hd
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg h.taper.1 power_pos.le) hd)]
  have pay : 3 * speed ≤
      (power * density x + 3 / lip * speed - χ * power * density x) * (1 - |x ^ 2|) := by
    rw [show (3 : 𝓡) * speed = (3 / lip * speed) * lip by
      rw [mul_right_comm, div_mul_cancel₀ _ lip_pos.ne']]
    exact mul_le_mul (by tiny_linarith) (room cut) lip_pos.le (by
      have t := mul_nonneg (div_nonneg (by norm_num : (0 : 𝓡) ≤ 3) lip_pos.le) speed_pos.le
      tiny_linarith)
  refine le_trans ?_ pay
  rw [show 3 * speed = 2 * 1 * speed + speed by ring, abs_mul, abs_mul, abs_of_pos speed_pos,
    abs_of_pos zero_lt_two]
  refine add_le_add (by have := speed_pos; gcongr; exact h.core.trans cut_lt_one.le)
    (col_abs_lt speed_pos.le ?_).le
  rw [mul_assoc (χ * power), ←sq, density_sq h.core,
    show g - x ^ 2 * k - χ * power * (1 - (x ^ 2) ^ 2) =
      (g - χ * power) - x ^ 2 * (k - χ * power * x ^ 2) by ring]
  trop [norm_le_of_abs_le cut, h.g_eq, h.p_eq]

lemma lower (h : Core x g k 1) (z : Edge) :
    (power - speed) * density x * im z ≤ g * mass z - k * re z := by
  have cut := tilt_allowed h.core
  have slack : 0 ≤ power - speed := by
    have : (1 : 𝓡) < Λ := by simpa using fixed_lt_Λ 1
    exact sub_nonneg.mpr (le_mul_of_one_le_left speed_pos.le
      ((one_le_div area_pos).mpr (by tiny_linarith [area_upper])))
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (coherence cut (density_sq h.core) z)) slack) ?_
  have e : |k - power * x ^ 2| + |g - power| ≤ speed * (1 - |x ^ 2|) :=
    le_trans (col_lt (mul_nonneg speed_pos.le lip_pos.le) (by
      have b := h.g_eq; have c := h.p_eq
      rw [one_mul] at b c; trop [b, c])).le
      (mul_le_mul_of_nonneg_left (room cut) speed_pos.le)
  have b := (abs_le.mp (error e (cut.trans_lt cut_lt_one)
    (abs_of_nonneg (mass_nonneg z)).le)).1
  unfold E at *
  linear_combination b

end Core

namespace Path
variable [Separated p] {s : 𝓡 → State} {fog : 𝓡 → 𝓡} {z : 𝓡 → Edge} {a b : 𝓡}

lemma model (h : Path d s fog z a b) (lo : d.m = 1) {t k' Y} (ht : t ∈ Icc a b)
    (hx : |v d.f.time t| ≤ cut) (i : d.Info s (Icc a b) t k' Y) :
    Core (v d.f.time t) (d.couple (s t)) (d.detune (s t) Y) d.χ := by
  set x := v d.f.time t
  have ux : u d.f.time t = x * csqrt Δ := by
    rw [← (div_eq_iff sqrtΔ_pos.ne'), ← v_eq]
  have xn := norm_le_of_abs_le hx
  have c := i.near (by rw [ux]; exact (col_abs_lt (sp_pos _).le (by trop [xn])).le)
  have gr := c.grazes h.ok
  rw [lo] at gr
  have q := gr.quadratic (.inl (by rw [ux]; trop [xn]))
  rw [ux, mul_pow, sq_csqrt Δ_pos.le] at q
  have hit : ‖1 - d.k (s t)‖ ≤ ‖Δ‖ := by trop [q, xn]
  refine ⟨hx, h.ok.taper, c.couple h.ok (h.k_nonneg ht) hit, ?_⟩
  rw [detune, show ∀ k A H, (1 - k) * A - k * Y - H * x ^ 2 =
    (1 - k - x ^ 2 * Δ) * A + (A * Δ - H) * x ^ 2 - k * Y by intros; ring]
  trop [hit, q, c.amp h.ok, h.ok.norm_χ, xn, norm_le_of_abs_le c.rate,
    base_norm (u d.f.time t)]

/-! ## Upper price -/

lemma center (h : Path d s fog z a b) (lo : d.m = 1)
    (hc : ∀ t ∈ Icc a b, |v d.f.time t| ≤ cut) :
    d.Step fog z a b := by
  refine h.energy ((ni_v d.f.time).pow 2)
    (((NearlyInternalOn.const (2 * Λ)).mul (ni_prog d.f.time)).add
      ((NearlyInternalOn.const (3 / lip)).mul (ni_v d.f.time)))
    (fun t ht => tilt_allowed (hc t ht)) ?_ ?_
  · intro x hx y hy l
    have b : |(3 / lip * (v d.f.time y - v d.f.time x)) * lip| ≤ 1000000 := by
      rw [mul_right_comm, div_mul_cancel₀ _ lip_pos.ne']
      rw [abs_le]; constructor <;>
        tiny_linarith [(abs_le.mp (hc x hx)).1, (abs_le.mp (hc x hx)).2,
          (abs_le.mp (hc y hy)).1, (abs_le.mp (hc y hy)).2, cut_lt_one]
    have j := cal lo l b
    rw [add_sub_add_comm, ← mul_sub (3 / lip), mul_assoc 2 Λ, mul_assoc 2 Λ]
    exact ⟨j.1, j.2.le⟩
  intro t ht _ _ i
  have v' := (d_v d.f.time t).hasDerivWithinAt (s := Icc a b)
  refine ⟨_, _, v'.pow 2,
    ((d_prog hc ht).const_mul _).add (v'.const_mul _), ?_⟩
  rw [show 2 * Λ * (density (v d.f.time t) * speed / area) = power * density (v d.f.time t) by
    unfold power; ring, h.foggy.zero lo]
  simpa using (h.model lo ht (hc t ht) i).upper

lemma estimate (h : Path d s fog z a b) : d.Step fog z a b := by
  rcases h.ok.carrier with l | k
  · exact h.low l fun _ _ g => g.center l
  exact h.high k

/-! ## Lower price -/

lemma sharp (h : Path d s 0 z a b) (lo : d.m = 1) (full : d.χ = 1)
    (hc : ∀ t ∈ Icc a b, |v d.f.time t| ≤ cut)
    (start : im (d.adjusted s z a) = 2) :
    0 ≤ im (d.adjusted s z b) ∧ d.cost a b ^ 2 ≤ ‖im (d.adjusted s z b)‖ := by
  let f := d.f.time
  let G t := (2 * Λ - area) * progress f t
  have price t (ht : t ≤ b) : ExpOK (G b - G t) ∧ ‖cexp (G b - G t)‖ = d.cost t b ^ 2 := by
    unfold G
    rw [show ∀ u v, (2 * Λ - area) * u - (2 * Λ - area) * v =
      (2 * (Λ * u) - 2 * (Λ * v)) + (-(area * (u - v))) by intros; ring]
    apply cal lo ht
    rw [abs_mul, abs_neg, abs_of_pos lip_pos]
    have l := mul_nonneg area_pos.le (sub_nonneg.mpr (monotone_progress f ht))
    have bound : area * (progress f b - progress f t) ≤ 2 :=
      (mul_le_of_le_one_right area_pos.le
        ((sub_le_self _ (progress_nonneg ..)).trans (progress_le_one ..))).trans area_upper
    rw [abs_of_nonneg l]
    exact ((mul_le_of_le_one_right l (by tiny_linarith [lip_small])).trans bound).trans
      (by norm_num)
  have n := h.ni_adjusted
  have ni : NearlyInternalOn (fun t => im (d.adjusted s z t)) (Icc a b) :=
    (NearlyInternalOn.const _).mul ((n.fst.cim.mul n.snd.cre).sub (n.fst.cre.mul n.snd.cim))
  have l : cexp (G b - G a) * im (d.adjusted s z a) ≤ im (d.adjusted s z b) := by
    refine ni.exp_compare_ge h.le ((NearlyInternalOn.const _).mul (ni_prog f))
      (fun t ht => (price t ht.2).1) ?_
    intro t ht
    have k := Ioo_subset_Icc_self ht
    obtain ⟨_, _, i⟩ := h.rates k
    obtain ⟨_, _, _, b, g, j⟩ := h.adjusted_rhs ht i
    refine ⟨_, _, (moments j).2.2,
      ((d_prog hc k).const_mul _).hasDerivAt (Icc_mem_nhds ht.1 ht.2), ?_⟩
    have m := h.model lo k (hc t k) i
    rw [full] at m
    rw [b, g, show ∀ D, (2 * Λ - area) * (D * speed / area) = (power - speed) * D by
      intro D
      rw [sub_mul, mul_div_cancel₀ _ area_pos.ne', power]
      ring]
    simpa using m.lower _
  rw [start] at l
  have nn := mul_nonneg (cexp_nonneg (G b - G a)) zero_le_two
  exact ⟨nn.trans l, by trop [norm_mono nn l, (price a h.le).2]⟩

omit [Params] [Separated p] in
lemma read (φ : 𝓡) (z : Edge) :
    cabs (pairing (1, wave φ * cI) z) ^ 2 = mass (gauge φ z) + im (gauge φ z) := by
  have e : pairing (1, wave φ * cI) z = (gauge φ z).1 + cI * (gauge φ z).2 := by
    simp [pairing, gauge, star_wave]
    ring
  rw [e, cabs_sq]
  simp [cre_mul, cim_mul, mass, im]
  ring

lemma gain (h : Path d s 0 z (cutL d.f.time) (cutR d.f.time))
    (lo : d.m = 1) (full : d.χ = 1) (start : z (cutL d.f.time) = d.launchPlus s) :
    ‖pairing (d.launchMinus s) (z (cutR d.f.time))‖ = cap 900 := by
  let a := cutL d.f.time
  let b := cutR d.f.time
  have fee : d.cost a b = cap 900 := by
    simp only [cost, max_eq_right h.le, min_eq_left h.le, boost, ite_eq_left lo, a, b,
      rise_post le_rfl, rise_pre le_rfl, norm_gain, norm_one, div_one]
  apply le_antisymm
  · have bound := h.estimate.1
    rw [start] at bound
    trop [bound, fee]
  have hc t (ht : t ∈ Icc a b) : |v d.f.time t| ≤ cut := by
    have x := (strictMono_v d.f.time).monotone (a := cutL d.f.time) ht.1
    have y := (strictMono_v d.f.time).monotone (b := cutR d.f.time) ht.2
    rw [v_cutL] at x; rw [v_cutR] at y
    exact abs_le.mpr ⟨x, y⟩
  have seed : im (d.adjusted s z (cutL d.f.time)) = 2 := by
    rw [adjusted, start, launchPlus, gauge]
    dsimp only
    rw [← mul_assoc, ←wave_add]
    simp [im]
  obtain ⟨nn, price⟩ := h.sharp lo full hc seed
  have r : im (d.adjusted s z b) ≤ cabs (pairing (d.launchMinus s) (z b)) ^ 2 := by
    rw [launchMinus, read]
    exact le_add_of_nonneg_left (mass_nonneg _)
  trop [norm_mono nn r, fee, price, norm_cabs (pairing (d.launchMinus s) (z b))]

end Path
end Tone
variable [Separated p]

/-! ## Stability under shape errors

Transport back to ideal flow. The tariff is multiplicative on
ordered intervals, so tiny generator errors cannot buy any extra gain.
Also carries sharpness from the ideal to the actual flow.
-/

namespace Tone
variable {d : Tone} {s : 𝓡 → State} {fog : 𝓡 → 𝓡} {z : 𝓡 → Edge} {a b : 𝓡}

namespace Ready
variable (h : d.Ready s fog a b)
include h

lemma ni : NearlyInternalOn (fun p => d.gen s fog p.1 p.2) (uIcc a b ×ˢ univ) :=
  ni_gen (d := fun _ => d) (z := Prod.snd) (s := fun _ => s) (fog := fun _ => fog) (t := Prod.fst)
    (.const _) (h.focused.ni.liftLeft)
    (fun _ _ => h.ok) (fun _ k => (h.focused.late _ k.1).pos)
    ((h.foggy.ni (I := uIcc a b)).liftLeft) NearlyInternalOn.id.snd

lemma stable_of
    (bound : ∀ i j, d.Ready s fog i j → uIcc i j ⊆ uIcc a b →
      ∀ y, CTraj (d.gen s fog) y (uIcc i j) → ‖y j‖ ≤ d.cost i j * ‖y i‖) :
    LinStable (d.gen s fog) a b (d.cost a b) := by
  have n := h.ni
  refine ⟨(d.cost_pos ..).le, n, fun t ht =>
    gen_linear d s fog t (n.holdLeft ht), ?_⟩
  intro i hi j hj y hy
  have w := (uIcc_subset_uIcc_left hj).trans (uIcc_subset_uIcc_right hi)
  exact (bound i j ((h.right hi).left hj) w y hy).trans (by trop [d.cost_sub w])

omit [Separated p] in
lemma ideal {q} (k : Profile d.f q (uIcc a b)) : d.Ready q fog a b :=
  ⟨h.ok, ⟨k.ni, q, k, fun _ _ => by rw [sub_self]; trop []⟩,
    h.short, h.foggy, h.travel⟩

lemma ideal_stable (k : Profile d.f s (uIcc a b)) :
    LinStable (d.gen s fog) a b (d.cost a b) := by
  refine h.stable_of ?_
  intro i j g sub y hy
  rcases le_or_gt i j with l | l
  · rw [uIcc_of_le l] at sub hy
    have w : Path d s fog y i j :=
      ⟨l, g.ok, k.mono sub, g.foggy, (abs_le.mp g.short).2, hy⟩
    exact w.estimate.1
  rw [uIcc_of_ge l.le] at sub hy
  have w : Path d s fog y j i :=
    ⟨l.le, g.ok, k.mono sub, g.foggy, by rw [← neg_sub j]; exact (neg_le_abs _).trans g.short, hy⟩
  rw [cost_comm]
  exact w.estimate.2 (g.travel.resolve_left l.not_ge)

/-- Duhamel perturbation, with price absorption. -/
lemma err {q} (k : Profile d.f q (uIcc a b))
    (close : ∀ t ∈ uIcc a b, ‖s t - q t‖ ≤ (cap 800.1)⁻¹)
    (hy : CTraj (d.gen s fog) z (uIcc a b)) :
    ‖z b‖ ≤ d.cost a b * ‖z a‖ ∧
    ‖z b - cflow (d.gen q fog) a b (z a)‖ ≤
      (cap 730)⁻¹ * d.cost a b * ‖z a‖ := by
  let Price B := ∀ t ∈ uIcc a b, ‖z t‖ ≤ d.cost a t * B
  have err (B) (nn : 0 ≤ B) (y : Price B) t (ht : t ∈ uIcc a b) :
      ‖z t - cflow (d.gen q fog) a t (z a)‖ ≤ (cap 730)⁻¹ * d.cost a t * B := by
    have r := (h.ideal k).left ht
    have sub := uIcc_subset_uIcc_left ht
    have kt := k.mono sub
    have st := r.ideal_stable kt
    have ni := st.niOn_cflow .id (.const _) (hy.ni.mono sub)
      (fun _ x => x) (fun _ _ => right_mem_uIcc)
    rw [← cflow_self (v := d.gen q fog) (a := t) (x := z t)]
    refine (ni.norm_sub_le' (A := (cap 730)⁻¹ * d.cost a t * B)
      (fun u hu => st.along_start_deriv hu ((hy.mono sub).deriv u hu)) ?_).trans
      (by trop [nn, short_norm r.short])
    intro u hu
    have sr := (r.right hu).ideal_stable (kt.mono (uIcc_subset_uIcc_right hu))
    refine (sr.cflow_bound _).trans ?_
    have late := kt.late u hu
    have near := h.ok.nearby late (close u (sub hu))
    trop [near.gen_small h.ok h.ok late (h.focused.late u (sub hu)) fog (z u),
      d.cost_comp hu, y u (sub hu), nn]
  obtain ⟨M, m⟩ := hy.ni.interval_bounded
  have test : AbsorptionTest Price :=
    .all fun t => .all fun _ => (AbsorptionTest.bound _).scale (d.cost_pos a t).le
  have charge : Price ‖z a‖ := by
    refine test.absorb_max (norm_nonneg _) (by trop : (cap 730)⁻¹ < 1)
      ⟨M, fun t ht => by trop [m t ht]⟩ ?_
    intro B hb y t ht
    have st := ((h.ideal k).left ht).ideal_stable (k.mono (uIcc_subset_uIcc_left ht))
    have nn := (norm_nonneg _).trans hb.le
    trop [err B nn y t ht, st.cflow_bound (z a), nn]
  exact ⟨charge b right_mem_uIcc, err _ (norm_nonneg _) charge b right_mem_uIcc⟩

/-- Propagator price bound. -/
public lemma stable : LinStable (d.gen s fog) a b (d.cost a b) :=
  h.stable_of (fun _ _ g _ _ hy =>
    let ⟨_, k, c⟩ := g.focused.close
    (g.err k c hy).1)

end Ready

open scoped DiffRules

/-- Matching gain at the fundamental (measured by cross pairing). -/
public lemma Ready.gain
    (h : d.Ready s 0 (cutL d.f.time) (cutR d.f.time)) (low : d.m = 1) (hc : d.χ = 1) :
    ‖pairing (d.launchMinus s) (cflow (d.gen s 0) (cutL d.f.time) (cutR d.f.time)
      (d.launchPlus s))‖ = cap 900 := by
  obtain ⟨q, k, close⟩ := h.focused.close
  have phase t ht := (h.ok.nearby (k.late t ht) (close t ht)).2.1
  have xl : ‖d.launchPlus s - d.launchPlus q‖ < 1 := by
    unfold launchPlus; trop [phase _ left_mem_uIcc]
  have xr : ‖d.launchMinus s - d.launchMinus q‖ < 1 := by
    unfold launchMinus; trop [phase _ right_mem_uIcc]
  have l := ((cutL_lt d.f.time).trans (lt_cutR _)).le
  have st := (h.ideal k).ideal_stable k
  have w : Path d q 0 (fun t => cflow (d.gen q 0) (cutL d.f.time) t (d.launchPlus q))
      (cutL d.f.time) (cutR d.f.time) :=
    ⟨l, h.ok, uIcc_of_le l ▸ k, h.foggy, (abs_le.mp h.short).2, uIcc_of_le l ▸ st.traj _⟩
  have m := w.gain low hc cflow_self
  have e := (h.err k close (h.stable.traj (d.launchPlus s))).2
  rw [cflow_self] at e
  have u := st.cflow_bound (d.launchPlus s - d.launchPlus q)
  rw [st.cflow_sub] at u
  set y := cflow (d.gen s 0) _ _ (d.launchPlus s)
  let x := cflow (d.gen q 0) (cutL d.f.time) (cutR d.f.time) (d.launchPlus q)
  have r : ‖y - x‖ < cap 900 := by
    rw [← sub_add_sub_cancel y (cflow (d.gen q 0) (cutL d.f.time) (cutR d.f.time) (d.launchPlus s)) x]
    trop [e, u, xl]
  have v : ‖pairing (d.launchMinus s) y - pairing (d.launchMinus q) x‖ < cap 900 := by
    unfold pairing; trop [r, xr, st.cflow_bound (d.launchPlus q)]
  trop [m, v]

end Tone
end PressureFeedback.ShearAmplifier

end

end OAI.MathematicalPhysics.NavierStokes
