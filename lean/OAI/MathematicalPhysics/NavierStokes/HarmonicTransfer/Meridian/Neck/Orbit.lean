module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Neck.NetworkPolynomialAndStaticTests
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Dynamics
public import OAI.Analysis.AsymptoticField.MVT
public import OAI.Analysis.AsymptoticField.Derivative
public import OAI.Analysis.AsymptoticField.Comparison


open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Meridian.Neck
open Analysis.AsymptoticField Set Dynamics
open scoped FastNormed FastCol FastAv

variable [Scale]

open Filter
open Long (clock run)
open Long.Transit (clock₀ clock_ord)
open scoped Topology

section

lemma clock_len {s t} (hs : s ∈ clock) (ht : t ∈ clock) : t - s ≼ₐ clogN :=
  Long.Transit.clock_sub ht hs
lemma run_zero : 0 ∈ run := ⟨clock₀, le_rfl⟩
lemma run_ord : run.OrdConnected := clock_ord.inter ordConnected_Ici

def sample (K : State → 𝓡) (p : State) : Sample := (K p, da K p, dz K p)

/-- Hypotheses on K = stream / a. -/
structure Driver (r : 𝓡) (K : State → 𝓡) : Prop extends Engine K where
  radius : Radius r
  close {x} (t) : Safe x → Close r x (sample K (t, x))
  tiny {p : State} : Safe p.2 →
    dt K p ≺ₚ 1 ∧ da (dt K) p ≺ₚ 1 ∧ dz (dt K) p ≺ₚ 1

variable {r : 𝓡} {K : State → 𝓡} {x : Plane}

namespace Driver

variable (D : Driver r K)
include D

lemma sample_lim (t) (hx : Limited x) : Limited (sample K (t, x)) :=
  (D.av (p := (t, x)) hx).limited.prod
    ((D.av_da (p := (t, x)) hx).limited.prod (D.av_dz (p := (t, x)) hx).limited)

lemma tests (t) (hx : Safe x) : Tests r x (sample K (t, x)) :=
  D.radius.tests hx (D.sample_lim _ hx.lim) (D.close t hx)

lemma speed (t) (hx : Safe x) : cmag (wind K (t, x)) ≼ₐ (ρ x) ^ 8 := by
  have h := D.close t hx
  have hk : K (t, x) ≼ₐ (ρ x) ^ 9 := h.k D.radius.lim hx
  have ha : da K (t, x) ≼ₐ (ρ x) ^ 8 := h.a D.radius.lim hx
  have hz' : dz K (t, x) ≼ₐ (ρ x) ^ 8 := h.h D.radius.lim hx
  unfold wind g
  ptrop [hk, ha, hz', hx.lim, limited_ρ hx.lim]

end Driver

/-- Motion starting near the short circle. -/
structure Voyage (r : 𝓡) (K : State → 𝓡) (X : 𝓡 → Plane) : Prop extends Driver r K where
  ni : NearlyInternalOn X clock
  deriv {t} : t ∈ clock → HasDerivAt X (wind K (t, X t)) t
  lim {t} : t ∈ clock → Limited (X t)
  round : ∃ u, Round r (X 0) u

lemma Round.limited {u} (h : Round r x u) (hr : Radius r) : Limited x := by
  actrop [h.lim, h.2, hr.lim]

lemma Driver.voyage (D : Driver r K) {u} (hx : Round r x u) :
    Voyage r K (fun t => move K 0 t x) := by
  have h := D.flow.traj clock₀ (mem_univ x)
  refine ⟨D, h.ni,
    fun ht => (h.deriv _ ht).hasDerivAt (Long.Transit.clock_mem ht),
    fun ht => D.lim_move clock₀ ht (hx.limited D.radius), u, ?_⟩
  simpa only [move_same] using hx

/-! ## Motion calculus -/

section
variable {X : 𝓡 → Plane} {t : 𝓡} {v : Plane}

lemma deriv_fst (h : HasDerivAt X v t) : HasDerivAt (fun t => (X t).1) v.1 t :=
  h.fst

lemma deriv_snd (h : HasDerivAt X v t) : HasDerivAt (fun t => (X t).2) v.2 t :=
  h.snd
end

variable {X : 𝓡 → Plane} {t : 𝓡}

namespace Voyage
variable (M : Voyage r K X)
include M

lemma deriv_a (ht : t ∈ clock) :
    HasDerivAt (fun t => (X t).1) (-(X t).1 * dz K (t, X t)) t :=
  deriv_fst (M.deriv ht)
lemma deriv_z (ht : t ∈ clock) :
    HasDerivAt (fun t => (X t).2) (g K (t, X t)) t :=
  deriv_snd (M.deriv ht)

lemma deriv_state (ht : t ∈ clock) :
    HasDerivAt (fun t => (t, X t)) (1, wind K (t, X t)) t :=
  (hasDerivAt_id t).prodMk (M.deriv ht)

lemma ni_state : NearlyInternalOn (fun t => (t, X t)) clock := NearlyInternalOn.id.prod M.ni
lemma ni_H : NearlyInternalOn (fun t => H K (t, X t)) clock := M.regular_H.ni.after M.ni_state

lemma deriv_H (ht : t ∈ clock) :
    HasDerivAt (fun t => H K (t, X t)) ((X t).1 * dt K (t, X t)) t := by
  have hd := hasDerivAt_dirDerivWithin_comp (M.regular_H.regAt univ_mem).diff (M.deriv_state ht)
  rw [M.dirDerivWithin_H] at hd
  refine hd.congr_deriv ?_
  unfold wind U dot
  ring

lemma lim_a (ht : t ∈ clock) : (X t).1 ≼ₐ 1 := limited_real.mp (M.lim ht).fst
lemma lim_z (ht : t ∈ clock) : (X t).2 ≼ₐ 1 := limited_real.mp (M.lim ht).snd
lemma lim_K (ht : t ∈ clock) : K (t, X t) ≼ₐ 1 :=
  limited_real.mp ((M.av (p := (t, X t)) (M.lim ht)).limited)

lemma H_scale (ht : t ∈ clock) : H K (t, X t) ≼ₐ (X t).1 := by
  unfold H; ctrop [M.lim_K ht]

/-- Uniqueness on the axis by ordinary Grönwall. -/
lemma axis {s} (hs : s ∈ clock) (ht : t ∈ clock)
    (hz0 : (X s).1 = 0) : (X t).1 = 0 := by
  have sub := clock_ord.uIcc_subset hs ht
  obtain ⟨u, hu, hmax⟩ := kSet_uIcc.exists_isMaxOn ⟨s, left_mem_uIcc⟩
    (ni_cmag.after (M.regular_dz.ni.after (M.ni_state.mono sub)))
  have hl := (M.av_dz (p := (u, X u)) (M.lim (sub hu))).limited
  have h := gronwall_cmag (M.ni.fst.mono sub)
    (fun _ hv => (M.deriv_a (sub hv)).hasDerivWithinAt)
    (cmag_nonneg _) (le_refl 0)
    (exp_ok_length (clock_len hs ht) (limited_cmag.mpr hl))
    (fun v hv => by
      rw [add_zero, mul_comm (cmag _) _, cmag_real, abs_mul, abs_neg]
      rw [← cmag_real, ← cmag_real]
      exact mul_le_mul_of_nonneg_left (hmax hv) (cmag_nonneg _))
  simpa [hz0, cmag_real] using h

lemma places : Places (X 0) :=
  M.round.elim fun _ hr => M.radius.places (M.lim clock₀) hr

lemma fat : 1 ≼ₐ (X 0).1 := by ctrop [M.places.1]

lemma start {u v} (hx : Round r (X 0) u) (hv : Limited v) :
    Start r (X 0) (sample K (0, X 0)) u v :=
  M.radius.start (M.lim clock₀) hx (M.sample_lim _ (M.lim clock₀))
    (M.close _ M.places.safe) hv

lemma low : |H K (0, X 0)| < r / 2 :=
  M.round.elim fun _ hr => (M.start hr limited_zero).low

lemma pos (ht : t ∈ clock) : 0 < (X t).1 := by
  by_contra! h
  have hp : 0 < (X 0).1 := (by norm_num : (0 : 𝓡) < 1 / 2).trans M.places.1
  have hs := clock_ord.uIcc_subset ht clock₀
  obtain ⟨u, hu, hz⟩ := (M.ni.fst.mono hs).ivt (mem_uIcc.mpr (.inl ⟨h, hp.le⟩))
  exact hp.ne' (M.axis (hs hu) clock₀ hz)

end Voyage

end

/-!
## Network confinement and forward radius ratios

The tiny variation of energy suffices on the whole run. Slow vertices
can't be approached too closely. A key estimate concerns passing to the
axis: the radial coordinate can become extremely small but it can never
grow again except by a polylogarithmic factor.
-/

section
variable {f : 𝓡 → 𝓡} {s t c : 𝓡}

lemma hit_up (hst : s ≤ t) (hf : NearlyInternalOn f (Icc s t)) (hs : f s ≤ c) (ht : c ≤ f t) :
    ∃ u ∈ Icc s t, f u = c ∧ ∀ v ∈ Icc s u, f v ≤ c := by
  rw [← uIcc_of_le hst] at hf
  obtain ⟨u, hu, e, h⟩ := hf.hit hs ht
  rw [uIcc_of_le hst] at hu
  rw [uIcc_of_le hu.1] at h
  exact ⟨u, hu, e, h⟩

lemma hit_slope {d} (hst : s ≤ t) (hs : f s < c) (he : f t = c)
    (h : ∀ u ∈ Icc s t, f u ≤ c) (hd : HasDerivAt f d t) : 0 ≤ d := by
  have hlt : s < t := lt_of_le_of_ne hst (by rintro rfl; exact hs.ne he)
  apply col_deriv_nonneg hd
  filter_upwards [Ico_mem_nhdsLT hlt] with x hx
  exact (h x ⟨hx.1, hx.2.le⟩).trans_eq he.symm

lemma barrier (hst : s ≤ t) (hf : NearlyInternalOn f (Icc s t)) (hs : c < f s)
    (hd : ∀ u ∈ Icc s t, f u = c → ∃ d, HasDerivAt f d u ∧ 0 < d) :
    c < f t := by
  by_contra! ht
  obtain ⟨u, hu, e, h⟩ := hit_up hst hf.neg (neg_le_neg hs.le) (neg_le_neg ht)
  obtain ⟨d, hd, hp⟩ := hd u hu (neg_injective e)
  exact (neg_neg_of_pos hp).not_ge (hit_slope (f := fun v => -f v) hu.1 (neg_lt_neg hs) e h hd.neg)
end

lemma earlier {t} (ht : t ∈ run) : Icc 0 t ⊆ run := run_ord.out run_zero ht

lemma during {t} (ht : t ∈ run) : Icc 0 t ⊆ clock := clock_ord.out clock₀ ht.1

lemma χdrift {t} (ht : t ∈ clock) : t * χ ^ 9 ≺ₐ 1 := by
  unfold χ; ctrop [show t ≼ₐ clogN from ht]

namespace Voyage
variable {r : 𝓡} {K : State → 𝓡} {X : 𝓡 → Plane} {s t : 𝓡}
variable (M : Voyage r K X)
include M

/-- Can't fall too near a slow vertex while in the zone. -/
lemma safe_until (ht : t ∈ run) (h : ∀ u ∈ Icc 0 t, Zone (X u)) : Safe (X t) := by
  refine ⟨h t (right_mem_Icc.mpr ht.2), ?_⟩
  by_contra! he
  have hn := ni_ρ.after M.ni
  have hs := M.places.2.2
  have hχ : χ < 2 * χ := by linarith only [χpos]
  obtain ⟨u, hu, eu, hlo⟩ := hit_up ht.2 (hn.neg.mono (during ht))
    (neg_le_neg (hχ.trans hs).le) (neg_le_neg he.le)
  have eu := neg_injective eu
  -- From the hit at χ work backwards to a hit at 2χ.
  have hc := during ht hu
  obtain ⟨v, hv, ev, hhi⟩ := (hn.mono (clock_ord.uIcc_subset hc clock₀)).hit
    (eu.le.trans hχ.le) hs.le
  rw [uIcc_of_ge hu.1] at hv
  have hc' := clock_ord.out clock₀ hc hv
  -- Use the slow speed on this annulus.
  have sub := clock_ord.uIcc_subset hc hc'
  obtain ⟨w, hw, hm⟩ := NearlyInternalOn.exists_cmag_sub_le (M.ni.mono sub) fun _ hw =>
    (M.deriv (sub hw)).hasDerivWithinAt
  have hhi := hhi w hw
  rw [uIcc_of_ge hv.2] at hw
  have hlo : χ ≤ ρ (X w) := neg_le_neg_iff.mp (hlo w ⟨hv.1.trans hw.1, hw.2⟩)
  have hwi : w ∈ Icc 0 t := ⟨hv.1.trans hw.1, hw.2.trans hu.2⟩
  have hw' := M.speed w ⟨h w hwi, hlo⟩
  have hl := lip_ρ (M.lim hc') (M.lim hc)
  rw [ev, eu, show 2 * χ - χ = χ by ring] at hl
  have htime : (v - u) * χ ^ 7 ≺ₐ 1 := by unfold χ; ctrop [clock_len hc hc']
  actrop [χpos, hl, hlo, hhi, hw', hm, htime]

lemma drift (hs : s ∈ clock) (ht : t ∈ clock) (hst : s ≤ t)
    {b} (hb : 0 < b) (h : ∀ u ∈ Icc s t, Safe (X u) ∧ (X u).1 ≼ₚ b) :
    H K (t, X t) - H K (s, X s) ≺ₚ b := by
  have sub := clock_ord.out hs ht
  obtain ⟨u, hu, e⟩ := (M.ni_H.mono sub).mvt_Icc hst fun _ hu => M.deriv_H (sub hu)
  rw [e]
  ctrop [clock_len hs ht, hb, (h u hu).2, (M.tiny (p := (u, X u)) (h u hu).1).1]

/-- A too-large radius increase would produce a hit in the contracting regime. -/
lemma ratio_safe (hs : s ∈ clock) (ht : t ∈ clock) (hst : s ≤ t)
    (h : ∀ u ∈ Icc s t, Safe (X u)) : (X t).1 ≼ₚ (X s).1 := by
  by_contra he
  let b := csqrt ((X s).1 * (X t).1)
  have hb : 0 < b := by unfold b; ctrop [M.pos hs, M.pos ht]
  have bs : (X s).1 ≺ₚ b := by unfold b; ctrop [M.pos hs, M.pos ht, he]
  have bt : b ≺ₚ (X t).1 := by unfold b; ctrop [M.pos hs, M.pos ht, he]
  have lt : (X s).1 < b := by ctrop [bs, hb]
  obtain ⟨u, hu, e, cap⟩ := hit_up hst (M.ni.fst.mono (clock_ord.out hs ht)) lt.le
    (by ctrop [bt, M.pos ht])
  have hc := clock_ord.out hs ht hu
  have hd := M.drift hs hc hu.1 hb fun v hv =>
    ⟨h v ⟨hv.1, hv.2.trans hu.2⟩, by ctrop [cap v hv, M.pos (clock_ord.out hs hc hv)]⟩
  have hm : H K (u, X u) ≺ₚ b := by ctrop [hd, bs, M.H_scale hs]
  have ha : (X u).1 ≺ₚ 1 := by ctrop [e, bt, M.lim_a ht]
  have hk : K (u, X u) ≺ₚ 1 := by unfold H at hm; ctrop [e, hm]
  have hhalf : 1 / 2 < dz K (u, X u) := ((M.tests u (h u hu)).saddle ha hk).2
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos (M.pos hc))
    ((by norm_num : (0 : 𝓡) < 1 / 2).trans hhalf)).not_ge
    (hit_slope hu.1 lt e cap (M.deriv_a hc))

lemma drift_safe (hs : s ∈ clock) (ht : t ∈ clock) (hst : s ≤ t)
    (h : ∀ u ∈ Icc s t, Safe (X u)) :
    H K (t, X t) - H K (s, X s) ≺ₚ (X s).1 :=
  M.drift hs ht hst (M.pos hs) fun u hu =>
    ⟨h u hu, M.ratio_safe hs (clock_ord.out hs ht hu) hu.1
      fun v hv => h v ⟨hv.1, hv.2.trans hu.2⟩⟩

/-- Terminal nonnegative energy prohibits crossing the negative ring,
because the drift is tiny *even on the radial scale at the crossing*. -/
lemma inner (ht : t ∈ run) (h : ∀ w ∈ Icc 0 t, Safe (X w))
    (he : 0 ≤ H K (t, X t)) (hs : s ∈ Icc 0 t) : d (X s) < 4 := by
  by_contra! bad
  obtain ⟨u, hu, eu, -⟩ := hit_up hs.1
    ((ni_d.after M.ni).mono (during (earlier ht hs))) M.places.2.1.le bad
  have hu : u ∈ Icc 0 t := ⟨hu.1, hu.2.trans hs.2⟩
  have cu := during ht hu
  have dr := M.drift_safe cu ht.1 hu.2 fun w hw => h w ⟨hu.1.trans hw.1, hw.2⟩
  have lo : (X u).1 * r < H K (t, X t) - H K (u, X u) := by
    refine lt_of_lt_of_le ?_ (sub_le_sub_right he (H K (u, X u)))
    rw [H, zero_sub, ← mul_neg]
    exact mul_lt_mul_of_pos_left (lt_neg_of_lt_neg ((M.tests u (h u hu)).ring4 eu)) (M.pos cu)
  ctrop [lo, mul_pos (M.pos cu) M.radius.pos, M.radius.fat, dr]

lemma confine (ht : t ∈ run) : d (X t) < 16 := by
  by_contra! he
  have hs := M.places.2.1.le
  have hn := ni_d.after M.ni
  obtain ⟨v, hv, ev, hall⟩ := hit_up ht.2 (hn.mono (during ht))
    (hs.trans (by norm_num)) he
  have rv := earlier ht hv
  have safe u (hu : u ∈ Icc 0 v) := M.safe_until (earlier rv hu)
    fun w hw => ⟨(M.pos (during (earlier rv hu) hw)).le, hall w ⟨hw.1, hw.2.trans hu.2⟩⟩
  have hv' := right_mem_Icc.mpr hv.1
  have hp := M.radius.pos.trans ((M.tests v (safe v hv')).ring16 ev)
  have hd := M.inner rv safe (mul_pos (M.pos rv.1) hp).le hv'
  rw [ev] at hd
  norm_num at hd

lemma safe (ht : t ∈ run) : Safe (X t) :=
  M.safe_until ht fun _ hu =>
    ⟨(M.pos (during ht hu)).le, (M.confine (earlier ht hu)).le⟩

lemma ratio (hs : s ∈ run) (ht : t ∈ run) (hst : s ≤ t) :
    (X t).1 ≼ₚ (X s).1 :=
  M.ratio_safe hs.1 ht.1 hst fun _ hu => M.safe (run_ord.out hs ht hu)

lemma drift_radius (hs : s ∈ run) (ht : t ∈ run) (hst : s ≤ t) :
    H K (t, X t) - H K (s, X s) ≺ₚ (X s).1 :=
  M.drift_safe hs.1 ht.1 hst fun _ hu => M.safe (run_ord.out hs ht hu)

lemma drift_zero (ht : t ∈ run) : H K (t, X t) - H K (0, X 0) ≺ₚ 1 := by
  ctrop [M.drift_radius run_zero ht ht.2, M.lim_a clock₀]

lemma tests_at (ht : t ∈ run) : Tests r (X t) (sample K (t, X t)) :=
  M.tests t (M.safe ht)

/-- Passing near a critical point is excluded, by energy and the network tests.
Here we use weighted coordinates even at the saddle. -/
lemma regular (ht : t ∈ run) : 1 ≼ₚ cmag (U K (t, X t)) := by
  have hd : |H K (t, X t) - H K (0, X 0)| < r / 2 := by
    ctrop [M.drift_zero ht, M.radius.fat, half_pos M.radius.pos]
  apply (M.tests_at ht).regular
  show |H K (t, X t)| ≤ r
  linarith only [hd, abs_sub_abs_le_abs_sub (H K (t, X t)) (H K (0, X 0)), M.low]

lemma tiny_start (ht : t ∈ run) (ha : (X t).1 ≺ₚ 1) : H K (0, X 0) ≺ₚ 1 := by
  ctrop [M.drift_zero ht, M.H_scale ht.1, ha]

/-- Tiny-radius endpoint has come through the saddle. -/
lemma saddle_time (ht : t ∈ run) (ha : (X t).1 ≺ₚ 1) :
    ∃ s ∈ Icc 0 t, (X s).1 ≺ₚ 1 ∧ K (s, X s) ≺ₚ 1 := by
  let b := csqrt (X t).1
  have hp := M.pos ht.1
  have hf := M.fat
  obtain ⟨s, hs, he, -⟩ := hit_up ht.2 (M.ni.fst.neg.mono (during ht)) (c := -b)
    (neg_le_neg (by unfold b; ctrop [hp, ha, hf, M.pos clock₀]))
    (neg_le_neg (by unfold b; ctrop [hp, ha]))
  have e : (X s).1 = csqrt (X t).1 := neg_injective he
  have hm := M.drift_radius (earlier ht hs) ht hs.2
  have hm' : H K (s, X s) ≺ₚ (X s).1 := by ctrop [e, hm, hp, ha, M.H_scale ht.1]
  unfold H at hm'
  exact ⟨s, hs, by ctrop [e, hp, ha], by ctrop [hm']⟩

/-- Hence it started on the lower side, since z cannot cross 1 downwards. -/
lemma side (ht : t ∈ run) (ha : (X t).1 ≺ₚ 1) : (X 0).2 ≤ 1 := by
  obtain ⟨s, hs, ha', hk⟩ := M.saddle_time ht ha
  have rs := earlier ht hs
  have he := ((M.tests_at rs).saddle ha' hk).1
  by_contra! h
  have hh := barrier hs.1 (M.ni.snd.mono (during rs)) h fun u hu e => by
    have ru := earlier rs hu
    have hm : H K (u, X u) ≺ₚ 1 := by ctrop [M.tiny_start ht ha, M.drift_zero ru]
    exact ⟨_, M.deriv_z ru.1, (M.tests_at ru).barrier e hm⟩
  ctrop [he, hh, χinf]

/-- If the endpoint energy is exactly zero and we start on the crossing,
we can maintain the hypotheses of the aiming test. -/
lemma aim_through (ht : t ∈ run) (hz0 : (X 0).2 ≤ 1 - r / 2)
    (he : H K (t, X t) = 0) (hs : s ∈ Icc 0 t) :
    g K (s, X s) + r ^ 12 * (1 - dz K (s, X s)) < χ ^ 9 := by
  have aimAt u (hu : u ∈ Icc 0 t) :=
    (M.tests_at (earlier ht hu)).aim
      (M.inner ht (fun _ h => M.safe (earlier ht h)) he.ge hu).le
      (show K (u, X u) ≺ₚ 1 by
        have dr := M.drift_radius (earlier ht hu) ht hu.2
        rw [he, H] at dr
        ctrop [dr])
  refine (aimAt s hs).2 ?_
  have sub := during (earlier ht hs)
  obtain ⟨u, hu, em⟩ := (M.ni.snd.mono sub).mvt_Icc hs.1 fun _ h => M.deriv_z (sub h)
  have hg : g K (u, X u) < χ ^ 9 := (aimAt u ⟨hu.1, hu.2.trans hs.2⟩).1
  have cap : s * χ ^ 9 < r / 4 := by
    have hp := M.radius.pos
    ctrop [M.radius.fat, χdrift (during ht hs), show 0 < r / 4 by positivity]
  linarith only [hz0, em, mul_le_mul_of_nonneg_left hg.le hs.1, cap]

end Voyage

/-!
## Precise exponential rate

Comparisons for the lower radial bound and for the point aimed at the saddle.
-/

private lemma comparison {f e : 𝓡 → 𝓡} {σ t : 𝓡} (ht : t ∈ run) (hs : σ ≼ₐ 1)
    (hf : NearlyInternalOn f (Icc 0 t)) (hp : 0 ≤ f t) (hi : f 0 ≼ₐ 1)
    (he : NearlyInternalOn e (Icc 0 t)) (hel : ∀ u ∈ Icc 0 t, e u ≼ₐ 1)
    (hd : ∀ u ∈ Icc 0 t, ∃ a b, HasDerivAt f a u ∧ HasDerivAt e b u ∧ a ≤ (σ + b) * f u) :
    f t ≼ₐ cexp (σ * t) := by
  have ht' := right_mem_Icc.mpr ht.2
  have ht'' : t ≼ₐ clogN := ht.1
  have h := hf.exp_compare ht.2 (((NearlyInternalOn.const σ).mul NearlyInternalOn.id).add he)
    (fun u hu => exp_ok_of_arch (by
      ctrop [hs, ht'', hel t ht', hel u hu, show u ≼ₐ clogN from during ht hu]))
    (by
      intro u hu
      obtain ⟨a, b, ha, hb, hle⟩ := hd u (Ioo_subset_Icc_self hu)
      exact ⟨a, σ + b, ha, by simpa only [mul_one] using!
        ((hasDerivAt_id u).const_mul σ).add hb, hle⟩)
  have hl : Limited (e t - e 0) := by actrop [hel t ht', hel 0 (left_mem_Icc.mpr ht.2)]
  rw [mul_zero, zero_add, add_sub_assoc,
    cexp_add (exp_ok_of_arch (by ctrop [hs, ht''])) hl.exp_ok] at h
  actrop [h, hp, hi, hl.cexp]

namespace Voyage
variable {r : 𝓡} {K : State → 𝓡} {X : 𝓡 → Plane} {t : 𝓡}

private lemma barrier_alg {a h k b C η : 𝓡} (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < C) (he : 0 < η)
    (hh : h - 1 ≤ C * (a + k + η)) (hk : a * k ≤ b + η * a)
    (B : 𝓡) (hB : B = a + C * b) :
    a * h / B ^ 2 ≤ (1 + 2 * C * η) * (B⁻¹ + C) := by
  have ha' : a ≤ B := hB ▸ le_add_of_nonneg_right (mul_nonneg hc.le hb)
  have hp := ha.trans_le ha'
  rw [div_le_iff₀ (by positivity), mul_assoc, add_mul (B⁻¹), pow_two, ← mul_assoc (B⁻¹),
    inv_mul_cancel₀ hp.ne', one_mul, ← pow_two]
  have hq := pow_le_pow_left₀ ha.le ha' 2
  have hr : a ≤ B + C * B ^ 2 := ha'.trans (le_add_of_nonneg_right (by positivity))
  -- First three terms give a*h ≤ B + C*a² + 2*C*η*a.
  linear_combination a * hh + C * hk - hB + C * hq + 2 * C * η * hr

variable (M : Voyage r K X)
include M

private lemma end_energy {s} (ht : t ∈ run) (hs : s ∈ Icc 0 t) :
    (X s).1 * |K (s, X s)| ≤ |H K (t, X t)| + χ ^ 9 * (X s).1 := by
  have hp := M.pos (during ht hs)
  have he : |H K (t, X t) - H K (s, X s)| ≤ χ ^ 9 * (X s).1 := by
    ctrop (mode := polylog) [M.drift_radius (earlier ht hs) ht hs.2,
      mul_pos (pow_pos χpos 9) hp, χpoly]
  rw [abs_sub_comm] at he
  have h := (abs_sub_abs_le_abs_sub (H K (s, X s)) _).trans he
  rw [H, abs_mul, abs_of_pos hp] at h
  exact sub_le_iff_le_add'.mp h

/-- Reciprocal barrier with an offset using the terminal absolute energy. -/
lemma lower (ht : t ∈ run) : cexp (-t) ≼ₐ (X t).1 := by
  let C := r⁻¹
  have hc : 0 < C := inv_pos.mpr M.radius.pos
  have cl : C ≼ₐ 1 := by unfold C; ctrop [M.radius.fat]
  let B s := (X s).1 + C * |H K (t, X t)|
  have hp {s} (hs : s ∈ clock) : 0 < B s :=
    add_pos_of_pos_of_nonneg (M.pos hs) (mul_nonneg hc.le (abs_nonneg _))
  have hn : NearlyInternalOn B (Icc 0 t) := (M.ni.fst.mono (during ht)).add (.const _)
  have key : (B t)⁻¹ + C ≼ₐ cexp (1 * t) := by
    refine comparison (f := fun s => (B s)⁻¹ + C) ht (by ctrop)
      ((hn.inv (fun _ hs => (hp (during ht hs)).ne')).add (.const C))
      (add_nonneg (inv_nonneg.mpr (hp ht.1).le) hc.le) ?_
      (NearlyInternalOn.id.mul (.const (2 * C * χ ^ 9))) ?_ ?_
    · unfold B
      ctrop [M.fat, M.pos clock₀, hc, cl]
    · intro s hs
      ctrop [cl, χdrift (during ht hs)]
    · intro s hs
      have rs := earlier ht hs
      have hd : HasDerivAt B _ s := (M.deriv_a rs.1).add_const _
      refine ⟨_, 2 * C * χ ^ 9, (hd.inv (hp rs.1).ne').add_const _,
        by simpa only [one_mul] using! (hasDerivAt_id s).mul_const (2 * C * χ ^ 9), ?_⟩
      rw [neg_mul, neg_neg]
      refine barrier_alg (M.pos rs.1) (abs_nonneg _) hc (pow_pos χpos _) ?_
        (M.end_energy ht hs) _ rfl
      exact (le_inv_mul_iff₀ M.radius.pos).mpr (M.tests_at rs).upper.le
  have hb : B t ≼ₐ (X t).1 := by unfold B; ctrop [M.H_scale ht.1, cl]
  rw [one_mul] at key
  rw [cexp_neg (exp_ok_of_arch ht.1)
    (exp_ok_of_arch (by ctrop [show t ≼ₐ clogN from ht.1]))]
  ctrop [key, hb, hp ht.1, hc]

/-- Complementary exponential estimate for a successful shot.
Compare with growth rate −1 plus total derivative of a limited correction,
essentially a multiple of z. -/
lemma upper (ht : t ∈ run) (hz0 : (X 0).2 ≤ 1 - r / 2) (he : H K (t, X t) = 0) :
    (X t).1 ≼ₐ cexp (-t) := by
  rw [← neg_one_mul t]
  let C := (r ^ 12)⁻¹
  have cl : C ≼ₐ 1 := by unfold C; ctrop [M.radius.fat]
  refine comparison (f := fun s => (X s).1) ht (by ctrop) (M.ni.fst.mono (during ht))
    (M.pos ht.1).le (M.lim_a clock₀)
    ((NearlyInternalOn.const C).mul
      ((NearlyInternalOn.id.mul (.const (χ ^ 9))).sub (M.ni.snd.mono (during ht)))) ?_ ?_
  · intro s hs
    ctrop [χdrift (during ht hs), M.lim_z (during ht hs), cl]
  · intro s hs
    have cs := during ht hs
    refine ⟨_, _, M.deriv_a cs,
      (((hasDerivAt_id s).mul_const _).sub (M.deriv_z cs)).const_mul _, ?_⟩
    have hi : 1 - dz K (s, X s) ≤ C * (χ ^ 9 - g K (s, X s)) := by
      apply (le_inv_mul_iff₀ (pow_pos M.radius.pos _)).mpr
      linarith only [M.aim_through ht hz0 he hs]
    rw [one_mul]
    have hp := M.pos cs
    linear_combination (X s).1 * hi

end Voyage

lemma Driver.origin_gap {r K} (D : Driver r K) {t} {x : Plane}
    (hx : x ≈ₛ 0) (hh : 1 ≼ₐ dz K (t, x)) (hk : K (t, x) = 0) :
    cmag x ≼ₐ x.1 := by
  have hn := D.reg.ni.after (f := fun s : 𝓡 => (t, s • x)) (S := Icc 0 1) (by fun_prop)
  have hd (s : 𝓡) : HasDerivAt (fun u => (t, u • x)) (0, x) s :=
    (hasDerivAt_const s t).prodMk (by simpa only [one_smul] using! (hasDerivAt_id s).smul_const x)
  obtain ⟨s, hs, e⟩ := hn.mvt_Icc zero_le_one fun s _ =>
    hasDerivAt_dirDerivWithin_comp (D.reg.regAt Filter.univ_mem).diff (hd s)
  rw [one_smul, zero_smul, hk, D.origin, sub_zero, sub_zero, mul_one, dirDerivWithin_state] at e
  change 0 = 0 * _ + _ + _ at e
  rw [zero_mul, zero_add] at e
  have hxl : Limited x := by actrop [hx]
  have hl : Limited (s • x) := by actrop [hs.1, hs.2, hxl]
  have hm : (t, s • x) ≈ₛ (t, x) :=
    anear_prod.mpr ⟨.refl t, by actrop [hs.1, hs.2, hx]⟩
  have hz' := (D.av_dz (p := (t, x)) hxl).anear hm
  have he : x.2 * dz K (t, s • x) = -(x.1 * da K (t, s • x)) := by linear_combination -e
  have hw : x.2 ≼ₐ x.1 := by
    actrop [he, hz', hh, (D.av_da (p := (t, s • x)) hl).limited]
  rw [cmag_prod, cmag_real, cmag_real]
  ctrop [hw]

lemma Voyage.aim {r K X} (M : Voyage r K X) {t} (ht : t ∈ run)
    (hz0 : (X 0).2 ≤ 1 - r / 2) (he : H K (t, X t) = 0) (h : cexp (-t) ≺ₚ 1) :
    cmag (X t) ≼ₐ cexp (-t) := by
  have hi := M.upper ht hz0 he
  have ha : (X t).1 ≺ₚ 1 := by ctrop [hi, h]
  have hk : K (t, X t) = 0 := (mul_eq_zero.mp he).resolve_left (M.pos ht.1).ne'
  obtain ⟨hz, hh⟩ := (M.tests_at ht).saddle ha (show K (t, X t) ≺ₚ 1 by ctrop [hk])
  change 1 / 2 < Dynamics.dz K (t, X t) at hh
  have hn : X t ≈ₛ 0 := anear_prod.mpr
    ⟨anear_zero.mpr (by ctrop [ha]), anear_zero.mpr (by ctrop [hz, χinf])⟩
  ctrop [hi, M.origin_gap hn (by ctrop [hh]) hk]

end HarmonicTransfer.Meridian.Neck

end

end OAI.MathematicalPhysics.NavierStokes
