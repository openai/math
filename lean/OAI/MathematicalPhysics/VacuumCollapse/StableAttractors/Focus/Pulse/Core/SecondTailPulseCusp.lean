module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Pulse.Core.SecondTailPulseMatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Ledger
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PulseBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges

/-!
# Cusp matching and cancellation

Second half of the leading cancellation.
We show that `signal`, from the same incident oscillation, agrees
with the same `bridge`. Thus both descriptions of the radiation
agree to leading order. Features:

* Localization in the echo sum. Any contributing pulse implies
  that we are on a deep flight in its echo (`reachable`).
* On such a flight we get an exact formula in terms of just the
  single-echo shell. The gain in the tree pulsations easily covers
  the non-root nodes, leaving the root to match the desired datum.
  We also account for the change in two arguments.
* Symbol estimates throughout. The comparison on this side,
  unlike on the scroll side, needs no truncation in the variation
  parameter.

The final estimate returns to event coordinates.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Pulse.Core

set_option autoImplicit false

open scoped EvRW

open ER Veil Tail Wedge Set Filter Topology Gauge
open Source (Profile locate Node root)
open Job.Venue (depthSize)
open Band (applyColumn applyColumn_eq)
open scoped Accelerate FastAdditive

variable {c : Source.Config} {j : Job c}
variable {v : j.Venue} {K : Scale} {pin : Bool} {u : ℋ (Harp j)} {s : ℋ (Scroll c)}
  {d : ℋ (ℝ × ℝ → Chord c)} {i : j.Id}

local notation "k" => K.val
local notation "W" => (32 * j.w)

/-! ### Audience localization -/

private def aud (v : j.Venue) (x : Pt) :=
  Source.audience (patches v (2*j.w)) j.root.v j.root.L (x 0) (X.tail x)

private def sent (j : Job c) := uncom j.D.o j.D.b 0

section
variable (hv : v.Sound) (hg : Ground j)
include hv

private theorem wt3 : 3*j.w ≤ W := by linarith only [hv.pos]

private theorem tight : Source.Tight (patches v (2*j.w)) := by
  have hw : 2*j.w ≤ W := by linarith only [hv.pos]
  refine ⟨compact hv hw, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact (hv.packed x (interior_subset (hv.patch i (v.patch_mono _ hw hi)))).1

omit hv in
private theorem locate_eq (hg : Ground j) (p : Pt) :
    X.tail (sent j p) = locate j.root.v (p 0) (X.tail p) := by
  rw [sent, tail_uncom, depth, sub_zero, (drum hg).center, hg.deck.nest.rates]; rfl

include hg

/-- A pulse which can arrive here is represented in a narrow deep flight.
This uses filling by comoving patches. -/
private theorem reach {p : ℋ Pt}
    (hc : Cv (j.D.ρ p) 0) (hp : Ev (X.tail (sent j p) ∈ patches v (2*j.w))) :
    ∃ i : j.Id, Ev (p ∈ (j.beam i).tube j.G (3*j.w)) := by
  have hw : Weights j.D.b := (drum hg).weights
  obtain ⟨x, hx, hl⟩ := exists_cv_mem (tight hv).compact hp
  have ht : Follows (p 0) atBot := by
    rw [Follows, tendsto_atBot]
    intro t
    have hs := (hl.post X.continuous_tail.continuousAt).post hw.rho_reg.continuous.continuousAt
    have hf : Cv ((depth j.D.b 0 t)⁻¹ * j.D.ρ p) 0 := by
      simpa using hc.const_mul (depth j.D.b 0 t)⁻¹
    filter_upwards [hf.eventually_lt hs (hw.rho_pos.mpr ((tight hv).offAxis x hx))] with _ h
    rw [sent, tail_uncom, tail_dil, hw.rho_adil (by unfold depth; positivity)] at h
    by_contra! e
    apply (not_le_of_gt h)
    refine mul_le_mul_of_nonneg_right (inv_anti₀ ?_ ?_) ((drum hg).ρ_nonneg _)
    · exact Real.exp_pos _
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_right e.le 0) (drum hg).κ_pos.le)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨b, hb, hb'⟩ := exists_between (show 2*j.w < 3*j.w by linarith only [hv.pos])
  have hs := hv.com_spread hg.deck (wt3 hv) hb' (z := sent j p)
    (hl.ev (mem_interior_iff_mem_nhds.mp (hv.patch_interior (hb'.le.trans (wt3 hv)) hb hi)))
    (by simpa only [sent, time_uncom])
  simp only [sent, com_uncom] at hs
  refine ⟨i, hs.mono fun h => ?_⟩
  obtain ⟨t, y, hx, he, _⟩ := (interior_subset h).1
  exact ⟨t, y, hx, he⟩

private theorem reachable {p : ℋ Pt} (hc : Cv (j.D.ρ p) 0)
    {r : ℋ ℤ} (hr : Ev (r ∈ aud v p)) :
    ∃ i : j.Id, Ev (j.echo (-r) p ∈ (j.beam i).tube j.G (3*j.w)) := by
  refine reach hv hg ?_ ?_
  · simpa only [Drum.ρ, Drum.θ, j.echo_rel] using hc
  · simp only [locate_eq hg, j.echo_time, j.echo_tail, Int.cast_neg, neg_mul, ← sub_eq_add_neg]
    exact hr

private theorem unique {p : ℋ Pt} (hc : Cv (j.D.ρ p) 0)
    {r : ℋ ℤ} (hp : Ev (j.echo (-r) p ∈ (j.beam i).tube j.G W)) :
    Ev (aud v p ⊆ {r}) := by
  refine Ev.forall_iff.mpr fun l => Ev.imp_iff.mpr fun hl => ?_
  obtain ⟨i', hi⟩ := reachable hv hg hc hl
  evt [hp, hi]
  exact (hv.unique_echo (.inl (Beam.tube_mono (wt3 hv) hi)) (.inl hp)).2

private theorem empty {p : ℋ Pt} (hc : Cv (j.D.ρ p) 0)
    (hp : Ev (p ∉ j.tubes (3*j.w))) :
    Ev (aud v p ⊆ ∅) := by
  refine Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hr => ?_
  obtain ⟨i, hi⟩ := reachable hv hg hc hr
  evt [hp, hi]
  exact hp ⟨i, r, hi⟩
end

private theorem signal_eq (d : Chord c) (μ : Profile) (x : Pt) :
    signal j d μ x = pullSym (jacAt j d (x 0) (X.tail x))
      (Source.cusp (input j d (x 0)).1 (input j d (x 0)).2
        j.root.v j.root.L (fun _ => μ) (x 0) (X.tail x)) := by
  rw [jacAt, X.cons_tail, pullSym_apply]
  rfl

private theorem scalar [c.Ready] (hg : Ground j) {μ : Profile} (hμ : Source.Valid μ)
    (d : Chord c) (x : Pt) (r : ℝ) :
    signal j d (r • μ) x = r • signal j d μ x := by
  rw [signal_eq, signal_eq, ← map_smul, ← Source.cusp_smul hg.deck.good.source hg.deck.good.pos
      (hμ.playlist.lower le_top)]
  rfl

private theorem signal_sum [c.Ready] (hg : Ground j) (hv : v.Sound)
    {x : Pt} (hx : x ∈ j.D.punct)
    (S : Finset ℤ) (hS : aud v x ⊆ S)
    {μ : Profile} (hμ : tsupport μ ⊆ patches v (2*j.w)) :
    ∀ᶠ x in 𝓝 x, ∀ d, signal j d μ x =
      pullSym (jacAt j d (x 0) (X.tail x)) (Source.cut (X.tail x) •
        ∑ r ∈ S, Source.shell (input j d (x 0)).1 (input j d (x 0)).2 j.root.v μ
          (x 0 - r * j.root.L) (X.tail x)) := by
  have hin : ContinuousAt (fun x : Pt => (j.root.v, j.root.L, x 0, X.tail x)) x :=
    continuousAt_const.prodMk (continuousAt_const.prodMk ((continuous_apply _).continuousAt.prodMk
      X.continuous_tail.continuousAt))
  have hn : X.tail x ≠ Cyl.focus := (drum hg).center ▸ hx
  have hm := (tight hv).audience_upper (t := x 0) hg.deck.good.source hg.deck.good.pos hn
  filter_upwards [hin.eventually hm] with x hx d
  rw [signal_eq, Source.cusp_sum (fun r hr e => hr (hS (hx (hμ e))))]

/-! ### Outside the packet -/

private theorem in_ext (hg : Ground j) (hv : v.Sound) :
    j.D.strip ∩ j.D.punct ⊆ v.exterior := by
  rintro _ ⟨hs, hp⟩
  have hd := drum hg
  refine ⟨⟨hd.band_subset_wedge (by linarith only [hd.tail_pos]) hs, hp⟩, fun hb =>
    (hv.cores_subset hg.deck (interior_subset
      (hv.boxes_cores hg.deck ?_ (subset_closure hb)))).2
    (hd.band_subset_cove (by linarith only [hd.tail_small]) hs)⟩
  unfold Job.Venue.half; linarith only [hv.narrow, hv.pos]

private theorem outside [c.Ready] (hg : Ground j) (hv : v.Sound) (h : Input v K pin u s) (n : ℕ)
    {x : ℋ Pt} (hx : Ev (x ∈ j.D.strip ∩ j.D.punct)) (hc : Cv (j.ρ x) 0)
    (hp : Ev (x ∉ j.tubes (3*j.w))) :
    Ev (flash v pin k n u s d =ᶠ[𝓝 (0, x)] 0) := by
  have hc' : Cv (j.D.ρ x) 0 := hc.congr_ev (hx.mono fun hx => ite_eq_left hx.1)
  evt [hx, hp, h.packed.neat, h.packed.focus, empty hv hg hc' hp, (regular hv h n).valid]
    with hx hp hn hf he hμ
  have h₁ := hn.ok.blackout (fun i => hf i _ (in_ext hg hv hx) (fun h =>
    hp (Job.tubes_mono (by linarith only [hv.pos]) h)))
  have h₂ := signal_sum hg hv hx.2 ∅ (by simpa using he) (msg_support hv k n u s)
  filter_upwards [continuousAt_snd.eventually (h₁.and h₂)] with y hy
  simp only [flash, hy.1, scalar hg hμ, hy.2, Finset.sum_empty, smul_zero, map_zero,
    sub_self, Pi.zero_apply]

/-! ### Inside a packet: exact formula -/

namespace Deep
variable {z : ℋ Pt} (hz : Deep v i z) (hg : Ground j) (hv : v.Sound)
include hz hg hv

private theorem radial (r : ℋ ℤ) : Cv (j.D.rel (port v i r z)) 0 := by
  simp only [port, j.echo_rel]
  exact (hv.early_iff hg.deck (hz.tube hv)).mp (by simpa only [v.fly_time] using hz.past)

private theorem unique_port (r : ℋ ℤ) : Ev (aud v (port v i r z) ⊆ ({r} : Set ℤ)) := by
  apply unique (i := i) hv hg
  · have hw : Weights j.D.b := (drum hg).weights
    simpa using! ((hz.radial hg hv r).post X.continuous_tail.continuousAt).post
      hw.rho_reg.continuous.continuousAt
  · simpa only [port, j.echo_neg_echo] using hz.tube hv

private theorem cut_port (r : ℋ ℤ) :
    Ev (∀ᶠ p in 𝓝 (port v i r z), Source.cut (X.tail p) = 1) := by
  have hl : ∀ᶠ x : X 3 in 𝓝 0, len x ≤ 1/150 :=
    continuous_len.continuousAt.eventually (ge_mem_nhds (by rw [len_zero]; norm_num))
  evt [(hz.radial hg hv r).ev hl.eventually_nhds] with hc
  filter_upwards [j.D.rel_reg.continuous.continuousAt.eventually hc] with p hp
  apply Source.cut_one
  rw [← (drum hg).center]; exact hp

private theorem shell_port [c.Ready] (r : ℋ ℤ) {μ : ℋ Profile}
    (hμ : Ev (tsupport μ ⊆ patches v (2*j.w))) :
    Ev (∀ᶠ q in 𝓝 z, ∀ d,
      signal j d μ (port v i r q) =
        let τ := j.now r (q 0); let x := X.tail (v.fly i q)
        pullSym (jacAt j d τ x)
          (Source.shell (input j d τ).1 (input j d τ).2 j.root.v μ (q 0) x)) := by
  evt [hz.here hv, hz.ext_port hg hv r, hz.cut_port hg hv r, hz.unique_port hg hv r, hμ]
    with hm he hc hu hμ
  have hp : ContinuousAt (port v i r) z :=
    (j.echo_reg _ _).continuousAt.comp (hv.fly_reg hm.1 hm.2).continuousAt
  have hs := signal_sum hg hv he.1.2 {r} (by simpa using hu) hμ
  filter_upwards [hp.eventually hc, hp.eventually hs] with q hc hs d
  rw [hs, hc, one_smul, Finset.sum_singleton]
  simp only [port, j.echo_tail, j.echo_time, v.fly_time, add_sub_cancel_right]
  rfl

end Deep

/-! ### Error prices

* `gain`: the depth gain we're targeting.
* `bulk`: allowance for large derivatives of the profile
  appearing in higher nodes.
* `gap`: combined price (gain times bulk plus arbitrary power of
  frequency). Coarser than the `rem` price used in PulseMatch.
-/

private def bulk (c : Source.Config) (k' : ℝ) := k' ^ (4*c.W)
private def gain (j : Job c) (z : Pt) := depthSize j (z 0) (c.α/10)
private def fee (c : Source.Config) (k' d N : ℝ) := bulk c k' * d + k' ^ N
private def gap (j : Job c) (z : Pt) (k' N : ℝ) := fee c k' (gain j z) N

private theorem bulk_pos [Cur] : 0 ≤ bulk c k := pow_nonneg K.pos.le _

private theorem gain_pos (j : Job c) (z : Pt) : 0 ≤ gain j z := (depth_pos ..).le

private theorem bulk_dom {n : ℕ} (hn : n ≤ 4*c.W) :
    K.g.Dom (k ^ n) (bulk c k) :=
  Dom.of_le (Ev.all (by
    intro; rw [Real.norm_of_nonneg (pow_nonneg K.pos.le _), abs_of_nonneg bulk_pos]
    exact pow_le_pow_right₀ K.one_lt.le hn))

private theorem fee_dom {d : ℋ ℝ} (hd : Ev (0 ≤ d)) (N : ℝ) :
    K.g.Dom (bulk c k * d) (fee c k d N) ∧ K.g.Dom (k ^ N) (fee c k d N) :=
  margin_dom (hd.mono fun h => mul_nonneg bulk_pos h) N

private theorem gap_d {z : ℋ Pt} (N : ℝ) : K.g.Dom (gain j z) (gap j z k N) := by
  refine Dom.trans ?_ (fee_dom (Ev.all (gain_pos ..)) N).1
  simpa using (bulk_dom (Nat.zero_le _)).mul_right (gain j z)

private theorem gap_k {z : ℋ Pt} (N : ℝ) : K.g.Dom (k ^ N) (gap j z k N) :=
  (fee_dom (Ev.all (gain_pos ..)) N).2

namespace Deep
variable {z : ℋ Pt} (hz : Deep v i z) (hg : Ground j)
include hz hg

private theorem decay {a b : ℝ} (h : a ≤ b) :
    K.g.Dom (depthSize j (z 0) b) (depthSize j (z 0) a) :=
  Dom.of_le ((hz.early 0).mono fun ht => by
    rw [Real.norm_of_nonneg (depth_pos ..).le, abs_of_pos (depth_pos ..), depth_eq, depth_eq]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right
      (mul_le_mul_of_nonneg_left h (drum hg).κ_pos.le) ht.le))

private theorem gain_dom : K.g.Dom (gain j z) 1 := by
  simpa only [gain, Job.Venue.depthSize, Real.rpow_zero] using
    hz.decay hg (div_nonneg c.α_pos.le (by norm_num : (0:ℝ) ≤ 10))

private theorem gap_rem (N : ℝ) : K.g.Dom (rem j z k N) (gap j z k N) :=
  ((hz.decay hg (by unfold Job.Venue.bonus; linarith only [c.α_pos])).trans (gap_d N)).add (gap_k N)

end Deep

/-! ### The two small displacements

`arg` vs flight label; `position` vs center. -/

private def arg (v : j.Venue) (i : j.Id) (z : Pt) := X.tail (sent j (v.fly i z))
private def position (v : j.Venue) (i : j.Id) (z : Pt) := X.tail (v.fly i z)

namespace Deep
variable {z : ℋ Pt} (hz : Deep v i z) (hg : Ground j) (hv : v.Sound)
include hz hg hv

private theorem arg_error [c.Ready] :
    K.g.Sym ⊤ (fun x => arg v i x - X.tail x) z 1 (gain j z) := by
  have h : c.α/10 ≤ 0.2 * αs j.D.b 0 := by
    rw [hg.deck.nest.rates]
    change _ ≤ 0.2 * j.root.v.α 0
    linarith only [(hg.deck.good.source.α_bounds 0).1, c.α_pos]
  exact ((hv.send_error hg.deck (hz.here hv)).of_ordinary.clm (X.tailL _)).mono (hz.decay hg h)

omit hg in
private theorem head_arg : K.g.Sym ⊤ (fun x => X.tail x) z 1 1 := by
  obtain ⟨x, -, hl⟩ := exists_cv_mem (hv.patch_compact i le_rfl) (hz.full hv)
  exact ((id1 K z).clm (X.tailL _)).sym hl.dom.of_ordinary

private theorem arg_sym [c.Ready] : K.g.Sym ⊤ (arg v i) z 1 1 := by
  simpa only [sub_add_cancel] using
    ((hz.arg_error hg hv).mono (hz.gain_dom hg)).add (hz.head_arg hv)

omit hz hg hv in
private theorem depth_sym (j : Job c) (z : ℋ Pt) (b : ℝ) :
    K.g.Sym ⊤ (fun x => depthSize j (x 0) b) z 1 (depthSize j (z 0) b) :=
  then1 ((id1 K z).apply 0) (depth_est j _ b)

private theorem position_error [c.Ready] :
    K.g.Sym ⊤ (fun x => position v i x - Cyl.focus) z 1 (gain j z) := by
  refine Sym.pi fun l => ?_
  have he (x : Pt) : (position v i x - Cyl.focus) l =
      depthSize j (x 0) (wt j.D.b l) * arg v i x l := by
    have hc := tail_com j.D.o j.D.b 0 (uncom j.D.o j.D.b 0 (v.fly i x))
    rw [com_uncom, time_uncom, v.fly_time] at hc
    rw [position, hc, ← (drum hg).center, add_sub_cancel_left]
    rfl
  simp only [he]
  have hw : c.α/10 ≤ wt j.D.b l := by
    rw [hg.deck.nest.rates]
    cases l using Fin.cases with
    | zero => rw [wt_zero]; linarith only [hg.deck.good.source.α_small]
    | succ l =>
      rw [wt_succ]
      change _ ≤ j.root.v.α l
      linarith only [(hg.deck.good.source.α_bounds l).1, c.α_pos]
  exact ((depth_sym j z _).mul ((hz.arg_sym hg hv).apply l)).mono (by
    simpa only [mul_one] using! hz.decay hg hw)

private theorem position_cv : Cv (position v i z) Cyl.focus := by
  have h := (hz.radial hg hv 0).add_const Cyl.focus
  simpa [Drum.rel, port, j.echo_tail, (drum hg).center, position] using h

private theorem position_sym [c.Ready] : K.g.Sym ⊤ (position v i) z 1 1 := by
  simpa only [sub_add_cancel] using
    ((hz.position_error hg hv).mono (hz.gain_dom hg)).add (Sym.const (Dom.const Cyl.focus))

end Deep

local notation "Q" => (ℝ × Pt)
local notation "Pair" => (ℝ × ℝ)

/-- Plot arguments and actual time. -/
private def screen (j : Job c) (k' : ℝ) (r : ℤ) (y : Q) : Pair × ℝ :=
  ((a k', y.1), j.now r (y.2 0))

private theorem screenDr (j : Job c) (z : ℋ Pt) (r : ℋ ℤ) :
    K.g.Drift ⊤ (screen j k r) (0, z) 1 1 := by
  have h := id1 K ((0:ℝ), z)
  exact ((Drift.const (a k)).prodMk h.fst).prodMk
    ((h.snd.apply 0).add (Drift.const (r * j.root.L)))

private def J (j : Job c) (k' : ℝ) (d : Pair → Chord c) (r : ℤ) (f : Pt → X 3) (y : Q) :=
  jacField j d ((screen j k' r y).1, (screen j k' r y).2, f y.2)

private theorem jac_both [c.Ready] (hg : Ground j) (hv : v.Sound) (hd : Path j K s d)
    {z : ℋ Pt} (hz : Deep v i z) (r : ℋ ℤ) :
    K.g.Sym ⊤ (J j k d r (position v i)) (0, z) (fun _ => k) 1 ∧
    K.g.Sym ⊤ (J j k d r (fun _ => Cyl.focus)) (0, z) (fun _ => k) 1 ∧
    K.g.Sym ⊤ (fun y => J j k d r (position v i) y - J j k d r (fun _ => Cyl.focus) y)
      (0, z) (fun _ => k) (gain j z) := by
  have hi := id1 K ((0:ℝ), z)
  have hs := screenDr (K := K) j z r
  have ha := hs.fst.prodMk (hs.snd.prodMk (then1 hi.snd (hz.position_sym hg hv)).drift)
  have hb := hs.fst.prodMk (hs.snd.prodMk (Drift.const Cyl.focus))
  have hc := hz.position_cv hg hv
  have h : Ev (|a k| ≤ a k) := Ev.all (abs_of_pos a_pos).le
  refine ⟨fast (then1 ha (jac_sym hd h _ hc)), fast (then1 hb (jac_sym hd h _ cv_const)),
    fast (Sym.comp_sub_one (g := jacField j d) ?_ ha hb ?_)⟩
  · simp only [Prod.mk_sub_mk, sub_self]
    exact Sym.zero.prodMk (Sym.zero.prodMk (then1 hi.snd (hz.position_error hg hv)))
  · intro y hy
    have hmem : Ev (y ∈ {(a k, 0)} ×ˢ (univ ×ˢ segment ℝ Cyl.focus (position v i z))) :=
      hy.mono fun hy => by
        refine ((convex_singleton _).prod (convex_univ.prod (convex_segment ..))).segment_subset
          ?_ ?_ hy
        · exact ⟨rfl, trivial, left_mem_segment ..⟩
        · exact ⟨rfl, trivial, right_mem_segment ..⟩
    have he : Ev (y = ((a k, 0), y.2)) := hmem.mono fun h => Prod.ext h.1 rfl
    evrw [he]
    exact (jac_sym hd h _ (cv_segment cv_const hc (hmem.mono fun h => h.2.2))).drift

/-! ### Pulse estimates

Encode all contributing nodes by their datum just before the depth
rotation. To compare with the bridge, compare to a second family
of data, supported just on the root. -/

private def feed (v : j.Venue) (i : j.Id) (μ : Profile) (n : Node c) (x : Pt) : X 2 :=
  depthSize j (x 0) (n.word.gain j.root.v) • n.word.profile c μ (arg v i x)

private def desired (v : j.Venue) (k' : ℝ) (u : Harp j) (s : Scroll c) : Profile :=
  pref j k' • profile v k' u s

open Classical in
private def reference (c : Source.Config) (μ : Profile) (n : Node c) (x : Pt) : X 2 :=
  if n = root c then μ (X.tail x) else 0

private theorem feed_pulse (hg : Ground j) (μ : Profile) (n : Node c) (x : Pt) :
    depthSpin j (x 0) (feed v i μ n x) =
      Source.pulse c j.root.v μ n.word (x 0) (position v i x) := by
  unfold feed arg depthSpin Source.pulse Source.evolve
  rw [locate_eq hg, v.fly_time, smul_apply, map_smul, Source.Radio.rotate_eq, smul_smul]
  simp only [Job.Venue.depthSize, hg.deck.nest.rates, depth, sub_zero,
    ← Real.rpow_add (Real.exp_pos _)]
  rfl

private theorem feed_root (μ : Profile) (x : Pt) :
    feed v i μ (root c) x = long c.moments μ (arg v i x) := by
  change depthSize j (x 0) 0 • Source.data c μ 0 (arg v i x) = _
  simp [Job.Venue.depthSize, Source.data, long]

section
variable [c.Ready] (hg : Ground j) (hv : v.Sound) {z : ℋ Pt} (hz : Deep v i z)
include hg hv hz

private theorem word_sym {μ : ℋ Profile} (hm : Regular j v K μ) (n : Node c) :
    K.g.Sym ⊤ (fun x => n.word.profile c μ (arg v i x)) z (fun _ => k) (bulk c k) := by
  have ha := hz.arg_sym (K := K) hg hv
  refine ((Source.Word.sym_profile (w := n.word) (φ := fun _ => μ) K.one_dom ha.val
    (s := 1) ?_).graph (g := arg v i) (fitsFast ha.drift)).mono ?_
  · rw [top_add]
    exact ((hm.sym _).mono a_dom).comp (f := Prod.snd) Fits.id.snd
  · simp only [one_mul]
    exact bulk_dom (n.need_le.trans (by omega))

private theorem feed_nr {μ : ℋ Profile} (hm : Regular j v K μ)
    {n : Node c} (hn : n ≠ root c) (N : ℝ) :
    K.g.Sym ⊤ (feed v i μ n) z (fun _ => k) (gap j z k N) := by
  have hg' : c.α/10 ≤ n.word.gain j.root.v :=
    le_trans (by linarith only [c.α_pos]) (Source.Node.gain_pos hg.deck.good.source hn)
  refine ((fast (Deep.depth_sym j z _)).smul (word_sym hg hv hz hm n)).mono
    (((hz.decay hg hg').mul_right _).trans ?_)
  simp only [mul_comm _ (bulk c _)]
  exact (fee_dom (Ev.all (gain_pos ..)) N).1

variable (h : Input v K pin u s)
include h

omit [c.Ready] hg hz in
private theorem desired_bound (ξ : ℋ (X 3)) :
    K.g.Sym ⊤ (desired v k u s) ξ (fun _ => k) k⁻¹ := by
  simpa only [mul_one] using! (Sym.const (pref_inv j)).smul (profile_sym hv h ξ)

omit [c.Ready] hg hz in
private theorem ref_bound (n : Node c) (x : ℋ Pt) :
    K.g.Sym ⊤ (reference c (desired v k u s) n) x (fun _ => k) 1 := by
  unfold reference
  split
  · exact (thenFast ((id1 K x).clm (X.tailL _)) (desired_bound hv h _)).mono inv_dom
  · exact Sym.zero

private theorem shift_desired :
    K.g.Sym ⊤ (fun x => desired v k u s (arg v i x) - desired v k u s (X.tail x))
      z (fun _ => k) (gain j z) := by
  refine sym_comp_sub (e := fun _ => gain j z) (s := k⁻¹) ?_
    (fitsFast (hz.arg_sym hg hv).drift) (fitsFast ((id1 K z).clm (X.tailL _)))
    (fun l => (fast (hz.arg_error hg hv)).coord l) ?_
  · intro ξ _
    exact (desired_bound hv h ξ).drift
  · exact fun _ => Dom.refl.congr (Ev.all (by intro; rw [inv_mul_cancel₀ K.pos.ne', mul_one]))

private theorem feed_diff (m : ℕ) (n : Node c) (N : ℝ) :
    K.g.Sym ⊤ (fun x => feed v i (msg v k m u s) n x - reference c (desired v k u s) n x)
      z (fun _ => k) (gap j z k N) := by
  by_cases hn : n = root c
  · subst n
    have h₁ : K.g.Sym ⊤ (fun x =>
        long c.moments (msg v k m u s) (arg v i x) - desired v k u s (arg v i x))
        z (fun _ => k) (k ^ N) :=
      thenFast (hz.arg_sym hg hv).drift (msg_der hv h m N _)
    simpa only [feed_root, reference, ite_true, sub_add_sub_cancel] using
      (h₁.mono (gap_k (z := z) (j := j) N)).add ((shift_desired hg hv hz h).mono (gap_d N))
  · simpa only [reference, ite_eq_right hn, sub_zero] using
      feed_nr hg hv hz (regular hv h m) hn N

end

/-! ### Assembly -/

private def mix (j : Job c) (k' : ℝ) (d : Pair → Chord c)
    (r : ℤ) (f : Node c → Pt → X 2) (y : Q) :=
  ∑ n, applyColumn (ratesCol j (d (a k', y.1)) (j.now r (y.2 0)) n)
    (depthSpin j (y.2 0) (f n y.2))

private theorem mix_sub (k' : ℝ) (d : Pair → Chord c)
    (r : ℤ) (f g : Node c → Pt → X 2) (y : Q) :
    mix j k' d r (f-g) y = mix j k' d r f y - mix j k' d r g y := by
  simp only [mix, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

private theorem mix_sym (hd : Path j K s d)
    {z : ℋ Pt} (r : ℋ ℤ) {f : ℋ (Node c → Pt → X 2)} {B : ℋ ℝ}
    (hf : ∀ n : Node c, K.g.Sym ⊤ (f n) z (fun _ => k) B) :
    K.g.Sym ⊤ (mix j k d r f) (0, z) (fun _ => k) (unit j z * B) := by
  refine Sym.sum _ fun n _ => ?_
  have hi := (id1 K ((0:ℝ), z)).snd
  have hb : Ev (|a k| ≤ a k) := Ev.all (abs_of_pos a_pos).le
  have hc := then1 (screenDr (K := K) j z r) (ratesCol_sym hd hb _ n)
  have hs := then1 (hi.apply 0) (spin_sym (j := j) _)
  simpa only [one_mul] using!
    (fast hc).bilinear ((fast hs).eval (thenFast hi (hf n))) applyColumn

private theorem mix_ref (hg : Ground j) (K' : ℝ) (d : Pair → Chord c)
    (r : ℤ) (μ : Profile) (y : Q) :
    pullSym (J j K' d r (fun _ => Cyl.focus) y)
      (mix j K' d r (reference c μ) y) =
    applyColumn (slowCol j K' d r y) (μ (X.tail y.2)) := by
  rw [mix, Finset.sum_eq_single_of_mem (root c) (Finset.mem_univ _)]
  · rw [slowCol, root_echo hg, reference, ite_eq_left rfl]
    rfl
  · intro n _ hn
    rw [reference, ite_eq_right hn, map_zero, map_zero]

private theorem mix_actual (hg : Ground j) (k' : ℝ) (d : Pair → Chord c)
    (r : ℤ) (μ : Profile) (y : Q) :
    mix j k' d r (feed v i μ) y =
      let b := input j (d (a k', y.1)) (j.now r (y.2 0))
      Source.shell b.1 b.2 j.root.v μ (y.2 0) (position v i y.2) := by
  simp only [mix, applyColumn_eq, feed_pulse hg]; rfl

section
variable [c.Ready] (hg : Ground j) (hv : v.Sound)
  (h : Input v K pin u s) (hd : Path j K s d) {z : ℋ Pt} (hz : Deep v i z)
include hg hv h hd hz

private theorem pulled (r : ℋ ℤ) (n : ℕ) (N : ℝ) :
    K.g.Sym ⊤ (fun y : Q =>
      signal j (d (a k, y.1)) (msg v k n u s) (port v i r y.2) -
        applyColumn (slowCol j k d r y) (desired v k u s (X.tail y.2)))
      (0, z) (fun _ => k) (unit j z * gap j z k N) := by
  obtain ⟨ha, hb, hJ⟩ := jac_both hg hv hd hz r
  have hf := mix_sym hd r (f := feed v i (msg v k n u s) - reference c (desired v k u s))
    (fun l => feed_diff hg hv hz h n l N)
  have hr := mix_sym hd r (fun l => ref_bound hv h l z)
  simp only [mul_one] at hr
  have hΔ := hf.along_unpack
  simp only [Function.comp_def, mix_sub, unpack_sub] at hΔ
  refine (hΔ.pull_delta_bounded hr.along_unpack ha hb hJ ((gap_d N).mul_left _)).along_pack.congr ?_
  have hm : Ev (tsupport (msg v k n u s) ⊆ patches v (2*j.w)) :=
    Ev.all (fun hx => msg_support hv _ _ _ _ hx)
  evt [hz.shell_port hg hv r hm] with hs
  filter_upwards [continuousAt_snd.eventually hs] with y hy
  rw [Function.comp_apply]
  rw [pack_sub, ← pullSym_apply, ← pullSym_apply, mix_ref hg, hy, mix_actual hg]
  rfl

private theorem inside (r : ℋ ℤ) (n : ℕ) (N : ℝ) :
    K.g.Sym ⊤ (fun y : Q => flash v pin k n u s d (y.1, port v i r y.2))
      (0, z) (fun _ => k) (unit j z * gap j z k N) (Mask.limit 1).left := by
  have hf := (match_fast hg hv h hd hz r N).mono ((hz.gap_rem hg N).mul_left _)
  have hb : K.g.Sym ⊤ (fun y : Q => probe pin y.1) (0, z) (fun _ => k) 1 := by
    unfold probe
    split
    · exact Sym.const Dom.refl
    · exact fast ((id1 K _).fst.sym Dom.zero)
  have hp := hb.smul (pulled hg hv h hd hz r n N)
  simp only [one_mul] at hp
  refine (hf.sub (hp.mask le_top)).congr ?_
  evt [(regular hv h n).valid] with hμ
  refine Eventually.of_forall fun y => ?_
  simp only [flash, scalar hg hμ]
  rw [smul_sub, bridge, map_smul]
  symm; exact sub_sub_sub_cancel_right ..
end

/-! ### Returning from flight coordinates -/

private def back (v : j.Venue) (i : j.Id) (r : ℤ) := v.map i ∘ j.echo (-r)

private theorem back_spec (hg : Ground j) (hv : v.Sound) {x : ℋ Pt} {r : ℋ ℤ}
    (hx : Ev (x ∈ v.exterior)) (hc : Cv (j.ρ x) 0)
    (hp : Ev (j.echo (-r) x ∈ (j.beam i).tube j.G (3*j.w))) :
    Deep v i (back v i r x) ∧
    K.g.Fits ⊤ (back v i r) x (j.cost x) 1 ∧
    Ev (port v i r ∘ back v i r =ᶠ[𝓝 x] id) := by
  have he := hx.mono fun hx => (v.echo_exterior hg.deck (-r)).mpr hx
  have ht := hp.mono fun h => Beam.tube_mono (wt3 hv) h
  have hm := hv.map_fits hg.deck le_rfl ht (hv.exterior_away hg.deck he)
  simp only [j.echo_cost] at hm
  refine ⟨⟨?_, ?_⟩, (hm.comp (x := x) (f := j.echo (-r)) (Fits.id.add (Fits.const _))).of_ordinary, ?_⟩
  · evt [he, hp]; exact hv.map_patch (wt3 hv) (hv.exterior_punct (wt3 hv) hp he)
  · simp only [back, Function.comp_apply, v.map_time]
    exact (hv.early_iff' hg.deck ht).mpr (by simpa only [j.echo_ρ])
  · evt [he, ht]
    filter_upwards [(j.echo_reg _ _).continuousAt.eventually
      (hv.fly_map (hv.exterior_punct le_rfl ht he))] with p hp
    rw [Function.comp_apply, port, back, Function.comp_apply, hp, j.echo_echo_neg, id_eq]

private theorem back_cost {x : ℋ Pt} {b : ℋ (Pt → Pt)}
    (hb : K.g.Fits ⊤ b x (j.cost x) 1) :
    K.g.Fits ⊤ (fun y : Q => (y.1, b y.2)) (0, x)
      (k • Sum.elim (1 : Unit → ℝ) (j.cost x)) (fun _ => k) := by
  have hi : K.g.Fits ⊤ id ((0:ℝ), x) (Sum.elim 1 (j.cost x)) (Sum.elim 1 (j.cost x)) := Fits.id
  have hf := hi.fst.prodMk (Fits.comp (f := Prod.snd) hb hi.snd)
  have he (r : ℝ) : r • (1 : (Unit ⊕ Fin 4) → ℝ) = fun _ => r := by ext; simp
  simpa only [elim_one, he] using! hf.ramp K.one_dom

private theorem return_fee (hg : Ground j) (hv : v.Sound) {x z : ℋ Pt} {r : ℋ ℤ}
    (hz : Deep v i z) (he : Ev (port v i r z = x)) (N : ℝ) :
    K.g.Dom (unit j z * gap j z k N) (j.ρ x ^ j.m * fee c k (j.ρ x ^ (c.α/10)) N) := by
  have hp (a : ℝ) : K.g.Dom (depthSize j (z 0) a) (j.ρ x ^ a) :=
    (hz.prices hg hv r a).2.congr_right (he.mono fun e => by rw [e])
  have hd : Ev (0 ≤ j.ρ x ^ (c.α/10)) := Ev.all (Real.rpow_nonneg (rho_nonneg hg _) _)
  exact (hp _).mul ((((hp _).mul_left _).trans (fee_dom hd N).1).add (fee_dom hd N).2)

public theorem flash_est [c.Ready] (hg : Ground j) (hv : v.Sound)
    (h : Input v K pin u s) (hd : Path j K s d) (n : ℕ) {x : ℋ Pt}
    (hx : Ev (x ∈ j.D.strip ∩ j.D.punct)) (hc : Cv (j.ρ x) 0) (N : ℝ) :
    K.g.Sym ⊤ (flash v pin k n u s d) (0, x) (k • Sum.elim (1 : Unit → ℝ) (j.cost x))
      (j.ρ x ^ j.m * (k ^ (4*c.W) * j.ρ x ^ (c.α / 10) + k ^ N))
      (Mask.limit 1).left := by
  by_cases hp : Ev (x ∈ j.tubes (3*j.w))
  · obtain ⟨i, r, hi⟩ := Job.tubes_ev.mp hp
    obtain ⟨hz, hb, he⟩ := back_spec (K := K) hg hv (hx.mono fun h => in_ext hg hv h) hc hi
    have hf := (inside hg hv h hd hz r n N).mono
      (return_fee hg hv hz (he.mono fun e => e.self_of_nhds) N)
    refine (hf.comp_mask (f := fun y : Q => (y.1, back v i r y.2)) ((back_cost hb).mask le_top)
      (Tied.fst.prodMk Tied.untagged)).congr ?_
    evt [he]
    filter_upwards [continuousAt_snd.eventually he] with y hy
    change _ = flash v pin k n u s d (y.1, (port v i r ∘ back v i r) y.2)
    rw [hy, id_eq, Prod.mk.eta]
  · exact Sym.zero.congr (outside hg hv h n hx hc (Ev.not_iff.mpr hp))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Pulse.Core
