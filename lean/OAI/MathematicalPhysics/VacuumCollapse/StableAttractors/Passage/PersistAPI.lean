module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Escape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPoles
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Steer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Shadow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear

-- internal

/-!
# Persistence of the escape test (Passage.2, Stock)

API `Escape.transfer` at file end. After anchoring to compare the
two worlds and their poles, we have two stability tools:

* `Steer`: transfer the short arc by a Grönwall argument,
  controlling its velocity through the correction;
* `Shadow`: transfer the ray from its endpoint, with all the rank and
  patch tests; again using stability after correction.

What's tricky here is that comparison at the derivative level may
not be available everywhere on the **inner** cylinder (see the
`WeakCmp` region D). With full comparison (e.g. for transferring
during slow transitions) the coverage check below is unnecessary.

For partial comparison, as in Stock, we assume D contains the
outside (gap ≥ 0, at unit momenta and within the cylinder), with
some margin. We verify:

1. The phases along the reference arc have their rays entirely
   outside on this cylinder.
2. Thus comparison also covers rays to the past of nearby phases
   (split off remote past using freezing within this fixed world).

Proof of 1: First perturb the arc to be tilted outwards (taut =
−pitch < 0 along it). Flow it back to a very early slice, and
normalize again to unit momenta. Along this arc, the gap differential
agrees with a negative multiple of the contact one-form up to error
of order distance to the generator lift. Even after multiplying by
frequency (before normalization) and pairing with velocity, this
error is tiny by the bunching. So we see increasing gap along this
arc, by preservation of contact with the frequency factor. Hence
outside by barrier propagation. Now take pitch → 0.

We can perturb the arc via `Steer` with no change of world, so there
is no issue with needing coverage before we prove coverage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

noncomputable section

open Set

open Cyl
open Ray

-- begin internal

namespace Windward
open scoped Price
open Filter Topology
open scoped Accelerate FastAdditive

open Real (exp)

def cut (h : Side → Horizon) (t : ℝ) (z : Phase 3) := gap (h .inner) (event t z)

variable {g : Pair} {h : Side → Horizon} {u : ℝ}

lemma cut_periodic {L : ℝ} (ph : Periodic (h .inner) L) :
    Function.Periodic (cut h) L := by
  intro u; funext z
  change len z.1 - (h .inner) (X.cons (u + L) z.1) = _
  rw [ph.cons]
  rfl

def wind (h : Side → Horizon) (u : ℝ) (z : Phase 3) :=
  X.tail (normal .inner (h .inner) (event u z))

lemma dcut (w : World g h) {l : ℝ → Phase 3} {r : ℝ} {v : Phase 3}
    (d : HasDerivAt l v r) (hn : (l r).1 ≠ 0) :
    HasDerivAt (cut h u ∘ l) (-(wind h u (l r) ⬝ᵥ v.1)) r := by
  have e : HasDerivAt (event u ∘ l) (X.cons 0 v.1) r :=
    (X.consEquiv 3).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const _ _).prodMk d.fst)
  have a := w.hor .inner
  have p : 0 < rad (event u (l r)) := len_pos.mpr hn
  have g := ((a.reg_gap (mem_univ _) p).diff (by decide)).hasFDerivAt.comp_hasDerivAt
    (f := event u ∘ l) r e
  rw [a.fderiv_gap (by decide) (mem_univ _) p, X.dot_tail, X.cons_zero, mul_zero, zero_add,
    Side.sign, neg_one_mul, X.tail_cons] at g
  exact g

/-- On the horizon lift, the gap differential is just a negative
multiple of taut. Nearby, control its sign on sufficiently pitched
variations (proportional to distance × speed). -/
lemma dcut_nonneg (w : World g h) (u : ℝ) :
    ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ y, (u, y) ∈ horSet .inner (h .inner) →
    ∀ l : ℝ → Phase 3, ∀ r v, HasDerivAt l v r → dist (l r) y ≤ ε →
      C * dist (l r) y * ‖v‖ ≤ -taut (l r) v →
        ∃ b ≥ 0, HasDerivAt (cut h u ∘ l) b r := by
  -- A compact neighborhood avoiding the center.
  let K := horLift .inner (h .inner) u '' shell 3
  have a := w.hor .inner
  have hc : IsCompact K :=
    (isCompact_shell _).image_of_continuousOn fun _ hz =>
      ((a.reg_lift (j := 1) (by decide) (mem_univ u)
        (ne_zero_of_mem_shell hz)).continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have hopen : IsOpen {z : Phase 3 | z.1 ≠ 0} :=
    isOpen_ne_fun continuous_fst continuous_const
  obtain ⟨ε, he, near⟩ := hc.exists_cthickening_subset_open hopen (by
    rintro _ ⟨θ, hθ, rfl⟩
    exact len_pos.mp (lt_trans (by norm_num) (a.len_lift (mem_univ _)
      (ne_zero_of_mem_shell hθ)).1))
  -- Lipschitz estimate on the discrepancy.
  let Δ (z : Phase 3) := dotCLM _ (ang (wind h u z) - z.2)
  have hl : LocallyLipschitzOn (Metric.cthickening ε K) Δ := by
    intro z hz
    have p : 0 < rad (event u z) := len_pos.mpr (near hz)
    have d : CAt 1 Δ z := by
      have e : CAt 1 (event u) z :=
        X.contDiff_cons.contDiffAt.comp z (contDiffAt_const.prodMk contDiffAt_fst)
      have hw : CAt 1 (wind h u) z :=
        X.contDiff_tail.contDiffAt.comp z ((a.reg_normal (mem_univ _) p (by decide)).comp z e)
      have n : wind h u z ≠ 0 := a.normal_ne (by decide) (mem_univ _) p
      exact (dotCLM (Fin 3)).contDiff.contDiffAt.comp z
        (((contDiffAt_ang n).comp z hw).sub contDiffAt_snd)
    obtain ⟨C, _, hu, h⟩ := d.exists_lipschitzOnWith
    exact ⟨C, _, mem_nhdsWithin_of_mem_nhds hu, h⟩
  obtain ⟨C, lip⟩ := hl.exists_lipschitzOnWith_of_compact hc.cthickening
  refine ⟨ε, he, C, C.2, ?_⟩
  intro y hy l r v d hd hk
  have hyK : y ∈ K := hy.imp fun _ h => ⟨h.1, h.2.symm⟩
  have mem := Metric.mem_cthickening_of_dist_le _ _ _ _ hyK hd
  refine ⟨_, ?_, dcut w d (near mem)⟩
  -- The discrepancy vanishes on the lift.
  have h0 : Δ y = 0 := by
    obtain ⟨_, -, rfl⟩ := hyK
    exact (congrArg (dotCLM _) (sub_self _)).trans (ContinuousLinearMap.map_zero _)
  have hd' := lip.dist_le_mul (l r) mem y (Metric.self_subset_cthickening K hyK)
  rw [h0, dist_zero_right] at hd'
  have b := ((Δ (l r)).le_opNorm v.1).trans
    ((mul_le_mul hd' (norm_fst_le v) (norm_nonneg _) (mul_nonneg C.2 dist_nonneg)).trans hk)
  -- Thus (at l r): Δ(v) ≤ -taut(v), as wanted.
  rw [← len_smul_ang (wind h u (l r)), smul_dotProduct, smul_eq_mul, ge_iff_le, neg_nonneg]
  apply mul_nonpos_of_nonneg_of_nonpos (len_nonneg _)
  simpa only [Δ, dotCLM_apply, sub_dotProduct, taut, sub_le_iff_le_add,
    neg_add_cancel] using (le_abs_self _).trans b

/-- Arbitrarily early times (at period offsets) with simultaneous smallness. -/
lemma early_return {u L w μ ε k : ℝ} (hL : 0 < L) (hw : w < 0)
    (hm : w + μ < 0) (he : 0 < ε) (hk : 0 < k) (C D B K t : ℝ) :
    ∃ v ≤ min u t, (∃ n : ℕ, v = u - n * L) ∧
      C * exp (w * |v - u|) ≤ ε ∧
      K * (C * exp (w * |v - u|)) * (D * exp (μ * |v - u|) * B) ≤ k := by
  have hl := tendsto_natCast_atTop_atTop.atTop_mul_const hL
  have sm (x r : ℝ) (hr : r < 0) {δ : ℝ} (hd : 0 < δ) :
      ∀ᶠ n : ℕ in atTop, x * exp (r * (n * L)) ≤ δ := by
    have f := Real.tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg hr)
    exact (f.const_mul x).eventually (ge_mem_nhds (by simpa using hd))
  obtain ⟨n, hn, hc, h⟩ := ((hl.eventually (eventually_ge_atTop (u - t))).and
    ((sm C _ hw he).and (sm (K * C * D * B) _ hm hk))).exists
  rw [add_mul, Real.exp_add] at h
  refine ⟨_, ?_, ⟨n, rfl⟩, ?_⟩
  · price
  · rw [show |u - n * L - u| = n * L by price]
    exact ⟨hc, (show _ = _ by ring).trans_le h⟩

section
variable {pole : ℝ → Phase 3} (w : World g h)
  (gen : (u, dir (pole u)) ∈ horSet .inner (h .inner))
  {k : ℝ} {x : X 3} {f : ℝ → Phase 3}
include w gen

/-- On arbitrarily early slices the image arc is outside. -/
lemma early (p : RudderArc g h pole u x k f) (hk : 0 < k) (t : ℝ) :
    ∃ v ≤ min u t, ∀ r ∈ line, 0 ≤ cut h v (dflow (g .inner) u v (f r)) := by
  have a := w.attractor .inner
  obtain ⟨L, hL, -, ph⟩ := a.period
  obtain ⟨μ, hm, growth, gain⟩ := a.bunched
  obtain ⟨C, c, decay⟩ := a.asymptote growth hm gain
  obtain ⟨D, d, slow⟩ := a.fast_decay_weighted growth hm
  obtain ⟨B, bd⟩ := isCompact_Icc.exists_bound_of_continuousOn (p.der_cont w)
  obtain ⟨ε, he, K, nn, pos⟩ := dcut_nonneg w u
  -- Period translate v of the original slice u, far enough that
  -- our estimate of the discrepancy is within k.
  obtain ⟨v, hv, ⟨n, e⟩, small, small'⟩ :=
    early_return (u := u) (w := -(bunch 0 * μ - μ)) (μ := μ)
      hL (by unfold bunch; price only [hm]) (by unfold bunch; price only [hm])
      he hk C D B K t
  refine ⟨v, hv, ?_⟩
  have hl : horLift .inner (h .inner) v = horLift .inner (h .inner) u := by
    rw [e]; exact (Function.Periodic.nat_mul (ph.lift _) n).sub_eq u
  have ch : cut h v = cut h u := by
    rw [e]; exact ((cut_periodic ph).nat_mul n).sub_eq u
  have hd r (hr : r ∈ line) : ∃ b ≥ 0, HasDerivAt
      (cut h v ∘ (dflow (g .inner) u v ∘ f)) b r := by
    have ball := p.ball hr
    have ne := p.ne hr
    have seg := w.backward ball ne (le_of_le_min_left hv)
    have sign : 0 ≤ Side.inner.sign * (v - u) := by rw [Side.sign]; price only [hv]
    have da := decay u v _ ball ne sign
    -- da controls distance to a generator phase on this slice.
    rw [ch]
    refine pos _ ⟨_, (w.hor2 _).flow_mem (w.side2 _) 0 v
      (ne_zero_of_mem_shell (a.label_mem u ball ne)), congrFun hl _⟩ _ _ _
      (seg.flows.diff_dflow.hasFDerivAt.comp_hasDerivAt _ (p.der hr)) (da.trans small) ?_
    -- Need K × dist × speed ≤ -taut; compare after multiplying by frequency.
    have ds := slow u v _ ball ne sign _ (p.mem hr)
    rw [fderiv_dir_of_tangent (p.unit hr) (p.moves r hr).2.2.1] at ds
    apply le_of_mul_le_mul_left _ seg.flows.factor_pos
    have contact := seg.flows.dcontact (deriv f r)
    rw [seg.flows.freq_flow, p.unit hr, mul_one, p.taut_eq hr] at contact
    dsimp only [Function.comp_apply]
    rw [mul_neg, contact, neg_neg, mul_left_comm]
    have speed := ds.trans (mul_le_mul_of_nonneg_left (bd r hr)
      (mul_nonneg d.le (Real.exp_pos _).le))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left da nn) speed
      (mul_nonneg seg.flows.factor_pos.le (norm_nonneg _))
      (mul_nonneg nn (mul_nonneg c.le (Real.exp_pos _).le))).trans small'
  -- Thus gap is monotone, and initially zero.
  have start : cut h v (dflow (g .inner) u v (f 0)) = 0 := by
    obtain ⟨θ, hθ, e⟩ := (w.hor2 _).dflow_mem (w.side2 _) gen v
    dsimp at e
    rw [p.start, e]
    exact (w.hor _).gap_lift (mem_univ _) (ne_zero_of_mem_shell hθ)
  choose! b pos d using hd
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun r hr => (d r hr).continuousAt.continuousWithinAt)
    (fun r hr => (d r (interior_subset hr)).hasDerivWithinAt)
    (fun r hr => pos r (interior_subset hr))
  exact fun r hr => start.ge.trans (m left_line hr hr.1)

lemma tilted (p : RudderArc g h pole u x k f) (hk : 0 < k)
    {r t : ℝ} (hr : r ∈ line) (ht : t ≤ u) :
    0 ≤ cut h t (dflow (g .inner) u t (f r)) := by
  obtain ⟨v, hv, pos⟩ := early w gen p hk t
  have seg₁ := w.backward (p.ball hr) (p.ne hr) (le_of_le_min_left hv)
  have seg₂ := w.backward (p.ball hr) (p.ne hr) ht
  have h := w.barrier (le_of_le_min_right hv) (seg₁.change seg₂) (pos _ hr)
  rw [seg₁.flows.flow_change seg₂.flows] at h
  exact h

/-- A contact arc too stays outside, throughout both the
past and (by barrier) onward. -/
lemma outside (p : RudderArc g h pole u x 0 f) {r t : ℝ} (hr : r ∈ line)
    (seg : Segment (g .inner) u t (f r) (tube 1)) :
    0 ≤ cut h t (dflow (g .inner) u t (f r)) := by
  obtain ⟨k, ck, hk⟩ := exists_follows (frequently_gt_nhds (0 : ℝ))
  obtain ⟨F, hF, cF⟩ := p.perturb w cv_const ck
  have b := w.backward (p.ball hr) (p.ne hr) (min_le_left u t)
  have cv : Cv (F r) (f r) := cv_const.nearC (cF r (.all hr))
  have safe : 0 ≤ cut h (min u t) (dflow (g .inner) u (min u t) (f r)) := by
    refine w.fixed.frost.gap_nonneg .inner (Cv.zero_centerC (min u t))
      (cv.post b.flows.diff_dflow.continuousAt).fstC cv_const ?_
    evt [hF, hk] with p k
    exact tilted w gen p k hr (min_le_left u t)
  have g := w.barrier (min_le_right u t) (b.change seg) safe
  rw [b.flows.flow_change seg.flows] at g
  exact g

lemma margin (p : RudderArc g h pole u x 0 f) {r ε : ℝ} (hr : r ∈ line)
    (he : 0 < ε) :
    ∀ᶠ y in 𝓝 (f r), ∀ t ≤ u,
      freq (dflow (g .inner) u t (dir y)) = 1 ∧
      (dflow (g .inner) u t (dir y)).1 ∈ ball 1 ∧
      -ε ≤ cut h t (dflow (g .inner) u t (dir y)) := by
  apply eventually_of_follows
  intro y cy
  change Cv y (f r) at cy
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
  have seg : Ev (Segment (g .inner) u t y (tube 1)) := by
    evt [ht, cy.fstC.lenC.lt_constC (p.lt hr), cy.sndC.neC (p.ne hr)] with ht hx hn
    exact w.backward hx.le hn ht
  have fz := w.fixed
  have cu := Cv.zero_centerC u
  have near : Ev (-ε < cut h t (dflow (g .inner) u t y)) := by
    rcases (time_before cu ht).symm with past | ⟨t₀, ct⟩
    · have gg := fz.view.remote (seg.mono fun h => h.dsymm) (bot_right past cu)
      exact gg.2.gt_constC (neg_neg_of_pos he)
    · have safe := outside w gen p hr (fz.frost.segment .inner cu cy ct (p.ne hr) seg)
      have cx := (fz.frost.cv_flow .inner cu cy ct (p.ne hr) seg).fstC
      refine (fz.frost.cv_gap .inner ct cx ?_).gt_constC ((neg_neg_of_pos he).trans_le safe)
      let a := (dflow (g .inner) u t₀ (f r)).1
      change 0 ≤ len a - h .inner (X.cons t₀ a) at safe
      have hp := ((w.hor .inner).range (X.cons t₀ a) (mem_univ _)).1
      exact len_pos.mp (show 0 < len a by price only [hp, safe])
  evt [seg, near] with seg e
  rw [seg.flows.dflow_dir]
  exact ⟨seg.flows.freq_dflow, seg.dsymm.start, e.le⟩

end

/-- Projective ray segment along the pole. -/
lemma orbit_seg {g : Pair} {h : Side → Horizon} {P : Orbit}
    (w : World g h) (hp : Sol (g .inner) 0 P.p univ) (hl : P.On .inner (h .inner))
    (u t : ℝ) :
    Segment (g .inner) u t (P.p u) (tube 1) ∧
    dflow (g .inner) u t (P.p u) = dir (P.p t) := by
  have gen : Gen g h .inner u (P.p u) := ⟨w, _, (hl u).1, (hl u).2⟩
  refine ⟨gen.seg t, ?_⟩
  rw [dflow, (hp.mono (subset_univ _)).flow_eq]

end Windward
open Windward Filter Topology

-- end internal

variable {n : ℕ} {g₀ : Pair} {h₀ : Side → Horizon} {P₀ : Orbit}
  {g : ℋ Pair} {h : ℋ (Side → Horizon)} {P : ℋ Orbit}

/-- Persistence at one anchored freeze. Both poles are actual lifted rays.
Full comparison need not hold everywhere, only down to some negative
horizon gap. Keep the `D = univ` case for convenience. -/
public theorem Escape.transfer
    (he : Escape n g₀ h₀ P₀.p)
    (hg₀ : BiAttractor g₀ h₀)
    (hp₀ : Sol (g₀ .inner) 0 P₀.p univ)
    (hl₀ : P₀.On .inner (h₀ .inner))
    (hg : Ev (BiAttractor g h))
    (hp : Ev (Sol (g .inner) 0 P.p univ))
    (hl : Ev (P.On .inner (h .inner)))
    (c : ℋ (Side → Corr))
    (hf : ∀ s, Freezes 0 s (g s) (c s))
    (hc : Ev (∀ s, ∃ L > (0 : ℝ), Corr.Periodic (c s) L))
    (B : ℋ ℝ) (hcv : Cv (dir (P.p B)) (dir (P₀.p 0)))
    {D : Set (ℝ × Phase 3)}
    (hi : WeakCmp (g .inner) (c .inner) B (g₀ .inner) D)
    (ho : WeakCmp (g .outer) (c .outer) (-B) (g₀ .outer) univ)
    (hD : D = univ ∨ ∃ ε > (0 : ℝ), {q | freq q.2 = 1 ∧ q.2.1 ∈ ball 1 ∧
      -ε ≤ gap (h₀ .inner) (event q.1 q.2)} ⊆ D) :
    Ev (Escape n g h P.p) := /-impl-/ by
  obtain ⟨u, x, f, e, p, travels⟩ := he
  have coverage :
      (∀ r ∈ line, ∀ᶠ y in 𝓝 (f r), ∀ t ≤ u, (t, dflow (g₀ .inner) u t (dir y)) ∈ D) ∧
      (∀ t ≤ endTime g₀ u (f 1), (t, dthrough g₀ .inner u t (f 1)) ∈ D) := by
    rcases hD with rfl | ⟨ε, he, hD⟩
    · simp
    have gen : (u, dir (P₀.p u)) ∈ horSet .inner (h₀ .inner) :=
      ⟨_, (hl₀ u).1, (hl₀ u).2⟩
    refine ⟨fun r hr => (margin hg₀ gen p hr he).mono fun y h t ht => hD (h t ht), fun t ht => ?_⟩
    have sg := (Tour.mk hg₀ travels.exits).seg ht
    exact hD ⟨sg.flows.freq_dflow, sg.dsymm.start,
      (neg_neg_of_pos he).le.trans (outside hg₀ gen p right_line sg)⟩
  have glaze : Glaze g₀ h₀ g h c B D :=
    ⟨hg₀, hg, hf, hc.mono (fun h => h _), hi, ho⟩
  have cv := cv_restore B u
  have start : Cv (dir (P.p (u + B))) (dir (P₀.p u)) := by
    have seg := ((hg.and hp).and hl).mono fun h => orbit_seg h.1.1 h.1.2 h.2 B (u + B)
    have h := (hi.segment (show Cv (B - B) 0 by simp) cv hcv (seg.mono fun h => h.1)).2.1
    obtain ⟨seg₀, echo⟩ := orbit_seg hg₀ hp₀ hl₀ 0 u
    rw [seg₀.flows.dflow_dir, echo] at h
    exact h.congr_ev (seg.mono fun h => h.2)
  obtain ⟨F, arc, cF⟩ := glaze.steer cv cv_const cv_const p start coverage.1
  have s : Shadow g₀ h₀ g h c B D u (f 1) (u + B) (F 1) := {
    glaze
    exits := travels.exits
    proj := (p.helm glaze.base right_line).proj
    history := coverage.2
    time := cv
    phase := (cv_const.nearC (cF 1 (.all right_line))).dirC (p.ne right_line)
    ne := arc.mono fun h => h.ne right_line }
  evt [arc, s.travels cv (cv_restore _ e) s.lifts_fast travels] with arc travel
  exact ⟨_, _, _, _, arc, travel⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
