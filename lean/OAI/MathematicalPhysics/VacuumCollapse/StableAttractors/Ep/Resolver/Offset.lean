module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Basis
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.OffsetFits

/-!
# Offsets and chart passage

Here we move windows on three frames. The maps sending aligned
coordinates to lab coordinates are

* tuned (fixed): `chart` (no plot)
* varying with the plot: `s.chartP`
* for each birth, virtual: the chart in its stage.

These are three choices of *aligned* coordinates, before any comoving
offset is inserted. Comoving coordinates always have an offset c. Near a lit birth
its center time is a good choice; the box convention is also an
offset of comparable depth.

Our plot-dependent changes of coordinates (poses) are fiberwise (unchanged plot parameter).
They preserve the first event coordinate. More importantly they
have tight fitting estimates from the harness. Here we pay for
movement to/fro fixed by inflating plot costs. While working between
virtual and varying alignment there is no inflation (hence the
anisotropic slow estimates stay tight).

Use estimates in windows; e.g., `Seen (g.through A) f w` on `f`
is by definition the `Seen` estimate on `pull f A` at window `g`.
`Zoom` means any Seen estimate (on any field) transfers to the
new window. All this with actual costs, budget, derivative mask
and germ-level identities; no order losses.

* Comoving estimates, including putting in / removing offsets.
* Comparing windows across frames (possibly also through offsets).
* Taking lab partials of a field estimated in varying aligned
  box coordinates (`nook_pd`).
* Estimates from slow uncut for stroke ingredients, in lab
  and nook windows.
* Using transitions to rebase (`Stamp.rebase`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false

public section
noncomputable section

open scoped Dominance
open ER Wedge Packet Filter Topology Function
open scoped Accelerate
set_option synthInstance.maxSize 512

variable [Epoch]

-- We work in uniform context (`Ladder`, `Buffer`, `Basis`) for convenience;
-- not minimizing hypotheses for internal steps.

set_option linter.unusedSectionVars false

variable [Ladder] [Buffer] [Basis]
open Cyl hiding radial
open Gauge

variable {m : Mode} {s : ℋ Strokes} {Q : ℋ Bobbin} {pc : ℋ Pay} {γ : ℋ ℝ}
variable {x : ℋ Event}

variable {M : PM} {p0 : ℋ (X 2)} {R T c c' : ℋ ℝ} {C : ℋ Event}

lemma target_bench : (bench γ x).Targets (chart x) := target_flat

/-! ## Unshifted comoving costs -/

abbrev dd (c : ℋ ℝ) (x : ℋ Event) : ℋ ℝ :=
  depth rates c (x 0)

@[expose] def deck (M : PM) (p0 : ℋ (X 2)) (x : ℋ Event) (c : ℋ ℝ)
    (C : ℋ Event) : Glass :=
  ⟨M, p0, C, uncom focus rates c x, fun _ => com focus rates c⟩

lemma target_deck : (deck M p0 x c C).Targets x := by
  evt []
  have h := (com_reg focus rates c (uncom focus rates c x)).continuousAt
  rw [ContinuousAt, com_uncom] at h
  exact h.comp continuousAt_snd

private lemma wt_span (i : Fin 3) : wt rates i ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioc_subset_Icc_self (Basis.good.weights.wt_mem i)

private lemma rel_bound (hx : Full x) (i : Fin 3) :
    K.g.Dom (x i.succ - focus i) 1 := by
  have h : K.g.Dom (X.tail x - focus) 1 := by dominance only [hx.tail]
  exact h.mono_left <| Ev.all <| norm_le_pi_norm (X.tail x - focus) i

/-- Enter comoving at no extra cost, with flat cap at least one.
Here and below we allow staying off the actual active shell:
depth bounded and spatial position bounded suffice. -/
lemma deck_in (hx : Full x) (hd : K.Bd 0 (dd c x)) (hr : K.g.Dom (1 : ℋ ℝ) R) :
    Zoom (flat M p0 x R) (deck M p0 x c (fun _ => R)) :=
  Zoom.fits
    (Fits.comp (f := Prod.snd)
      (com_fits_flat wt_span (rel_bound hx) (Scale.Bd.zero_iff.mp hd) hr) Fits.snd_proj)
    (Ev.all (com_uncom ..))

/-- Exit at a new cap covering old time cost and spatial costs
divided by depth. (When using the sharper transverse scaling,
we have the alternative `box_exit` via `GoodSlow.of_box_plot`.) -/
lemma deck_out (hx : Full x) (hd : K.Bd 0 (dd c x)) (hr : K.g.Dom (1 : ℋ ℝ) R)
    (ht : K.g.Dom (C 0) R)
    (hs : ∀ i : Fin 3, K.g.Dom (C i.succ) (R * dd c x)) :
    Zoom (deck M p0 x c C) (flat M p0 x R) := by
  refine Zoom.fiber (fun _ => uncom focus rates c)
    (Fits.comp (f := Prod.snd)
      (uncom_fits_flat wt_span (rel_bound hx) (Scale.Bd.zero_iff.mp hd) hr ht hs) Fits.snd_proj)
    (Ev.all rfl) ?_
  evt []
  exact Eventually.of_forall fun _ => (com_uncom ..).symm

/-- Changing offset: comoving-to-comoving transition is a constant
diagonal scaling, cheap as long as the new depth isn't more expensive. -/
lemma deck_shift (hd : K.g.Dom (dd c' x) (dd c x)) :
    Zoom (deck M p0 x c C) (deck M p0 x c' C) := by
  let f : ℋ (Event → Event) := uncom focus rates c ∘ com focus rates c'
  refine Zoom.fiber (fun _ => f) (Fits.comp (f := Prod.snd) (g := f) ?_ Fits.snd_proj) ?_ ?_
  · exact uncom_com_fits wt_span hd
  · evt []
    simp [f]
  · evt []
    exact Eventually.of_forall fun _ => (com_uncom ..).symm

/-! ## Canonical deck (box) -/

lemma Polar.offset (hp : Polar x) : Ev (dd (ocean.offset x) x = ocean.ρ x) :=
  ocean_good.offset hp

lemma Polar.offset_bd (hp : Polar x) : K.Bd 0 (dd (ocean.offset x) x) := by
  dominance only [hp.bd, hp.offset]

lemma box_in (hp : Polar x) (m : Mode) :
    Zoom (flat M p0 x m.cap) (box M p0 x (m.slow.cap x)) :=
  (deck_in hp.wet.full hp.offset_bd m.cap_big).trans
    (Zoom.enlarge (m.good.cap_lo hp))

lemma offset_eq (hp : Ev (0 < ocean.ρ x)) : Ev (dd (ocean.offset x) x = ocean.ρ x) := by
  evt [hp] with hp
  have h : rates.κ ≠ 0 := Basis.good.pos.ne'
  change Real.exp (rates.κ * (x 0 - (x 0 - Real.log (ocean.ρ x) / rates.κ))) = _
  rw [sub_sub_cancel, mul_div_cancel₀ _ h, Real.exp_log hp]

open Fourth.Opt in
lemma box_profile (hx : Profile.front x) :
    Zoom (flat M p0 x Mode.low.cap) (box M p0 x (Profile.cost x)) := by
  obtain ⟨hon, hf, _, _, hp⟩ := profile_front hx
  have hb : K.Bd 0 (dd (ocean.offset x) x) := by
    dominance only [offset_eq hp, hp, ocean_good.rho_le (zone_of_near hf)]
  exact (deck_in hon.wet.full hb Mode.low.cap_big).trans (Zoom.enlarge (profile_cost hx))

lemma box_exit (hp : Polar x) (m : Mode) :
    Zoom (box M p0 x (m.slow.cap x)) (flat M p0 x (m.cap / ocean.ρ x)) :=
  fun _ _ _ f _ h => m.good.of_box_plot (f := f) hp h

lemma box_out (hp : Polar x) (ht : ¬ Tiny x) (m : Mode) :
    Zoom (box M p0 x (m.slow.cap x)) (flat M p0 x (wheelCost x)) :=
  (box_exit hp m).trans (Zoom.enlarge fun _ => by
    dominance only [hp.wheel_rho (nontiny_lo ht), wheel_pos x, m.cap_glint])

/-! ## Frame changes -/

variable {y : ℋ Event}
variable {A B : ℋ (Pic Event)}
variable {E : Type} {f g : ℋ (Pic E)}

lemma aims_of (h : Joint A x) (e : Ev (A 0 x = y)) : Aims A x y := by
  evt [h.continuous, e] with hc e
  rw [← e]; exact hc

/-- A change of alignment. -/
structure Arch (A B : ℋ (Pic Event)) (x y : ℋ Event) : Prop where
  aims : Aims A x y
  smooth : Joint B y
  left : Like (pull B A) (fun _ => id) x
  right : Like (pull A B) (fun _ => id) y

namespace Arch

variable (a : Arch A B x y)
include a

lemma center : Ev (B 0 y = x) := by
  evt [a.aims.value, a.left.value] with h e
  rw [← h]
  exact e

lemma back : Aims B y x := aims_of a.smooth a.center

lemma undo (f : ℋ (Pic E)) :
    Like (pull (pull f A) B) f y :=
  a.right.pull_right f

/-- Zoom on a field in target coordinates (e.g. lab), going from
the aligned observation back to the target observation. -/
lemma zoom_back {G : Glass} {D : ℋ Event}
    (hg : Zoom G ((port M p0 y D).through B)) :
    Zoom (G.through A) (port M p0 y D) := by
  refine (hg.through A).trans ?_
  exact Zoom.congr a.right.symm

end Arch

open Harness

@[expose] def pose [Cur] (s : StagePlot) : Pic Event := fun q => (s q).chart
@[expose] def rear [Cur] (s : StagePlot) : Pic Event := fun q => (s q).back

lemma pose_ref [Cur] (s : Strokes) : pose (refP s.atQ) = s.chartP :=
  funext fun _ => Stroke.reference_chart _

lemma rear_ref [Cur] (s : Strokes) : rear (refP s.atQ) = s.backP :=
  funext fun _ => Stroke.reference_back _

variable {l k : ℋ StagePlot}

lemma pose_arch (h : Present l (x 0) R p0) :
    Arch (pose l) (rear l) x (chart x) := by
  have u := Basis.kiln_.hot h.lit
  refine ⟨aims_of (u.chart (Ev.all rfl)) ?_, u.back (Ev.all rfl), ?_, ?_⟩
  · evt [h.lit.anchor] with e
    rw [pose, e]; rfl
  · evt [h.inv] with v
    have t : Tendsto (fun z : Track => (z.1, z.2 0)) (𝓝 (0, x)) (𝓝 (0, x 0)) := by
      change ContinuousAt _ _
      fun_prop
    filter_upwards [t.eventually v] with z e using (e z.2 rfl).1
  · evt [h.inv] with v
    have t : Tendsto (fun z : Track => (z.1, z.2 0)) (𝓝 (0, chart x)) (𝓝 (0, x 0)) := by
      change ContinuousAt _ _
      fun_prop
    filter_upwards [t.eventually v] with z e using (e z.2 rfl).2

lemma fits_plot {D : ℋ Event} {p1 : ℋ (X 2)}
    (h : K.g.Fits ⊤ (uncurry A) (0, x) (Sum.elim p0 C) D)
    (e : ∀ i, K.g.Dom (p0 i) (p1 i)) :
    K.g.Fits ⊤ (uncurry A) (0, x) (Sum.elim p1 C) D M.left := by
  refine Fits.of_scaled h.uc fun i => ((h.scaled i).mask le_top).cost ?_
  rintro (j|j)
  · exact e j
  · exact Dom.refl

/-! ## Offset passages -/

structure FairDeck (x : ℋ Event) (c : ℋ ℝ) : Prop where
  full : Full x
  lo : K.Lo (-1.3*p) (dd c x)
  bd : K.Bd 0 (dd c x)
  tail : K.Bd 0 (X.tail (uncom focus rates c x))

lemma Polar.deck (hp : Polar x) (ht : ¬ Tiny x) :
    FairDeck x (ocean.offset x) :=
  ⟨hp.wet.full, by dominance only [nontiny_lo ht, hp.size, hp.offset], hp.offset_bd, by
    have : K.g.Dom (X.tail (uncom focus rates (ocean.offset x) x)) 1 := ocean_good.box hp
    dominance only [this]⟩

/-- Main relative-chart passage: comoving-to-comoving, using the
`Transit` from Harness. Fixed→varying or varying→virtual orbit,
as appropriate (thus *estimates* transfer the other way). -/
lemma transit_deck (hl : Aims (pose l) x (chart x))
    (hk : Arch (pose k) (rear k) x (chart x))
    (t : Transit l k (x 0) R p0) (hd : FairDeck x c) (hc : ∀ i, fare R (C i))
    {p1 : ℋ (X 2)} (e : ∀ i, K.g.Dom (p0 i) (p1 i)) :
    Zoom ((deck M p1 x c C).through (pose k)) ((deck M p1 x c C).through (pose l)) := by
  refine Zoom.fiber (orbit l k c) (fits_plot (t.offset c
    (y := uncom focus rates c x) (Ev.all rfl) hd.tail ?_ hd.bd hd.lo hc) e) ?_ ?_
  · simp only [com_uncom]
    exact hd.full.tail
  · evt [hl.value, hk.center] with h g
    simp only [pose] at h
    simp only [rear] at g
    simp [orbit, swing, h, g, deck]
  · have ha := (target_deck (M := M) (p0 := p1) (C := C) (c := c)).through hl
    evt [hk.right.pull ha] with h
    filter_upwards [h] with z g
    change (l _).chart _ = (k z.1).chart (com focus rates c (orbit l k c z.1 z.2))
    simp only [orbit, comp_apply, com_uncom]
    exact g.symm

private lemma zoom_shines (h : Shines A 0 x p0 R) (e : Ev (A 0 x = y)) :
    Zoom (flat M p0 y R) ((flat M p0 x R).through A) :=
  Zoom.fits ((h.drift.fits (by intro; dominance only)).mask le_top) e

namespace Rigged
variable (h : Rigged m pc s)
include h

lemma arch (x : ℋ Event) : Arch s.chartP s.backP x (chart x) := by
  simpa only [pose_ref, rear_ref] using pose_arch (h.healthy.reference (x 0))

lemma shines (hx : Full x) :
    Shines s.chartP 0 x (pc (x 0)) m.cap ∧ Shines s.backP 0 (chart x) (pc (x 0)) m.cap := by
  simp only [← pose_ref, ← rear_ref]
  have a := Basis.kiln_.hot (h.healthy.reference (x 0)).lit
  exact ⟨(a.shines (Ev.all rfl) hx.tail).1, (a.shines (x := chart x) (Ev.all rfl) hx.lab_tail).2⟩

lemma zoom_in (hx : Full x) :
    Zoom (flat M (pc (x 0)) (chart x) m.cap)
      ((flat M (pc (x 0)) x m.cap).through s.chartP) :=
  zoom_shines (h.shines hx).1 (h.arch x).aims.value

lemma back_zoom (hx : Full x) :
    Zoom (flat M (pc (x 0)) x m.cap)
      ((flat M (pc (x 0)) (chart x) m.cap).through s.backP) :=
  zoom_shines (h.shines hx).2 (h.arch x).center

lemma zoom_lab (hx : Full x) :
    Zoom ((flat M (pc (x 0)) x m.cap).through s.chartP)
      (flat M (pc (x 0)) (chart x) m.cap) :=
  (h.arch x).zoom_back (h.back_zoom hx)

lemma move_aims (x : ℋ Event) : Aims s.move x x :=
  (chart_aims x).pull (h.arch x).back

lemma move_joint (x : ℋ Event) : Joint s.move x := by
  have a := (h.arch x).smooth
  intro n hn
  evt [a n hn, (stories.raw.maps.high_chart x).uc n hn] with ha g
  have b : CAt n chart x := by simpa using! g.add contDiffAt_id
  exact ha.comp (0, x)
    (contDiffAt_fst.prodMk (b.comp (0, x) contDiffAt_snd))

end Rigged

/-- Shift of alignment windows induces movement zoom. -/
lemma motion_of {G : Glass} (a : Arch s.chartP s.backP x (chart x)) (t : G.Targets x)
    (z : Zoom (G.through s.chartP) (G.through (fun _ => chart))) :
    Zoom G (G.through s.move) := by
  refine Zoom.trans ?_ (z.through s.backP)
  have k := a.left.pull t
  exact Zoom.congr k

lemma fare_wheel (x : ℋ Event) (m : Mode) :
    fare m.cap (wheelCost x) :=
  ⟨m.cap_wheel _, (fair_wheel _).2⟩

lemma fare_cap (m : Mode) : fare m.cap m.cap :=
  ⟨.refl, m.fair.2⟩

lemma fare_box (hp : Polar x) (m : Mode) (i : Fin 4) :
    fare m.cap (m.slow.cap x i) :=
  ⟨m.good.cap_lo hp i, by dominance only [m.box_H hp i]⟩

lemma fare_H (m : Mode) :
    fare m.cap (H.val ^ 6) :=
  ⟨by dominance only [m.cap_solver], by dominance only⟩

namespace Fabric
variable (h : Fabric m γ s Q)
include h

/-- At inflated plot price, can move across higher caps too. -/
lemma wider (hx : Full x) (ht : fare m.cap T) :
    Zoom (flat M (pricePC γ (x 0)) x T)
      ((flat M (pricePC γ (x 0)) (chart x) T).through s.backP) := by
  refine Zoom.fits (fits_plot ?_ (inflate_price γ (x 0))) (h.rig.arch x).center
  simp only [← rear_ref]
  exact ((h.rig.healthy.reference (x 0)).fits (x := chart x) (Ev.all rfl) hx.lab_tail ht).2

lemma wheel_lab (hx : Full x) :
    Zoom ((flat .simple (pricePC γ (x 0)) x (wheelCost x)).through s.chartP)
      (bench γ x) :=
  (h.rig.arch x).zoom_back (h.wider hx (fare_wheel x m))

lemma flat_fixed (hx : Full x) :
    let g := flat M (pricePC γ (x 0)) x m.cap
    Zoom (g.through s.chartP) (g.through (fun _ => chart)) :=
  ((h.rig.arch x).zoom_back (h.wider hx (fare_cap m))).trans (hx.zoom_aligned m.fair)

lemma deck_fixed (hd : FairDeck x c) (hc : ∀ i, fare m.cap (C i)) :
    let g := deck M (pricePC γ (x 0)) x c C
    Zoom (g.through s.chartP) (g.through (fun _ => chart)) := by
  have a : Aims (pose (fun _ => hearth)) x (chart x) := chart_aims x
  simpa only [pose_ref] using!
    transit_deck (M := M) a (pose_arch (h.rig.healthy.reference (x 0)))
      (h.rig.healthy.forward (x 0)) hd hc (inflate_price γ (x 0))

lemma box_fixed (hp : Polar x) (ht : ¬ Tiny x) :
    let g := box M (pricePC γ (x 0)) x (m.slow.cap x)
    Zoom (g.through s.chartP) (g.through (fun _ => chart)) :=
  h.deck_fixed (hp.deck ht) (fare_box hp m)

lemma box_bench (hp : Polar x) (ht : ¬ Tiny x) :
    Zoom ((box .simple (pricePC γ (x 0)) x (m.slow.cap x)).through s.chartP)
      (bench γ x) :=
  ((box_out hp ht m).through _).trans (h.wheel_lab hp.wet.full)

lemma deck_bench (hd : FairDeck x c)
    (ht : K.g.Dom (C 0) (wheelCost x))
    (hs : ∀ i : Fin 3, K.g.Dom (C i.succ) (wheelCost x * dd c x)) :
    Zoom ((deck .simple (pricePC γ (x 0)) x c C).through s.chartP) (bench γ x) :=
  ((deck_out hd.full hd.bd (m.cap_big.trans (m.cap_wheel x)) ht hs).through _).trans
    (h.wheel_lab hd.full)

lemma box_seat (hp : Polar x) (ht : ¬ Tiny x) :
    Zoom ((box .simple (pricePC γ (x 0)) x (m.slow.cap x)).through s.chartP)
      (seat γ x m.cap) := by
  refine (h.box_fixed hp ht).trans (Zoom.enlarge fun i => ?_)
  cases i using Fin.cases with
  | zero => exact Dom.refl
  | succ i =>
    change K.g.Dom _ (H.val ^ 6)
    refine (m.box_H hp i.succ).trans ?_
    dominance only

lemma flat_motion (hx : Full x) :
    let g := flat M (pricePC γ (x 0)) x m.cap
    Zoom g (g.through s.move) :=
  motion_of (h.rig.arch _) target_flat (h.flat_fixed hx)

lemma box_motion (hp : Polar x) (ht : ¬ Tiny x) :
    let g := box M (pricePC γ (x 0)) x (m.slow.cap x)
    Zoom g (g.through s.move) :=
  motion_of (h.rig.arch _) target_box (h.box_fixed hp ht)

end Fabric

/-! ## Eulerian derivatives through moving alignment -/

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {w : ℋ ℝ}

lemma Joint.pullback (ha : Joint A x) (ht : Aims A x y) (hf : Joint f y) :
    Joint (pull f A) x := by
  intro n hn
  evt [ha n hn, ht.value, hf n hn] with ha h hf
  rw [← h] at hf
  exact hf.comp (0, x) (contDiffAt_fst.prodMk ha)

lemma Seen.unthrough {G : Glass} (h : Seen (G.through A) f w) :
    Seen G (pull f A) w := h

lemma slice_smooth (h : Joint f x) (n : ℕ) :
    Ev (∀ᶠ z : Track in 𝓝 (0, x), CAt n (f z.1) z.2) := by
  evt [h n le_top] with h
  filter_upwards [h.eventually (by simp)] with z hz
  exact hz.comp (f := fun x => (z.1, x)) z.2 (contDiffAt_const.prodMk contDiffAt_id)

lemma Like.thick {E' : Type} {f g : ℋ (Pic E')} (h : Like f g x) :
    Ev (∀ᶠ z : Track in 𝓝 (0, x), f z.1 =ᶠ[𝓝 z.2] g z.1) := by
  evt [h] with e
  filter_upwards [e.eventuallyEq_nhds] with z h
  exact h.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)

lemma Arch.partial (a : Arch A B x y) (hf : Joint (pull f A) x)
    (i : Fin 4) :
    Like (pull (fun q => pd i (f q)) A)
      (fun q u => ∑ j : Fin 4, pd i (B q) (A q u) j • pd j (pull f A q) u) x := by
  evt [a.aims, slice_smooth a.smooth 1, slice_smooth hf 1, a.left, (a.undo f).thick] with t h k l g
  have e : Tendsto (fun z : Track => (z.1, A z.1 z.2)) (𝓝 (0, x)) (𝓝 (0, y)) :=
    continuousAt_fst.prodMk_nhds t
  filter_upwards [e.eventually h, k, l, e.eventually g] with z h k l g
  change B z.1 (A z.1 z.2) = z.2 at l
  have k' : DifferentiableAt ℝ (pull f A z.1) (B z.1 (A z.1 z.2)) := by
    rw [l]
    exact k.diff (by simp)
  refine (pd_congr i g.symm).trans ((pd_comp i k' (h.diff (by simp))).trans ?_)
  rw [l]
  rfl

lemma Seen.box_joint (hp : Polar x) (h : Seen (box M p0 x (m.slow.cap x)) f w) :
    Joint f x :=
  (h.zoom (box_exit hp m)).joint

lemma Seen.box_pd (hp : Polar x) (h : Seen (box M p0 x (m.slow.cap x)) f w) (i : Fin 4) :
    Seen (box M p0 x (m.slow.cap x)) (fun q => StableAttractors.pd i (f q))
      (w * (m.cap / ocean.ρ x)) := by
  have a := m.good.box_pds_plot (f := f) hp h [i]
  simp only [List.length_singleton, pow_one] at a
  exact a

namespace Rigged

variable (h : Rigged m pc s)
include h

lemma back_pd (hx : Full x) (i : Fin 4) :
    Seen (flat M (pc (x 0)) (chart x) m.cap) (fun q => pd i (s.backP q)) 1 := by
  have u := (h.shines hx).2.drift
  exact ((u.mask le_top).pd_fiber (M := M) i le_top).mono (by dominance only)

lemma lab_joint (hf : Joint (pull f s.chartP) x) : Joint f (chart x) :=
  let z := Joint.pullback (h.arch x).smooth (h.arch x).back hf
  z.congr ((h.arch x).undo f).symm

end Rigged

/-- Window through the canonical box through varying alignment. -/
@[expose] def nook (m : Mode) (s : ℋ Strokes) (M : PM) (pc : ℋ Pay) (x : ℋ Event) : Glass :=
  (box M (pc (x 0)) x (m.slow.cap x)).through s.chartP

namespace Rigged

variable (h : Rigged m pc s)
include h

lemma nook_target : (nook m s M pc x).Targets (chart x) :=
  target_box.through (h.arch x).aims

lemma nook_in (hp : Polar x) :
    Zoom (flat M (pc (x 0)) (chart x) m.cap) (nook m s M pc x) :=
  (h.zoom_in hp.wet.full).trans ((box_in hp m).through _)

lemma nook_joint (hp : Polar x) (hf : Seen (nook m s M pc x) f w) :
    Joint f (chart x) :=
  h.lab_joint (Seen.box_joint (f := pull f s.chartP) hp hf)

/-- Even in the anisotropic estimates a lab partial costs only
`m.cap / ρ`: differentiate across varying alignment and use box
calculus (accounts for transverse scaling). -/
lemma nook_pd (hp : Polar x) (hf : Seen (nook m s M pc x) f w) (i : Fin 4) :
    Seen (nook m s M pc x) (fun q => pd i (f q)) (w * (m.cap / ocean.ρ x)) := by
  let g := box M (pc (x 0)) x (m.slow.cap x)
  have a : Seen g (pull f s.chartP) w := hf
  have b : Seen g (pull (fun q => pd i (s.backP q)) s.chartP) 1 :=
    (h.back_pd hp.wet.full i).zoom (h.nook_in hp)
  suffices Seen g (pull (fun q => pd i (f q)) s.chartP) _ by exact this
  refine Seen.congr ?_ target_box ((h.arch x).partial (a.box_joint hp) i)
  let F : ℋ (Fin 4 → Pic E) :=
    fun j q u => pd i (s.backP q) (s.chartP q u) j • pd j (pull f s.chartP q) u
  refine Sym.sum (f := fun j => uncurry (pull (F j) g.read)) Finset.univ fun j _ => ?_
  exact ((b.clm (Axes.coord j)).smul (a.box_pd hp j)).mono (by dominance only)

lemma back_deck (x : ℋ Event) :
    Zoom (box M (pc (x 0)) x (m.slow.cap x)) ((nook m s M pc x).through s.backP) := by
  have e := (h.arch x).left.pull (target_box (M := M) (pc := pc (x 0)) (cap := m.slow.cap x))
  exact Zoom.congr e

end Rigged

/-! ## The reference estimates on a stroke -/

namespace Strokes
@[expose] section
variable [Cur] (s : Strokes)

/-- Host before gating, in lab coordinates. -/
def before : Film := pull (s.base + s.bump) s.backP

/-- Regular field before bump, in lab coordinates. -/
def prior : Film := pull s.part s.backP

end

lemma before_sub [Cur] (s : Strokes) :
    s.before - s.regular = pull (s.base - s.part) s.backP :=
  funext fun _ => funext fun _ => add_sub_add_right_eq_sub ..

end Strokes

namespace Rigged

variable (h : Rigged m pc s)
include h

lemma rem :
    SplitsPlot K.g m.slow kRem nTail 1 pc s.rem s.part 0 ⊤ :=
  h.healthy.direct.rem

lemma base :
    SplitsPlot K.g m.slow kRem density 1 pc s.base s.part 0 ⊤ :=
  h.healthy.direct.host

lemma bump (x : ℋ Event) :
    Seen (flat ⊤ (pc (x 0)) x m.cap) s.bump (pay (-0.006)) :=
  h.healthy.bump x

lemma part (hx : Zoned x) :
    Seen (flat ⊤ (pc (x 0)) x m.cap) s.part 1 :=
  (h.rem x).regular hx

lemma prior (hx : Zoned x) :
    Seen (flat ⊤ (pc (x 0)) (chart x) m.cap) s.prior 1 :=
  ((h.part hx).zoom (h.back_zoom hx.full)).unthrough

lemma prior_diff (hx : Full x) :
    Seen (flat ⊤ (pc (x 0)) (chart x) m.cap)
      (s.regular - s.prior) (pay (-0.006)) := by
  have b : Seen (flat ⊤ (pc (x 0)) (chart x) m.cap)
      (pull s.bump s.backP) (pay (-0.006)) :=
    ((h.bump x).zoom (h.back_zoom hx)).unthrough
  refine b.of_eq (Ev.all (funext fun _ => funext fun _ => ?_))
  exact add_sub_cancel_left ..

lemma regular (hx : Zoned x) :
    Seen (flat ⊤ (pc (x 0)) (chart x) m.cap) s.regular 1 := by
  simpa only [sub_add_cancel] using
    ((h.prior_diff hx.full).mono (by dominance only)).add (h.prior hx)

lemma before_warm (hx : Bay x) :
    Seen (flat ⊤ (pc (x 0)) (chart x) m.cap) s.before 1 := by
  have u : Seen (flat ⊤ (pc (x 0)) x m.cap) s.base 1 :=
    (h.base x).sym_far m.good hx.1 (far_iff.mp hx.2)
  unfold Strokes.before
  exact ((u.add ((h.bump x).mono (by dominance only))).zoom (h.back_zoom hx.1.full)).unthrough

lemma dust (hp : Polar x) :
    Seen (nook m s ⊤ pc x) s.dust (ocean.ρ x ^ nTail) := by
  have u : Seen (box ⊤ (pc (x 0)) x (m.slow.cap x)) (s.rem - s.part)
      (1 * ocean.ρ x ^ nTail) :=
    (h.rem x).tail hp
  exact (u.zoom (h.back_deck x)).unthrough.mono (by dominance only)

lemma before_cold (hp : Polar x) :
    Seen (nook m s ⊤ pc x) (s.before - s.regular) (ocean.ρ x ^ density) := by
  have u : Seen (box ⊤ (pc (x 0)) x (m.slow.cap x)) (s.base - s.part)
      (1 * ocean.ρ x ^ density) :=
    (h.base x).tail hp
  simp only [Strokes.before_sub]
  exact (u.zoom (h.back_deck x)).unthrough.mono (by dominance only)

lemma before_lower (hb : Below x) : Like s.before s.regular (chart x) := by
  have u : Like s.base s.part x := by
    evt [(h.base x).agrees, hb] with h b
    have g := continuousAt_snd (p := ((0 : X 2), x))
    filter_upwards [h (interior_subset b), g (mem_interior_iff_mem_nhds.mp b)] with z e k using e k
  exact (u.add (Like.refl (f := s.bump))).pull (h.arch x).back

lemma lin_dust (hp : Polar x) :
    Seen (nook m s ⊤ pc x)
      (fun q => (station.law .inner).base.linF (s.prior q) (s.dust q))
      (ocean.ρ x ^ (nTail-1)) := by
  have t := Basis.lin.est x (Buffer.roll_ok m) h.healthy.plot hp
  simp only [Draft.back_trim, Draft.chart_trim] at t
  exact t

end Rigged

lemma Strokes.prior_zero [Cur] (s : Strokes) : s.prior 0 = s.regular 0 := by
  rw [regular, s.at_zero]
  funext x
  simp [prior, pull, part, backP, s.at_zero, Stroke.labB, Stroke.regular, Stroke.bump]

/-! ## Rebasing a stamp -/

lemma Seen.at_zero {D : ℋ (Event → Event)}
    (h : Seen ⟨M, p0, C, x, fun _ => D⟩ f w) :
    Seen ⟨M, p0, C, x, fun _ => D⟩ (fun _ => f 0) w :=
  h.slice.liftRight.mask (by intro _ _; trivial)

namespace Stamp
variable {a b c₁ d : ℋ Film}

lemma add (h : Stamp m M p0 w a b x) (k : Stamp m M p0 w c₁ d x) :
    Stamp m M p0 w (a+c₁) (b+d) x where
  regular z := (h.regular z).add (k.regular z)
  warm z := (h.warm z).add (k.warm z)
  cold z y := by
    simp only [add_sub_add_comm]
    exact (h.cold z y).add (k.cold z y)
  lower z y := (h.lower z y).add (k.lower z y)

lemma mono {N : PM} {p1 : ℋ (X 2)} {w' : ℋ ℝ}
    (h : Stamp m M p0 w a b x)
    (hw : K.g.Dom w w') (hm : N ≤ M) (hp : ∀ i, K.g.Dom (p0 i) (p1 i)) :
    Stamp m N p1 w' a b x where
  regular z := ((h.regular z).mono hw).zoom (Zoom.cost hm hp (fun _ => .refl))
  warm z := ((h.warm z).mono hw).zoom (Zoom.cost hm hp (fun _ => .refl))
  cold z y := ((h.cold z y).mono (hw.mul .refl)).zoom (Zoom.cost hm hp (fun _ => .refl))
  lower := h.lower

lemma wheel_seen (h : Stamp m M p0 w a b x) (hx : Wet x) (hf : Fresh x) :
    Seen (flat M p0 x (wheelCost x)) a w := by
  by_cases he : Far x
  · exact (h.warm ⟨hx, he⟩).zoom (Zoom.enlarge fun _ => m.cap_wheel x)
  have rb : Seen (flat M p0 x (wheelCost x)) b w :=
    (h.regular (zone_of_near he)).zoom (Zoom.enlarge fun _ => m.cap_wheel x)
  rcases hx.region he hf.not_tiny with hp|hb
  · have u := (h.cold hp hf).zoom (box_out hp.1 hf.not_tiny m)
    have k : K.g.Dom (w * ocean.ρ x ^ (nTail-1)) w := by
      dominance only [hp.1.pos, hp.1.bd, nTail_gt]
    simpa using (u.mono k).add rb
  exact rb.congr target_flat (h.lower hb hf)

lemma joint (h : Stamp m M p0 w a b x) (hx : Wet x) (hf : Fresh x) :
    Joint a x :=
  (h.wheel_seen hx hf).joint

/-- Rebase preserves the slow part estimates at inflated plot cost.
Use movement zoom for the cold estimate: available thanks to freshness.
We also subtract the center; this will make the first plot derivatives
at center *unchanged* by rebasing. -/
lemma rebase (k : Fabric m γ s Q)
    (h : Stamp m M (pricePC γ (x 0)) w a b x) :
    Stamp m M (pricePC γ (x 0)) w (s.rebase a) (s.rebase b) x where
  regular z := ((h.regular z).sub (h.regular z).at_zero).zoom (k.flat_motion z.full)
  warm z := ((h.warm z).sub (h.warm z).at_zero).zoom (k.flat_motion z.1.full)
  cold hp hf := by
    have u := h.cold hp hf
    have t := (u.sub u.at_zero).zoom (k.box_motion hp.1 hf.not_tiny)
    refine Seen.sym t |>.congr ?_
    evt []
    exact Eventually.of_forall fun _ => sub_sub_sub_comm ..
  lower z hf := by
    have e : Like (fun _ => a 0) (fun _ => b 0) x := by
      evt [(h.lower z hf).slice] with e
      exact e.comp_tendsto continuousAt_snd
    exact ((h.lower z hf).sub e).pull (k.rig.move_aims x)

end Stamp

/-- Restore rebasing as pulling a difference through varying back chart. -/
lemma restore_rebase (s : ℋ Strokes) (f : ℋ Film) :
    Ev (restore (s.rebase f) = pull (f - fun _ => f 0) s.backP) := by
  evt [chart_right] with h
  funext q y
  simp [restore, Strokes.rebase, Strokes.move, pull, h y]

lemma Fabric.rebase_error (h : Fabric m γ s Q) (hx : Full x) {f : ℋ Film}
    (hf : K.g.Sym ⊤ (f 0) x (fun _ => wheelCost x) w) :
    Seen (bench γ x) (pull f s.backP - restore (s.rebase f)) w := by
  have t : Seen (bench γ x) (pull (fun _ => f 0) s.backP) w :=
    (Seen.of_slice hf).zoom (h.wider hx (fare_wheel x m))
  refine t.of_eq ?_
  evt [restore_rebase s f] with e
  rw [e]
  funext q y
  exact sub_sub_cancel ..

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
