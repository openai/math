module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CW.Patch.Statement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active
public import OAI.Analysis.AsymptoticField.Hyperfinite.Timeline
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Stitching motions

Common assembly lemma used twice (Kick minus and Patch upgrade for
Kick plus). See:

* `Mesh.exists_mesh`: uniform Col mesh on [0,1] of specified sharp step size.
* `Tape.stitch_active`, `Tape.stitch_stamp`, `stitch_lip`, `stitch_disc`:
  concatenate piece pulses to a global smooth pulse, with exact
  playback value, CJet and support, Lipschitz and Disc in piece pulses.
  No explicit margin needed: by Taylor rigidity, if a pulse is nonzero
  anywhere on a test disc, the center time is in the assigned piece's
  interior. Thus we paste preserving Disc, which (along with NI) gives
  full regularity.
* `Playback.post_eq`, `post_zero`, `post_one`, `post_ni`,
  `Playback.post_tracks`: from motion charts on pieces implementing
  an ideal velocity, build a *postmap*: a change of variables from ideal to
  actual trajectories with no error accumulation (because piece endpoints
  are realized exactly). Postmap preserves initial and final positions.
  Intermediate positions: explicit formula, postmap = piece chart composed
  with inverse short flow; spatial properties (not here) thus only from
  one piece at a time. For NI pasting we use a mesh row selector compatible
  with Col reps (`Timeline`) and agreement at seams. Trajectory
  correspondence only needs first-order time derivatives, which we
  paste at endpoints by one-sided arguments.

These lemmas kick in when no estimates on entire trajectories (or even
existence results) for the ideal velocity are available; we only need the
velocity to be tiny in piece coordinates.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open Flow Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

open Set Metric Function

namespace HarmonicTransfer.Asymptotic.CW.Patch

open scoped FastCol

variable [Scale]

/-- A hyperfinite mesh on [0,1] with constant step. -/
structure Mesh extends Timeline where
  start_eq : toTimeline.start = 0
  stop_eq : toTimeline.stop = 1
  d : 𝓡
  dur_eq (i : Hyper ℕ) (hi : i < toTimeline.n) : toTimeline.dur i = d

namespace Mesh

section

variable (g : Mesh)

/-- Change a velocity to piece units. -/
def piece (v : Tiny.Wind) (i : Hyper ℕ) : Tiny.Wind := fun u x =>
  g.d • v (g.stamp i u) x

/-- Place piece pulses on the timeline, scaling amplitude to compensate
for playback speed. -/
def stitch (c : Hyper ℕ → Pulse) : Pulse :=
  g.glue fun i t => g.d⁻¹ • c i (g.phase i t)

/-- Join motion charts of each piece, transforming from reference
trajectories along `v`. By exact realization at the end of each
piece, these local postmaps will simply agree with one another
(and with identity) at all seams. -/
def post (v : Tiny.Wind) (G : Hyper ℕ → Tiny.Wind) : Tiny.Wind :=
  g.glue fun i t => G i (g.phase i t) ∘ Tiny.step (g.piece v i) (g.phase i t) 0

/-- A pulse on each piece, of common rate, supported in interiors.
Used to assemble a single wave command without losing smoothness. -/
structure Tape (c : Hyper ℕ → Pulse) (N : ℝ) : Prop where
  one_le : 1 ≤ N
  active {i} (hi : i < g.n) : TwoRegionControl.Active 0 1 (c i) N
  ni : NearlyInternalOn (uncurry c) (Iio g.n ×ˢ univ)

/-- Playback of piece velocities. On ideal labels `x` in the piece,
the paths `G i t x` follow `w` (in piece units),
starting at x and ending at the same point as the short flow of `v`. -/
structure Playback (v w : Tiny.Wind) (U : Set AsymptoticVector3)
    (r A : ℝ) (G : Hyper ℕ → Tiny.Wind) : Prop where
  good {i} (hi : i < g.n) : Tiny.Good I U r A (g.piece v i)
  ni_v : NearlyInternalOn (uncurry v) (I ×ˢ U)
  ni_G : NearlyInternalOn (fun p => G p.1 p.2.1 p.2.2) (Iio g.n ×ˢ I ×ˢ U)
  start {i} (hi : i < g.n) : EqOn (G i 0) id U
  finish {i} (hi : i < g.n) : EqOn (G i 1) (Tiny.step (g.piece v i) 0 1) U
  traj {i} (hi : i < g.n) (x) (hx : x ∈ U) :
    CTraj (g.piece w i) (fun t => G i t x) I

end

/-! ## The mesh -/

lemma exists_mesh {r : ℝ} (hr : 0 < r) (hle : r ≤ 1) :
    ∃ g : Mesh, ‖g.d‖ = r := by
  obtain ⟨T, d, h0, h1, hd, he, _⟩ := Timeline.exists_uniform zero_lt_one hr (by simpa using hle)
  exact ⟨⟨T, h0, h1, d, hd⟩, he⟩

section

variable (g : Mesh) {i : Hyper ℕ}

lemma d_pos : 0 < g.d := (g.dur_pos g.pos).trans_eq (g.dur_eq _ g.pos)

lemma span_eq : g.span = I := by
  rw [Timeline.span, g.start_eq, g.stop_eq]

lemma stamp_mem_I (hi : i < g.n) {u} (hu : u ∈ I) : g.stamp i u ∈ I := by
  rw [← g.span_eq]; exact g.seg_subset hi (g.stamp_mem hi hu)

/-- For fixed-time properties of the postmap, test compositions on individual pieces. -/
lemma post_at {v} {G : Hyper ℕ → Tiny.Wind} {t} (ht : t ∈ I)
    {P : (AsymptoticVector3 → AsymptoticVector3) → Prop}
    (h : ∀ i, i < g.n → ∀ u ∈ I, P (G i u ∘ Tiny.step (g.piece v i) u 0)) :
    P (g.post v G t) := by
  rw [← g.span_eq] at ht
  exact h _ (g.idx_lt t) _ (g.phase_mem (g.idx_lt t) (g.seg_idx ht))

lemma lt_n_of_succ (hi : i + 1 < g.n) : i < g.n :=
  lt_trans (by transfer k; omega) hi

lemma piece_ni {v : Tiny.Wind} {U : Set AsymptoticVector3}
    (h : NearlyInternalOn (uncurry v) (I ×ˢ U)) :
    NearlyInternalOn (fun p => g.piece v p.1 p.2.1 p.2.2) (Iio g.n ×ˢ I ×ˢ U) := by
  refine (NearlyInternalOn.const g.d).smul ?_
  exact h.comp ((g.niOn_stamp NearlyInternalOn.id.fst NearlyInternalOn.id.snd.fst
    (fun _ h ↦ h.1)).prod NearlyInternalOn.id.snd.snd)
    (fun _ h ↦ ⟨g.stamp_mem_I h.1 h.2.1, h.2.2⟩)

end

/-! ## Stitching pulses -/

/-- The pulse of one row in grid coordinates. -/
def cell (g : Mesh) (c : Hyper ℕ → Pulse) (i : Hyper ℕ) (t : 𝓡) : Low :=
  g.d⁻¹ • c i (g.phase i t)

namespace Tape

variable {g : Mesh} {c : Hyper ℕ → Pulse} {N : ℝ}
  (h : g.Tape c N) {i : Hyper ℕ} {t : 𝓡}

include h

private lemma ni_cell :
    NearlyInternalOn (uncurry (g.cell c)) (Iio g.n ×ˢ univ) :=
  (NearlyInternalOn.const _).smul (h.ni.comp
    (NearlyInternalOn.id.fst.prod
      (g.niOn_phase NearlyInternalOn.id.fst NearlyInternalOn.id.snd fun _ hp => hp.1))
    (fun _ hp => ⟨hp.1, trivial⟩))

private lemma regular_cell (hi : i < g.n) : Regular (g.cell c i) := by
  have hp : Regular (g.phase i) := by
    unfold Timeline.phase
    simp only [div_eq_mul_inv]
    fun_prop
  unfold cell
  exact (RegularOn.const _).smul ((h.active hi).reg.after hp)

private lemma jet_cell (hi : i < g.n) (t) :
    JetBound (closedBall 0 (N / ‖g.d‖)⁻¹) (g.cell c i) t (N / ‖g.d‖) := by
  have e : N / ‖g.d‖ = ‖g.d⁻¹‖ * N := by rw [norm_inv, mul_comm, div_eq_mul_inv]
  refine (JetBound.smul (JetBound.const g.d⁻¹)
    (f := fun y => c i (g.phase i y)) (B := N) ?_).mono e.ge
  have eqn : g.phase i = fun t => -g.t i * g.d⁻¹ + g.d⁻¹ * t := by
    funext t
    rw [Timeline.phase, g.dur_eq _ hi, div_eq_mul_inv]; ring
  rw [eqn]
  refine JetBound.comp_affine_one _ _ ((h.active hi).jet _) ?_
  intro v hv
  rw [mem_closedBall_zero_iff, norm_mul, norm_inv]
  rw [mem_closedBall_zero_iff] at hv
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
  rw [inv_div, div_eq_mul_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr g.d_pos.ne')]

private lemma edge_cell (hi : i < g.n) (ht : g.cell c i t ≠ 0) :
    t ∈ Ioo (g.t i) (g.t (i + 1)) := by
  have hz : c i (g.phase i t) ≠ 0 := fun hz => ht (by rw [cell, hz, smul_zero])
  obtain ⟨h₀, h₁⟩ := (h.active hi).supp hz
  have a := g.stamp_strictMono hi h₀
  have b := g.stamp_strictMono hi h₁
  rw [g.stamp_phase hi] at a b
  simpa using And.intro a b

private lemma eq_cell (hi : i < g.n) (ht : t ∈ g.row i) :
    g.stitch c t = g.cell c i t := by
  refine g.idx_eq (fun j => g.cell c j t) (fun j hj ht => ?_) hi ht
  subst t
  refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
  · by_contra he
    exact (h.edge_cell (g.lt_n_of_succ hj) he).2.false
  · by_contra he
    exact (h.edge_cell hj he).1.false

/-- Restriction of the stitch to a piece agrees with its pulse (in phase units). -/
lemma stitch_stamp (hi : i < g.n) {u} (hu : u ∈ I) :
    g.stitch c (g.stamp i u) = g.d⁻¹ • c i u := by
  rw [h.eq_cell hi (g.seg_row (g.stamp_mem hi hu)), cell, g.phase_stamp hi]

private lemma cell_active (hi : i < g.n) :
    TwoRegionControl.Active (g.t i) (g.t (i+1)) (g.cell c i) (N / ‖g.d‖) :=
  ⟨h.regular_cell hi, h.jet_cell hi, h.edge_cell hi⟩

private lemma pos : 0 < (N / ‖g.d‖)⁻¹ :=
  inv_pos.mpr (div_pos (zero_lt_one.trans_le h.one_le) (norm_pos_iff.mpr g.d_pos.ne'))

/-- A jet-test disc sees only one row. -/
private lemma on_disc (hi : i < g.n) (ht : t ∈ g.row i) {v z : 𝓡}
    (hv : v ∈ closedBall 0 (N / ‖g.d‖)⁻¹) (hz : ‖z‖ < 1) :
    g.stitch c (t + z • v) = g.cell c i (t + z • v) := by
  let s := t + z • v
  change g.stitch c s = g.cell c i s
  by_cases hx : g.cell c i s ≠ 0
  · exact h.eq_cell hi (g.seg_row (Ioo_subset_Icc_self (h.edge_cell hi hx)))
  rw [not_ne_iff.mp hx]
  by_contra hx'
  rw [h.eq_cell (g.idx_lt s) (g.row_idx s)] at hx'
  have ht' : t ∈ ball s (N / ‖g.d‖)⁻¹ := by
    rw [mem_ball, dist_comm, dist_eq_norm, show s = t +
      z • v from rfl, add_sub_cancel_left, norm_smul]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hv) (norm_nonneg z)).trans_lt
      (mul_lt_of_lt_one_left h.pos hz)
  have hy := (h.cell_active (g.idx_lt s)).supp_ball hx' ht'
  have hz := g.seg_row (Ioo_subset_Icc_self hy)
  rcases lt_trichotomy i (g.idx s) with e | e | e
  · exact hy.1.ne (g.seam e (g.idx_lt s) ht hz).2.symm
  · exact hx (e.symm ▸ hx')
  · obtain ⟨rfl, h⟩ := g.seam e hi hz ht
    exact hy.2.ne h

lemma stitch_active : TwoRegionControl.Active 0 1 (g.stitch c) (N / ‖g.d‖) := by
  have ni : NearlyInternal (g.stitch c) :=
    g.niOn_idx_row (f := g.cell c) NearlyInternalOn.id (h.ni_cell.mono fun _ hp => ⟨hp.1, trivial⟩)
      (fun i hi t _ e => by
        subst t
        have hi' := g.lt_n_of_succ hi
        exact (h.eq_cell hi' (g.seg_row (g.right_mem hi'))).symm.trans
          (h.eq_cell hi (g.seg_row (g.left_mem hi))))
  have reg : DiscRegion 𝓡 univ (closedBall (0 : 𝓡) (N / ‖g.d‖)⁻¹) :=
    ⟨closedBall_mem_nhds (0 : 𝓡) h.pos, by intros; trivial⟩
  have jets : DiscMap 𝓡 univ (closedBall 0 (N / ‖g.d‖)⁻¹) (g.stitch c) (N / ‖g.d‖) :=
    fun t _ v hv =>
      (DiscMap.of_cjet reg (h.regular_cell (g.idx_lt t)) (fun s _ => h.jet_cell (g.idx_lt t) s)
        (mem_univ t) hv).congr (fun _ hz => (h.on_disc (g.idx_lt t) (g.row_idx t) hv hz).symm)
  refine ⟨jets.regOn reg ni, fun _ => jets.cjet reg ni trivial, ?_⟩
  intro t ht
  have hi := g.idx_lt t
  obtain ⟨a,b⟩ := h.edge_cell hi ht
  have hm := g.seg_subset hi
  rw [g.span_eq] at hm
  exact ⟨(hm (g.left_mem hi)).1.trans_lt a, b.trans_le (hm (g.right_mem hi)).2⟩

end Tape

lemma stitch_lip (g : Mesh) {c c' : Hyper ℕ → Pulse} {D}
    (h : ∀ i, i < g.n → ∀ u, ‖c i u - c' i u‖ ≤ D) (t) :
    ‖g.stitch c t - g.stitch c' t‖ ≤ D / ‖g.d‖ := by
  rw [stitch, stitch, Timeline.glue, Timeline.glue, ← smul_sub, norm_smul, norm_inv,
    div_eq_mul_inv, mul_comm D]
  exact mul_le_mul_of_nonneg_left (h _ (g.idx_lt _) _) (by positivity)

lemma stitch_disc (g : Mesh) {c : 𝓡 → Hyper ℕ → Pulse}
    (h : ∀ i, i < g.n → ∀ u, Disc (fun z => c z i u)) (t) :
    Disc (fun z => g.stitch (c z) t) :=
  (Disc.const g.d⁻¹).smul (h _ (g.idx_lt _) _)

/-! ## Playback postmap -/

namespace Playback

variable {g : Mesh} {v w : Tiny.Wind} {U : Set AsymptoticVector3} {r A : ℝ} {G : Hyper ℕ → Tiny.Wind}
  (h : g.Playback v w U r A G) {i : Hyper ℕ} {x : AsymptoticVector3} {u t : 𝓡}

include h

private lemma first (hi : i < g.n) (hx : x ∈ U) :
    G i 0 (Tiny.step (g.piece v i) 0 0 x) = x := by
  rw [(h.good hi).start (left_mem_Icc.mpr zero_le_one) hx]
  exact h.start hi hx

private lemma last (hi : i < g.n) (hx : x ∈ U) :
    G i 1 (Tiny.step (g.piece v i) 1 0 x) = x := by
  have hg := (h.good hi)
  have h0 : 0 ∈ I := left_mem_Icc.mpr zero_le_one
  have h1 : 1 ∈ I := right_mem_Icc.mpr zero_le_one
  exact (h.finish hi (hg.step_mapsTo h1 h0 hx)).trans (hg.back h1 h0 hx)

private lemma seam (hi : i + 1 < g.n) (hx : x ∈ U) (ht : t = g.t (i + 1)) :
    G i (g.phase i t) (Tiny.step (g.piece v i) (g.phase i t) 0 x) =
      G (i + 1) (g.phase (i + 1) t) (Tiny.step (g.piece v (i + 1)) (g.phase (i + 1) t) 0 x) := by
  rw [ht, g.phase_right (g.lt_n_of_succ hi), g.phase_left, h.first hi hx,
    h.last (g.lt_n_of_succ hi) hx]

lemma post_eq (hi : i < g.n) (ht : t ∈ g.seg i) (hx : x ∈ U) :
    g.post v G t x = G i (g.phase i t) (Tiny.step (g.piece v i) (g.phase i t) 0 x) :=
  g.idx_eq (fun i => G i (g.phase i t) (Tiny.step (g.piece v i) (g.phase i t) 0 x))
    (fun _ hj => h.seam hj hx) hi (g.seg_row ht)

lemma post_zero : EqOn (g.post v G 0) id U := by
  rw [← g.start_eq]
  intro x hx
  rw [Timeline.start, h.post_eq g.pos (g.left_mem g.pos) hx, g.phase_left]
  exact h.first g.pos hx

lemma post_one : EqOn (g.post v G 1) id U := by
  rw [← g.stop_eq, Timeline.stop, ← g.last_add]
  intro x hx
  rw [h.post_eq g.last_lt (g.right_mem g.last_lt) hx, g.phase_right g.last_lt]
  exact h.last g.last_lt hx

lemma post_ni : NearlyInternalOn (uncurry (g.post v G)) (I ×ˢ U) := by
  refine g.niOn_idx (s := Prod.fst)
    (f := fun i p => G i (g.phase i p.1) (Tiny.step (g.piece v i) (g.phase i p.1) 0 p.2))
    NearlyInternalOn.id.fst (by rw [g.span_eq]; exact fun _ hp => hp.1) ?_
    (fun i hi p hp => h.seam hi hp.2)
  let S : Set (Hyper ℕ × 𝓡 × AsymptoticVector3) :=
    {p | p.1 < g.n ∧ p.2 ∈ I ×ˢ U ∧ p.2.1 ∈ g.seg p.1}
  have ht : NearlyInternalOn (fun p => g.phase p.1 p.2.1) S :=
    g.niOn_phase NearlyInternalOn.id.fst NearlyInternalOn.id.snd.fst (fun _ hp => hp.1)
  have h0 : 0 ∈ I := left_mem_Icc.mpr zero_le_one
  have hs : NearlyInternalOn (fun p => Tiny.step (g.piece v p.1) (g.phase p.1 p.2.1) 0 p.2.2) S :=
    (Tiny.Good.step_ni_param (fun _ hi => h.good hi) (g.piece_ni h.ni_v)).comp
      (NearlyInternalOn.id.fst.prod
        (ht.prod ((NearlyInternalOn.const 0).prod NearlyInternalOn.id.snd.snd)))
      (fun _ hp => ⟨hp.1, g.phase_mem hp.1 hp.2.2, h0, hp.2.1.2⟩)
  exact h.ni_G.comp (NearlyInternalOn.id.fst.prod (ht.prod hs)) (fun _ hp =>
    ⟨hp.1, g.phase_mem hp.1 hp.2.2, (h.good hp.1).step_mapsTo (g.phase_mem hp.1 hp.2.2) h0 hp.2.1.2⟩)

variable {y : 𝓡 → AsymptoticVector3} {J : Set 𝓡}

/-- On a piece, pull a trajectory for v back to a constant label. -/
private lemma label (hi : i < g.n) (ho : J.OrdConnected)
    (hm : MapsTo y J U) (hy : CTraj v y J)
    (ht : t ∈ J ∩ g.seg i) :
    ∃ x ∈ U, ∀ s ∈ J ∩ g.seg i, Tiny.step (g.piece v i) (g.phase i s) 0 (y s) = x := by
  let J' := I ∩ (g.stamp i ⁻¹' J)
  have ho' : J'.OrdConnected := by
    refine ordConnected_Icc.inter ⟨fun _ hx _ hy _ hz => ho.out hx hy ?_⟩
    exact ⟨(g.stamp_strictMono hi).monotone hz.1, (g.stamp_strictMono hi).monotone hz.2⟩
  let f := y ∘ g.stamp i
  have hm' : MapsTo f J' U := fun _ hu => hm hu.2
  have hpath : CTraj (g.piece v i) f J' := by
    refine ⟨hy.ni.comp (g.niOn_stamp (NearlyInternalOn.const i) NearlyInternalOn.id (fun _ _ => hi))
      (fun _ hu => hu.2),
      fun u hu => ?_⟩
    have hd : HasDerivAt (g.stamp i) g.d u := by
      rw [← g.dur_eq i hi]
      simpa only [mul_one] using!
        (((hasDerivAt_id' u).const_mul (g.dur i)).const_add (g.t i))
    exact (hy.deriv _ hu.2).scomp _ hd.hasDerivWithinAt (fun _ hu => hu.2)
  have hp : MapsTo (g.phase i) (J ∩ g.seg i) J' := by
    intro s hs
    exact ⟨g.phase_mem hi hs.2, by rw [mem_preimage, g.stamp_phase hi]; exact hs.1⟩
  let z := fun u => Tiny.step (g.piece v i) (g.phase i t) u (f (g.phase i t))
  have hg := (h.good hi)
  have hmz : MapsTo z I U := fun _ hu => hg.step_mapsTo (hp ht).1 hu (hm' (hp ht))
  have hz : CTraj (g.piece v i) z I := hg.traj (hp ht).1 (hm' (hp ht))
  have h0 : 0 ∈ I := left_mem_Icc.mpr zero_le_one
  refine ⟨z 0, hmz h0, fun s hs => ?_⟩
  have e : y s = z (g.phase i s) := by
    calc
      y s = f (g.phase i s) := by simp only [f, comp_apply, g.stamp_phase hi]
      _ = _ := hg.unique ho' inter_subset_left _ hm' hpath (hp ht) (hp hs)
  rw [e]
  exact (hg.unique ordConnected_Icc subset_rfl _ hmz hz (hp hs).1 h0).symm

lemma post_deriv (hi : i < g.n) (ho : J.OrdConnected)
    (hm : MapsTo y J U) (hy : CTraj v y J) (ht : t ∈ J ∩ g.seg i) :
    HasDerivWithinAt (fun s => g.post v G s (y s)) (w t (g.post v G t (y t))) (J ∩ g.seg i) t := by
  obtain ⟨x, hx, hlabel⟩ := h.label hi ho hm hy ht
  have he (s) (hs : s ∈ J ∩ g.seg i) :
      g.post v G s (y s) = G i (g.phase i s) x := by
    rw [h.post_eq hi hs.2 (hm hs.1), hlabel s hs]
  rw [he t ht]
  have hd : HasDerivWithinAt (g.phase i) g.d⁻¹ (J ∩ g.seg i) t := by
    apply HasDerivAt.hasDerivWithinAt
    rw [← g.dur_eq i hi, ← one_div]
    exact ((hasDerivAt_id' t).sub_const (g.t i)).div_const _
  have hchain := ((h.traj hi x hx).deriv _ (g.phase_mem hi ht.2)).scomp t hd
    (fun _ hs => g.phase_mem hi hs.2)
  rw [piece, g.stamp_phase hi, inv_smul_smul₀ g.d_pos.ne'] at hchain
  exact hchain.congr he (he t ht)

/-- Transform any trajectory with the stipulated reference velocity into
one with the implemented velocity. -/
lemma post_tracks
    (hJ : J ⊆ I) (ho : J.OrdConnected)
    (y : 𝓡 → AsymptoticVector3) (hm : MapsTo y J U) (hy : CTraj v y J) :
    CTraj w (fun t => g.post v G t (y t)) J where
  ni := h.post_ni.comp (NearlyInternalOn.id.prod hy.ni) (fun _ ht => ⟨hJ ht, hm ht⟩)
  deriv _ ht := g.hasDerivWithinAt (by rwa [g.span_eq]) ht
    (fun _ hi ht' => h.post_deriv hi ho hm hy ⟨ht, ht'⟩)

end Playback
end Mesh
end HarmonicTransfer.Asymptotic.CW.Patch

end

end

end OAI.MathematicalPhysics.NavierStokes
