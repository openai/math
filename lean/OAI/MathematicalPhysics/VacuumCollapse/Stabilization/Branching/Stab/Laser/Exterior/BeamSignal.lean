module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.BeamLight
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.BeamListen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayTailAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.AudioRide
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Beam decoding: reading phase and amplitude

See Hl, [V] K. We verify the decoding contract for the fast
fields stored in `FlashRaw` (see `Beam.Film`, `Beam.API`). First we
obtain ordinary estimates from the screen (e.g., `Flood.spark_pair`).
Then, working in comoving coordinates, we prepare for the gain
in the eikonal and linear equation terms (`Comet`).

* Desired estimates in the comoving frame; reduction to
  stationarity criteria `Cue`, `Chord` and LC-field criterion `Fair`.
* `Remote`: choose the cabin (comoving coordinates covering the
  fundamental ray and its echo). The label map is stationary in
  time up to a decaying error.
* `Remote.cue`, `Remote.chord`: reading fields as a superposition
  of a leading term (in given ray label) and a remainder.
  Stationarity by the slot evolution and the criterion on the
  label map.

We have yet to check actual field regularity, the LC-field
criterion and coordinate transfer. See `Beam.Comet`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Board
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open scoped Topology Real ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

set_option genInjectivity false
set_option genSizeOf false
attribute [local irreducible] AllJetAt

/-!
## Sparks

Check the elementary decoding bounds (as opposed to the linear
equation gain). We can read all regularity in *aligned* coordinates.
-/

section

variable {θ : Turf} {B : Board θ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {U : Set X} {pin silent : Bool} {z : Hy ℂ}

lemma Allowed.twist_ne (h : B.Allowed pin z) : Ev (z ≠ 0) :=
  h.lower.mono fun l => norm_pos_iff.mp ((Real.exp_pos _).trans_le l)

/-- Geometry and sizes for basic decoding estimates. -/
structure Flood (B : Board θ) (j : Beam) : Prop extends B.Globe where
  wears : Wears B.fleet j
  per : BeamPer j B.P

omit [FiniteDimensional ℝ X] in
lemma Medium.drop_le [Cusp.Engine] {l : Hy (X → Lilt θ)} (h : B.Medium U l)
    {p : Hy X} (hp : Ev (p ∈ U)) : B.baseDrop ≤ B.tag.r.m := by
  have b : Cusp.Bright θ B.tag.r :=
    ev_const.mp ((hp.and h.ready.well).mono fun ⟨hp, w⟩ => (w _ hp).bright)
  have n := (abs_lt.mp b.near).1
  unfold Turf.Splan at n
  have k := B.drop_large h.ready.valid
  unfold baseDrop at *
  unfold Frame.Rates.m Frame.Rates.mean
  linarith [b.valid.α_small 0, b.valid.α_small 1]

/-! ### Smoothness from low tests -/

/-- The three smoothness requirements on individual phase/amplitude
fields, here checked via the low family bounds. -/
structure Clear (B : Board θ) (f : FlashRaw B.count) : Prop where
  phase (x) : x ∈ B.E → ContDiffAt ℝ ∞ f.1.1 x
  amp (x) : x ∈ B.E → ∀ t, ContDiffAt ℝ ∞ f.2.1 (x, t)
  chime (x) : x ∈ B.E → ∀ t, ContDiffAt ℝ ∞ (B.chimeIn f.2.2) (x, t)

lemma Globe.clear (G : B.Globe) (ho : IsOpen U) (hz : Ev (z ≠ 0))
    {f : Hy (X → Duo (FlashRaw B.count))}
    (h : (B.weakFlash pin silent z).FamilyOk .base 1 U f) :
    Ev (∀ p ∈ U, ∀ i, B.Clear (f p i)) := by
  filter_upwards [weak_flash_std h, hz] with _ h hz
  obtain ⟨a, b⟩ := flash_bounds h.hi
  intro p hp i
  constructor
  · intro x hx
    exact (G.sound_cd (a.sound G ho (.of_forall hz) i) hp hx).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  · intro x hx t
    exact (G.soundA_cd (b.sound G ho (.of_forall hz) i) hp hx t).comp (x, t)
      (contDiffAt_const.prodMk contDiffAt_id)
  · intro x hx t
    exact (G.soundA_cd (G.chime_sound ho b i) hp hx t).comp (x, t)
      (contDiffAt_const.prodMk contDiffAt_id)

section

variable {f : FlashRaw B.count} {J : ℝ → Mat 10 2} {l : Lilt θ}

lemma Clear.leading_cd (h : B.Clear f) (hJ : ContDiff ℝ ∞ J)
    {x} (hx : x ∈ B.E) (t) : ContDiffAt ℝ ∞ (B.leading J f.2.2) (x, t) :=
  ((clmBil (Matrix.mulVecBilin (m := Fin 10) (n := Fin 2) (A := ℝ) ℝ ℝ)).contDiff.comp (hJ.comp
    ((contDiff_apply ℝ ℝ 0).comp contDiff_fst))).contDiffAt.clm_apply (h.chime x hx t)

lemma Clear.carrier_cd (h : B.Clear f) (hJ : ContDiff ℝ ∞ (B.stem l).J)
    (x) (hx : x ∈ B.E) (t) :
    ContDiffAt ℝ ∞ (B.carrierFilm l f.2) (x, t) :=
  (h.amp x hx t).add (h.leading_cd hJ hx t)
end

/-! ### Aligned estimates -/

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
private lemma parcel (ho : IsOpen U) {p : Hy X} (hp : Ev (p ∈ U))
    {Y : Type} [TopologicalSpace Y] (y : Hy Y) {P : Hy (X → Prop)}
    (e : Ev (∀ p ∈ U, P p)) :
    Ev (∀ᶠ q : X × Y in 𝓝 (p, y), P q.1) :=
  (hp.and e).mono fun ⟨hp, e⟩ =>
    ((continuous_fst.tendsto (p, y)).eventually (ho.eventually_mem hp)).mono fun _ h => e _ h

variable {j : Beam} {f : Hy (X → FlashRaw B.count)} {df : Hy (X → Duo (FlashRaw B.count))}
variable [Cusp.Engine] [Cusp.TransportAPI]
variable {l : Hy (X → Lilt θ)} {dl : Hy (X → Duo (Lilt θ))}

namespace Flood

lemma spark (F : B.Flood j) (ho : IsOpen U) (h : B.Medium U l)
    (a : (B.weakFlash false false 1).FamilyOk .base 1 U (fun p _ => f p)) :
    B.Spark U l (fun p => B.reveal j.φ (l p) (f p)) := by
  obtain ⟨P, A⟩ := flash_bounds a.hi
  have hz : Ev ((1:ℂ) ≠ 0) := .of_forall one_ne_zero
  constructor
  · filter_upwards [h.proper, h.ready.well, F.clear ho hz a, A.rule false] with _ m w c b
    intro p hp
    have hj := (m p hp).J_cd h.ready.valid (w p hp).toFine
    exact (m p hp).fit.flash (b p hp)
      (fun x hx => (F.phase_cd F.wears hx).add ((c p hp false).phase x hx))
      ((c p hp false).carrier_cd hj)
  · filter_upwards [h.proper, P.echo, A.echo, A.rule false] with _ m ep ea b
    exact fun p hp => F.revealEcho (m p hp) (m p hp).J_periodic (fun x _ => F.per.per_φ x)
      (ep p hp) (b p hp) (ea p hp)
  · filter_upwards [h.proper, A.rule false] with _ m b
    exact fun p hp => F.shine (m p hp).fit (by norm_num) (b p hp).duty
  · apply sound_of_uses
    intro p hp ℓ hl
    have t := (P.sound F.toGlobe ho hz false).uses hp hl
    simp only [fee, fare_one, Real.rpow_zero, one_mul] at t ⊢
    refine ((JetRoute.snd.pull (F.jacket_jet F.wears hl).2).add t).congr ?_
    exact (parcel ho hp _ h.proper).mono fun n =>
      n.mono fun _ m => congrFun (m.fit.reveal_phase _ _) _
  · apply soundA_of_uses
    intro p hp ℓ hl t
    refine ((F.soften (F.carrier_sound ho hz A h.J_jet false) (h.drop_le hp)).uses hp hl t).congr ?_
    exact (parcel ho hp _ h.proper).mono fun n =>
      n.mono fun _ m => congrFun (m.fit.reveal_amp _ _) _

lemma spark_pair (F : B.Flood j) (ho : IsOpen U) (hz : Ev (z ≠ 0))
    (h : B.Medium U l) (hd : B.MediumPair z U l dl)
    (a : (B.weakFlash false false 1).FamilyOk .base 1 U (fun p _ => f p))
    (b : (B.weakFlash pin silent z).FamilyOk .base 1 U df) :
    B.SparkPair z U l dl (fun p => B.reveal j.φ (l p) (f p))
      (fun p i => B.dReveal j.φ (l p) (dl p i) (f p) (df p i)) := by
  obtain ⟨-, A⟩ := flash_bounds a.hi
  obtain ⟨P, D⟩ := flash_bounds b.hi
  have s := F.spark ho h a
  have all := eventually_all.mpr D.rule
  constructor
  · filter_upwards [s.flash, h.proper, hd.proper, h.ready.well, F.clear ho (.of_forall one_ne_zero) a,
      F.clear ho hz b, A.rule false, all] with _ s m d w c e a b
    intro p hp i
    have hj := (m p hp).J_cd h.ready.valid (w p hp).toFine
    have dj := (d p hp).dJ_cd (m p hp) h.ready.valid (w p hp).toFine i
    exact F.dFlash (m p hp).fit ((d p hp).fit i) (s p hp) (a p hp) (b i p hp)
      (e p hp i).phase (fun x hx t =>
        ((e p hp i).carrier_cd hj x hx t).add ((c p hp false).leading_cd dj hx t))
  · filter_upwards [s.echo, h.proper, hd.proper, P.echo, D.echo, all] with _ s m d ep ea b
    exact fun p hp => F.dRevealEcho (m p hp) (d p hp) (m p hp).J_periodic
      ((d p hp).dJ_repeats (m p hp)) (s p hp) (ep p hp) (fun i => b i p hp) (ea p hp)
  · filter_upwards [h.proper, A.rule false, all] with _ m a b
    exact fun p hp i => F.dShine (m p hp).fit (by norm_num) (by norm_num)
      (a p hp).duty (b i p hp).duty
  · intro i
    apply sound_of_uses
    intro p hp ℓ hl
    refine ((P.sound F.toGlobe ho hz i).uses hp hl).congr ?_
    exact (parcel ho hp _ h.proper).mono fun n =>
      n.mono fun _ m => congrFun (m.fit.dReveal_phase _ _ _ _) _
  · intro i
    have t := F.dCarrier_sound ho hz D A h.J_jet (hd.dJ_jet h i) i
    apply soundA_of_uses
    intro p hp ℓ hl u
    refine ((F.soften t (h.drop_le hp)).uses hp hl u).congr ?_
    exact (parcel ho hp _ h.proper).mono fun n =>
      n.mono fun _ m => congrFun (m.fit.dReveal_amp _ _ _ _) _

lemma flashes (F : B.Flood j) (ho : IsOpen U) (h : B.Medium U l)
    (a : (B.weakFlash false false 1).FamilyOk .base 1 U (fun p _ => f p)) :
    B.Flashes j.φ U l f where
  spark := F.spark ho h a
  hears {p} hp := by
    obtain ⟨P, A⟩ := weakFlash_stamp a hp false
    have m := (hp.and h.proper).mono (q := B.Fitted (l p))
      (fun ⟨hp, m⟩ => (m p hp).fit)
    refine F.listens F.wears P A (m.mono fun m => m.reveal_phase ..)
      (m.mono fun m => m.reveal_amp ..) ?_
    filter_upwards [hp, m, (F.spark ho h a).flash] with _ hp m s
    rintro ⟨x, t⟩ hx
    apply ContDiffAt.differentiableAt _ (show ∞ ≠ 0 by simp)
    exact ((s p hp).amp _ (m.Y_mem_now.mpr hx) t).comp (f := (l p).YA) (x, t)
      (((F.Y_cd m).comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  shine s hs a := by
    filter_upwards [h.proper, flash_thin a.hi hs false] with _ m a
    exact fun p hp => F.shine (m p hp).fit le_rfl (a p hp)

lemma pair (F : B.Flood j) (ho : IsOpen U) (hz : B.Allowed pin z)
    (h : B.Medium U l) (hd : B.MediumPair z U l dl)
    (a : (B.weakFlash false false 1).FamilyOk .base 1 U (fun p _ => f p))
    (b : (B.weakFlash pin silent z).FamilyOk .base 1 U df)
    (comet : ∀ i, B.Comet z U
      (fun p => ⟨l p, B.reveal j.φ (l p) (f p)⟩)
      (fun p => ⟨dl p i, B.dReveal j.φ (l p) (dl p i) (f p) (df p i)⟩)) :
    B.FlashPair U pin silent z l dl f df
      (fun p => B.reveal j.φ (l p) (f p))
      (fun p i => B.dReveal j.φ (l p) (dl p i) (f p) (df p i)) where
  spark := F.spark_pair ho hz.twist_ne h hd a b
  comet := comet
  frequency := frequency_of_bounds b .rfl
  pinned := by rintro rfl; exact pinned_of_bounds b
  hears {p} hp hs i := by
    subst silent
    obtain ⟨P, A⟩ := weakFlash_stamp b hp i
    exact F.listens_pair P A ((hp.and h.proper).mono fun ⟨hp, m⟩ => (m p hp).fit.dReveal_phase ..)
      ((hp.and h.proper).mono fun ⟨hp, m⟩ => (m p hp).fit.dReveal_amp ..)
  shine s hs a b := by
    obtain ⟨v, hv, w⟩ := exists_between (lt_min hs (by norm_num : (0:ℝ) < 16))
    filter_upwards [h.proper, flash_thin a.hi hv false,
      eventually_all.mpr (flash_thin b.hi hv)] with _ m a b
    exact fun p hp i => F.dShine (m p hp).fit (lt_min_iff.mp w).1 (lt_min_iff.mp w).2
      (a p hp) (b i p hp)

end Flood
end

/-!
## Indicial gain: the algebra

At a zoomed point in comoving coordinates. Extend the tail
algebra's first-order variations to handle auxiliary parameters
(in addition to the variation parameter and the angle). Given
gains for distinguished time derivatives of phase and amplitude,
obtain gains for both leading LC terms and the eikonal.
-/

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {w a η : Hy ℝ} {p : Hy P}

section

variable {X Y E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : Hy X} {y : Hy Y}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.JetRoute.t_pull {f : Hy (X → Y)} {g : Hy (ℝ → Y → E)}
    (r : JetRoute f x y) (h : TJetAt .base w a g y) :
    TJetAt .base w a (fun s v => g s (f v)) x :=
  let e := r.val.mono Eq.symm
  (h.congr_point e).comp_centered (.stationary (r.target e).jet)

/-- Tangent jet bound with parameters. -/
abbrev Reel (w a : Hy ℝ) (f : Hy (ℝ → P → X → E)) (p : Hy P) (x : Hy X) :=
  TJetAt .base w a (fun s q => f s q.1 q.2) (p, x)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.JetRoute.roll {f : Hy (X → Y)} {g : Hy (ℝ → P → Y → E)}
    (r : JetRoute f x y) (h : Reel w a g p y) :
    Reel w a (fun s u v => g s u (f v)) p x :=
  (r.withLeft p).t_pull h

def trackD (v : X) (f : X → E) (x : X) :=
  fderiv ℝ f x v

lemma trackD_has {f : X → E} {x} (hf : DifferentiableAt ℝ f x) (v : X) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (trackD v f x) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq _ (hasDerivAt_linearize ..) (by simp)

namespace Reel

variable {f g : Hy (ℝ → P → X → E)}

lemma track (h : Reel w a f p x) (v : X) :
    Reel w a (fun s u => trackD v (f s u)) p x := by
  refine (h.fderiv.map (.apply ℝ E (0, v))).congr ?_
  filter_upwards [h.ediff_right] with _ h
  filter_upwards [h] with ⟨s, u, y⟩ hd
  have e := hd.hasFDerivAt.comp (f := fun y => (u, y)) y
    ((hasFDerivAt_const u y).prodMk (hasFDerivAt_id y))
  exact DFunLike.congr_fun e.fderiv v

lemma slice (h : Reel w a f p x) (n : ℕ) :
    Ev (∀ᶠ q : ℝ × P × X in 𝓝 (0, p, x),
      ContDiffAt ℝ n (f q.1 q.2.1) q.2.2) := by
  filter_upwards [h.cd n] with _ h
  filter_upwards [h.eventually (by simp)] with q h
  exact h.comp (f := fun y => (q.1, q.2.1, y)) _ (by fun_prop)

lemma see (h : Reel w a f p x) :
    Ev (∀ᶠ q : ℝ × P × X in 𝓝 (0, p, x),
      DifferentiableAt ℝ (f q.1 q.2.1) q.2.2) :=
  (h.slice 1).mono fun h => h.mono fun _ h => h.differentiableAt (by decide)

private lemma commute {f : X → E} {x} (h : ContDiffAt ℝ 2 f x) (v u : X) :
    trackD v (trackD u f) x = trackD u (trackD v f) x := by
  have d := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)).hasFDerivAt
  unfold trackD
  rw [show fderiv ℝ (fun y => fderiv ℝ f y u) x = _ from
    ((ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp x d).fderiv,
    show fderiv ℝ (fun y => fderiv ℝ f y v) x = _ from
    ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp x d).fderiv]
  exact (h.isSymmSndFDerivAt (by simp)).eq v u

lemma swap (h : Reel w a f p x) (v u : X) :
    Ev (∀ᶠ q : ℝ × P × X in 𝓝 (0, p, x),
      trackD v (trackD u (f q.1 q.2.1)) q.2.2 = trackD u (trackD v (f q.1 q.2.1)) q.2.2) :=
  (h.slice 2).mono fun h => h.mono fun _ h => commute h _ _

end Reel

end

/-! ### Hypotheses

Phase with gain on the time derivative; amplitude with gain
on the displaced time derivative; LC model and error.
-/

open Branching.EAlg SmoothBranching.EAlg

structure Cue (w η : Hy ℝ) (φ : Hy (ℝ → P → Scalar)) (p : Hy P) (x : Hy Sp) : Prop where
  cost : Reel w 1 φ p x
  time : Reel w η (fun s q => pd 0 (φ s q)) p x

structure Chord (w η a : Hy ℝ) (R : Hy (ℝ → P → ℝ → Mat 10 10))
    (f : Hy (ℝ → P → Carrier)) (p : Hy P) (x : Hy Sp) (t : Hy ℝ) : Prop where
  cost : Reel w a f p (x, t)
  time : Reel w (η*a)
    (fun s q y => dSpace 0 (f s q) y - R s q (y.1 0) *ᵥ f s q y) p (x, t)

abbrev Fair (w η : Hy ℝ) (l : Hy (ℝ → P → Sp → LC SymIx ℝ))
    (R : Hy (ℝ → P → ℝ → Mat 10 10)) (p : Hy P) (x : Hy Sp) :=
  Nice .base w η (fun s q => l s q.1 q.2) (fun s q => R s q.1 (q.2 0)) (p, x)

variable {φ : Hy (ℝ → P → Scalar)} {R : Hy (ℝ → P → ℝ → Mat 10 10)}
variable {l : Hy (ℝ → P → Sp → LC SymIx ℝ)} {f : Hy (ℝ → P → Carrier)}
variable {x : Hy Sp} {t : Hy ℝ}

lemma Reel.pdAt (h : Reel w a φ p x) (i) :
    Reel w a (fun s q => pd i (φ s q)) p x := h.track (Pi.single i 1)

lemma Cue.timid (h : Cue w η φ p x) :
    Timid .base w η (fun s q => jCov (φ s q.1) q.2) (p, x) where
  cost := .prodMk (.pi h.cost.pdAt)
    (.pi fun i => .pi fun j => (h.cost.pdAt j).pdAt i)
  time := h.time
  cross {i j} e := by
    rcases show i = 0 ∨ j = 0 by tauto with rfl|rfl
    · exact (h.time.pdAt j).congr (h.cost.swap ..)
    · exact h.time.pdAt i

private lemma Cue.timidA (h : Cue w η φ p x) (t : Hy ℝ) :
    Timid .base w η (fun s q => jCov (φ s q.1) q.2.1) (p, x, t) where
  cost := (JetRoute.fst.withLeft p).t_pull h.timid.cost
  time := (JetRoute.fst.withLeft p).t_pull h.timid.time
  cross e := (JetRoute.fst.withLeft p).t_pull (h.timid.cross e)

def pane (i : Fin 4) : Pad := (Pi.single i 1, 0)

lemma Reel.space {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (ℝ → P → Pad → E)} (h : Reel w a f p (x, t)) (i) :
    Reel w a (fun s q => dSpace i (f s q)) p (x, t) := h.track (pane i)

lemma Reel.fast (h : Reel w a f p (x, t)) :
    Reel w a (fun s q => jFast (f s q)) p (x, t) :=
  let j := h.track (0, 1)
  .prodMk (.prodMk (.prodMk h (.pi h.space)) (.pi fun i => .pi fun j => (h.space j).space i))
    (.prodMk (.prodMk j (.pi j.space)) (j.track (0, 1)))

namespace Chord

private lemma law_rate {f g : Carrier} {R : ℝ → Mat 10 10} {z}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hd : DifferentiableAt ℝ (fun y => g y - R (y.1 0) *ᵥ f y) z)
    {v : Pad} (hv : v.1 0 = 0) :
    trackD v g z - R (z.1 0) *ᵥ trackD v f z =
      trackD v (fun y => g y - R (y.1 0) *ᵥ f y) z := by
  refine ((trackD_has hd v).unique ?_).symm
  simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, hv, smul_zero, add_zero]
  exact (trackD_has hg v).sub ((Matrix.mulVecLin (R (z.1 0))).toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt _ (trackD_has hf v))

variable (h : Chord w η a R f p x t)
include h

lemma mixed {v : Pad} (hv : v.1 0 = 0) :
    Reel w (η*a) (fun s q y =>
      trackD v (dSpace 0 (f s q)) y - R s q (y.1 0) *ᵥ trackD v (f s q) y) p (x, t) := by
  refine (h.time.track v).congr ?_
  filter_upwards [h.cost.see, (h.cost.space 0).see, h.time.see] with _ a b c
  filter_upwards [a, b, c] with _ a b c
  exact law_rate a b c hv

lemma mixed' {v : Pad} (hv : v.1 0 = 0) :
    Reel w (η*a) (fun s q y =>
      dSpace 0 (trackD v (f s q)) y - R s q (y.1 0) *ᵥ trackD v (f s q) y) p (x, t) := by
  refine (h.mixed hv).congr ?_
  filter_upwards [h.cost.swap (pane 0) v] with _ e
  exact e.mono fun _ e => congrArg (· - _) e

end Chord

/-! ### Gains -/

namespace Fair

variable (h : Fair w η l R p x)
include h

private lemma joint (t : Hy ℝ) :
    Nice .base w η (fun s q => l s q.1 q.2.1)
      (fun s q => R s q.1 (q.2.1 0)) (p, x, t) :=
  h.comp_centered (f := fun _ (q : P × Pad) => (q.1, q.2.1)) (y := (p, x, t))
    (.stationary (JetRoute.fst.withLeft p).jet)

lemma eikonal (q : Cue w η φ p x) :
    Reel w η (fun s u y => symb (l s u y).a (grad (φ s u) y)) p x :=
  h.symb q.timid.cost.fst q.time

lemma slow_gain (c : Chord w η a R f p x t) :
    Reel w (η*a) (fun s u y => (l s u y.1).resid (jFast (f s u) y).1) p (x, t) :=
  h.joint t |>.resid c.cost.fast.fst
    (fun i hi => c.mixed' (v := pane i) (Pi.single_eq_of_ne hi.symm _))
    (fun i hi => c.mixed (v := pane i) (Pi.single_eq_of_ne hi.symm _))

lemma fast_gain (q : Cue w η φ p x) (c : Chord w η a R f p x t) :
    Reel w (η*a) (fun s u y =>
      (l s u y.1).transport (jCov (φ s u) y.1) (jFast (f s u) y).2.1) p (x, t) :=
  h.joint t |>.transport (q.timidA t) c.cost.fast.snd.fst
    (c.mixed' (v := (0, 1)) rfl)

end Fair
end

/-!
## Sources of indicial gain

Phase leading data may depend on an asymptotically stationary label.
Similarly, amplitude leading data are obtained by feeding such a signal
into the moving full-slot lift.

This file gives the calculus. It suffices that the lift matrix satisfy
its transport equation through first order at variation parameter zero.
-/

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

open Branching.EAlg SmoothBranching.EAlg

variable {w a η : Hy ℝ} {p : Hy P}

/-! ### Asymptotically stationary route -/

section
variable {X Y E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : Hy X} {y : Hy Y}

lemma Reel.endD {f : Hy (ℝ → P → X → E)} (h : Reel w a f p x) :
    Reel w a (fun s q => fderiv ℝ (f s q)) p x := by
  let L := ContinuousLinearMap.inr ℝ P X
  let D : (P × X →L[ℝ] E) →L[ℝ] (X →L[ℝ] E) := (ContinuousLinearMap.compL ..).flip L
  refine (h.fderiv.map D).congr ?_
  filter_upwards [h.ediff_right] with _ h
  filter_upwards [h] with ⟨s, u, y⟩ hd
  exact (hd.hasFDerivAt.comp (f := fun y => (u, y)) y
    ((hasFDerivAt_const u y).prodMk (hasFDerivAt_id y))).fderiv

structure Keel (η : Hy ℝ) (v : X) (r : Hy (X → Y)) (x : Hy X) (y : Hy Y) : Prop extends
    JetRoute r x y where
  drift : AllJetAt .base η (trackD v r) x

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.JetRoute.ediff
    {r : Hy (X → Y)} (h : JetRoute r x y) :
    Ev (∀ᶠ t in 𝓝 x, DifferentiableAt ℝ r t) := by
  filter_upwards [all_cd h.jet 1] with _ c
  filter_upwards [c.eventually (by decide)] with _ c
  simpa only [sub_add_cancel] using (c.differentiableAt (by decide)).add_const y

variable {r : Hy (X → Y)} {v : X}

lemma Keel.track (rj : Keel η v r x y) {f : Hy (ℝ → P → Y → E)}
    (h : Reel w 1 f p y) :
    Reel w η (fun s q => trackD v (f s q ∘ r)) p x := by
  have j := (rj.roll h.endD).clm_apply (.stationary (JetRoute.snd.pull rj.drift))
  simp only [one_mul] at j
  refine j.congr ?_
  filter_upwards [rj.ediff, h.see, rj.val] with _ d e m
  have w : Tendsto (fun v : ℝ × P × X => (v.1, v.2.1, r v.2.2))
      (𝓝 (0, p, x)) (𝓝 (0, p, y)) := by
    rw [← m]
    exact (continuous_fst.tendsto _).prodMk_nhds ((continuous_snd.fst.tendsto _).prodMk_nhds
      (d.self_of_nhds.continuousAt.tendsto.comp (continuous_snd.snd.tendsto _)))
  filter_upwards [w.eventually e, (continuous_snd.snd.tendsto _).eventually d] with _ e d
  exact DFunLike.congr_fun (fderiv_comp _ e d) v

lemma Keel.paired (rj : Keel η v r x y) (t : Hy ℝ) :
    Keel η (v, 0) (Prod.map r id) (x, t) (y, t) where
  toJetRoute := rj.withRight t
  drift := by
    refine ((JetRoute.fst.pull rj.drift).prodMk AllJetAt.zero).congr ?_
    filter_upwards [rj.ediff] with _ d
    filter_upwards [(continuous_fst.tendsto (x, t)).eventually d] with q d
    exact DFunLike.congr_fun (((d.hasFDerivAt.comp q (hasFDerivAt_fst ..)).prodMk
      (hasFDerivAt_snd ..)).fderiv) (v, 0)

lemma Reel.split {f g : Hy (ℝ → P → X → E)} (hg : Reel w a g p x)
    (hd : Reel w a (fun s q u => f s q u - g s q u) p x) :
    Reel w a f p x := by simpa only [sub_add_cancel] using hd.add hg

end

variable {x : Hy Sp} {t : Hy ℝ}

lemma Cue.from_parts {φ g : Hy (ℝ → P → Scalar)}
    (h : Cue w η g p x)
    (e : Reel w η (fun s q y => φ s q y - g s q y) p x)
    (b : η ≲ 1) : Cue w η φ p x := by
  have a := h.cost.split (e.mono (Budget.base.of_bound b))
  refine ⟨a, h.time.split ((e.pdAt 0).congr ?_)⟩
  filter_upwards [a.see, h.cost.see] with _ a c
  filter_upwards [a, c] with _ a c
  exact DFunLike.congr_fun (a.hasFDerivAt.sub c.hasFDerivAt).fderiv.symm _

lemma Keel.cue {r : Hy (Sp → Label)} {y : Hy Label}
    (hr : Keel η (Pi.single 0 1) r x y) {g : Hy (ℝ → P → Label → ℝ)}
    (h : Reel w 1 g p y) :
    Cue w η (fun s q => g s q ∘ r) p x :=
  ⟨hr.roll h, hr.track h⟩

/-! ### Amplitude

Pipe = the lift from the two-dimensional TT signal to the full amplitude.
-/

structure Pipe (w a : Hy ℝ) (R : Hy (ℝ → P → ℝ → Mat 10 10))
    (K : Hy (ℝ → P → ℝ → Mat 10 2)) (p : Hy P) (t : Hy ℝ) : Prop where
  rate : Reel w 1 R p t
  cost : Reel w a K p t
  flow : Ev (∀ᶠ q : P × ℝ in 𝓝 (p, t),
    Teq (fun s => deriv (K s q.1) q.2)
        (fun s => R s q.1 q.2 * K s q.1 q.2))

variable {R : Hy (ℝ → P → ℝ → Mat 10 10)} {K : Hy (ℝ → P → ℝ → Mat 10 2)}
variable {f : Hy (ℝ → P → Carrier)}

lemma pad_time (x : Hy Sp) (t : Hy ℝ) :
    JetRoute (fun y : Pad => y.1 0) (x, t) (x 0) :=
  JetRoute.fst.trans (route_time x)

lemma Chord.from_parts {g : Hy (ℝ → P → Carrier)}
    (h : Chord w η a R g p x t)
    (r : Reel w 1 R p (x 0))
    (e : Reel w (η*a) (fun s q y => f s q y - g s q y) p (x, t))
    (b : η ≲ 1) : Chord w η a R f p x t := by
  have u := b.mul (Bound.refl a)
  simp only [one_mul] at u
  have c := h.cost.split (e.mono (Budget.base.of_bound u))
  have d := ((pad_time x t).roll r).mulVec e
  simp only [one_mul] at d
  refine ⟨c, h.time.split (((e.space 0).sub d).congr ?_)⟩
  filter_upwards [c.see, h.cost.see] with _ c h
  filter_upwards [c, h] with _ c h
  simp only [Function.uncurry, Matrix.mulVec_sub]
  rw [sub_sub_sub_comm]
  exact congrArg (· - _) (DFunLike.congr_fun (c.hasFDerivAt.sub h.hasFDerivAt).fderiv.symm _)

namespace Pipe

lemma forcing (h : Pipe w a R K p t) (b : Hy ℝ) :
    Reel w b (fun s q u => deriv (K s q) u - R s q u * K s q u) p t := by
  have j := h.rate.mat_mul h.cost
  simp only [one_mul] at j
  refine TJetAt.zero.congr_teq (((h.cost.track 1).sub j).cd) ?_
  filter_upwards [h.flow] with _ d
  filter_upwards [d] with q d
  simpa only [sub_self] using d.sub (.refl d.right)

private lemma product {K : ℝ → Mat 10 2} {σ : Pad → V 2} (R : Mat 10 10) {z}
    (hK : DifferentiableAt ℝ (fun y : Pad => K (y.1 0)) z)
    (hs : DifferentiableAt ℝ σ z) :
    dSpace 0 (fun y => K (y.1 0) *ᵥ σ y) z - R *ᵥ (K (z.1 0) *ᵥ σ z) =
      (deriv K (z.1 0) - R * K (z.1 0)) *ᵥ σ z + K (z.1 0) *ᵥ dSpace 0 σ z := by
  have d := (trackD_has hK (pane 0)).deriv
  simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, pane,
    Pi.single_eq_same, smul_eq_mul, mul_one, deriv_comp_const_add, add_zero] at d
  have e := ((mulVecB.hasFDerivAt.comp _ hK.hasFDerivAt).clm_apply hs.hasFDerivAt).fderiv
  rw [d, Matrix.sub_mulVec, Matrix.mulVec_mulVec, sub_add_eq_add_sub, add_comm]
  exact congrArg (· - _) (DFunLike.congr_fun e (pane 0))

lemma chord (h : Pipe w a R K p (x 0)) {σ : Hy (ℝ → P → Pad → V 2)}
    (hs : Reel w 1 σ p (x, t))
    (ds : Reel w η (fun s q => dSpace 0 (σ s q)) p (x, t)) :
    Chord w η a R (fun s q y => K s q (y.1 0) *ᵥ σ s q y) p x t := by
  have k := (pad_time x t).roll h.cost
  have g := ((pad_time x t).roll (h.forcing (η*a))).mulVec hs
  simp only [mul_one] at g
  refine ⟨by simpa only [mul_one] using k.mulVec hs,
    (g.add ((k.mulVec ds).mono (.of_ev_eq (.of_forall (mul_comm ..))))).congr ?_⟩
  filter_upwards [hs.see, k.see] with _ a b
  filter_upwards [a, b] with _ a b
  exact product _ b a

end Pipe
end

/-!
## Remote points

Choose the comoving chart observing the backward asymptotics. In
particular the label is stationary in time up to a decaying error.
-/

section

variable {θ : Turf} {B : Board θ}

structure Remote (B : Board θ) (c : Hy Sp) where
  globe : B.Globe
  i : Fin B.count
  k : Hy ℤ
  y : Hy Sp
  band : Ev (c ∈ B.S.band)
  sleeve : Ev (y ∈ B.sleeve i .back 12)
  at_c : Ev (B.deploy i k y = B.X c)
  tiny : B.rayD y ≺ 1

namespace Remote

variable {c : Hy Sp} (r : B.Remote c)

def shift : Hy ℝ := r.k * B.fleet.P

def x : Hy Sp := B.S.r.unroll r.shift c

def d : Hy ℝ := B.S.r.d r.shift (r.x 0)

def η : Hy ℝ := r.d ^ B.beamGain
def mass : Hy ℝ := r.d ^ B.tag.r.m
def cabin : Hy (Sp → Sp) := B.cabin r.k

def readY : Hy (Sp → Sp) := B.gather r.k ∘ r.cabin

def label : Hy (Sp → Label) := Label.unpack ∘ r.readY
def l : Hy Label := Label.unpack r.y
def w (z : Hy ℂ) : Hy ℝ := B.fee z r.x

lemma cabin_x : Ev (r.cabin r.x = B.X c) :=
  .of_forall (by simp [cabin, Board.cabin, x, shift])

lemma x_eq : Ev (r.x = B.aboard r.i r.k r.y) :=
  r.at_c.mono r.globe.focus_aboard

lemma d_eq : Ev (r.d = B.rayD r.y) := r.at_c.mono Globe.focus_d

lemma d_scale : r.d ≐ B.S.ρ (sp c) :=
  (SameOrder.of_ev_eq r.d_eq).trans (r.globe.focus_scale r.sleeve r.at_c r.tiny)

lemma d_bound : r.d ≲ 1 :=
  (SameOrder.of_ev_eq r.d_eq).1.trans (r.globe.rayD_bound r.sleeve)

lemma d_pos : Ev (0 < r.d) := r.d_eq.mono fun e => e.symm ▸ B.rayD_pos _

lemma gain {a : ℝ} (ha : B.beamGain ≤ a) : r.d ^ a ≲ r.η :=
  rpow_reduce r.d_bound r.d_pos ha

lemma η_bound : r.η ≲ 1 := by
  simpa [η] using rpow_reduce r.d_bound r.d_pos B.beamGain_pos.le

lemma zoom_route : JetRoute (B.S.r.unroll r.shift ∘ B.S.zoom c) 0 r.x :=
  r.globe.route_zoom r.band r.d_scale

lemma zoom_portal : Portal (B.cam c) 0 r.cabin r.x :=
  r.globe.portal_zoom r.band r.d_scale

lemma route : JetRoute r.readY r.x r.y :=
  (r.globe.gather_cabin_route r.sleeve r.tiny r.k).source r.x_eq

lemma near_label : ∃ u, Near (𝓝 u) r.l := by
  obtain ⟨u, -, h⟩ := r.globe.near_label r.sleeve
  exact ⟨u, h⟩

lemma zoomAt : ZoomAt B.S r.shift r.x :=
  r.globe.sector_valid.wvalid.zoomAt_unroll r.band r.d_scale

private def hat0 : Hy (Sp → Label) :=
  fun v => B.fleet.ofPage B.τ r.i (sp (v - B.fleet.step r.k))

private lemma ripple :
    AllJetAt .base r.η (r.label - r.hat0) r.x := by
  have t := r.globe.rayD_trip r.sleeve r.tiny
  have s : JetRoute (fun v => v - B.fleet.step r.k) r.x (B.fleet.A B.τ r.i r.y) :=
    (JetRoute.id.plus (-B.fleet.step r.k)).target (r.x_eq.mono fun e => by simp [e, aboard])
  let L : Sp →L[ℝ] Label := ⟨⟨⟨Label.unpack, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    (Label.cd_unpack (m := ∞)).continuous⟩
  refine (((s.pull t.err_B).mono (Budget.base.of_bound ?_)).map L).congr ?_
  · have le : B.beamGain ≤ 0.4 * θ.α := by
      unfold beamGain Turf.α
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    refine (SameOrder.of_ev_eq ?_).1.trans (r.gain le)
    exact r.d_eq.mono fun e => by rw [e]; rfl
  · exact .of_forall (.of_forall fun v => by
      simp only [Function.comp_apply, Pi.sub_apply, map_sub]
      simp only [hat0, label, readY, cabin, Function.comp_apply, r.globe.gather_cabin]
      change _ = Label.unpack _ - Label.unpack _
      simp only [Fleet.B₀, Label.unpack_pack])

lemma keel : Keel r.η (Pi.single 0 1) r.label r.x r.l := by
  have j := r.route.trans (Globe.route_unpack r.y)
  refine ⟨j, (r.ripple.fderiv.map (.apply ℝ Label (Pi.single 0 1))).congr ?_⟩
  filter_upwards [j.ediff, all_cd r.ripple 1] with _ j c
  filter_upwards [j, c.eventually (by decide)] with v j c
  change DifferentiableAt ℝ r.label v at j
  have d := trackD_has (c.differentiableAt (by decide)) (Pi.single 0 1)
  simp only [Pi.sub_apply, hat0, sp_sub, sp_add, sp_smul, sp_single_zero, smul_zero, add_zero] at d
  exact ((trackD_has j (Pi.single 0 1)).sub_const _).unique d

lemma aboard :
    Ev (∀ᶠ v in 𝓝 r.x, r.readY v ∈ B.sleeve r.i .back 12 ∧
      B.deploy r.i r.k (r.readY v) = r.cabin v) := by
  filter_upwards [r.route.tendsto, r.sleeve, r.x_eq] with _ j hy e
  refine (j.eventually (r.globe.isOpen_sleeve.eventually_mem hy)).and ?_
  have n : Tendsto r.cabin (𝓝 r.x) (𝓝 (B.deploy r.i r.k r.y)) := by
    rw [e, ← r.globe.cabin_aboard]
    exact (r.globe.cabin_cd _).continuous.tendsto _
  exact n.eventually (r.globe.germ_deploy_gather hy r.k)

lemma cabin_sector :
    Ev (∀ᶠ v in 𝓝 r.x, r.cabin v ∈ B.sector) := by
  filter_upwards [r.band, r.cabin_x] with _ b e
  unfold cabin at e
  exact (r.globe.cabin_cd _).continuous.continuousAt.eventually <|
    r.globe.isOpen_sector.eventually_mem (by rw [e]; exact ⟨c, b.1, rfl⟩)

lemma cabin_lit :
    Ev (∀ᶠ v in 𝓝 r.x, r.cabin v ∈ B.E ∧ B.lamp (r.cabin v) = 1) :=
  r.cabin_sector.mono fun h => h.mono fun _ s =>
    ⟨r.globe.sector_sub s, (r.globe.lamp_on (subset_closure s)).self_of_nhds⟩

lemma read_leading :
    Ev (∀ᶠ v in 𝓝 r.x, ∀ J P t, B.leading J P (r.cabin v, t) =
      (J (v 0) * B.tag.r.msg (v 0 - r.shift)) *ᵥ P r.i (r.label v, t)) := by
  filter_upwards [r.aboard, r.cabin_lit] with _ h l
  filter_upwards [h, l] with v h l
  have e := deploy_echo h.1 r.k
  rw [h.2] at e
  intro J P t
  rw [leading_apply, r.globe.chimeIn_back _ e, l.2, one_smul, Matrix.mulVec_mulVec,
    ← r.globe.period]
  rfl

lemma remote_fee {z : Hy ℂ} (hz : Ev (z ≠ 0)) :
    Ev (r.w z = ‖z ^ r.k‖ * B.fee z r.y) := by
  filter_upwards [r.at_c, hz] with _ e hz
  rw [← r.globe.echo_fee hz r.i, e]
  rfl

end Remote

lemma Globe.remote (G : B.Globe) {c : Hy Sp} (hc : Ev (c ∈ B.S.band))
    (hr : Ev (B.X c ∈ B.rays 12)) (ht : ‖sp c‖ ≺ 1) :
    Nonempty (B.Remote c) := by
  obtain ⟨i, s, k, y, hy, e⟩ := G.address_hy hr
  have d := (G.rayD_iff_coord hy e).mpr (by simpa only [G.tag_X] using ht)
  obtain rfl := G.rayD_side hy d
  exact ⟨⟨G, i, k, y, hc, hy, e, d⟩⟩
end

/-!
## Reading beams at a remote point

We read actual phase and amplitude through first variation, at the
comoving point chosen by `Remote`. The terms from signals enjoy
stationarity, with the time evolution of the amplitude lift given
by the indicial rate (hypothesis `Pipe`); the remainder gains
directly from the input decay.

This is formulated for any smoothly varying fields with the correct
zeroth and first variation. In particular it's independent of how
one realizes Eulerian variations by one-parameter families.
-/

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {p : Hy P} {U : Set P}

section
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {x : Hy X}

/-- Actual field pulled onto the varying comoving chart, specified
through first order. -/
structure Readout (φ : Hy (ℝ → P → X → E))
    (g h : Hy (P → X → E)) (p : Hy P) (x : Hy X) : Prop where
  cd (k : ℕ) : Ev (ContDiffAt ℝ k (fun q => φ q.1 q.2.1 q.2.2) (0, p, x))
  first : Ev (∀ᶠ q : P × X in 𝓝 (p, x), φ 0 q.1 q.2 = g q.1 q.2 ∧
    HasDerivAt (fun s => φ s q.1 q.2) (h q.1 q.2) 0)

lemma Readout.rest {φ lead : Hy (ℝ → P → X → E)}
    {g h u v : Hy (P → X → E)} {w a b : Hy ℝ}
    (r : Readout φ g h p x) (l : Reel w a lead p x)
    (hu : AllJetAt .base b (fun q => u q.1 q.2) (p, x))
    (hv : AllJetAt .base (w*b) (fun q => v q.1 q.2) (p, x))
    (e : Ev (∀ᶠ q : P × X in 𝓝 (p, x),
      lead 0 q.1 q.2 = g q.1 q.2 - u q.1 q.2 ∧
      HasDerivAt (fun s => lead s q.1 q.2) (h q.1 q.2 - v q.1 q.2) 0)) :
    Reel w b (fun s q y => φ s q y - lead s q y) p x := by
  refine TJetAt.of_hasDeriv (fun k => ?_) (hu.congr ?_) hv ?_
  · filter_upwards [r.cd k, l.cd k] with _ c d using c.sub d
  · filter_upwards [r.first, e] with _ g h
    filter_upwards [g, h] with q g h
    rw [g.1, h.1, sub_sub_cancel]
  · filter_upwards [r.first, e] with _ g h
    filter_upwards [g, h] with q g h
    simpa only [sub_sub_cancel] using! g.2.sub h.2

end

namespace Remote

variable {θ : Turf} {B : Board θ} {c : Hy Sp} (r : B.Remote c)
variable {z : Hy ℂ} {pin silent : Bool}

/-! ### Phase -/

private def last (z : Hy ℂ) (f : Hy (P → Duo (PhRaw B.count))) (j : Bool) : Hy (P → Label → ℝ) :=
  fun q v => zMix (z ^ r.k) j (fun m => (f q m).2 r.i v)

private def rest (z : Hy ℂ) (f : Hy (P → Duo (PhRaw B.count))) (j : Bool) : Hy (P → Scalar) :=
  fun q v => (f q j).1 (r.cabin v) - r.last z f j q (r.label v)

private lemma last_jet (ho : IsOpen U) (hp : Ev (p ∈ U)) (hz : Ev (z ≠ 0))
    {f : Hy (P → Duo (PhRaw B.count))} (b : B.PhaseBounds .base 1 z U pin f) (j) :
    AllJetAt .base (r.w z) (fun q => r.last z f j q.1 q.2) (p, r.l) :=
  (jet_zMix (z := z^r.k) (fun m => b.limit_fee ho hp m r.i r.l r.y) j).mono
    (.of_ev_eq ((r.remote_fee hz).mono fun e => by rw [e, one_mul]))

private lemma rest_jet (ho : IsOpen U) (hp : Ev (p ∈ U)) (hz : Ev (z ≠ 0))
    {f : Hy (P → Duo (PhRaw B.count))} (b : B.PhaseBounds .base 1 z U pin f) (j) :
    AllJetAt .base (r.w z * r.η) (fun q => r.rest z f j q.1 q.2) (p, r.x) := by
  have s m := (r.route.withLeft p).pull (b.sleeve m hp r.sleeve)
  refine (turns_jet (z := z^r.k) (g := fun j q => r.rest z f j q.1 q.2) ?_ s j).mono
    (.of_ev_eq ?_)
  · filter_upwards [hp, hz, b.echo, r.aboard] with _ hp hz echo h
    filter_upwards [(ho.eventually_mem hp).prodMk_nhds h] with q h
    have e := r.globe.turns_echo hz (echo _ h.1) h.2.1 r.k
    rw [h.2.2] at e
    exact e.sub (fun _ => rfl)
  · filter_upwards [r.remote_fee hz, r.d_eq] with _ e d
    rw [one_mul, e, η, d, rayFee, mul_assoc]

lemma cue {j : Beam} (W : Wears B.fleet j)
    (ho : IsOpen U) (hp : Ev (p ∈ U)) (hz : Ev (z ≠ 0))
    {f : Hy (P → PhRaw B.count)} {df : Hy (P → Duo (PhRaw B.count))}
    (a : B.PhaseBounds .base 1 1 U false (fun q _ => f q))
    (b : B.PhaseBounds .base 1 z U pin df) {i}
    {φ : Hy (ℝ → P → Scalar)}
    (h : Readout φ
      (fun q => (j.φ + (f q).1) ∘ r.cabin)
      (fun q => (df q i).1 ∘ r.cabin) p r.x) :
    Cue (r.w z) r.η φ p r.x := by
  let F : Hy (P → Duo (PhRaw B.count)) := fun q _ => f q
  let g : Hy (ℝ → P → Label → ℝ) := fun s q v =>
    (v.1 + r.last 1 F false q v) + s • r.last z df i q v
  have c : Reel (r.w z) 1 g p r.l := by
    obtain ⟨u, n⟩ := r.near_label
    have l := r.last_jet ho hp (.of_forall one_ne_zero) a false
    simp only [w, fee, fare_one] at l
    exact TJetAt.linearize
      ((JetRoute.snd.pull (.of_near contDiffAt_fst n)).add l)
      (by simpa only [mul_one] using r.last_jet ho hp hz b i)
  have u := r.rest_jet ho hp (.of_forall one_ne_zero) a false
  simp only [w, fee, fare_one, one_mul] at u
  have l := r.keel.cue c
  refine Cue.from_parts l (h.rest l.cost (u := r.rest 1 F false) (v := r.rest z df i)
    u (r.rest_jet ho hp hz b i) ?_) r.η_bound
  filter_upwards [r.aboard] with _ h
  filter_upwards [(continuous_snd.tendsto (p, r.x)).eventually h] with q h
  have e : j.φ (r.cabin q.2) = (r.label q.2).1 := by
    rw [← h.2]
    exact r.globe.phase_deploy W (by norm_num) h.1 _
  simp only [Function.comp_apply, g, rest, F, zero_smul, add_zero, Pi.add_apply, e,
    add_sub_assoc, sub_sub_cancel]
  exact ⟨trivial, hasDerivAt_linearize ..⟩

/-! ### Amplitude -/

def cabinA : Hy (Pad → Pad) := Prod.map r.cabin id

private lemma rem_amp (ho : IsOpen U) (hp : Ev (p ∈ U)) (hz : Ev (z ≠ 0))
    {f : Hy (P → Duo (AmpRaw B.count))} (b : B.AmpBounds .base 1 z U silent f)
    (i) (t : Hy ℝ) :
    AllJetAt .base (r.w z * (r.η*r.mass))
      (fun q => (f q.1 i).1 (r.cabinA q.2)) (p, r.x, t) := by
  have h := (b.sound r.globe ho hz i).band p hp c r.band t
  refine (((r.zoom_portal.symm.withRight t).withLeft p).pull
    (q := fun q => (f q.1 i).1 q.2) h).mono (Budget.base.of_bound ?_)
  simp only [one_mul, feeBand]
  refine Bound.mul .rfl ?_
  have e := rpow_same r.d_scale r.d_pos (r.band.mono r.globe.sector_valid.ρ_pos)
    (.const B.beamRemainder)
  refine e.2.trans (SameOrder.of_ev_eq (r.d_pos.mono ?_)).1
  intro _ h
  rw [beamRemainder, Real.rpow_add h, mul_comm, η, mass]

private lemma signal_fee (ho : IsOpen U) (hp : Ev (p ∈ U))
    {f : Hy (P → Duo (AmpRaw B.count))} (b : B.AmpBounds .base 1 z U silent f)
    (i) (t : Hy ℝ) :
    AllJetAt .base (r.w z * 1)
      (fun q => (f q.1 i).2 r.i q.2) (p, r.l, t) := by
  by_cases h : Ev (z = 1)
  · exact (b.signal i r.i hp (r.l, t)).mono (.of_ev_eq
      (h.mono fun e => by simp [w, fee, e]))
  apply AllJetAt.zero.congr
  filter_upwards [ev_not.mpr h, hp, b.rule i] with _ h hp rule
  filter_upwards [(continuous_fst.tendsto (p, r.l, t)).eventually (ho.eventually_mem hp)] with q hq
  rw [(rule _ hq).silent' (.inr h)]
  rfl

def liftMatrix (l dl : Hy (P → Lilt θ)) : Hy (ℝ → P → ℝ → Mat 10 2) :=
  fun s q u =>
    ((B.stem (l q)).J u + s • ((B.stem (l q)).dJ (B.dStem (dl q)) u))
      * B.tag.r.msg (u - r.shift)

private lemma product {J dJ : Mat 10 2} {M : Mat 2 2} {P dP : V 2} :
    HasDerivAt (fun s : ℝ => ((J + s • dJ)*M) *ᵥ (P + s • dP))
      ((J*M) *ᵥ dP + (dJ*M) *ᵥ P) 0 := by
  simp only [Matrix.add_mul, Matrix.smul_mul]
  rw [add_comm]
  simpa only [Function.comp_apply, zero_smul, add_zero] using!
    (mulVecB.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_linearize (J*M) (dJ*M))).clm_apply
      (hasDerivAt_linearize P dP)

lemma chord (ho : IsOpen U) (hp : Ev (p ∈ U)) (hz : Ev (z ≠ 0))
    {f : Hy (P → AmpRaw B.count)} {df : Hy (P → Duo (AmpRaw B.count))}
    (a : B.AmpBounds .base 1 1 U false (fun q _ => f q))
    (b : B.AmpBounds .base 1 z U silent df) {i}
    {l dl : Hy (P → Lilt θ)} {R : Hy (ℝ → P → ℝ → Mat 10 10)}
    (k : Pipe (r.w z) r.mass R (r.liftMatrix l dl) p (r.x 0))
    {amp : Hy (ℝ → P → Carrier)} {t : Hy ℝ}
    (h : Readout amp
      (fun q => B.carrierFilm (l q) (f q) ∘ r.cabinA)
      (fun q => B.dCarrierFilm (l q) (dl q) (f q) (df q i) ∘ r.cabinA)
      p (r.x, t)) :
    Chord (r.w z) r.η r.mass R amp p r.x t := by
  have c : Reel (r.w z) 1
      (fun s q v => (f q).2 r.i v + s • (df q i).2 r.i v) p (r.l, t) :=
    .linearize (a.signal false r.i hp _) (r.signal_fee ho hp b i t)
  have g := k.chord ((r.keel.paired t).roll c) ((r.keel.paired t).track c)
  have u := r.rem_amp ho hp (.of_forall one_ne_zero) a false t
  simp only [w, fee, fare_one, one_mul] at u
  refine Chord.from_parts g k.rate (h.rest g.cost
    (u := fun q => (f q).1 ∘ r.cabinA) (v := fun q => (df q i).1 ∘ r.cabinA)
    u (r.rem_amp ho hp hz b i t) ?_) r.η_bound
  filter_upwards [r.read_leading] with _ e
  filter_upwards [(continuous_snd.fst.tendsto (p, r.x, t)).eventually e] with q e
  simp only [Function.comp_apply, dCarrierFilm, carrierFilm_apply, Pi.add_apply,
    add_assoc, add_sub_cancel_left, cabinA, Prod.map, id_eq, e, liftMatrix, zero_smul, add_zero]
  exact ⟨trivial, product⟩

end Remote
end

/-!
## The slot evolution in the lift

Verification of the time equation for the slot matrix used in
the leading term of the amplitude. We use real matrices throughout.
-/

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {θ : Turf} {B : Board θ}

lemma mat_product_has {i j k : ℕ}
    {f : ℝ → Mat i j} {g : ℝ → Mat j k} {f' g' s}
    (df : HasDerivAt f f' s) (dg : HasDerivAt g g' s) :
    HasDerivAt (fun t => f t * g t) (f' * g s + f s * g') s :=
  (matrixMulB.hasFDerivAt.comp_hasDerivAt s df).clm_apply dg

open Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame

/-- The universal scalar growth included in `msg` restores the
full indicial generator. -/
lemma combine_spin (r : Rates) (S : Mat 10 10) (J : Mat 10 2) (M : Mat 2 2) :
    ((S - r.drift • 1)*J - J*r.spin) * M + J*(r.U*M) = S*(J*M) := by
  change _ + J*((r.drift • 1 + r.spin)*M) = _
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
  abel

variable [Cusp.Engine]

section
variable [Cusp.LiftAPI] {i v : Cusp.Input θ}
variable (hθ : θ.Valid) (h : i.Motion univ) (d : i.DMotion v univ) (e : v.r = 0)
include hθ h

lemma solve_msg (u t : ℝ) :
    HasDerivAt (fun t => i.J t * i.r.msg (t-u))
      (i.redR t * (i.J t * i.r.msg (t-u))) t := by
  rw [← combine_spin i.r]
  exact mat_product_has (Cusp.LiftAPI.lift hθ .univ h t trivial)
    ((i.r.hasDerivAt_msg _).comp_sub_const t u)

include d e

lemma solve_dmsg (u t : ℝ) :
    HasDerivAt (fun t => i.dJ v t * i.r.msg (t-u))
      (i.dR v t * (i.J t * i.r.msg (t-u)) + i.redR t * (i.dJ v t * i.r.msg (t-u))) t := by
  have hv : v.r.spin = 0 := by
    rw [e]
    change (2 * (0:ℝ)) • _ = _
    rw [mul_zero, zero_smul]
  rw [← combine_spin i.r (i.redR t), ← Matrix.mul_assoc (i.dR v t), ← add_assoc,
    ← Matrix.add_mul, ← add_sub_assoc, add_comm (i.dR v t * i.J t)]
  have j := Cusp.LiftAPI.dlift hθ .univ h d (mem_univ t)
  rw [hv, Matrix.mul_zero, sub_zero] at j
  exact mat_product_has j ((i.r.hasDerivAt_msg _).comp_sub_const t u)

omit [Cusp.Engine] [Cusp.LiftAPI] hθ h d e in
lemma rates_var (i v : Cusp.Input θ) (e : v.r = 0) (s : ℝ) : (i + s • v).r = i.r := by
  change i.r + s • v.r = _
  rw [e, smul_zero, add_zero]

lemma redR_var (t : ℝ) : HasDerivAt (fun s : ℝ => (i + s • v).redR t) (i.dR v t) 0 := by
  have h := (Cusp.LiftAPI.dR hθ .univ h d (mem_univ t)).1.add_const (i.r.drift • 1)
  have eq (f : Cusp.Input θ) : f.R t = f.redR t - f.r.drift • 1 := rfl
  simpa only [eq, rates_var i v e, sub_add_cancel] using h

lemma solved_teq (u t : ℝ) :
    let K := fun s t => (i.J t + s • i.dJ v t) * i.r.msg (t-u)
    Teq (fun s : ℝ => deriv (K s) t) (fun s => (i + s • v).redR t * K s t) := by
  simp only [Matrix.add_mul, Matrix.smul_mul]
  have c := solve_msg hθ h u t
  have cd := solve_dmsg hθ h d e u t
  simp only [show ∀ s : ℝ, deriv
    (fun t => i.J t * i.r.msg (t-u) + s • (i.dJ v t * i.r.msg (t-u))) t = _
    from fun s => (c.add (cd.const_smul s)).deriv]
  exact Teq.of_hasDeriv (hasDerivAt_linearize ..)
    (mat_product_has (redR_var hθ h d e t) (hasDerivAt_linearize ..))
    (by simp) (by simp)

end

variable {U : Set P} {p : Hy P} {l : Hy (P → Lilt θ)}

omit [Cusp.Engine] in
lemma stem_setting (B : Board θ) (l) :
    (B.stem l).s.uncurry = B.τ.tip.s.uncurry := rfl

lemma Medium.setting_cd (h : B.Medium U l) (hp : Ev (p ∈ U)) :
    ContDiff ℝ ∞ B.τ.tip.s.uncurry := by
  refine contDiff_iff_contDiffAt.mpr fun x => jet_cd_const (A := 1) (β := .base) ?_
  exact (JetRoute.const.prodMk JetRoute.id).pull (h.ready.settings p hp x (.of_forall trivial))

lemma Medium.stem_motion (h : B.Medium U l) (hp : Ev (p ∈ U)) :
    Ev (∀ q ∈ U, (B.stem (l q)).Motion univ) := by
  have c := h.setting_cd hp
  filter_upwards [h.ready.well, h.proper, h.ready.law] with _ w s h
  intro q hq
  refine ⟨⟨(w q hq).toFine, ⟨?_, ?_⟩⟩, h q hq,
    fun _ _ => (s q hq).fit.slots_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)⟩
  · exact fun _ _ _ => c.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  · intro _ _ _
    rw [stem_under]
    exact (s q hq).lit.under.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

variable {dl : Hy (P → Duo (Lilt θ))} {z : Hy ℂ}

lemma MediumPair.stem_dmotion (d : B.MediumPair z U l dl) (i) :
    Ev (∀ q ∈ U, (B.stem (l q)).DMotion (B.dStem (dl q i)) univ) := by
  filter_upwards [d.proper, (d.variation i).law] with _ s h
  intro q hq
  refine ⟨⟨fun _ _ _ => contDiffAt_const, ?_⟩, h q hq,
    fun _ _ => ((s q hq).fit i).slots_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)⟩
  intro _ _ _
  rw [dStem_under]
  exact ((s q hq).lit i).under.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

/-- Input path on the tip. -/
def stemLine (B : Board θ) (l d : Lilt θ) (s : ℝ) : Cusp.Input θ :=
  B.stem l + s • B.dStem d

/-- Linear-rate model, depending on the tip data. -/
def tapeRate (B : Board θ) (l d : Lilt θ) (s : ℝ) (t : ℝ) : Mat 10 10 :=
  (B.stemLine l d s).redR t

variable [Cusp.LiftAPI] [Cusp.TransportAPI]

lemma Remote.pipe {c : Hy Sp} (r : B.Remote c)
    (ho : IsOpen U) (hp : Ev (p ∈ U))
    (h : B.Medium U l) (d : B.MediumPair z U l dl) {i}
    (hr : Reel (r.w z) 1
      (fun s q => B.tapeRate (l q) (dl q i) s) p (r.x 0)) :
    Pipe (r.w z) r.mass (fun s q => B.tapeRate (l q) (dl q i) s)
      (r.liftMatrix l (fun q => dl q i)) p (r.x 0) where
  rate := hr
  cost := by
    have j : Reel (r.w z) 1 (fun s q u =>
        (B.stem (l q)).J u + s • (B.stem (l q)).dJ (B.dStem (dl q i)) u) p (r.x 0) :=
      .linearize (by simpa only [fare_one, one_mul] using! h.J_jet p hp (r.x 0))
        (by simpa only [one_mul, mul_one, w, fee] using! d.dJ_jet h i p hp (r.x 0))
    have m : Reel (r.w z) r.mass (fun _ (_ : P) u => B.tag.r.msg (u - r.shift)) p (r.x 0) := by
      refine .stationary (((JetRoute.snd.plus (-r.shift)).pull
        (msg_jet B.tag.r r.globe.κ_pos _)).mono (.of_ev_eq (.of_forall ?_)))
      intro
      simp only [Rates.d, Remote.mass, Remote.d, sub_zero]
      rfl
    simpa only [one_mul] using! j.mat_mul m
  flow := by
    filter_upwards [hp, h.stem_motion hp, d.stem_dmotion i] with _ hp m v
    exact ((continuous_fst.tendsto (p, r.x 0)).eventually (ho.eventually_mem hp)).mono
      fun _ hq => solved_teq h.ready.valid (m _ hq) (v _ hq) rfl r.shift _
end

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
