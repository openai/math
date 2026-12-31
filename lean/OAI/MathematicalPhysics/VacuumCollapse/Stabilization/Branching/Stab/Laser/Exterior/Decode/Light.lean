module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Decode.Edit
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.RadioPlay
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Decode

open scoped Names

open_stabilization_methods

/-!
# Slow decoder: light remainders and inserting songs

This file defines the actual decoder (`Console.organ`) from the preceding
rig construction; records its algebraic behavior at the root including
the two insertions of linear data; and gives some of the estimates on
the slow remainder (after peeling off the cusp, in particular).

A light term in fixed coordinates satisfies the joint sector decay
estimates in slot coordinates and ordinary all-jet estimates in the
exterior away from the tip halo. This characterization of the
`SoftOn` condition (for field minus understudy) is used both to
construct valid seed data and later to verify the decoder's bounds.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra Set Function Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {P R : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
variable {θ : Turf} {B : Board θ}

/-- All jets in the exterior outside the tip halo. -/
def Distant (B : Board θ) (β : Budget) (z : Hy ℂ) (U : Set P)
    (f : Hy (P → Sp → R)) : Prop :=
  ∀ p : Hy P, Ev (p ∈ U) → ∀ x : Hy Sp, Ev (x ∈ B.E) → 1 ≲ ‖B.tag.coord x‖ →
    AllJetAt β (B.fee z x) (uncurry f) (p, x)

structure Light (B : Board θ) (β : Budget) (z : Hy ℂ) (U : Set P) (d : ℝ)
    (f : Hy (P → Sp → R)) : Prop where
  away : Distant B β z U f
  pure : JointPure β U B.S (fare B.P z) d (fun p => f p ∘ B.X)

variable {β : Budget} {z : Hy ℂ} {U : Set P} {d d' : ℝ} {f g : Hy (P → Sp → R)}

lemma Distant.add (hf : Distant B β z U f) (hg : Distant B β z U g) :
    Distant B β z U (f + g) :=
  fun p hp x hx c => (hf p hp x hx c).add (hg p hp x hx c)

lemma Distant.sub (hf : Distant B β z U f) (hg : Distant B β z U g) :
    Distant B β z U (f - g) :=
  fun p hp x hx c => (hf p hp x hx c).sub (hg p hp x hx c)

/-- A field times the fixed lamp cutoff. -/
def glow (B : Board θ) (f : Sp → R) (x : Sp) :=
  B.lamp x • f x

lemma Light.add (hf : Light B β z U d f) (hg : Light B β z U d g) :
    Light B β z U d (f + g) :=
  ⟨hf.away.add hg.away, hf.pure.add hg.pure⟩

lemma Light.sub (hf : Light B β z U d f) (hg : Light B β z U d g) :
    Light B β z U d (f - g) :=
  ⟨hf.away.sub hg.away, hf.pure.sub hg.pure⟩

lemma glow_eq (a : B.Axle) (f : Sp → R) {y} (hy : y ∈ B.S.domain) :
    glow B f (B.X y) = f (B.X y) := by
  rw [glow, a.X_box_lamp (a.sector_box hy.2), one_smul]

lemma Distant.glow (hf : Distant B β z U f) (a : B.Axle) :
    Distant B β z U (fun p => glow B (f p)) := by
  intro p hp x hx c
  simpa only [one_mul] using! (jet_snd (a.lamp_jet β x) p).smul (hf p hp x hx c)

/-- Replacing a field by cutoff incurs arbitrarily light error. -/
lemma Distant.glow_error (hf : Distant B β z U f) (a : B.Axle) (hu : IsOpen U)
    (d : ℝ) :
    Light B β z U d ((fun p => Decode.glow B (f p)) - f) := by
  refine ⟨(hf.glow a).sub hf, JointPure.zero.congr (.of_forall hu) a.sector_valid.wvalid ?_⟩
  exact .of_forall fun _ _ _ hy => sub_eq_zero.mpr (glow_eq a _ hy)

lemma Light.mono (hf : Light B β z U d f) (a : B.Axle) (h : d' ≤ d) :
    Light B β z U d' f :=
  ⟨hf.away, hf.pure.mono_b a.sector_valid.wvalid (.of_forall h)⟩

lemma Light.congr (hf : Light B β z U d f) (a : B.Axle) (hu : IsOpen U)
    (he : Ev (∀ p ∈ U, g p = f p)) : Light B β z U d g := by
  refine ⟨?_, hf.pure.congr (.of_forall hu) a.sector_valid.wvalid
    (he.mono fun h p hp => by rw [h p hp]; exact fun _ _ => rfl)⟩
  intro p hp x hx c
  refine (hf.away p hp x hx c).congr ?_
  filter_upwards [hp, he] with i hp e
  filter_upwards [continuousAt_fst.eventually (hu.eventually_mem hp)] with v hv
  exact congrFun (e _ hv) _

lemma JointPure.germ (h : JointPure β U B.S (fare B.P z) d (fun p => f p ∘ B.X))
    (a : B.Axle) (hu : IsOpen U) :
    Ev (∀ p ∈ U, ∀ y ∈ B.S.lower, uncurry f =ᶠ[𝓝 (p, B.X y)] 0) := by
  filter_upwards [h.lower] with i h p hp y hy
  have e : ∀ᶠ x in 𝓝 (B.X y), B.unX x ∈ B.S.lower :=
    a.unX_cd.continuous.continuousAt.eventually
      (a.sector_valid.isOpen_lower.eventually_mem (by rwa [a.unX_X]))
  filter_upwards [continuousAt_snd.eventually e, continuousAt_fst.eventually (hu.eventually_mem hp)]
    with v hv hp
  change f _ v.2 = 0
  rw [← a.X_unX v.2]
  exact h _ hp hv

lemma Light.flat (h : Light B β z U d f) (a : B.Axle) (hu : IsOpen U) :
    B.On β 1 z U B.flat f := by
  intro p hp x hx
  by_cases c : 1 ≲ ‖B.tag.coord x‖
  · simpa only [one_mul] using h.away p hp x hx.left c
  refine AllJetAt.zero.congr ?_
  filter_upwards [a.tiny_lower hx c, hp, JointPure.germ h.pure a hu] with i hy hp e
  simpa only [a.X_unX] using! e _ hp _ hy

lemma Light.soft (h : Light B β z U d (f - g)) (a : B.Axle) (hu : IsOpen U)
    (hg : B.All β 1 z U g) :
    B.SoftOn β 1 z U d f g where
  flat p hp x hx :=
    ((h.flat a hu p hp x hx).add (hg p hp x)).congr
      (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))
  band p hp x hx := by
    simpa only [one_mul] using! h.pure.band p hp x hx
  lower := h.pure.lower.mono fun h p hp _ hx => sub_eq_zero.mp (h p hp hx)

lemma of_soft [FiniteDimensional ℝ P] (hf : B.SoftOn β 1 z U d f g)
    (hg : B.All β 1 z U g) (a : B.Axle) :
    Light B β z U d (f - g) where
  pure := by simpa only [one_mul] using! hf.jointPure
  away p hp x hx c k := by
    simpa only [one_mul] using! a.sound_jet (hf.sound_sub hg) hp hx k (.inl c)

/-- The part from the moving chart. -/
def walk (v : Sp → Sp) (f : Sp → R) (x : Sp) := fderiv ℝ f x (v x)

variable {v : Hy (P → Sp → Sp)}

lemma Distant.walk (h : Distant B β 1 U f) (hv : B.All β 1 z U v) :
    Distant B β z U (fun p => walk (v p) (f p)) := by
  intro p hp x hx c
  simpa only [Board.fee, fare_one, one_mul] using!
    (jet_dx (h p hp x hx c)).clm_apply (hv p hp x)

/-- Moving-chart cost: one power. -/
lemma Light.walk [FiniteDimensional ℝ P] (h : Light B β 1 U d f)
    (a : B.Axle) (hu : IsOpen U) (hv : B.All β 1 z U v) :
    Light B β z U (d-1) (fun p => walk (v p) (f p)) := by
  refine ⟨h.away.walk hv, ?_, ?_⟩
  · intro p hp x hx
    have w := Warp.of_ride (p := p) (a.focus_ride (β := β) (w := 1) hx)
    have jf := w.fderiv_base (g := f) (h.pure.band p hp x hx)
    let e : Hy (P × Sp → P × Sp) := fun u => (u.1, B.cam x u.2)
    have jv := AllJetAt.comp_centered (f := e) (g := uncurry v) (hv p hp _) w.joint.centered.base
    refine (jf.clm_apply jv).mono (.of_ev_eq ?_)
    filter_upwards [hx] with i hx
    simp only [Board.fee, Board.cam, comp_apply, fare_one, Sector.zoom_zero, Board.X_time,
      one_mul, Real.rpow_sub (a.sector_valid.ρ_pos hx), Real.rpow_one, div_eq_mul_inv]
    rw [mul_comm]
  · filter_upwards [JointPure.germ h.pure a hu] with i e p hp y hy
    have hz : f p =ᶠ[𝓝 (B.X y)] 0 :=
      (e p hp y hy).comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)
    simp only [comp_apply, Decode.walk, hz.fderiv_eq, fderiv_zero,
      zero_apply, Pi.zero_apply]

lemma Light.budget {β' : Budget} (h : Light B β z U d f) (e : β ≤ β') :
    Light B β' z U d f :=
  ⟨fun _ hp _ hx c => (h.away _ hp _ hx c).mono_budget e, h.pure.mono_budget e⟩

lemma E_big (a : B.Axle) : B.E ⊆ B.M.D B.τ.view 2 2 :=
  fun _ hx => B.M.D_subset a.sector_valid.weights (by norm_num) (by norm_num) hx.1

open Branching.EAlg SmoothBranching.EAlg
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Cusp.Fast

local notation "H" => (θ.prominence : ℝ)

lemma distant_of_away (a : B.Axle) {f : Hy (Sp → R)}
    (h : Away β B.τ B.M (fare B.P z) f) :
    Distant B β z U (fun _ => f) :=
  fun p _ _ hx c => jet_snd (h.jet_coord (hx.mono fun hx => E_big a hx) (β.of_bound c)) p

private lemma match_light (a : B.Axle) {b : Hy ℝ}
    {u c stem : Hy (Ground (Ten ℝ))} {q : Hy (SlotsFn θ)}
    (s : Sounds β B.τ B.M (fare B.P z) b u c q)
    (m : PrimerMatch β B.τ B.M (fare B.P z) u c stem) :
    Light B β z U (H+1000) (fun _ => u.uncurry - c.uncurry - stem.uncurry) where
  away :=
    ((distant_of_away a s.away).sub (distant_of_away a s.away_cusp)).sub
      (fun p _ x _ _ => jet_snd (m.smooth x (.of_forall trivial)) p)
  pure := Wedge.JointPure.of_const (m.tail.core s.valid (ev_const.mpr (by norm_num : (1:ℝ) ≤ 2)))

/-- Static residual of field against shadow and cutoff cusp. -/
def veil (B : Board θ) (u c s : TenField) :=
  u - glow B c - s

private lemma veil_light {u c s : Hy TenField} (a : B.Axle) (hu : IsOpen U)
    (h : Light B β z U d (fun _ => u - c - s))
    (g : Distant B β z U (fun _ => c)) :
    Light B β z U d (fun _ => veil B u c s) :=
  (h.sub (g.glow_error a hu d)).congr a hu
    (.of_forall fun _ _ => by simp only [Pi.sub_apply, veil]; abel)

abbrev base (B : Board θ) : TenField := B.τ.u.uncurry

abbrev shade (B : Board θ) : TenField := (primer B).u.uncurry

variable [Cusp.Engine]

abbrev chant (B : Board θ) : TenField := B.τ.cusp.uncurry

def tail (B : Board θ) := base B - chant B - shade B
def residue (B : Board θ) := veil B (base B) (chant B) (shade B)

variable [Tracks]

lemma Stage.chant (h : Stage B) : Distant B β 1 U (fun _ => chant B) := by
  apply distant_of_away h.axle
  simpa only [show fare B.P 1 = 1 from funext (fare_one B.P)] using!
    h.sounds.away_cusp.mono_budget (Budget.base_le β)

lemma Stage.tail (h : Stage B) :
    Light B β 1 U (H+1000) (fun _ => tail B) := by
  refine Light.budget (match_light (q := B.τ.slots) (b := B.τ.rates.m) h.axle ?_ ?_) (Budget.base_le β)
  all_goals simp only [show fare B.P 1 = 1 from funext (fare_one B.P)]
  · exact h.sounds
  · exact h.primed.base

lemma Stage.residue (h : Stage B) (hu : IsOpen U) :
    Light B β 1 U (H+1000) (fun _ => residue B) :=
  veil_light h.axle hu h.tail h.chant

lemma Stage.base_cd (h : Stage B) {x} (hx : x ∈ B.E) :
    ContDiffAt ℝ ∞ (base B) x :=
  h.sounds.away.std_contDiffAt (E_big h.axle hx)

lemma Stage.chant_cd (h : Stage B) {x} (hx : x ∈ B.E) :
    ContDiffAt ℝ ∞ (Decode.chant B) x :=
  h.sounds.away_cusp.std_contDiffAt (E_big h.axle hx)

lemma Stage.shade_cd (h : Stage B) : ContDiff ℝ ∞ (shade B) :=
  seen_origin h.primer_smooth.reg.seen_cd

structure Hall (B : Board θ) (page : Page) : Prop extends Stage B where
  hall : B.Auditorium
  tape : B.τ.tape = Page.long θ page
  box : Function.support page ⊆ Page.box B.venue

variable {page : Page}

/-- Repeat the primitive page on all indices. -/
def rows (page : Page) : RunList := fun _ => page

def long (θ : Turf) (p : RunList) : RunList := fun j => Page.long θ (p j)

lemma Hall.key (h : Hall B page) :
    ((primer B).play B.τ.cut B.P (long θ (rows page))).uncurry = chant B := by
  have e : long θ (rows page) = fun _ => B.τ.tape := funext fun _ => h.tape.symm
  rw [e, primer, h.stats.play]
  rfl

lemma Stage.shift (h : Stage B) : (primer B).shift B.P = primer B :=
  Prod.ext rfl (Prod.ext (funext h.stats.periodic.s)
    (Prod.ext (funext h.stats.periodic.u) (funext h.stats.periodic.q)))

lemma Hall.fed (h : Hall B page) :
    Cusp.Fed θ B.P (long θ (rows page)) :=
  (repeats_one_univ_diag.mpr (show Periodic (rows page) 1 from fun _ => rfl)).fed_long (.inl norm_one)
    h.hall.venue_pos (fun _ _ => h.box) false

lemma Hall.chant_periodic [Cusp.EmitAPI] (h : Hall B page) :
    Periodic (chant B) (tx B.P 0) := by
  rw [← h.key]
  exact echo_play h.valid h.pos h.stats.well h.fed h.shift fun _ => rfl

lemma Stage.base_periodic (h : Stage B) : Periodic (base B) (tx B.P 0) :=
  ground_periodic.mpr h.live.periodic.u

lemma Stage.shade_periodic (h : Stage B) : Periodic (shade B) (tx B.P 0) :=
  ground_periodic.mpr h.stats.periodic.u

omit [Cusp.Engine] [Tracks] in
lemma glow_periodic (a : B.Axle) {f : Sp → R} (hf : Periodic f (tx B.P 0)) :
    Periodic (glow B f) (tx B.P 0) :=
  fun x => by simp only [glow, hf x, a.lamp_per x]

lemma Hall.residue_periodic [Cusp.EmitAPI] (h : Hall B page) :
    Periodic (residue B) (tx B.P 0) :=
  (h.base_periodic.sub (glow_periodic h.axle h.chant_periodic)).sub h.shade_periodic

end

/-! ## Inserting songs

We prepare also for the variation at the root of the decoder.
`Recovery` below is the behavior we will need at the root on already
aligned data (`Rig.Solo`). To insert an Eulerian song, we give the
decoder the corresponding smooth primer. The raw field correction
includes the moving-chart term and subtraction of the cutoff cusp;
the spatial differentiation here is while working with the
*lens-aligned* field (not an Eulerian motion of a sharp sector).

`offset` below is the moving-chart term: walking with v, this is
`walk(base) − walk(shade) − glow(walk(chant))`. In the important
region it is just `walk(tail)`; the latter loses one power from a
light remainder.
-/

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra Set Function Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Branching.EAlg SmoothBranching.EAlg
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Cusp.Fast
sb_fix_matrix

variable {θ : Turf} {B : Board θ} {page : Page}
variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]

lemma glow_echo (a : B.Axle) {f : Duo (Sp → R)} {z : ℂ}
    {U : Set Sp} (hf : Repeats z (tx B.P 0) U f) :
    Repeats z (tx B.P 0) U (fun i => glow B (f i)) :=
  fun x hx => by
    simp only [glow, a.lamp_per x]
    exact (hf x hx).smul _

lemma walk_echo {v : Duo (Sp → Sp)} {z : ℂ} {f : Sp → R}
    (hf : Periodic f (tx B.P 0)) (hv : Repeats z (tx B.P 0) univ v) :
    Repeats z (tx B.P 0) univ (fun i => walk (v i) f) :=
  hv.apply_clm (fderiv_periodicOn isOpen_univ (fun x _ => hf x))

variable [Cusp.Engine]

def offset (B : Board θ) (v : Sp → Sp) :=
  walk v (tail B) - (glow B (walk v (chant B)) - walk v (chant B))

lemma offset_zero (B : Board θ) : offset B 0 = 0 := by
  funext x
  simp [offset, glow, walk]

def chorus (B : Board θ) (page : Page) (v : Cusp.Input θ) (p : RunList) : TenField :=
  ((primer B).dplay v B.τ.cut B.P (long θ (rows page)) (long θ p)).uncurry

lemma chorus_zero (B : Board θ) (page : Page) : chorus B page 0 0 = 0 := by
  have : long θ 0 = 0 := funext fun _ => map_zero _
  simp [chorus, Cusp.Input.dplay, this]
  rfl

def recover (B : Board θ) (page : Page) (s : Slow θ) (v : Cusp.Input θ) :=
  s.field + glow B (chorus B page v s.pages) - offset B (B.move s.frame)

def Recovery (B : Board θ) (page : Page) (o : Organ θ) : Prop :=
  ∀ᶠ q in seen B, ∀ v, Rig.Solo B q v → ∀ i,
    B.Reads (recover B page (q.v i) (v i), (v i).q) (o.drun q.z q.s q.v i)

abbrev sung (B : Board θ) := B.M.primerSong B.τ

def seed (B : Board θ) (w : Song θ) (p : RunList) : Slow θ :=
  Slow.mk
    (w.u.uncurry - glow B (songCusp B.τ w).uncurry + offset B (B.move (sung B w).frame),
      (sung B w).u.uncurry)
    (sung B w).frame p

variable [Tracks]

lemma offset_eq (h : Stage B) (v : Sp → Sp) {x} (hx : x ∈ B.E) :
    offset B v x =
      walk v (base B) x - walk v (shade B) x - B.lamp x • walk v (chant B) x := by
  have d := (h.base_cd hx).differentiableAt (by simp)
  have c := (h.chant_cd hx).differentiableAt (by simp)
  simp only [offset, tail, walk, glow, Pi.sub_apply,
    fderiv_sub (d.sub c) (h.shade_cd.differentiable (by simp) x), fderiv_sub d c, sub_apply]
  abel

lemma offset_echo [Cusp.EmitAPI] (h : Hall B page) {v : Duo (Sp → Sp)} {z : ℂ}
    (hv : Repeats z (tx B.P 0) univ v) :
    Repeats z (tx B.P 0) univ (fun i => offset B (v i)) := by
  have c := walk_echo h.chant_periodic hv
  have t := (h.base_periodic.sub h.chant_periodic).sub h.shade_periodic
  exact (walk_echo t hv).sub ((glow_echo h.axle c).sub c)

local notation "H" => (θ.prominence : ℝ)

lemma offset_light (h : Stage B) {β : Budget} {z : Hy ℂ} {v : Hy (ℝ → Sp → Sp)}
    (hv : B.All β 1 z univ v) :
    Light B β z univ (H+1000-1) (fun p => offset B (v p)) :=
  (h.tail.walk h.axle isOpen_univ hv).sub
    ((h.chant.walk hv).glow_error h.axle isOpen_univ _)

variable {pin : Bool} {d : ℝ}

lemma seed_jets (h : Stage B) {β : Budget} {z : Hy ℂ} {w : Hy (Song θ)}
    (hw : WInput β B.τ B.M.lo w (fare B.P z))
    (hd : d = H ∨ d = H + 4) (p : Hy RunList) :
    (B.soft z d univ).test β 1 (seed B w p).1 ∧
    (B.timesScreen z).test β 1 (seed B w p).frame := by
  have s := h.sounds_song hw
  have m := (h.primed.song hw).2
  let f : Hy (Slow θ) := seed B w p
  let U := (univ : Set ℝ)
  have fr (t : Hy ℝ) : AllJetAt β (fare B.P z t) f.frame t :=
    (s.slots t).fst
  have sh : B.All β 1 z U (fun _ => f.shadow) := by
    intro a _ x
    simpa only [one_mul] using! jet_snd (m.smooth x (.of_forall trivial)) a
  have mv : B.All β 1 z U (fun _ => B.move f.frame) := by
    intro a _ x
    have j : AllJetAt β (B.fee z x) (fun x : Sp => f.frame (x 0)) x :=
      AllJetAt.comp_centered (f := Axial.clock) (fr (x 0)) (by
        simpa only [map_sub] using! (Ride.centered_id (x := x) (β := β)).map Axial.clock)
    have t := (h.axle.moveL_jet β x).clm_apply j
    exact (jet_snd t a).congr (.of_forall (.of_forall fun _ => B.move_eq ..))

  have d1 : d ≤ H + 1000 - 1 := by rcases hd with rfl|rfl <;> linarith
  have d0 : d ≤ H + 1000 := by linarith
  have l := veil_light h.axle (U := U) isOpen_univ (match_light h.axle s m)
    (distant_of_away h.axle s.away_cusp)
  have soft : B.SoftOn β 1 z U d (fun _ => f.field) (fun _ => f.shadow) := by
    refine Light.soft ?_ h.axle isOpen_univ sh
    refine ((l.mono h.axle d0).add ((offset_light h mv).mono h.axle d1)).congr
      h.axle isOpen_univ ?_
    exact .of_forall fun _ _ => add_sub_right_comm ..
  have zero : Ev (0 ∈ U) := .of_forall trivial
  refine ⟨B.soft_test.mpr ?_, Board.timesScreen_test.mpr ?_⟩
  · exact ⟨fun _ hx => jet_slice (soft.flat _ zero _ hx), fun x _ => jet_slice (sh _ zero x),
      fun _ hx => jet_slice (soft.band _ zero _ hx),
      soft.lower.mono fun h => h 0 trivial⟩
  · simpa only [one_mul] using! fr

def seeds (B : Board θ) (w : Duo (Song θ)) (p : Duo RunList) :=
  fun i => seed B (w i) (p i)

private structure Indexed (B : Board θ) (page : Page) (z : ℂ)
    (w : Duo (Song θ)) (p : Duo RunList) : Prop where
  echo : B.SoftEcho z univ (fun i => (seeds B w p i).1)
  frame : Repeats z B.P univ (fun i => (seeds B w p i).frame)
  solo : Rig.Solo B ⟨0, z, seeds B w p, false⟩ (fun i => sung B (w i))
  read (i) : recover B page (seeds B w p i) (sung B (w i)) = (w i).u.uncurry

lemma sung_shift (h : Stage B) (w : Song θ) :
    sung B (Song.shift B.P 1 w) = (sung B w).shift B.P := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · funext t
    change B.M.primerDress B.τ (Song.shift _ _ w).u t =
      B.M.primerDress B.τ w.u (t + B.P)
    rw [h.stats.echo]
    simp
  · change (Song.shift _ _ w).slots = fun t => w.slots (t + B.P)
    simp

omit [Cusp.Engine] [Tracks] in
private lemma ground_echo {z : ℂ} {w : Duo (Ground R)} {P : ℝ}
    (h : Turns z w (fun i t => w i (t + P))) :
    Repeats z (tx P 0) univ (fun i => (w i).uncurry) := fun x _ => by
  simp only [Ground.uncurry_apply, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero]
  exact (h.apply _).apply _

omit [Cusp.Engine] [Tracks] in
lemma move_echo (a : B.Axle) {z : ℂ} {v : Duo (ℝ → Frame.Slot θ.a)}
    (h : Repeats z B.P univ v) :
    Repeats z (tx B.P 0) univ (fun i => B.move (v i)) :=
  fun x _ => by
    simp only [Board.move_eq, a.moveL_per x, Pi.add_apply, tx_zero]
    exact (h _ trivial).map (B.moveL x).toLinearMap

private lemma indexed [Cusp.EmitAPI] (h : Hall B page) {z : ℂ}
    {w : Duo (Song θ)} {p : Duo RunList}
    (hw : Turns z w (fun i => Song.shift B.P 1 (w i)))
    (hr : ∀ i, (w i).rates = 0)
    (hs : ∀ i, PrimerSongStats B.τ B.M (w i))
    (ht : ∀ i j, (w i).tape j = Page.long θ (p i j))
    (he : Repeats z 1 univ p) (hz : ‖z‖ = 1 ∨ p = 0)
    (hb : ∀ i j, Function.support (p i j) ⊆ Page.box B.venue) :
    Indexed B page z w p := by
  let v := fun i => sung B (w i)
  have ev : Turns z v (fun i => (v i).shift B.P) :=
    (hw.map (sung B)).congr (fun _ => rfl) (fun _ => sung_shift h.toStage _)
  have s : Repeats z B.P univ (fun i => (v i).q) := repeats_univ.mpr ev.snd.snd.snd
  have f : Repeats z B.P univ (fun i => (v i).frame) := s.fst
  have c (i) : chorus B page (sung B (w i)) (p i) = (songCusp B.τ (w i)).uncurry := by
    have e : long θ (rows page) = fun _ => B.τ.tape := funext fun _ => h.tape.symm
    have t : (w i).tape = long θ (p i) := funext (ht i)
    rw [chorus, e, songCusp, t, ← (hs i).dplay]
  refine ⟨⟨?_, ground_echo ev.snd.snd.fst⟩, f,
    ⟨rfl, hr, fun _ => rfl, fun _ => rfl, fun _ => rfl, s.snd, fun i => (hs i).motion.dlaw⟩, ?_⟩
  · have ee : Repeats z (tx B.P 0) univ (fun i => (songCusp B.τ (w i)).uncurry) := by
      simp only [← c]
      exact echo_dplay h.valid h.pos h.stats.well h.fed h.shift (fun _ => rfl) ev
        (he.fed_long hz h.hall.venue_pos hb) (he.long _)
    have eu : Repeats z (tx B.P 0) univ (fun i => (w i).u.uncurry) := by
      refine ground_echo (hw.snd.fst.congr (fun _ => rfl) ?_)
      intro i
      change (Song.shift _ _ (w i)).u = _
      simp
    have m := (eu.sub (glow_echo h.axle ee)).add (offset_echo h (move_echo h.axle f))
    exact fun x _ => m x trivial
  · intro i
    simp only [recover, seeds, seed, Slow.field, Slow.frame, Slow.pages, Slow.mk, c]
    abel

variable {o : Organ θ} {β : Budget} {z : Hy ℂ}
variable {w : Hy (Duo (Song θ))} {p : Hy (Duo RunList)}

private lemma seed_test (h : Hall B page) (hd : d = H ∨ d = H + 4)
    (hi : Ev (Indexed B page z w p))
    (hw : ∀ i, WInput β B.τ B.M.lo (w i) (fare B.P z))
    (hp : (B.pagesPair pin z).test β 1 p) :
    (B.slowPair pin z d).test β 1 (seeds B w p) := by
  have j i := seed_jets h.toStage (hw i) hd (p i)
  exact ⟨⟨fun i => (j i).1, hi.mono fun i => i.echo⟩,
    ⟨fun i => (j i).2, hi.mono fun i => i.frame⟩, hp⟩

lemma Recovery.song [Cusp.EmitAPI] (r : Recovery B page o) (h : Hall B page)
    (hz : B.Allowed pin z) (hd : d = H ∨ d = H + 4)
    (c : B.Chime pin z β w p) :
    ∃ v : Hy (Duo (Slow θ)), (B.slowPair pin z d).Ok β 1 v ∧
      Ev (∀ i, B.Shows (w i) (o.drun z 0 v i)) := by
  have hi : Ev (Indexed B page z w p) := by
    have t : Ev (∀ i, B.Tagged pin (p i)) :=
      eventually_all.mpr fun i => (c.ok.hi.1 i).2
    have s : Ev (∀ i, PrimerSongStats B.τ B.M (w i)) :=
      eventually_all.mpr fun i => (h.primed.song (c.input i)).1
    have u : Ev (pin = false → ‖z‖ = 1) :=
      ev_imp.mpr fun e => hz.unit (ev_const.mp e)
    filter_upwards [t, s, u, c.ok.hi.2, c.rates, c.shift, c.tape] with j t s u e r b a
    refine indexed h b r s a e ?_ (fun i => (t i).1)
    cases pin
    · exact .inl (u rfl)
    · exact .inr (funext fun i => (t i).2 rfl)
  have k : (B.slowPair pin z d).Ok β 1 (seeds B w p) := by
    refine ⟨seed_test h hd hi c.input c.ok.hi, ?_⟩
    filter_upwards [hi, c.single, c.ok.lo] with j hi s hp
    exact seed_test h hd (ev_const.mpr hi) s hp
  refine ⟨_, k, ?_⟩
  filter_upwards [hi, seen_insert hd (permit B hz) k r] with j hi g i
  have a : B.Reads
      (recover B page (seeds B w p i) (sung B (w i)), (w i).slots)
      (o.drun z 0 (seeds B w p) i) :=
    g _ hi.solo i
  rw [hi.read] at a
  exact a

omit [Tracks] in
lemma Recovery.field (r : Recovery B page o)
    (hz : B.Allowed pin z) (hd : d = H ∨ d = H + 4) {f : Hy (Duo TenField)}
    (h : (B.softPair z d univ).Ok β 1 (fun i => (f i, 0))) :
    ∃ v : Hy (Duo (Slow θ)), (B.slowPair pin z d).Ok β 1 v ∧
      Ev (∀ i, B.Reads (f i, 0) (o.drun z 0 v i)) := by
  let v : Hy (Duo (Slow θ)) := fun i => Slow.mk (f i, 0) 0 0
  have z0 := (B.slowPair_valid pin z d).zero (b := β) (A := 1)
  have k : (B.slowPair pin z d).Ok β 1 v := by
    refine ⟨⟨h.hi, z0.hi.2⟩, ?_⟩
    filter_upwards [h.lo, z0.lo] with _ h k
    exact ⟨h, k.2⟩
  refine ⟨_, k, ?_⟩
  filter_upwards [seen_insert hd (permit B hz) k r] with j g i
  have s : Rig.Solo B ⟨0, z, v, false⟩ (fun _ => 0) := by
    refine ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, Repeats.zero,
      fun _ t _ => ?_⟩
    rw [map_zero]
    exact hasDerivAt_const ..
  have e : recover B page (v i) 0 = f i := by
    change f i + glow B (chorus B page 0 0) - offset B (B.move 0) = _
    rw [chorus_zero, B.linear_move.map_zero, offset_zero, sub_zero]
    funext x
    simp [glow]
  rw [← e]
  exact g _ s i

end

/-! ## The decoder -/

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra Set Function Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Branching.EAlg SmoothBranching.EAlg
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Cusp.Fast

variable {θ : Turf} {B : Board θ} {page : Page}

def ink (B : Board θ) (s : Slow θ) (film : Lilt θ) :=
  s.field - s.shadow + glow B film.cusp + film.under

variable [Cusp.Engine]

/-- Reassemble the slow field from its film. -/
def joinField (B : Board θ) (s : Slow θ) (l : Lilt θ) :=
  (residue B + ink B s l.film) ∘ l.Z

def djoinField (B : Board θ) (l : Lilt θ) (s : Slow θ) (dl : Lilt θ) :=
  (ink B s (l.dfilm dl) -
    fun x => fderiv ℝ l.g (l.Y x) (dl.ξ x)) ∘ l.Z

/-! Linearity in the variation -/

private def dcusp (B : Board θ) (l : Lilt θ) : Lilt θ →ₗ[ℝ] TenField :=
  let f : Lilt θ →ₗ[ℝ] Cusp.Input θ := {
    toFun := B.dStem
    map_add' _ _ := Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl)
    map_smul' c _ := Prod.ext (smul_zero c).symm (Prod.ext (smul_zero c).symm rfl) }
  let p : Lilt θ →ₗ[ℝ] RunList := {
    toFun dl := (B.muteVar dl).tape
    map_add' a b := funext fun j => map_add (Page.long θ) (a.pages j) (b.pages j)
    map_smul' c a := funext fun j => map_smul (Page.long θ) c (a.pages j) }
  let G : Ground (Ten ℝ) →ₗ[ℝ] TenField := ⟨⟨Ground.uncurry, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let q := B.muted l
  G.comp ((((q.i.dplay₁ B.τ.cut B.P).flip q.tape).comp f) + (q.i.play B.τ.cut B.P).comp p)

private def djoinL (B : Board θ) (l : Lilt θ) : (Slow θ × Lilt θ) →ₗ[ℝ] TenField :=
  LinearMap.pi fun y =>
    let x := l.Z y
    let raw : Slow θ × Lilt θ →ₗ[ℝ] Ten ℝ :=
      (⟨⟨fun s => s.1.field x, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : Slow θ × Lilt θ →ₗ[ℝ] Ten ℝ)
      - ⟨⟨fun s => s.1.shadow x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let move : Slow θ × Lilt θ →ₗ[ℝ] Sp :=
      ⟨⟨fun s => s.2.ξ x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let c : Slow θ × Lilt θ →ₗ[ℝ] Ten ℝ :=
      ⟨⟨fun s => s.2.cusp (l.Y x), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let u : Slow θ × Lilt θ →ₗ[ℝ] Ten ℝ :=
      ⟨⟨fun s => s.2.under (l.Y x), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let walk (f : TenField) := (fderiv ℝ f (l.Y x)).toLinearMap.comp move
    raw + B.lamp x • (c + walk l.cusp) + (u + walk l.under) - walk l.g

/-- The final assembly step at first variation: recover cusp and field,
ignoring the cusp and field coordinates of the input variation. -/
def reload (B : Board θ) (l : Lilt θ) (a : Slow θ × Lilt θ) :=
  let dl := a.2
  let c := B.capsule.dcusp (B.muted l) (B.muteVar dl)
  let dc := Lilt.mk dl.slots dl.pages dl.ξ dl.ζ dl.under 0 c
  Lilt.mk dl.slots dl.pages dl.ξ dl.ζ dl.under (djoinField B l a.1 dc) c

theorem reload_linear (l : Lilt θ) : IsLinearMap ℝ (reload B l) := by
  let c := (dcusp B l).comp (LinearMap.snd ℝ (Slow θ) _)
  let pack (g : Slow θ × Lilt θ →ₗ[ℝ] TenField) : Slow θ × Lilt θ →ₗ[ℝ] Lilt θ := {
    toFun a := Lilt.mk a.2.slots a.2.pages a.2.ξ a.2.ζ a.2.under (g a) (c a)
    map_add' := by intros; rw [map_add, map_add]; rfl
    map_smul' := by intros; rw [map_smul, map_smul]; rfl }
  exact (pack ((djoinL B l).comp ((LinearMap.fst ..).prod (pack 0)))).isLinear

/-- Settings for the organ: rig and primitive page. -/
structure Console (B : Board θ) extends Rig B where
  page : Page

namespace Console

variable (k : Console B)

def l (s : Slow θ) :=
  let lay := Lilt.mk (k.slots.read s) (rows k.page + s.pages)
    (k.ξ.read s) (k.ζ.read s) (k.u.read s)
  let c := B.capsule.cusp (B.muted (lay 0 0))
  lay (joinField B s (lay 0 c)) c

def parts (z : ℂ) (s : Slow θ) (i : Bool) : Duo (Slow θ) →ₗ[ℝ] (Slow θ × Lilt θ) where
  toFun v := (v i, Lilt.mk (k.slots.linear z s v i) (v i).pages
    (k.ξ.linear z s v i) (k.ζ.linear z s v i) (k.u.linear z s v i) 0 0)
  map_add' v w := by
    simp only [map_add]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))
    exact (add_zero _).symm
  map_smul' c v := by
    simp only [map_smul]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))
    exact (smul_zero c).symm

def organ : Organ θ where
  run := k.l
  drun z s := LinearMap.pi fun i =>
    ((reload_linear (B := B) (k.l s)).mk' _).comp (k.parts z s i)

def d (q : Probe θ) := k.organ.drun q.z q.s q.v

lemma cusp (s) : B.capsule.cusp (B.muted (k.l s)) = (k.l s).cusp := rfl

lemma dcusp (q : Probe θ) (i) :
    B.capsule.dcusp (B.muted (k.l q.s)) (B.muteVar (k.d q i)) = (k.d q i).cusp := rfl

lemma stem (s) : B.stem (k.l s) = k.play s := rfl

lemma dstem (q) (i) : B.dStem (k.d q i) = k.dplay q i := rfl

lemma g (s) : (k.l s).g = joinField B s (k.l s) := rfl

lemma dg (q : Probe θ) (i) :
    (k.d q i).g = djoinField B (k.l q.s) (q.v i) (k.d q i) := rfl

lemma pages (s) : (k.l s).pages = rows k.page + s.pages := rfl

lemma dpages (q : Probe θ) (i) : (k.d q i).pages = (q.v i).pages := rfl

lemma film {s} (hi : LeftInverse (k.l s).Z (k.l s).Y) :
    (k.l s).film.g = residue B + ink B s (k.l s).film := by
  funext x
  change (k.l s).g ((k.l s).Y x) = _
  rw [k.g, joinField, comp_apply, hi]

lemma dfilm {q : Probe θ} (hi : LeftInverse (k.l q.s).Z (k.l q.s).Y) (i) :
    ((k.l q.s).dfilm (k.d q i)).g = ink B (q.v i) ((k.l q.s).dfilm (k.d q i)) := by
  funext x
  change (k.d q i).g ((k.l q.s).Y x) + _ = _
  rw [k.dg, djoinField, comp_apply, hi, Pi.sub_apply, sub_add_cancel]

lemma pages_zero : (k.l 0).pages = rows k.page := add_zero _

variable [Tracks]

structure Live : Prop extends Hall B k.page, k.Perfect

namespace Live

variable {k} (h : k.Live)
include h

lemma Y_zero : (k.l 0).Y = id :=
  (congrArg (id + ·) h.ξ_zero).trans (add_zero _)

lemma Z_zero : (k.l 0).Z = id :=
  (congrArg (id + ·) h.ζ_zero).trans (add_zero _)

lemma under_zero : (k.l 0).under = shade B := h.u0

variable [Cusp.LocatorAPI] [Cusp.TwistAPI] [Cusp.CastAPI]

lemma stem_zero : B.stem (k.l 0) = primer B := h.play_zero h.toStage

lemma cusp_zero : (k.l 0).cusp = chant B := by
  rw [← k.cusp]
  change ((B.stem _).play _ _ (long θ (k.l 0).pages)).uncurry = _
  rw [h.stem_zero, k.pages_zero]
  exact h.key

lemma g_zero : (k.l 0).g = base B := by
  rw [k.g, joinField, h.Z_zero, comp_id]
  change residue B +
    (0 - 0 + glow B ((k.l 0).cusp ∘ (k.l 0).Y) + (k.l 0).under ∘ (k.l 0).Y) = _
  rw [h.Y_zero, comp_id, comp_id, h.cusp_zero, h.under_zero, residue, veil]
  abel

lemma root : B.Root k.page (k.l 0) :=
  ⟨fun _ _ => congrFun h.g_zero _, congrArg Cusp.Input.q h.stem_zero,
    fun j => congrFun k.pages_zero j, h.ξ_zero, h.ζ_zero⟩

lemma lens : (B.stem (k.l 0)).lens (Cusp.focus θ) = B.τ.tip.lens (Cusp.focus θ) := by
  rw [h.stem_zero]
  exact h.stats.lens

lemma recovery : Recovery B k.page k.organ := by
  filter_upwards [h.restore] with q a
  intro v s i
  have e : B.dStem (k.d q i) = v i := a v s i
  have ec : (k.d q i).cusp = chorus B k.page (v i) (q.v i).pages := by
    rw [← k.dcusp]
    change ((B.stem (k.l q.s)).dplay (B.dStem (k.d q i)) _ _
      (long θ (k.l q.s).pages) (long θ (k.d q i).pages)).uncurry = _
    rw [e, s.base, h.stem_zero, k.pages_zero]
    rfl
  have eu : (k.d q i).under = (q.v i).shadow := by
    rw [← s.u, ← e]
    exact (Ground.uncurry_curry _).symm
  have m : (k.d q i).ξ = B.move (q.v i).frame := by
    rw [← s.f, ← e]
    exact k.ξ_d q i
  refine ⟨?_, congrArg Cusp.Input.q e⟩
  intro x hx
  change (k.d q i).g x = recover _ _ _ _ x
  rw [k.dg, s.base, djoinField, h.Z_zero, comp_id, Pi.sub_apply]

  have c := show ((k.l 0).dfilm (k.d q i)).cusp = along (k.l 0).Y (k.d q i).ξ
    (k.l 0).cusp (k.d q i).cusp from rfl
  have u := show ((k.l 0).dfilm (k.d q i)).under = along (k.l 0).Y (k.d q i).ξ
    (k.l 0).under (k.d q i).under from rfl
  simp only [ink, c, u, h.Y_zero, h.g_zero, h.cusp_zero, h.under_zero, ec, eu, m,
    recover, Pi.add_apply, Pi.sub_apply, glow, along, id_eq,
    offset_eq h.toStage _ hx, walk, smul_add]
  abel

end Live
end Console

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Decode
