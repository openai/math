module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.BH.RigNHingeWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.VSeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Hinge.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Reverse inversion and detuning

An explicit strategy to recover a leg: fly in reverse (in the virtual
seam) and project to initial position, keeping final transverse position.
Invert this projection on a small patch. We do this even for actual metrics,
not just for the limiting return.

For detuning use a critical *value* on the diagonal. The critical point
is found using pure Hessian inequalities, without a center curve.

* `Run` is the pair of metrics (background and actual). `raw` is a
  background-only run and `start` the particular one at the disk origin.
  `Port` is configuration data (two radii). `Patch` says the projection
  `Run.Q` is invertible on this patch, plus regularity. We have a leg
  `Port.L` there; key formula `Patch.gradient`.
* Convergence modes: `Low` (the limit has a patch, only low convergence);
  `Warm` (also the incoming runs have the same patch; get C¹ leg convergence
  using **only** low convergence of rays); `High` (background only;
  high convergence of rays, automatically entails `Warm` and high leg
  convergence).
* `Guard`: the leg is cushioned (Hessian bounds) and has the critical
  point. These conditions give the bare `Kit` with continuity and band
  lemmas. The test at the critical point has a zero exactly in the closed
  ray/unit frequency case there.
* At a `Base`, or the derived `Foundation`, we select both lenses and
  patches (in this order, the patch can depend on the region needed in
  the impulse comparison). The guard and bridge properties in the
  background family are summarized in `raw_guards` and `quiet`.

This file doesn't do the placement-limit analysis: how the patch,
Hessian, and guard respond to the kick, or how to prove face signs
and exponent conclusions for the detuning strategy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.BH

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set Function Metric
open scoped Topology _root_.ContDiff

/-! ## Compact windows of invertibility -/

section
open scoped FastInstances.Normed

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {r s : ℝ} {f : E → F}

/-- Window with source radius `r` and destination radius `s`. -/
structure Window (r s : ℝ) (f : E → F) : Prop where
  rpos : 0 < r
  spos : 0 < s
  inj : InjOn f (closedBall 0 r)
  invert : ∀ x ∈ closedBall 0 r, (fderiv ℝ f x).IsInvertible
  cover : closedBall 0 s ⊆ f '' ball 0 r

def select (r : ℝ) (f : E → F) := invFunOn f (closedBall 0 r)

namespace Window

variable {x : E} {y : F}

lemma left (h : Window r s f) (hx : x ∈ closedBall 0 r) :
    select r f (f x) = x :=
  h.inj.leftInvOn_invFunOn hx

lemma inside_right (h : Window r s f) (hy : y ∈ closedBall 0 s) :
    select r f y ∈ ball 0 r ∧ f (select r f y) = y := by
  obtain ⟨x, hx, rfl⟩ := h.cover hy
  rw [h.left (ball_subset_closedBall hx)]
  exact ⟨hx, rfl⟩

variable {ι : Type*} {l : Filter ι} {fi : ι → E → F}

lemma inverse [CompleteSpace E] {n : ℕ∞ω} (h : Window r s f)
    (hi : ∀ᶠ i in l, Window r s (fi i))
    (hn : 1 ≤ n) (hy : y ∈ closedBall 0 s)
    (ht : TendsCAt n l fi f (select r f y)) :
    TendsCAt n l (fun i => select r (fi i)) (select r f) y := by
  obtain ⟨hx, he⟩ := h.inside_right hy
  have hv := h.invert _ (ball_subset_closedBall hx)
  rw [← he]
  exact ht.inverse hn hv
    ((tendsto_fst.eventually hi).mp
      ((tendsto_snd.eventually (isOpen_ball.mem_nhds hx)).mono fun z hz h' =>
        h'.left (ball_subset_closedBall hz)))
    (mem_of_superset (isOpen_ball.mem_nhds hx) fun _ hz => h.left (ball_subset_closedBall hz))

lemma cd [CompleteSpace E] {n : ℕ∞ω} (h : Window r s f)
    (hn : 1 ≤ n) (hy : y ∈ closedBall 0 s)
    (hc : ContDiffAt ℝ n f (select r f y)) :
    ContDiffAt ℝ n (select r f) y :=
  (h.inverse (l := pure ()) (.of_forall fun _ => h) hn hy hc.tendsCAt).contDiffAt

private lemma image [CompleteSpace E] (ht : TendsCAt 1 l fi f x)
    (hi : (fderiv ℝ f x).IsInvertible) (hx : x ∈ ball 0 r) :
    ∀ᶠ z in l ×ˢ 𝓝 (f x), z.2 ∈ fi z.1 '' ball 0 r := by
  rw [← ht.map_eq le_rfl hi, eventually_map]
  filter_upwards [tendsto_snd.eventually (isOpen_ball.mem_nhds hx)] with z hz
  exact ⟨_, hz, rfl⟩

lemma exists_small [CompleteSpace E] (hc : ContDiffAt ℝ 1 f 0)
    (he : f 0 = 0) (hi : (fderiv ℝ f 0).IsInvertible) {S : Set E} (hS : S ∈ 𝓝 0) :
    ∃ r s, Window r s f ∧ closedBall 0 r ⊆ S := by
  have ht := hc.tendsCAt (l := pure ())
  obtain ⟨U, hU, hj⟩ := ht.eventually_injOn le_rfl hi
  have hT : Tendsto (fun x : E => ((), x)) (𝓝 0) (pure () ×ˢ 𝓝 0) :=
    tendsto_const_pure.prodMk tendsto_id
  have hv := hT.eventually (ht.eventually_invertible le_rfl hi)
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (inter_mem hS hU) hv)
  have hm := image ht hi (mem_ball_self hr)
  rw [he] at hm
  have : f '' ball 0 r ∈ 𝓝 (0 : F) :=
    (tendsto_const_pure.prodMk tendsto_id).eventually hm
  obtain ⟨s, hs, hs'⟩ := nhds_basis_closedBall.mem_iff.mp this
  refine ⟨r, s, ⟨hr, hs, ?_, fun x hx => (hr' hx).2, hs'⟩, fun _ hx => (hr' hx).1.1⟩
  have hinj : InjOn f U := hj.exists.choose_spec
  exact hinj.mono fun _ hx => (hr' hx).1.2

omit [NormedSpace ℝ F] in
private lemma apart {A : Type*} {l : Filter A} {u v : A → F} {a b : F}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) (hne : a ≠ b) :
    ∀ᶠ i in l, u i ≠ v i :=
  ((hu.sub hv).eventually_ne (sub_ne_zero.mpr hne)).mono fun _ => sub_ne_zero.mp

lemma persists [ProperSpace E] [ProperSpace F] (h : Window r s f)
    (ht : TendsCOn 1 l fi f (closedBall 0 r)) : ∀ᶠ i in l, Window r s (fi i) := by
  have hr := isCompact_closedBall (0 : E) r
  have hinj : ∀ᶠ i in l, ∀ p ∈ (closedBall 0 r ×ˢ closedBall 0 r),
      fi i p.1 = fi i p.2 → p.1 = p.2 := by
    refine (hr.prod hr).eventually_all ?_
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    dsimp only at hx hz
    have hx' := (tendsto_snd (f := l) (g := 𝓝 (x,z))).fst_nhds
    have hz' := (tendsto_snd (f := l) (g := 𝓝 (x,z))).snd_nhds
    by_cases he : f x = f z
    · obtain rfl := h.inj hx hz he
      obtain ⟨U, hu, he⟩ := (ht x hx).eventually_injOn le_rfl (h.invert x hx)
      filter_upwards [tendsto_fst.eventually he, hx'.eventually hu, hz'.eventually hu]
        with p hp hx hz using hp hx hz
    · exact (apart ((ht x hx).tendsto.comp (tendsto_fst.prodMk hx'))
        ((ht z hz).tendsto.comp (tendsto_fst.prodMk hz')) he).mono fun _ hp e => (hp e).elim
  have cov : ∀ᶠ i in l, ∀ y ∈ closedBall 0 s, y ∈ fi i '' ball 0 r := by
    refine (isCompact_closedBall ..).eventually_all fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := h.cover hy
    have hx' := ball_subset_closedBall hx
    exact image (ht x hx') (h.invert x hx') hx
  have inv : ∀ᶠ i in l, ∀ x ∈ closedBall 0 r, (fderiv ℝ (fi i) x).IsInvertible :=
    hr.eventually_all fun x hx => (ht x hx).eventually_invertible le_rfl (h.invert x hx)
  filter_upwards [hinj, cov, inv] with i hi hc hv
  exact ⟨h.rpos, h.spos, fun {x} hx {z} hz => hi (x,z) ⟨hx,hz⟩, hv, fun _ => hc _⟩

lemma selects [ProperSpace E] (h : Window r s f) (hi : ∀ᶠ i in l, Window r s (fi i))
    (ht : ∀ x ∈ closedBall 0 r,
      Tendsto (fun p => fi p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (f x)))
    {yi : ι → F} (hy : y ∈ ball 0 s) (hyi : Tendsto yi l (𝓝 y)) :
    Tendsto (fun i => select r (fi i) (yi i)) l (𝓝 (select r f y)) := by
  intro U hU
  rw [mem_map]
  have hr := isCompact_closedBall (0 : E) r
  have key : ∀ᶠ i in l, ∀ x ∈ closedBall 0 r, fi i x = yi i → x ∈ U := by
    refine hr.eventually_all fun x hx => ?_
    by_cases e : f x = y
    · rw [← e, h.left hx] at hU
      filter_upwards [tendsto_snd.eventually hU] with _ hz _ using hz
    · exact (apart (ht x hx) (hyi.comp tendsto_fst) e).mono fun _ hp he => (hp he).elim
  filter_upwards [hi, key, hyi.eventually (isOpen_ball.mem_nhds hy)] with i hi hk hy
  obtain ⟨hx, he⟩ := hi.inside_right (ball_subset_closedBall hy)
  exact hk _ (ball_subset_closedBall hx) he

end Window
end

/-! ## Reverse leg -/

open Bichar hiding Phase
open Hb Hinge Band
open scoped _root_.Matrix Matrix.Norms.Elementwise
sb_fix_matrix
open scoped FastInstances FastInstances.Elementwise Hinge.Fast

variable {X : Type}

/-- Experiment. -/
structure Run (d : Disk X) where
  g : Met
  G : Met

/-- Scheduling parameters for reverse inversion. -/
structure Port (d : Disk X) where
  r : ℝ
  s : ℝ

variable {d : Disk X}

def Disk.run (d : Disk X) (x : X) (G : Met) : Run d := ⟨d.g x, G⟩
def Disk.raw (d : Disk X) (x : X) : Run d := d.run x (d.g x)
def Disk.start (d : Disk X) : Run d := d.raw d.orig

variable (p : Port d) (r : Run d)

abbrev Run.hop := d.seam.hop r.g r.G
abbrev Run.back := d.seam.back r.g r.G
abbrev Run.hops := d.seam.Hops r.g r.G
abbrev Run.backs := d.seam.Backs r.g r.G

/-- Full reverse ray from unit-frequency terminal state. -/
def Run.Ray (t : Phase) := d.seam.reverse r.g r.G (d.seam.cut.ofChart t)

/-- Both endpoints as a function of terminal state. -/
def Run.Q (t : Phase) : Ends := ((r.back t).1, t.1.2)

/-- Terminal state as function of endpoints. -/
def Port.T := select p.r r.Q

/-- The leg function. -/
def Port.L (q : Ends) := (p.T r q).1.1

def Disk.hi (d : Disk X) : ℕ∞ω := ↑(d.J + 1 : ℕ)

def Port.tray := closedBall (0 : Phase) p.r

def Port.room := ball (0 : Ends) p.s

structure Stage : Prop where
  good : d.seam.Good
  height : 2 ≤ d.hi
  bg : Safe d r.g
  actual : Safe d r.G

/-- Regular leg patch for an experiment. -/
structure Patch : Prop extends Stage r where
  window : Window p.r p.s r.Q
  backs : ∀ t ∈ p.tray, r.backs t

lemma Run.cut (t) : d.seam.cut.chart (r.Ray t) = r.back t := rfl

lemma Run.pos (t) : d.seam.cut.coord (r.Ray t).1 = (r.Q t).1 := rfl

lemma Port.room_open : IsOpen p.room := isOpen_ball
lemma Port.tray_compact : IsCompact p.tray := isCompact_closedBall ..

variable {p r} {q : Ends} {t : Phase}

lemma Disk.one_hi (d : Disk X) : 1 ≤ d.hi := by
  unfold hi
  exact_mod_cast Nat.succ_pos _

lemma Disk.hi_le (d : Disk X) : d.hi ≤ ∞ := by
  rw [hi, ← WithTop.coe_natCast]
  exact WithTop.coe_le_coe.mpr le_top

lemma Safe.smooth {g : Met} (h : Safe d g) :
    d.seam.Smooth d.hi g := by
  apply VSeam.smooth d.one_hi d.hi_le
  intro x hx
  refine (h.cd x hx).of_le ?_
  rw [Disk.hi, ← Nat.cast_succ]
  exact_mod_cast le_max_right _ _

namespace Stage
variable (h : Stage r)
include h

lemma cd_back (ht : r.backs t) : ContDiffAt ℝ d.hi r.back t :=
  ht.cd_pass h.good h.bg.smooth h.actual.smooth

lemma cd_hop (ht : r.hops t) : ContDiffAt ℝ d.hi r.hop t :=
  ht.cd_hop h.good h.bg.smooth h.actual.smooth

lemma cd_Q (ht : r.backs t) : ContDiffAt ℝ d.hi r.Q t :=
  (h.cd_back ht).fst.prodMk contDiffAt_fst.snd

end Stage

namespace Patch
variable (h : Patch p r)
include h

lemma origin : (0 : Ends) ∈ p.room := mem_ball_self h.window.spos

lemma left (ht : t ∈ p.tray) : p.T r (r.Q t) = t := h.window.left ht

lemma right (hq : q ∈ p.room) : r.Q (p.T r q) = q :=
  (h.window.inside_right (ball_subset_closedBall hq)).2

lemma inside_ball (hq : q ∈ p.room) : p.T r q ∈ ball 0 p.r :=
  (h.window.inside_right (ball_subset_closedBall hq)).1

lemma inside (hq : q ∈ p.room) : p.T r q ∈ p.tray :=
  ball_subset_closedBall (h.inside_ball hq)

lemma backs_T (hq : q ∈ p.room) : r.backs (p.T r q) := h.backs _ (h.inside hq)

lemma cd_T (hq : q ∈ p.room) : ContDiffAt ℝ d.hi (p.T r) q :=
  h.window.cd d.one_hi (ball_subset_closedBall hq) (h.cd_Q (h.backs_T hq))

lemma cd_L (hq : q ∈ p.room) : ContDiffAt ℝ d.hi (p.L r) q :=
  (h.cd_T hq).fst.fst

private lemma section_eq (hq : q ∈ p.room) :
    LegAt r.hop (p.L r) q ∧ launch (p.L r) q = r.back (p.T r q) := by
  have hs := (h.cd_back (h.backs_T hq)).comp q (h.cd_T hq)
  have hf := h.cd_hop ((h.backs_T hq).hops h.good)
  refine (legAt_of_section (L := p.L r) (hs.of_le d.one_hi)
    (hf.of_le d.one_hi) ?_ ?_ ?_).imp_right fun he => he.eq_of_nhds
  · filter_upwards [p.room_open.mem_nhds hq] with z hz
    exact ((h.backs_T hz).hops h.good).contactAt h.good
  · filter_upwards [p.room_open.mem_nhds hq] with z hz
    have he := congrArg Prod.fst (h.right hz)
    exact he
  · filter_upwards [p.room_open.mem_nhds hq] with z hz
    have he : r.hop (r.back (p.T r z)) = _ := (h.backs_T hz).hop_back h.good
    rw [comp_apply, he]
    have hx := congrArg Prod.snd (h.right hz)
    exact Prod.ext rfl hx

lemma leg (hq : q ∈ p.room) : LegAt r.hop (p.L r) q := (h.section_eq hq).1

lemma launch_eq (hq : q ∈ p.room) :
    launch (p.L r) q = r.back (p.T r q) := (h.section_eq hq).2

lemma hops (hq : q ∈ p.room) : r.hops (launch (p.L r) q) := by
  rw [h.launch_eq hq]
  exact (h.backs_T hq).hops h.good

lemma land_eq (hq : q ∈ p.room) : land (p.L r) q = p.T r q := by
  rw [← (h.leg hq).eq, h.launch_eq hq]
  exact (h.backs_T hq).hop_back h.good

lemma position (hq : q ∈ p.room) :
    (r.Ray (p.T r q)).1 = d.seam.cut.space q.1 := by
  rw [← (h.good.cut.here (r.Ray (p.T r q)).1).eq, r.pos, h.right hq]

end Patch

abbrev State := Bichar.Phase
abbrev Cot := Ends →L[ℝ] ℝ

open ContinuousLinearMap in
/-- Reading the gradient from two momenta. -/
def Disk.cot (d : Disk X) : (V 3 × V 2) →L[ℝ] Cot :=
  let x : Ends →L[ℝ] V 3 := d.v.fromSection.comp (fst ..)
  let y : Ends →L[ℝ] V 2 := snd ..
  ((x.precomp ℝ).comp dotProductB).coprod ((y.precomp ℝ).comp dotProductB)

lemma Disk.cot_apply (d : Disk X) (a b) (v : Ends) :
    d.cot (a,b) v = a ⬝ᵥ d.v.fromSection v.1 + b ⬝ᵥ v.2 := rfl

lemma Patch.frequency (h : Patch p r) (hq : q ∈ p.room) :
    d.seam.cut.omega (r.Ray (p.T r q)) = lu (p.L r) q := by
  rw [← h.land_eq hq]
  exact (h.hops hq).omega_reverse_land h.good (h.leg hq)

lemma Patch.gradient (h : Patch p r) (hq : q ∈ p.room) :
    fderiv ℝ (p.L r) q = d.cot ((r.Ray (p.T r q)).2, (p.T r q).2) := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : d.seam.cut.Valid (r.Ray (p.T r q)) := (h.backs_T hq).valid
  have dot := hv.on_space v.1
  have de (x) : fderiv ℝ d.seam.cut.space x = d.v.fromSection := d.v.d_cut_space x
  rw [de, h.frequency hq, r.cut, ← h.launch_eq hq] at dot
  rw [Disk.cot_apply, dot, ← h.land_eq hq]
  exact sub_eq_iff_eq_add.mp (leg_formula (h.leg hq).pos.ne' v)

/-! ## Continuity -/

variable {ι κ : Type} {l : Filter ι} {l' : Filter κ}
  {ri : ι → Run d}

/-- Inputs given Lite and safety. The limiting reverse leg patch
works; persistence to nearby metrics is a separate condition. -/
structure Low (p : Port d) (l : Filter ι) (ri : ι → Run d) (r : Run d) : Prop where
  patch : Patch p r
  stage : ∀ᶠ i in l, Stage (ri i)
  bg : Lite l (fun i => (ri i).g) r.g d.seam.U
  lite : Lite l (fun i => (ri i).G) r.G d.seam.U

structure Warm (p : Port d) (l : Filter ι) (ri : ι → Run d) (r : Run d) : Prop
    extends Low p l ri r where
  patches : ∀ᶠ i in l, Patch p (ri i)

lemma lite_reindex {U gi g} (h : Lite l gi g U) {σ : κ → ι} (hσ : Tendsto σ l' l) :
    Lite l' (gi ∘ σ) g U := by
  exact
    { op := h.op
      regular := h.regular
      eventually_regular := fun z hz =>
        ((hσ.comp tendsto_fst).prodMk tendsto_snd).eventually (h.eventually_regular z hz)
      metric := h.metric.reindex hσ
      lives := fun z hz => ((hσ.comp tendsto_fst).prodMk tendsto_snd).eventually (h.lives z hz)
      flow := h.flow.reindex hσ }

namespace Low
variable (h : Low p l ri r)
include h

lemma reindex {σ : κ → ι} (hσ : Tendsto σ l' l) : Low p l' (ri ∘ σ) r :=
  ⟨h.patch, hσ.eventually h.stage, lite_reindex h.bg hσ, lite_reindex h.lite hσ⟩

variable {ti : ι → Phase} (ht : t ∈ p.tray) (hti : Tendsto ti l (𝓝 t))

section
include ht hti

lemma back : Tendsto (fun i => (ri i).back (ti i)) l (𝓝 (r.back t)) ∧
    ∀ᶠ i in l, (ri i).backs (ti i) :=
  (h.patch.backs _ ht).tends_pass h.patch.good
    (VSeam.follows h.bg) (VSeam.follows h.lite) hti

lemma Q : Tendsto (fun i => (ri i).Q (ti i)) l (𝓝 (r.Q t)) :=
  (h.back ht hti).1.fst_nhds.prodMk_nhds hti.fst_nhds.snd_nhds

lemma ray : Tendsto (fun i => (ri i).Ray (ti i)) l (𝓝 (r.Ray t)) :=
  ((h.patch.backs _ ht).goes.tends_go
    (VSeam.follows h.bg) (VSeam.follows h.lite)
    ((h.patch.good.cut.there _).cd_ofChart.continuousAt.tendsto.comp hti)).1

end

lemma persists (ht : TendsCOn 1 l (fun i => (ri i).Q) r.Q p.tray) :
    Warm p l ri r := by
  refine ⟨h, ?_⟩
  have backs : ∀ᶠ i in l, ∀ t ∈ p.tray, (ri i).backs t := by
    refine p.tray_compact.eventually_all fun t hmem => ?_
    exact ((h.reindex tendsto_fst).back hmem tendsto_snd).2
  filter_upwards [h.stage, h.patch.window.persists ht, backs] with i hs hw hb
  exact ⟨hs, hw, hb⟩
end Low

lemma tends_one {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {fi : ι → E → F} {f : E → F} {x : E}
    (hc : ContDiffAt ℝ 1 f x)
    (hi : ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ 1 (fi z.1) z.2)
    (ht : Tendsto (fun z => fi z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f x)))
    (hd : Tendsto (fun z => fderiv ℝ (fi z.1) z.2) (l ×ˢ 𝓝 x) (𝓝 (fderiv ℝ f x))) :
    TendsCAt 1 l fi f x := by
  have hp := hc.eventually (by decide)
  have hfd : TendsCAt 0 l (fun i => fderiv ℝ (fi i)) (fderiv ℝ f) x :=
    .zero hd (hi.mono fun _ hz => hz.continuousAt_fderiv one_ne_zero)
      (hp.mono fun _ hz => hz.continuousAt_fderiv one_ne_zero)
  simpa only [Nat.cast_zero, zero_add] using
    TendsCAt.succ (N := 0) ht (hi.mono fun _ hz => hz.differentiableAt one_ne_zero)
      (hp.mono fun _ hz => hz.differentiableAt one_ne_zero) (by rwa [Nat.cast_zero])

namespace Warm
variable (h : Warm p l ri r)
include h

lemma reindex {σ : κ → ι} (hσ : Tendsto σ l' l) : Warm p l' (ri ∘ σ) r :=
  ⟨h.toLow.reindex hσ, hσ.eventually h.patches⟩

section
variable {qi : ι → Ends} (hq : q ∈ p.room) (hqi : Tendsto qi l (𝓝 q))
include hq hqi

lemma terminal : Tendsto (fun i => p.T (ri i) (qi i)) l (𝓝 (p.T r q)) :=
  h.patch.window.selects (h.patches.mono fun _ hi => hi.window)
    (fun _ ht => (h.toLow.reindex tendsto_fst).Q ht tendsto_snd) hq hqi

lemma value : Tendsto (fun i => p.L (ri i) (qi i)) l (𝓝 (p.L r q)) :=
  (h.terminal hq hqi).fst_nhds.fst_nhds

lemma gradient : Tendsto (fun i => fderiv ℝ (p.L (ri i)) (qi i)) l
    (𝓝 (fderiv ℝ (p.L r) q)) := by
  have ht := h.terminal hq hqi
  have hr := h.ray (h.patch.inside hq) ht
  rw [h.patch.gradient hq]
  refine ((d.cot.continuous.tendsto _).comp (hr.snd_nhds.prodMk_nhds ht.snd_nhds)).congr' ?_
  filter_upwards [h.patches, hqi.eventually (p.room_open.mem_nhds hq)] with i hi hz
  exact (hi.gradient hz).symm

lemma launch_tends : Tendsto (fun i => launch (p.L (ri i)) (qi i)) l
    (𝓝 (launch (p.L r) q)) := by
  rw [h.patch.launch_eq hq]
  refine (h.back (h.patch.inside hq) (h.terminal hq hqi)).1.congr' ?_
  filter_upwards [h.patches, hqi.eventually (p.room_open.mem_nhds hq)] with i hi hz
  exact (hi.launch_eq hz).symm
end

lemma leg : TendsCOn 1 l (fun i => p.L (ri i)) (p.L r) p.room := by
  intro q hq
  have h' := h.reindex (tendsto_fst (g := 𝓝 q))
  refine tends_one (h.patch.leg hq).cd ?_ (h'.value hq tendsto_snd) (h'.gradient hq tendsto_snd)
  filter_upwards [h'.patches, tendsto_snd.eventually (p.room_open.mem_nhds hq)] with z hz hmem
  exact (hz.leg hmem).cd
end Warm

/-- With high convergence (background). -/
structure High (p : Port d) (l : Filter ι) (ri : ι → Run d) (r : Run d) : Prop
    extends Low p l ri r where
  g : d.seam.High d.hi l (fun i => (ri i).g) r.g
  G : d.seam.High d.hi l (fun i => (ri i).G) r.G

namespace High
variable (h : High p l ri r)
include h

lemma high_Q : TendsCOn d.hi l (fun i => (ri i).Q) r.Q p.tray := fun _ ht =>
  ((h.patch.backs _ ht).high_pass h.patch.good h.g h.G).fst.prodMk tendsCAt_fst.snd

lemma high_ray : TendsCOn d.hi l (fun i => (ri i).Ray) r.Ray p.tray := by
  intro t ht
  have hb := h.patch.backs t ht
  exact ((hb.based.high_state h.patch.good h.g).andThen (h.G.ray hb.step)).andThen
    (h.g.ray hb.facing.fwd)

lemma warm : Warm p l ri r := h.persists (h.high_Q.of_le d.one_hi)

lemma high_T : TendsCOn d.hi l (fun i => p.T (ri i)) (p.T r) p.room := fun _ hq =>
  h.patch.window.inverse (h.warm.patches.mono fun _ hi => hi.window)
    d.one_hi (ball_subset_closedBall hq) (h.high_Q _ (h.patch.inside hq))

lemma high_L : TendsCOn d.hi l (fun i => p.L (ri i)) (p.L r) p.room :=
  fun _ hq => (h.high_T _ hq).fst.fst
end High

/-! ## Guard and detuning test -/

section
variable (p : Port d) (K R : ℝ) (r : Run d)

def Port.z := foot R (p.L r)
def Port.test := gap (p.L r) (p.z R r)
def Port.diag := stitch (p.z R r)
def Port.send := launch (p.L r) (p.diag R r)

def Port.roll : Roll where
  g := r.g
  G := r.G
  L := p.L r
  z := p.z R r
  e := d.seam.seam r.g (p.send R r)

/-- Internal conditions defining a guarded experiment. -/
structure Guard : Prop extends Patch p r where
  width : R ≤ p.s
  cush : Cushioned K R (p.L r)
  rest : Rest R (p.L r)

def Port.kit (ρ : ℝ) : Kit where
  test g G := p.test R ⟨g,G⟩
  roll g G := p.roll R ⟨g,G⟩
  guard g G := Guard p K R ⟨g,G⟩
  ρ := ρ

end

variable {K R ρ δ : ℝ}

namespace Guard
variable (h : Guard p K R r)
include h

lemma small : ‖p.z R r‖ < R :=
  h.rest.small.trans_lt (half_lt_self h.cush.radius)

lemma room : p.diag R r ∈ p.room := by
  apply mem_ball_zero_iff.mpr
  rw [Port.diag, norm_stitch]
  exact h.small.trans_le h.width

lemma box (hρ : ρ ≤ R/2) (hq : q ∈ (p.roll R r).box ρ) : ‖q‖ < R := by
  apply lt_of_le_of_lt (norm_le_norm_sub_add _ (p.diag R r))
  rw [← dist_eq_norm, Port.diag, norm_stitch]
  have hd : dist q (p.diag R r) < R/2 := lt_of_lt_of_le hq hρ
  exact (add_lt_add_of_lt_of_le hd h.rest.small).trans_le (add_halves R).le

lemma box_room (hρ : ρ ≤ R/2) : (p.roll R r).box ρ ⊆ p.room :=
  fun _ hq => mem_ball_zero_iff.mpr ((h.box hρ hq).trans_le h.width)

lemma hit (hz : p.test R r = 0) :
    land (p.L r) (p.diag R r) = p.send R r ∧ lu (p.L r) (p.diag R r) = 1 :=
  (return_iff (h.leg h.room).pos.ne').mp ⟨hz, h.rest.critical⟩

lemma fixed (hz : p.test R r = 0) : UnitFixed r.hop (p.send R r) :=
  VSeam.leg_unitFixed (h.leg h.room) (h.hit hz).1 (h.hit hz).2

lemma ok (hz : p.test R r = 0) (hρ : ρ ≤ R/2)
    (ha : ‖(p.send R r).2‖ ≤ δ)
    (pin : ∃ c, (p.roll R r).pinned d.seam c) :
    OK K δ ρ d.seam (p.roll R r) := by
  obtain ⟨S, hs⟩ := h.cush.stiff
  exact ⟨pin, rfl, (h.hit hz).1, (h.hit hz).2, ha,
    fun _ hq => h.leg (h.box_room hρ hq),
    fun _ hq => h.hops (h.box_room hρ hq),
    fun _ hq => h.cush.cd _ (h.box hρ hq),
    fun _ hq => (hs _ (h.box hρ hq)).norm,
    fun _ hq => (hs _ (h.box hρ hq)).axial,
    S, (hs 0 (by rw [norm_zero]; exact h.cush.radius)).bound,
    fun _ hq => (hs _ (h.box hρ hq)).pos⟩

lemma eq_foot {a} (ha : ‖a‖ < R)
    (he : residual (p.L r) (stitch a) = 0) : p.z R r = a := by
  have hh := h.cush.error h.rest ha
  rw [he, norm_zero, mul_zero] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

end Guard

lemma Warm.res_norm (hw : Warm p l ri r) (a) (ha : stitch a ∈ p.room)
    (he : residual (p.L r) (stitch a) = 0) (M : ℝ) :
    Tendsto (fun i => M * ‖residual (p.L (ri i)) (stitch a)‖) l (𝓝 0) := by
  have ht : Tendsto (fun i => residual (p.L (ri i)) (stitch a)) l
      (𝓝 (residual (p.L r) (stitch a))) :=
    ((onDiagonal.continuous.tendsto _).comp (hw.gradient ha tendsto_const_nhds)).sub
      tendsto_const_nhds
  rw [he] at ht
  have hm := ht.norm.const_mul M
  rwa [norm_zero, mul_zero] at hm

lemma Warm.guards (hw : Warm p l ri r) (hs : R ≤ p.s) (hR : 0 < R)
    (he : residual (p.L r) (stitch 0) = 0)
    (hc : ∀ᶠ i in l, Cushioned K R (p.L (ri i))) : ∀ᶠ i in l, Guard p K R (ri i) := by
  have ht := hw.res_norm 0 (by rw [stitch.map_zero]; exact hw.patch.origin) he (2*K)
  filter_upwards [hw.patches, hc, ht.eventually_lt_const (half_pos hR)] with i hp hc ht
  exact ⟨hp, hs, hc, hc.rest (a := 0) (by rwa [norm_zero, zero_add])⟩

section
variable (hw : Warm p l ri r) (h : Guard p K R r) (hi : ∀ᶠ i in l, Guard p K R (ri i))
include hw h hi

lemma tends_z : Tendsto (fun i => p.z R (ri i)) l (𝓝 (p.z R r)) := by
  have ht := hw.res_norm (p.z R r) h.room h.rest.critical K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (hi.mono fun _ hc => hc.cush.error hc.rest h.small) ht

lemma tends_diag : Tendsto (fun i => p.diag R (ri i)) l (𝓝 (p.diag R r)) :=
  (stitch.continuous.tendsto _).comp (tends_z hw h hi)

lemma tends_send : Tendsto (fun i => p.send R (ri i)) l (𝓝 (p.send R r)) :=
  hw.launch_tends h.room (tends_diag hw h hi)

lemma tends_roll (hρ : ρ ≤ R/2) :
    Tendsto (fun i => p.test R (ri i)) l (𝓝 (p.test R r)) ∧
    Band.Tends l ρ d.seam (fun i => p.roll R (ri i)) (p.roll R r) ∧
    Tendsto (fun i => (p.roll R (ri i)).e) l (𝓝 (p.roll R r).e) := by
  have hz := tends_z hw h hi
  exact ⟨(hw.value h.room (tends_diag hw h hi)).sub hz.fst_nhds,
    ⟨hw.bg, hw.lite, hw.leg.mono (h.box_room hρ), hz⟩,
    (h.hops h.room).based.tends_seam h.good (VSeam.follows hw.bg) (tends_send hw h hi)⟩

end

lemma Port.works (p : Port d) (K : ℝ) (hρ : ρ ≤ R/2) :
    Works d (p.kit K R ρ) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro ι l g G g₀ G₀ h hi hb hl
  change Guard p K R ⟨g₀,G₀⟩ at h
  change ∀ᶠ i in l, Guard p K R ⟨g i, G i⟩ at hi
  have hw : Warm p l (fun i => ⟨g i, G i⟩) ⟨g₀,G₀⟩ :=
    ⟨⟨h.toPatch, hi.mono fun _ h => h.toStage, hb, hl⟩, hi.mono fun _ h => h.toPatch⟩
  exact tends_roll hw h hi hρ

/-! ## The background -/

def Disk.center (d : Disk X) (x : X) : ℝ → Phase :=
  d.seam.central (d.g x) (d.c x)

def Disk.spot (d : Disk X) (x : X) : Phase := d.center x 0

lemma Disk.spot_eq (d : Disk X) (x : X) :
    d.spot x = d.seam.chart (d.g x) (d.e x) := rfl

lemma Disk.pos_spot (d : Disk X) (x : X) :
    (d.spot x).1 = d.v.cut.coord (sp (d.site x)) := by
  rw [Disk.site, sp_tx]
  rfl

lemma Base.orig {P : X → Prop} (h : Base d) (hp : ∀ᶠ x in d.l, P x) : P d.orig :=
  eventually_pure.mp (hp.filter_mono h.central)

lemma Base.valid (h : Base d) : (d.c d.orig).Valid d.P (d.g d.orig) := h.orig h.cells

/-- Remember alignment of the cut and the full-momentum return
at the virtual origin. -/
structure Foundation (d : Disk X) : Prop extends Base d where
  aligned : Aligned (d.g d.orig) (ray (d.g d.orig) 0 (d.e d.orig) d.τ) d.v
  good : d.seam.Good
  spot : d.spot d.orig = 0
  facing : d.seam.Facing (d.g d.orig) (d.e d.orig)
  hops : d.start.hops 0
  unit : UnitFixed d.start.hop 0

lemma Base.foundation [BridgeAPI] [SectionAPI] (h : Base d) : Foundation d := by
  obtain ⟨_, _, _, hinge⟩ := h.hinge
  have a := hinge.aligned
  have ht : d.τ ∈ uIcc 0 d.P := Icc_subset_uIcc (Ioo_subset_Icc_self hinge.inside)
  have g : d.seam.Good :=
    ⟨h.op, h.echo, global_cut a.seat, d.v.cd_cut_coord, d.v.cd_cut_space, h.valid.pos⟩
  have f : d.seam.Facing (d.g d.orig) (d.e d.orig) := ⟨h.through.sub ht, a.valid⟩
  have z : d.seam.chart (d.g d.orig) (d.e d.orig) = 0 := a.center
  have ret := f.fixed g h.through (h.valid.bridge h.zero).fixed
  rw [z] at ret
  exact ⟨h, a, g, z, f, ret.1, ret.2⟩

namespace Foundation
variable (h : Foundation d)
include h

lemma site : d.site d.orig = d.v.x := by
  rw [Disk.site, ← h.aligned.pos, Disk.τ, tx_sp]

lemma height : 2 ≤ d.hi := by
  rw [Disk.hi]
  exact_mod_cast h.depth.trans (Nat.le_succ _)

lemma stage : ∀ᶠ x in d.l, Stage (d.raw x) :=
  h.safe.mono fun _ hs => ⟨h.good, h.height, hs, hs⟩

lemma start : Stage d.start := h.orig h.stage

lemma regular : ∀ z ∈ d.U, ∀ᶠ y in d.l ×ˢ 𝓝 z, Regular (d.g y.1) y.2 :=
  fun _ hz => ((tendsto_fst.eventually h.safe).and
    (tendsto_snd.eventually (h.op.mem_nhds hz))).mono fun _ ⟨hs,hz⟩ => hs.reg _ hz

lemma metrics : TendsCOn (d.hi + 1) d.l d.g (d.g d.orig) d.U := by
  rw [Disk.hi, ← Nat.cast_succ]
  exact h.tends

lemma lite : Lite d.l d.g (d.g d.orig) d.seam.U := by
  have aux (a) (ha : a ∈ throughSet (d.g d.orig) d.U) :=
    (Through.lives ha).tends d.one_hi (d.hi_le.trans_lt (by decide)).ne
      (fun u hu => h.metrics _ (Through.mem ha u hu))
      (fun u hu => h.regular _ (Through.mem ha u hu))
  exact ⟨⟨h.op, (h.orig h.safe).reg, h.regular, h.metrics.of_le bot_le⟩,
    fun a ha => (aux a ha).2, fun a ha => (aux a ha).1.of_le bot_le⟩

lemma follows : d.seam.Follows d.l d.g (d.g d.orig) := VSeam.follows h.lite

lemma high : d.seam.High d.hi d.l d.g (d.g d.orig) :=
  VSeam.high h.good d.one_hi d.hi_le h.metrics (h.safe.mono fun _ hs => hs.reg)

lemma tends_e : Tendsto d.e d.l (𝓝 (d.e d.orig)) := h.dir.tendsto_apply tendsto_const_nhds

lemma tends_site : Tendsto d.site d.l (𝓝 d.v.x) := by
  have ht := (h.follows h.facing.fwd h.tends_e).1
  rw [← h.site]
  exact ((txCLE 3).continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds ht.fst_nhds)

lemma faces : ∀ᶠ x in d.l, d.seam.Facing (d.g x) (d.e x) :=
  (h.facing.tends_chart h.follows h.tends_e).2

lemma spot_tends : Tendsto d.spot d.l (𝓝 0) := by
  rw [← h.spot]
  exact (h.facing.tends_chart h.follows h.tends_e).1

lemma backs : d.start.backs 0 := by
  have hb : d.start.backs (d.start.hop 0) := h.hops.backs h.good
  rwa [h.unit.1] at hb

end Foundation

lemma Run.Q_hop (good : d.seam.Good) (ht : r.hops t) :
    r.Q (r.hop t) = joint r.hop t := by
  have e : r.back (r.hop t) = t := ht.back_hop good
  rw [Q, e, joint]

lemma Run.fixed_back (good : d.seam.Good) (ht : r.hops t) (hu : UnitFixed r.hop t) :
    r.back t = t := by
  have e : r.back (r.hop t) = t := ht.back_hop good
  rwa [hu.1] at e

lemma Run.fixed_ray (good : d.seam.Good) (ht : r.hops t) (hu : UnitFixed r.hop t) :
    r.Ray t = d.seam.cut.ofChart t := by
  have e := (ht.passes.unitFixed_iff good).mp hu
  have ht' := ht.passes.step.lives.back
  rw [e] at ht'
  change d.seam.fwd r.g (ray r.G d.seam.p (d.seam.state r.g t) 0) = _
  rw [ht', ht.based.fwd_state]

namespace Foundation
variable (h : Foundation d)
include h

lemma back_zero : d.start.back 0 = 0 := Run.fixed_back h.good h.hops h.unit

lemma ray_zero : d.start.Ray 0 = d.seam.cut.ofChart 0 := Run.fixed_ray h.good h.hops h.unit

lemma Q_zero : d.start.Q 0 = 0 := by rw [Run.Q, h.back_zero]; rfl

lemma leg_base :
    ∃ Λ > (0 : ℝ), d.rate ∈ Icc Λ (2 * Λ) ∧
    ∃ L, LegAt d.start.hop L 0 ∧ launch L 0 = 0 ∧ Strong Λ d.P (form L 0) := by
  obtain ⟨Λ, hp, hr, hinge⟩ := h.hinge
  obtain ⟨L, hl, he, hs⟩ := hinge.leg
  have ht : d.seam.Hops d.start.g d.start.g (launch L 0) := he.symm ▸ h.hops
  exact ⟨Λ, hp, hr, L, ht.leg h.good h.start.bg.per hl, he, hs⟩

lemma cd_Q : ContDiffAt ℝ 1 d.start.Q 0 :=
  (h.start.cd_Q h.backs).of_le d.one_hi

lemma invert : (fderiv ℝ d.start.Q 0).IsInvertible := by
  obtain ⟨_, _, _, L, hl, e, _⟩ := h.leg_base
  have eq : d.start.Q ∘ d.start.hop =ᶠ[𝓝 0] joint d.start.hop :=
    (h.hops.eventually h.good).mono fun _ => Run.Q_hop h.good
  have dc := hl.cd_map
  have hi := hl.invertible
  rw [e] at dc hi
  rw [← eq.fderiv_eq, fderiv_comp _ _ (dc.differentiableAt one_ne_zero), h.unit.1] at hi
  · let M := (fderiv ℝ d.start.Q 0).toLinearMap
    have hs : Surjective M := by
      intro y
      obtain ⟨x,hx⟩ := hi.surjective y
      exact ⟨_, hx⟩
    exact ⟨(LinearEquiv.ofBijective M
      ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩).toContinuousLinearEquiv, rfl⟩
  · rw [h.unit.1]
    exact h.cd_Q.differentiableAt one_ne_zero

lemma high_near {x : ι → X} (hp : Patch p d.start) (hx : Tendsto x l d.l) :
    High p l (d.raw ∘ x) d.start := by
  have hl := lite_reindex h.lite hx
  have ht : d.seam.High d.hi l (d.g ∘ x) d.start.g :=
    ⟨d.hi_le, fun hr => (h.high.ray hr).reindex hx⟩
  exact ⟨⟨hp, hx.eventually h.stage, hl, hl⟩, ht, ht⟩

/-- Open a regular patch with uniform reverse span. -/
lemma open_port {H : Set State} (hH : H ∈ 𝓝 (d.seam.cut.ofChart 0)) :
    ∃ p, Patch p d.start ∧ MapsTo d.start.Ray p.tray H := by
  have ct : ContinuousAt d.start.Ray 0 :=
    ((h.backs.goes.cd_go h.start.bg.smooth h.start.actual.smooth).continuousAt).comp
      (h.good.cut.there _).cd_ofChart.continuousAt
  rw [← h.ray_zero] at hH
  obtain ⟨r, s, hw, hs⟩ := Window.exists_small h.cd_Q h.Q_zero h.invert
    (inter_mem (h.backs.eventually h.good) (ct hH))
  exact ⟨⟨r,s⟩, ⟨h.start, hw, fun _ ht => (hs ht).1⟩, fun _ ht => (hs ht).2⟩

end Foundation

lemma Patch.launch_joint (h : Patch p r) (ht : r.hops t)
    (hq : q ∈ p.room) (hend : r.hop t ∈ p.tray) (he : joint r.hop t = q) :
    launch (p.L r) q = t := by
  have ht' := h.left hend
  rw [Run.Q_hop h.good ht, he] at ht'
  rw [h.launch_eq hq, ht']
  exact ht.back_hop h.good

lemma Patch.critical (h : Patch p r) (ht : r.hops t) (hu : UnitFixed r.hop t)
    (hq : stitch t.1 ∈ p.room) (htray : t ∈ p.tray) :
    launch (p.L r) (stitch t.1) = t ∧ gap (p.L r) t.1 = 0 ∧
      residual (p.L r) (stitch t.1) = 0 := by
  have e : joint r.hop t = stitch t.1 := by rw [joint, hu.1]; rfl
  have hl := h.leg hq
  have he := h.launch_joint ht hq (by rw [hu.1]; exact htray) e
  have hf : land (p.L r) (stitch t.1) = t := by rw [← hl.eq, he, hu.1]
  refine ⟨he, (return_iff hl.pos.ne').mpr ⟨hf.trans he.symm, ?_⟩⟩
  rw [← h.frequency hq, ← h.land_eq hq, hf, Run.fixed_ray h.good ht hu,
    (h.good.cut.there _).omega]

namespace Foundation
variable (h : Foundation d) (hp : Patch p d.start)
include h hp

lemma launch_zero :
    launch (p.L d.start) 0 = 0 ∧ residual (p.L d.start) (stitch 0) = 0 :=
  let hd := hp.critical h.hops h.unit hp.origin (mem_closedBall_self hp.window.rpos.le)
  ⟨hd.1, hd.2.2⟩

lemma terminal_zero : p.T d.start 0 = 0 :=
  (congrArg (p.T d.start) h.Q_zero.symm).trans (hp.left (mem_closedBall_self hp.window.rpos.le))

/-- Transfer any initial leg in the hypothesis to this port. -/
lemma form_eq {L} (hl : LegAt d.start.hop L 0) (he : launch L 0 = 0) :
    form (p.L d.start) 0 = form L 0 := by
  have hv := (hp.leg hp.origin).left
  rw [(h.launch_zero hp).1, ← he] at hv
  have eq : p.L d.start =ᶠ[𝓝 0] L := by
    filter_upwards [hl.cd_launch.continuousAt.eventually hv, hl.eventually,
      (hp.leg hp.origin).eventually] with q he hl hr
    rw [hl.joint_eq] at he
    have e := hr.eq.symm
    rw [he, hl.eq] at e
    exact congrArg (fun x => x.1.1) e
  exact (eq.fderiv (𝕜 := ℝ)).fderiv_eq

end Foundation

def Port.H (p : Port d) : Form := form (p.L d.start) 0

lemma Foundation.lenses [Profile.ImpulseDesign] (h : Foundation d)
    {s : Set (V 3)} {w : V 3} (hu : rad w = 1) (hs : w ∈ interior s) (ha : w 0 < 0) :
    ∃ lens : ℝ → Profile,
      (∀ᶠ x in 𝓝 d.rate, ∀ p : Port d,
        Patch p d.start → Installed d.P x p.H (lens x)) ∧
      ∃ I ∈ 𝓝 d.rate, Profile.Family lens I ∧ ∀ x ∈ I, (lens x).Support s := by
  obtain ⟨_, hΛ, hr, _, hl, he, strong⟩ := h.leg_base
  have hj := jacobi hl he h.unit ((h.start.cd_hop h.hops).of_le h.height)
  obtain ⟨lens, hv, hi⟩ := strong.lenses hj.sym hj.injective_B h.valid.pos hΛ hr hu hs ha
  refine ⟨lens, ?_, hi⟩
  filter_upwards [hv] with x hx p hp
  rwa [Port.H, h.form_eq hp hl he]

lemma High.form_tends (h : High p l ri r) (hq : q ∈ p.room) :
    Tendsto (fun z => form (p.L (ri z.1)) z.2) (l ×ˢ 𝓝 q) (𝓝 (form (p.L r) q)) :=
  ((h.high_L _ hq).fderiv_right (m := 1) h.patch.height).tendsto_fderiv le_rfl

lemma Warm.guards_of_stiff (hf : Foundation d) (h : Warm p l ri d.start)
    (hk : 0 < K) (hs : R ≤ p.s) (hr : 0 < R) {S}
    (hi : ∀ᶠ i in l, ∀ q, ‖q‖ < R → Stiff K S (form (p.L (ri i)) q)) :
    ∀ᶠ i in l, Guard p K R (ri i) := by
  apply h.guards hs hr (hf.launch_zero h.patch).2
  filter_upwards [h.patches, hi] with i hp hi
  exact ⟨hk, hr, fun q hq =>
    (hp.cd_L (mem_ball_zero_iff.mpr (hq.trans_le hs))).of_le hf.height, S, hi⟩

namespace Foundation
variable (h : Foundation d)
include h

lemma raw_guards (hp : Patch p d.start) {S} (hs : Spring S p.H) :
    ∀ᶠ K in atTop, ∀ᶠ R in 𝓝[>] 0, ∀ᶠ x in d.l, Guard p K R (d.raw x) := by
  have hh : High p d.l d.raw d.start := h.high_near hp tendsto_id
  have stiff := hs.stiff tendsto_fst ((hh.form_tends hp.origin).comp tendsto_snd)
  filter_upwards [stiff.curry, eventually_gt_atTop 0] with K he hk
  obtain ⟨u, hu, v, hv, huv⟩ := eventually_prod_iff.mp he
  obtain ⟨a, ha, ha'⟩ := nhds_basis_ball.mem_iff.mp hv
  filter_upwards [Ioo_mem_nhdsGT hp.window.spos, Ioo_mem_nhdsGT ha] with R hr hra
  apply hh.warm.guards_of_stiff h hk hr.2.le hr.1 (S := transferValue S)
  filter_upwards [hu] with x hx q hq
  exact huv hx (ha' (mem_ball_zero_iff.mpr (hq.trans hra.2)))

lemma origin_z (hg : Guard p K R d.start) : p.z R d.start = 0 :=
  hg.eq_foot (by rw [norm_zero]; exact hg.cush.radius) (h.launch_zero hg.toPatch).2

lemma origin_send (hg : Guard p K R d.start) : p.send R d.start = 0 := by
  rw [Port.send, Port.diag, h.origin_z hg]
  exact (h.launch_zero hg.toPatch).1

lemma angle (hw : Warm p l ri d.start) (hg : Guard p K R d.start)
    (hi : ∀ᶠ i in l, Guard p K R (ri i)) (hδ : 0 < δ) :
    ∀ᶠ i in l, ‖(p.send R (ri i)).2‖ ≤ δ := by
  have ht := tends_send hw hg hi
  rw [h.origin_send hg] at ht
  exact ht.snd_nhds.norm.eventually (ge_mem_nhds (by simpa using hδ))

lemma quiet [BridgeAPI] (hg : ∀ᶠ x in d.l, Guard p K R (d.raw x))
    (hδ : 0 < δ) (hρ : ρ ≤ R/2) :
    ∀ᶠ x in d.l, d.detune x = 0 → Quiet d (p.kit K R ρ) K δ x := by
  have h₀ := h.orig hg
  have hp := h₀.toPatch
  have hw : Warm p d.l d.raw d.start := (h.high_near hp tendsto_id).warm
  have hz : Tendsto (fun x => (d.spot x).1) d.l (𝓝 0) := h.spot_tends.fst_nhds
  filter_upwards [hg, h.faces, h.cells, h.angle hw h₀ hg hδ,
    (h.follows h.through h.tends_e).2, hz.eventually (ball_mem_nhds _ h₀.cush.radius),
    h.spot_tends.eventually (closedBall_mem_nhds _ hp.window.rpos)] with x g f c ha t z tray hx
  have b := c.bridge hx
  obtain ⟨hops, fixed⟩ := f.fixed h.good t b.fixed
  have hz' := mem_ball_zero_iff.mp z
  have hr : stitch (d.spot x).1 ∈ p.room := by
    apply mem_ball_zero_iff.mpr
    rw [norm_stitch]
    exact hz'.trans_le g.width
  obtain ⟨he, hg, hc⟩ := g.critical (t := d.spot x) hops fixed hr tray
  have ez := g.eq_foot hz' hc
  have zero : p.test R (d.raw x) = 0 := by rw [Port.test, ez]; exact hg
  have e : (p.roll R (d.raw x)).e = d.e x := by
    change d.seam.seam (d.g x) (p.send R _) = _
    have u : rad (d.e x).2 = 1 := b.unit
    rw [Port.send, Port.diag, ez, he, Disk.spot_eq, f.seam_chart, normed, u, inv_one, rescale_one]
  exact ⟨g, zero, g.ok zero hρ ha ⟨d.c x, ⟨c, hx, g.bg.per⟩, e.symm⟩, e⟩

end Foundation

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.BH
