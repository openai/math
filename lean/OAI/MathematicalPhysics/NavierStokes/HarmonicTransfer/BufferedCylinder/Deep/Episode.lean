module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.SeriesComparison
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Deep.DeepFilm
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Glue
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.ReelTheory
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Splice
import OAI.Analysis.AsymptoticField.Stress.Bounds
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Track
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Episodes

There are few types of pieces: short launches (including the
actual first piece), and joins. Most estimates are the same
for both; here we treat a single piece abstractly.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Stress OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Deep

open Analysis.AsymptoticField Asymptotic.Wind Excursion Day HyperfiniteJoining Set Metric
open scoped FastCol Matrix Matrix.Norms.Elementwise

section

variable [Scale] [p : Params] [Day] [Hall]

/-- A shot family and its timing and depth. -/
structure Episode where
  i : ℕ
  playback : LaunchDepth.Playback
  input : 𝓡 → LaunchDepth.Cassette
  a : 𝓡
  b : 𝓡

namespace Episode

variable (w : Episode)

abbrev e := ladder w.i
abbrev span := stage w.a w.b
abbrev phase := elapsed w.a

def play := dayTrack.delay w.a w.playback.play

def shot (σ : 𝓡) : LaunchDepth.Shot := ⟨w.playback, w.e, loopScale, w.input σ⟩

def layer : Vortex := fun p => (w.shot p.2).raw (w.phase p.1)

abbrev showtime := (w.shot 0).showtime legWidth

abbrev scale := radius w.i

structure Law : Prop where
  play : w.play.Good aperture scoreErr dayTrack.width (loom.turns ^ 3)⁻¹ univ
  order : w.a < w.b
  length : ‖w.b - w.a‖ = ‖loopScale‖
  time : MapsTo w.phase w.span w.showtime
  small {z} : ‖z‖ < 1 →
    (w.shot (w.scale * z)).Small aperture legWidth (size w.i) (w.scale * z)
  plot : LaunchDepth.Cassette.Plot (fun z => w.input (w.scale * z))
  far : LaunchDepth.Shot.FarChange (fun z => w.shot (w.scale * z)) legWidth (size w.i) reserve

omit [Hall] [Day] in
lemma phase_eq (t) : w.phase t = -w.a / loopScale + loopScale⁻¹ * t := by
  unfold phase elapsed; ring

lemma prog [HarmCol] (t) :
    w.play.prog t = loopScale⁻¹ • w.playback.play.prog (w.phase t) := by
  rw [phase_eq]
  exact Play.prog_inTime ..

namespace Law

variable {w}

lemma atZero (h : w.Law) :
    (w.shot 0).Small aperture legWidth (size w.i) 0 := by
  simpa only [mul_zero] using h.small (z := 0) (by simp)

variable [NearlyInternal.ColKernelTheory]

omit [Hall] [NearlyInternal.ColKernelTheory] in
private lemma drop {u : ℝ} (hu : 0 ≤ u) :
    (w.shot 0).e.L⁻¹ ^ 32 * u ≤ u :=
  mul_le_of_le_one_left hu (pow_le_one₀ (inv_pos.mpr w.e.L_pos).le
    (inv_le_one_of_one_le₀ w.e.one_lt.le))

lemma vel (h : w.Law) {t} (ht : t ∈ w.span) (x) :
    ‖(w.layer.base t).b x‖ ≤ size w.i ^ 2 :=
  (h.atZero.vel (h.time ht) x).trans (drop (sq_nonneg _))

lemma curl [DayOK] (h : w.Law) {t} (ht : t ∈ w.span) (x) :
    ‖(w.layer.base t).ω x‖ ≤ size w.i :=
  (h.atZero.curl (h.time ht) x).trans (drop (size_pos _).le)

lemma jac [DayOK] (h : w.Law) {t} (ht : t ∈ w.span) (x) :
    ‖jacobianWithin univ (w.layer.base t).b x‖ ≤ size w.i :=
  let r := h.atZero.ready.window (h.time ht)
  NearlyInternal.jacobianWithin_cBs_le r.reg.fst
    (Raw.Proof.bounded (Raw.Proof.wsupport r.support)) (h.curl ht) x

lemma project (h : w.Law) {t} (ht : t ∈ w.showtime) :
    LaunchDepth.Projection w.playback w.e loopScale (fun z => w.input (w.scale * z)) t :=
  h.plot.project (fun _ hz => ⟨_, (h.small hz).ready⟩) ht

lemma coarse [HarmCol] (h : w.Law) {I} (maps : MapsTo w.phase I w.showtime) :
    Room (w.layer.current w.play.prog) w.play.prog I aperture 1 (w.e.L ^ 2) := by
  have r := h.atZero.ready.room
  have ep (t) : -w.a / loopScale + t * loopScale⁻¹ = w.phase t := by
    rw [phase_eq, mul_comm]
  have ml : MapsTo (fun t => -w.a / loopScale + t * loopScale⁻¹) I w.showtime :=
    fun t ht => by dsimp only; rw [ep]; exact maps ht
  have scale_ne := (cpowN_pos (-p.S 214)).ne'
  apply (r.affine (inv_ne_zero scale_ne) ml).congr
  · intro t _
    dsimp only
    rw [ep, Vortex.current, prog]
    funext x
    let f := (w.shot 0).raw (w.phase t)
    let u := w.playback.play.prog (w.phase t) x
    change loopScale⁻¹ • u + (1 : 𝓡) • f.b x =
      loopScale⁻¹ • (u + loopScale • f.b x)
    rw [smul_add, one_smul, inv_smul_smul₀ scale_ne]
  · intro t _
    dsimp only
    rw [ep]
    exact w.prog t

variable [FarApart] [DayOK]

lemma first_variation (h : w.Law) {t} (ht : t ∈ w.span) {x} (hx : 1 < ‖x‖) :
    ‖w.layer.b1 t x‖ ≤ reachCost w.i := by
  let f (σ) := w.layer.b (t, σ) x
  have hd : Disc (fun z => f (w.scale * z)) :=
    (h.project (h.time ht)).exterior hx
  let C := reserve * w.e.L ^ 64 * (w.e.R * size w.i) * size w.i ^ 3
  have sub : BDisc (fun z => f (w.scale * z) - f (w.scale * 0)) C :=
    ⟨fun {r} => hd.sub (.const _) r, fun {z} hz => h.far z hz _ (h.time ht) x hx⟩
  have b := sub.norm_deriv_le (x := 0) (by simp)
  rw [deriv_sub_const, deriv_comp_mul_left, norm_smul, mul_zero] at b
  have le := (le_div_iff₀' (norm_pos_iff.mpr (radius_ne w.i))).mpr b
  rw [Vortex.b1, dirDerivWithin, fderivWithin_univ]
  exact le.trans (far_budget _)

variable [HarmCol]

lemma tiny (h : w.Law) {t} (ht : t ∈ w.span) (x) :
    w.play.Tiny (w.layer.current w.play.prog) t x delta := by
  refine Play.Tiny.of_vel (μ := 1) (f := w.layer.base t) rfl
    (h.atZero.ready.window (h.time ht)) ?_ ?_ <;>
      rw [norm_one, one_mul]
  · exact (h.vel ht x).trans (size_sq_le _)
  · exact (h.jac ht x).trans (size_le _)

lemma reel (h : w.Law) {I} (o : IsOpen I) (maps : MapsTo w.phase I w.showtime) :
    HyperfiniteJoining.Reel I w.play.prog (fun _ => 1) (expense w.i) w.layer where
  large := le_trans (by tfast) (speed_le_expense _)
  command := ⟨h.play.regular_prog.mono (subset_univ _), fun t _ => w.play.prog_cdiv t,
    fun t _ => w.play.prog_ccurl t⟩
  scene σ hσ := by
    have hz : ‖σ / w.scale‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr (radius_ne w.i))]
      exact hσ.trans_le (radius_large _)
    have hs := h.small hz
    rw [mul_div_cancel₀ _ (radius_ne _)] at hs
    have ok := hs.ready
    have sc : HyperfiniteJoining.Scene w.showtime w.playback.play.prog
        (fun _ => loopScale) (fun _ => σ) w.e.price legWidth (w.shot σ).raw :=
      ⟨isOpen_thicken, one_le_pow₀ w.e.R_gt.le, ok.picture.reg, ok.confined,
        fun _ => ok.scan.jet, fun _ ht => (ok.picture.window _ ht).safe,
        fun _ ht => (ok.picture.window _ ht).div, ok.picture.eqn,
        fun _ ht _ hx => ok.scan.exterior_jet ht hx⟩
    have aff t : w.phase t = w.phase 0 + loopScale⁻¹ * t := by
      rw [phase_eq, phase_eq, mul_zero, add_zero]
    have out := sc.affine
      o maps aff (price_budget w.i)
      (show ‖loopScale⁻¹‖ * sight ≤ legWidth by tfast)
    refine out.congr (fun t _ => (w.prog t).symm)
      (fun _ _ => inv_mul_cancel₀ (cpowN_pos _).ne')
      (fun _ _ => (mul_one _).symm) (fun _ _ => rfl)
  disc t ht x a ha := by
    have hd : ‖a / w.scale‖ ≤ w.e.price⁻¹ := by
      rw [norm_div, div_le_iff₀' (norm_pos_iff.mpr (radius_ne w.i))]
      exact ha.le.trans (radius_floor _)
    have eq z : a * z = w.scale * (a / w.scale * z) := by
      rw [← mul_assoc, mul_div_cancel₀ _ (radius_ne w.i)]
    simp_rw [eq]
    exact (h.project (maps ht)).raw hd x

end Law
end Episode
end

/-!
## Piecewise and cumulative ambient costs

Use the relative play and pay the mesh cost in the **unit**
ball; this can be paid even at every knot since its power is
controlled in terms of depth. Further out use the global play
to pay the (possibly much larger) clock cost only once.
-/

section

variable [Scale] [p : Params] [Day]
open scoped Topology

abbrev oneStep := (loom.turns ^ 3) ^ 2

/-- Tuned ambient bounds. -/
structure Cut (L : Vortex) (P : Play) (I : Set 𝓡) (i : ℕ) (m : ℝ) : Prop where
  ambient : Ambient I P.prog (fun _ => 1) (expense i) delta 1 L
  inside : Room (L.current P.prog) P.prog I 1 1 m
  tiny {t} : t ∈ I → ∀ x, P.Tiny (L.current P.prog) t x delta

variable {L L' : Vortex} {P P' : Play} {I : Set 𝓡} {i : ℕ} {m : ℝ}

section
variable [NearlyInternal.ColKernelTheory]

lemma Cut.congr (c : Cut L P I i m)
    (e : EqOn L L' (scope I)) (p : EqOn P.prog P'.prog I) :
    Cut L' P' I i m where
  ambient := c.ambient.congr p (fun _ _ => rfl) e
  inside := c.inside.congr (current_eq e p).symm p.symm
  tiny ht x := by
    have b := c.tiny ht x
    constructor
    · rw [← current_eq e p ht, ← p ht]; exact b.vel
    · rw [← current_eq e p ht, ← p ht]; exact b.jac

/-- Full per-leg guarantees. -/
abbrev Closeup (L : Vortex) (P : Play) (I : Set 𝓡) (i : ℕ) : Prop :=
  Crisp L P.prog I i ∧ Cut L P I i oneStep

lemma Closeup.congr (c : Closeup L P I i) (o : IsOpen I)
    (e : EqOn L L' (scope I)) (p : EqOn P.prog P'.prog I) :
    Closeup L' P' I i :=
  ⟨c.1.congr o e p, c.2.congr e p⟩

lemma Cut.restrict (c : Cut L P I i m) {J} (o : IsOpen J) (s : J ⊆ I) :
    Cut L P J i m :=
  ⟨c.ambient.restrict o s, c.inside.mono s, fun ht => c.tiny (s ht)⟩

lemma Cut.to_left [DayOK] (c : Cut L P I i m) {k} (h : k ≤ i) :
    Cut L P I k m :=
  { c with ambient := c.ambient.weaken (expense_anti h) le_rfl }

end

variable [FarApart]

omit [Day] in
private lemma stage_diam {a b : 𝓡} (h : ‖b - a‖ ≤ 1) :
    ∀ x ∈ stage a b, ∀ y ∈ stage a b, ‖y - x‖ ≤ 1 := by
  exact short_thicken (by tfast) h

variable [Hall] [Dates] [HarmCol]

/-- Pay clock cost once on the exterior. -/
private lemma sharpen {a b} (short : ‖b - a‖ ≤ 1) {W D M N}
    (g : P.Good W scoreErr dayTrack.width D univ)
    (coarse : Room (L.current P.prog) P.prog (stage a b) W 1 M)
    (inner : Room (L.current P.prog) P.prog (stage a b) 1 1 m)
    (tiny : ∀ t ∈ stage a b, ∀ x, P.Tiny (L.current P.prog) t x delta)
    (hm : m ≤ N) (hs : speed ≤ N) :
    Room (L.current P.prog) P.prog (stage a b) W 1 N := by
  have inv := inv_anti₀ (Real.exp_pos _) dayTrack_width
  have pow_le (k : ℕ) := pow_le_pow_left₀ (inv_pos.mpr g.time_pos).le inv k
  refine g.shell coarse (stage_diam short) (Real.exp_pos _).le ?_
    (fun _ ht _ _ _ => tiny _ ht _) (inner.weaken hm)
    ((pow_le 2).trans ((show _ ≤ speed by tfast).trans hs))
  exact (mul_le_mul_of_nonneg_right (pow_le 3) (Real.exp_pos _).le).trans_lt (by tfast)

variable [DayOK]

lemma Cut.union [NearlyInternal.ColKernelTheory] {a z b n k D}
    (left : Cut L P (stage a z) i m) (right : Cut L P (stage z b) i n)
    (g : P.Good aperture scoreErr dayTrack.width D univ)
    (az : a ≤ z) (zb : z ≤ b) (short : ‖b - a‖ ≤ 1)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (cost : m * n ≤ k) (price : k ≤ expense i) :
    Cut L P (stage a b) i k := by
  have lcut : stage a b ∩ Iic z ⊆ stage a z := fun _ ht => stage_left az ht.1 ht.2
  have rcut : stage a b ∩ Ici z ⊆ stage z b := fun _ ht => stage_right zb ht.1 ht.2
  have inner := (left.inside.cut right.inside le_rfl hm hn lcut rcut).weaken cost
  have tiny t (ht : t ∈ stage a b) x : P.Tiny (L.current P.prog) t x delta := by
    rw [← stage_union az zb] at ht
    exact ht.elim (fun l => left.tiny l x) (fun r => right.tiny r x)
  refine ⟨left.ambient.union right.ambient az zb ?_, inner, tiny _⟩
  have hw : 1 ≤ workspace := by tfast
  have he : 1 ≤ expense i := le_trans (by tfast) (speed_le_expense _)
  exact sharpen short (g.relax hw (by tfast) le_rfl)
    (left.ambient.room.cut right.ambient.room hw he he lcut rcut)
    inner tiny price (speed_le_expense _)

lemma Episode.Law.results [NearlyInternal.ColKernelTheory] {w : Episode} (h : w.Law) :
    Closeup w.layer w.play w.span w.i := by
  have short := h.length.trans_le (by tfast : ‖loopScale‖ ≤ 1)
  have mesh k := pow_le_pow_left₀ (zero_le_one.trans one_lt_turns.le) DayOK.mesh k
  have low : oneStep ≤ speed := by
    rw [oneStep, ← pow_mul]
    exact (mesh _).trans (by tfast)
  have inner : Room (w.layer.current w.play.prog) w.play.prog w.span 1 1 oneStep := by
    rw [oneStep, ← inv_inv (loom.turns ^ 3)]
    refine h.play.inside (h.coarse h.time) (stage_diam short)
      (Real.exp_pos _).le ?_ (fun _ ht x _ => h.tiny ht x)
    rw [inv_inv, ← pow_mul]
    exact (mul_le_mul_of_nonneg_right (mesh _) (Real.exp_pos _).le).trans_lt (by tfast)
  have room := sharpen short h.play (h.coarse h.time) inner (fun _ ht => h.tiny ht) low le_rfl
  have le := expense_le w.i
  have wide : sight ≤ ‖w.b - w.a‖ := by rw [h.length]; tfast
  obtain ⟨-, far1⟩ := (h.reel isOpen_stage h.time).exterior h.order.le wide
    (fun _ ht x _ => h.vel ht x)
    (fun _ ht _ hx => h.first_variation ht hx)
  refine ⟨⟨inner, fun _ => h.curl, fun _ => h.vel, fun _ => h.jac, far1⟩,
    ?_, inner, h.tiny⟩
  exact (h.reel isOpen_stage h.time).deep_ambient le h.order wide
    ((room.weaken (speed_le_expense _)).shrink (by tfast))
    (fun _ ht x _ => (h.vel ht x).trans (size_sq_le _))
    (fun _ ht _ hx => (h.first_variation ht hx).trans (reachCost_le _))

end

/-!
## Installing the episodes

The opening (virtual launch) at gate i and the join working
from gate i to gate i + 1.
-/

variable [Scale] [p : Params] [Day] [Hall]

abbrev knot (i) := stage (gate i) (gate i)

namespace Film

variable (F : Film)

def entry (i : ℕ) : Episode where
  i := i
  playback := theater.playback (dayTrack.base i) 0 (loom.short i)
  input σ := (F.start i σ).r
  a := dayTrack.start i
  b := gate i

def link (i : ℕ) : Episode where
  i := i + 1
  playback := theater.playback (dayTrack.base (i + 1)) 0 (loom.join i)
  input σ := (F.nextShot i σ).r
  a := gate i
  b := gate (i + 1)

end Film

section Timing

lemma enter_date (i) : elapsed (dayTrack.start i) (gate i) = (loom.short i).time := by
  rw [elapsed]
  change (_ - (gate i - loopScale * (loom.short i).time)) / _ = _
  rw [sub_sub_cancel, mul_div_cancel_left₀ _ (cpowN_pos _).ne']

variable [HallOK] [DayOK] [Play.Laws]

lemma track_laws : dayTrack.Laws aperture scoreErr :=
  LaunchDepth.Track.Setup.laws dayTrack_setup

lemma leave_date {i} (hi : i < passes) :
    elapsed (gate i) (gate (i + 1)) = (loom.join i).time := by
  have eq : gate (i + 1) = gate i + loopScale * (loom.join i).time := track_laws.gate_succ hi
  rw [eq, elapsed, add_sub_cancel_left, mul_div_cancel_left₀ _ (cpowN_pos _).ne']

end Timing

omit [Day] [Hall] in
private lemma map [FarApart] {a b dur} (h : elapsed a b = dur) :
    MapsTo (elapsed a) (stage a b) (thicken legWidth (Icc 0 dur)) := by
  have pos : 0 < loopScale := cpowN_pos _
  have eq : b = a + loopScale * dur := by
    rw [← h, elapsed, mul_div_cancel₀ _ pos.ne', add_sub_cancel]
  intro t ht
  rw [elapsed, ← inv_mul_eq_div]
  exact affine_thicken eq pos (by tfast) ht

namespace Film.Ready

variable [DayOK] [HallOK] [Dates] [FarApart] [NearlyInternal.ColKernelTheory]
  {F : Film}

lemma cassette (h : F.Ready) {i} (hi : i ≤ passes) :
    LaunchDepth.Cassette.Launch (ladder i) (size i) reserve (fun z => radius i * z)
      (fun z => roll.node i (F.root (radius i * z))) := by
  have input : LaunchDepth.Cassette.Launch (roll.e roll.top) delta reserve (fun z => stressRadius * z)
      (fun z => F.root (stressRadius * z)) := by
    change LaunchDepth.Cassette.Launch (ladder passes) _ _ _ _
    rw [ladder_top]
    exact h
  simp only [radius, mul_assoc, ← delta_scale]
  exact good_roll.launch input i hi

lemma fits (h : F.Ready)
    {σ} (tiny : ‖σ‖ < Slot.tiny) : roll.Fits delta σ (F.root σ) := by
  intro i hi
  have f := (h.cassette hi).fit (tiny_div_radius tiny i)
  rw [mul_div_cancel₀ _ (radius_ne i)] at f
  rw [delta_scale]
  exact f

variable [Play.Laws]

lemma entry (h : F.Ready) {i} (hi : i ≤ passes) : (F.entry i).Law where
  play := track_laws.short hi
  order := track_laws.start_lt hi
  length := track_laws.norm_start hi
  time := by
    change MapsTo (elapsed (dayTrack.start i)) (stage _ (gate i))
      (thicken legWidth (loom.short i).runs.span)
    rw [(DayOK.law.toFrame.laws.short hi).2.1.runs_span]
    exact map (enter_date i)
  small {z} hz := good_roll.short_small hi ((h.cassette hi).fit hz)
  plot := (h.cassette hi).plot
  far := good_roll.far_short hi (a := fun z => F.root (radius i * z)) (h.cassette hi)

lemma link (h : F.Ready) {i} (hi : i < passes) : (F.link i).Law where
  play := track_laws.join hi
  order := track_laws.gate_lt (Nat.lt_succ_self i) hi
  length := track_laws.norm_gate (Nat.lt_succ_self i) hi
  time := by
    change MapsTo (elapsed (gate i)) (stage _ (gate (i + 1)))
      (thicken legWidth (loom.join i).runs.span)
    rw [(DayOK.law.toFrame.laws.join hi).2.1.runs_span]
    exact map (leave_date hi)
  small {z} hz := good_roll.join_small hi ((h.cassette hi).fit hz)
  plot := good_roll.plot_join hi (h.cassette hi).plot
    (fun _ hz => ⟨_, (h.cassette hi).fit hz⟩)
  far := good_roll.far_join hi (a := fun z => F.root (radius (i + 1) * z)) (h.cassette hi)

end Film.Ready

variable [DayOK] [HallOK] [Dates] [FarApart] [Play.Laws]

lemma tiny_le : Slot.tiny ≤ dayTrack.pause :=
  le_trans (by tfast) (dayTrack_width.trans track_laws.width_le)

lemma prog_entry_knot {i} (hi : i ≤ passes) :
    EqOn (dayTrack.short i).prog dayTrack.whole.prog (knot i) := by
  intro t ht
  have h := (mem_stage_self.mp ht).trans_le tiny_le
  have m := track_laws.short_after hi (t := t) ⟨_, le_rfl, h⟩
  have n := track_laws.at_gate hi h
  rw [Play.prog, Play.prog, m.cmd, n.cmd]

lemma prog_entry_zero :
    EqOn (dayTrack.short 0).prog dayTrack.whole.prog (Film.opening 0) := by
  rw [Film.opening, track_laws.start_zero]
  intro t ht
  have e := track_laws.same_short (thicken_mono tiny_le (Subset.refl _) ht)
  rw [Play.prog, Play.prog, e.cmd]
  rfl

lemma prog_join {i} (hi : i < passes) :
    EqOn (dayTrack.join i).prog dayTrack.whole.prog (closing i) := by
  intro t ht
  have e := track_laws.same_join hi (thicken_mono tiny_le (Subset.refl _) ht)
  rw [Play.prog, Play.prog, e.cmd]
  rfl

end HarmonicTransfer.BufferedCylinder.Deep

end

end OAI.MathematicalPhysics.NavierStokes
