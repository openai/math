module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio.Gilt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Angle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.BowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumCleanAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Sharp polarization across the crossing

For a small transverse endpoint drop we have rays of a clean BVP. They
satisfy the sharp transport conclusions; over these durations the damped
pieces left out in our paint prescription are quadratically small in
the drop scale. We apply exact polarization for the true endpoint prisms,
then replace by enamel (which agrees at consecutive endpoints).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.UPar

open Bichar Ch Ultra Param Iris
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
local notation "ly" => Budget.level YY

/-! ## Sharp formula -/

open EAlg.Reduced (proj0 proj2 flux)

abbrev endpoint (c : Coeff) (s : ℝ) (x : Phase) (t : ℝ) :=
  ray (metric c) s x t

abbrev startWaste (c : Coeff) (u : Fld) (s : ℝ) (x : Phase) (t : ℝ) :=
  spark c s x t * proj0 (u (tx s x.1)) (cov (metric c) s x)

abbrev endWaste (c : Coeff) (u : Fld) (s : ℝ) (x : Phase) (t : ℝ) :=
  let y := endpoint c s x t
  proj2 (u (tx t y.1)) (cov (metric c) t y) * spark c s x t

abbrev ratio (c : Coeff) (u : Fld) (s : ℝ) (x : Phase) (t : ℝ) :=
  flux (u (tx s x.1)) / flux (u (tx t (endpoint c s x t).1))

structure Cast (c : Coeff) (u : Fld) (s : ℝ) (x : Phase) (p : Prism) (t : ℝ) (y : Phase) (q : Prism) :
    Prop where
  src : Seat u s x p
  dst : Seat u t y q
  carrier : Carrier (metric c) u
  through : Through (metric c) strip s x t
  finish : ray (metric c) s x t = y

namespace Cast
variable {c : Coeff} {u : Fld} {s t : ℝ} {x y : Phase} {p q : Prism}
variable (h : Cast c u s x p t y q)
include h

lemma raySkin : Ray u s x p t y q strip :=
  ⟨h.src, h.dst, h.carrier.costume_iff.mpr h.through,
    (h.carrier.ray_costume h.through).trans h.finish⟩

lemma srcK : p.k = cov (metric c) s x :=
  h.src.wav.trans (h.carrier.wav_costume
    (by simpa using h.through.mem _ Set.left_mem_uIcc) _)

lemma dstK : q.k = cov (metric c) t y :=
  h.dst.wav.trans (h.carrier.wav_costume
    (by simpa [h.finish] using h.through.mem _ Set.right_mem_uIcc) _)

variable {D : ℝ} (a : Turnout D c u s x t)
include a

lemma tri : proj2 q.u q.k * spark c s x t * p.cut = 0 := by
  rw [Prism.cut, h.dst.base, h.dstK, h.src.base, h.srcK, ← h.finish]
  exact a.sharp.tri2

open EAlg (screen)
open EAlg.Reduced (lift proj1)

lemma transfer :
    screen (beam u s x p t) * lift q.u * spark c s x t * proj1 p.u p.k =
      ratio c u s x t • (p.axes * proj1 p.u p.k) := by
  rw [Prism.axes, h.dst.base, h.src.base, h.srcK, ← h.finish]
  exact a.screen_eq h.src.pos

variable [CurvatureAPI]

lemma block (k : ℂ) :
    ttBlock p.flag q.flag (k • cx (spark c s x t)) =
      Matrix.diagonal ((k * ratio c u s x t) • doublet (shine u s x p t y q)) :=
  Prism.block _ h.src.ok (h.tri a) h.raySkin.reverse (h.transfer a) _

lemma loss (k : ℂ) :
    k • cx (spark c s x t) - tint p.flag q.flag (k • cx (spark c s x t)) =
      k • cx (endWaste c u s x t) + k • cx (startWaste c u s x t) := by
  rw [Prism.loss _ h.src.ok (h.tri a) h.raySkin.reverse (h.transfer a),
    h.src.base, h.srcK, h.dst.base, h.dstK, ← h.finish]

end Cast

section
variable [Scale] [CurvatureAPI]
variable {c : Hy Coeff} {u : Hy Fld} {s t : Hy ℝ} {x y : Hy Phase} {p q : Hy Prism}
variable (h : Ev (Cast c u s x p t y q)) (a : Angle c u s x t)
include h a

lemma shine_flash {p' q' : Hy Prism} (hp : Twin p p') (hq : Twin q q')
    (st : Ev (s ≤ t)) (e : Real.exp (-39 * (t - s)) ≲[sub] err)
    {k : Hy ℂ} {M : Hy Proc} (l : ‖k‖ ≐[ly] 1) (m : Ev (M = k • cx (spark c s x t))) :
    Flash p'.flag q'.flag M (shine u s x p t y q) := by
  obtain ⟨_, _, ta⟩ := (show Angle c u s x t from a)
  refine flash (h.mono fun h => h.raySkin.norm)
    (r := k * ratio c u s x t) ?_ hp.paired hq.paired ?_ ?_ ?_
  · have r : |ratio c u s x t| ≐[ly] 1 :=
      (Budget.SameOrder.abs_self _).trans a.scalar
    simpa [ratio, abs_div] using l.mul r
  · obtain ⟨_, k'⟩ := NearStd.of_bounded l.1
    obtain ⟨_, s'⟩ := NearStd.of_bounded (a.lim_spark st)
    exact (((k'.prod s').map_const
      (continuous_fst.smul (cx.continuous.comp continuous_snd))).congr (m.mono Eq.symm)).bound_norm
  · have waste {b : Hy (Mat 10 10)} (g : ‖b‖ ≲[ly] Real.exp (-39 * (t - s))) :
        Bill err (k • cx b) := by
      have j : Bill err b := (g.mono level_le_sub).trans e
      simpa using (Bill.by_ly l.1).smul (j.map cx)
    change Bill err (M - tint p.flag q.flag M)
    refine ((waste (a.damp2 st)).add (waste (a.damp0 st))).congr ?_
    exact filter_all _ => by rw [¡m]; exact ((¡h).loss ¡ta _).symm
  · exact filter_all _ => by rw [¡m]; exact (¡h).block ¡ta _

end

/-! ## Duration -/

variable [Scale]

structure Long (d : Hy ℝ) : Prop where
  ok : Scale.Ok
  bound : d - t * L ≲[ly] 1

namespace Long
variable {d : Hy ℝ} (h : Long d)
include h

lemma lower : Ev (t / 2 * L < d) := by
  have k := h.bound.trans_strict h.ok.one_strict_L
  filter_upwards [h.ok.L_pos,
    Budget.strict_level_iff.mp k (t / 2) (by upar) (by upar)] with i pos e
  rw [abs_of_pos pos] at e
  linarith [(abs_lt.mp e).1]

lemma huge : Huge YY d := by
  intro x std
  have a : Std YY (x / (t / 2)) := std.map₂ (show Std YY (t / 2) by upar) (· / ·)
  filter_upwards [h.lower, h.ok.hugeL _ a, show Ev (0 < t / 2) by upar] with i l e p
  rw [div_lt_iff₀ p, mul_comm] at e
  exact e.trans l

lemma damp : Real.exp (-39 * d) ≲[sub] err :=
  .trans (.of_le (.of_forall (Real.exp_pos _).le) (filter_all _ => by
    rw [Real.rpow_def_of_pos ¡h.ok.pos, Real.exp_le_exp, ← neg_neg (Real.log hh),
      ← Real.log_inv]
    have l := ¡h.lower
    unfold L at l
    linarith)) (le_err (a := 39 * (t / 2)) h.ok (by upar))

end Long

/-! ## Fixed-slice tests of a bright crossing -/

structure Touch (b : Hy Bow) (w : Hy Aim) : Prop where
  tiny : ‖w‖ ≺[ly] 1
  left : Ev (b.l w = b.l 0)
  right : Ev (b.r w = b.r 0)

omit [Scale] in
lemma touch_zero (b) : Touch b 0 :=
  ⟨by simp only [norm_zero]; exact small0, .of_forall rfl, .of_forall rfl⟩

lemma Drops.touch {w y z} (d : Drops w y z) (ok : Scale.Ok) (b) : Touch b w :=
  ⟨d.small ok, filter_all _ => (¡(d.l b)).trans (¡(drops_zero.l b)).symm,
    filter_all _ => (¡(d.r b)).trans (¡(drops_zero.r b)).symm⟩

structure Run (g : Hy Met) (b : Hy Bow) (w : Hy Aim) (E : Hy ℝ) : Prop where
  long : Long (b.r w - b.l w)
  times : Ev (b.times w = Set.uIcc (b.l w) (b.r w))
  target : OnTarget b 0 E w
  inner : Ev (∀ s ∈ b.times w, rad (b.path w s).1 ≤ 0.1289)
  ratio : Ratio g (b.l w) (b.start w) (b.r w)
  metric : Ev (b.g = g)

open Geo Stab Code

namespace Run

variable {g : Hy Met} {b : Hy Bow} {w : Hy Aim} {E : Hy ℝ}

lemma bright [Built] {n : Hy Node} (h : Bright n g 0 b) (ok : Scale.Ok) (k : Touch b w) :
    Run g b w (hh ^ (t * bridgeRate n)) := by
  have small {θ : Hy ℝ} (s : Std YY θ) (p : Ev (0 < θ)) : Ev (‖w‖ ≤ θ) :=
    (OnPatch.small_lt k.tiny s p).mono le_of_lt
  have l : Long (b.r w - b.l w) :=
    ⟨ok, .trans (.of_ev_eq (filter_all _ => by rw [¡k.left, ¡k.right])) h.duration⟩
  have e : Ev (b.times w = Set.uIcc (b.l w) (b.r w)) :=
    l.huge.pos.mono fun h => (Set.uIcc_of_le (sub_pos.mp h).le).symm
  refine ⟨l, e, ?_, ?_, ?_, h.metric⟩
  · obtain ⟨_, s, p, v⟩ := h.full
    exact (v _ (small s p)).1
  · obtain ⟨_, s, p⟩ := h.inner
    exact filter_all _ => (¡p).2 _ ¡(small s p.left)
  · obtain ⟨_, s, p, v⟩ := h.ratio
    intro u z i j
    refine Budget.Bound.trans (.of_ev_eq ?_) ((v _ (small s p) u z ?_ ?_).trans (.of_ev_eq ?_))
    · exact filter_all _ => by rw [Bow.path, ¡h.metric]
    · exact filter_all _ => by rw [¡e]; exact ¡i
    · exact filter_all _ => by rw [¡e]; exact ¡j
    · exact filter_all _ => by rw [Bow.path, ¡h.metric]

variable (h : Run g b w E)
include h

lemma through : Ev (Through g strip (b.l w) (b.start w) (b.r w)) := by
  filter_upwards [h.metric, h.target.lives, h.inner, h.times] with _ e l i t
  rw [← e]
  refine ⟨l, fun u m => ?_⟩
  rw [← t] at m
  exact lt_of_eq_of_lt (congrArg rad (sp_tx ..))
    ((i u m).trans_lt (by norm_num))

lemma endpoint : Ev (ray g (b.l w) (b.start w) (b.r w) = b.finish w) :=
  filter_all _ => by rw [← ¡h.metric]; rfl

lemma lr : Ev (b.l w ≤ b.r w) :=
  h.long.huge.pos.mono fun h => (sub_pos.mp h).le

end Run

/-! ## The clean field -/

omit [Scale] in
lemma in_strip {x z : Hy (V 4)} (h : ‖x - z‖ ≺[ly] 1)
    (g : Ev (rad (sp z) < 0.130)) : Ev (x ∈ strip) := by
  have d : Rime (x - z) 0 :=
    (Rime.bounded (by simp only [norm_zero]; exact .zero)).of_right (by simpa using h)
  have e := OnPatch.small_lt (d.map (continuous_rad.comp continuous_id'.sp)).diff
    (.const 0.002) (.of_forall (by norm_num))
  filter_upwards [e, g] with i e g
  change ‖rad (sp (x - z)) - rad (sp 0)‖ < _ at e
  rw [sp_zero, rad_zero, sub_zero, Real.norm_eq_abs] at e
  have t := rad_add_le (sp (x - z)) (sp z)
  rw [← sp_add, sub_add_cancel] at t
  exact t.trans_lt ((add_lt_add (lt_of_abs_lt e) g).trans (by norm_num))

variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Scope]

omit [Scope] in
lemma clean_at {τ : Hy Trial} (ht : Trial.Live τ) {x : Hy (V 4)} (hx : Ev (x ∈ strip)) :
    CleanAt (factory τ.req) x :=
  (cleanTicket ht.tiny).atPoint (hx.mono fun h => le_trans (le_of_lt h) (by norm_num))

variable [Colors]
open Hb (Socket Cord)

section
variable [ColorsOK] {τ : Hy Trial} (ht : Trial.Live τ)
include ht

omit [Scope] in
lemma rad_cut {s : Hy Socket} (hs : Ev (s ∈ circuit.sockets)) (i : Hy ℤ) :
    Ev (rad (sp (cut τ s i).center) < 0.130) :=
  filter_all _ => (¡(ColorsOK.good ht.tiny).timing.rad_face) _ ¡hs _

lemma uniform [DrumClean] : Uniform τ where
  lip hc _ _ hx hy :=
    halo_lipschitz (fun _ hw =>
      (clean_at ht (in_strip hw (rad_cut ht (main_mem hc) 0))).field.of_le (by upar)) hx hy
  echo := by
    have h := cleanTicket ht.tiny
    filter_upwards [h.periodic_u, h.period] with _ p eq x i
    rw [eq] at p
    have e : tx (cal.time i) (0 : V 3) = i • tx cal.P 0 := by
      rw [Calendar.time, ← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero]
    rw [e]
    exact p.zsmul i x

end

/-! ## Appointed passages -/

abbrev cleanG : Hy (Trial → Met) := fun τ => metric (clean τ)

structure Visit (τ : Hy Trial) (p : Hy Span) (i j : Hy ℤ) (b : Hy Bow) : Prop where
  slot : InkSlot τ p
  time : Ev ((i : ℝ) + τ.N p.island = j)
  bright : Bright (p.node circuit) (cleanG τ) 0 b
  src : Ev (b.src = cut τ p.src i)
  dst : Ev (b.dst = cut τ p.dst j)

variable {τ : Hy Trial} {p : Hy Span} {i j : Hy ℤ} {b : Hy Bow} {w : Hy Aim}

abbrev Ride [Rain] (τ : Hy Trial) (p : Hy Span) (i j : Hy ℤ) :=
  Visit τ p i j (Rain.bow τ p i)

lemma ride [Rain] [BowAPI] (hp : InkSlot τ p) (e : Ev ((i : ℝ) + τ.N p.island = j)) :
    Ride τ p i j :=
  let a := BowAPI.bright hp.2.1 hp.1 e
  ⟨hp, e, a.1, a.2.left, a.2.right⟩

omit [Bench] [Stock] [Scope] [Colors] in
lemma integral_floor {k : Hy Bool} (h : Wired τ k) :
    Ev ((⌊τ.N k⌋ : ℝ) = τ.N k) :=
  h.integral.mono fun ⟨_, e⟩ => by rw [e, Int.floor_natCast]; simp

lemma ride_any [Rain] [BowAPI] (hp : InkSlot τ p) (i : Hy ℤ) :
    ∃ j : Hy ℤ, Ride τ p i j :=
  ⟨i + ⌊τ.N p.island⌋, ride hp (filter_all _ => by rw [Int.cast_add, ¡(integral_floor hp.2)])⟩

namespace Visit
variable (h : Visit τ p i j b)
include h

lemma live : Trial.Live τ := h.slot.2.1

lemma src_mem : Ev (p.src ∈ circuit.sockets) := h.slot.1.mono Span.Ok.src
lemma dst_mem : Ev (p.dst ∈ circuit.sockets) := h.slot.1.mono Span.Ok.dst

lemma run (k : Touch b w) :
    Run (cleanG τ) b w (hh ^ (t * bridgeRate (p.node circuit))) :=
  .bright h.bright h.live.ok k

lemma angle [AngleAPI] (k : Touch b w) :
    Angle (clean τ) (blank τ) (b.l w) (b.start w) (b.r w) :=
  Ch.angle h.live.tiny (h.run k).through (h.run k).ratio

end Visit

variable [WriterMap] [Cal.BootPlan]

omit [Scale] [Cal.Program] [Built] [Cal.Device] in
lemma seat_film [UIdx] {τ : Trial} {c : Cord} {a : ℝ} {x : Phase} (h : (film τ c a x).Ok) :
    Seat (blank τ) a x (film τ c a x) := by
  have e : data (film τ c a x) = sample τ a x := data_repair ..
  exact ⟨h, congrArg Prod.fst e, congrArg (Prod.snd : RayData → _) e⟩

abbrev pane [UIdx] (τ : Trial) (x : Socket) := film τ x.cord

abbrev west [UIdx] (τ : Trial) (p : Span) (b : Bow) (w : Aim) :=
  pane τ p.src (b.l w) (b.start w)

abbrev east [UIdx] (τ : Trial) (p : Span) (b : Bow) (w : Aim) :=
  pane τ p.dst (b.r w) (b.finish w)

def sign [UIdx] (τ : Trial) (p : Span) (b : Bow) (w : Aim) :=
  shine (blank τ) (b.l w) (b.start w) (west τ p b w)
    (b.r w) (b.finish w) (east τ p b w)

structure Rainbow (τ : Hy Trial) (p : Hy Span) (b : Hy Bow) (w : Hy Aim)
    (y z : Hy (V 3)) : Prop where
  src : Twin (west τ p b w) (enamel τ p.src.cord y)
  dst : Twin (east τ p b w) (enamel τ p.dst.cord z)
  cast : Ev (Cast (clean τ) (blank τ)
    (b.l w) (b.start w) (west τ p b w)
    (b.r w) (b.finish w) (east τ p b w))

variable [DrumClean] [Gait] [Master] [CartoonAPI]
variable [ColorsOK] [BuiltOK] [ColorsGloss] [StockOK] [Cal.BootPlanOK] [Cal.BootSpecs] [WriterOK]
variable {y z : Hy (V 3)}

lemma Visit.rainbow (h : Visit τ p i j b) (d : Drops w y z) :
    Rainbow τ p b w y z :=
  let r := h.run (d.touch h.live.ok b)
  let g := glazing h.slot h.src h.dst d r.target
  let a := twins h.live (uniform h.live) g.1
  let c := twins h.live (uniform h.live) g.2
  ⟨a, c, filter_all _ =>
    ⟨seat_film ¡a.valid, seat_film ¡c.valid, ¡(live_story h.live).carrier, ¡r.through, ¡r.endpoint⟩⟩

variable [CurvatureAPI] [AngleAPI] [Rain] [Ink] [Pigment] [PigmentAPI]
open Geo.Rain (bow)

lemma Ride.shine (h : Ride τ p i j) (d : Drops w y z) :
    Flash (enamel τ p.src.cord y).flag (enamel τ p.dst.cord z).flag
      (Pigment.raw τ p w) (sign τ p (bow τ p i) w) := by
  have k := d.touch h.live.ok (bow τ p i)
  have r := h.run k
  have g := h.rainbow d
  obtain ⟨s, a, v⟩ := (h.slot.visible i).transport k.tiny
  refine shine_flash g.cast (h.angle k) g.src g.dst r.lr r.long.damp a ?_
  exact filter_all _ => by rw [¡v, spark, map_smul, neg_sub]; rfl

attribute [local instance] Iris.makeFlags

lemma lighting [BowAPI] (ht : Trial.Live τ) : Lighting τ := by
  refine ⟨fun c y => (enamel τ c y).flag, fun _ hc => (enamel_zero ht hc).right, ?_⟩
  intro p hp w y z d
  obtain ⟨_, h⟩ := ride_any hp 0
  exact ⟨(h.rainbow d).src.ok.mono Prism.Ok.ok, _, h.shine d⟩

attribute [local instance] paint

lemma Ride.shows [FlagsOK] (h : Ride τ p i j) :
    Shows (glint τ p) (sign τ p (bow τ p i) 0) :=
  (((h.shine drops_zero).reflag
    (enamel_zero h.live (cord_mem h.src_mem)).right
    (enamel_zero h.live (cord_mem h.dst_mem)).right).shows h.live.ok).congr
    ((glint_eq h.slot).mono Eq.symm)

lemma Ride.tide [FlagsOK] [ConformalAPI] (h : Ride τ p i j) {g : Hy Met}
    (k : Ev (Ray.Backlit (blank τ) g strip))
    {x y : Hy Prism} {e f : Hy Spin.Pair}
    (a : Inlaid (enamel τ p.src.cord 0) x e)
    (c : Inlaid (enamel τ p.dst.cord 0) y f) :
    Tide (bow τ p i) g e f (turn x e) (turn y f) (glint τ p) :=
  let r := h.rainbow drops_zero
  Studio.tide a c r.src r.dst h.shows (filter_all _ => (¡r.cast).raySkin.transfer ¡k)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio
