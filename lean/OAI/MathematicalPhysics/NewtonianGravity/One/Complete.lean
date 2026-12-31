module

public import OAI.MathematicalPhysics.NewtonianGravity.One.JoinSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.StraightSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.InputSpec
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge.Solve
import OAI.MathematicalPhysics.NewtonianGravity.FiberMap
import OAI.MathematicalPhysics.NewtonianGravity.One.Jac
import OAI.MathematicalPhysics.NewtonianGravity.One.ResetTame
import OAI.MathematicalPhysics.NewtonianGravity.One.Gauge.ChartAPI
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Window
import OAI.MathematicalPhysics.NewtonianGravity.One.Guard
import OAI.MathematicalPhysics.NewtonianGravity.One.TrainNC

/-!
# Joining: comparisons, computation and conclusion

Completing the joining specification of Paper I §J (`joinSpec`).
Two applications of the tame comparison of site predictions:

* split velocities at fixed count and seat;
* forward shape transfer and its Jacobian.

We also give the key computational result (cheapness in the
representative frame), for use in recovering flights.

## Solving at a station, winding twist and velocity comparison

The straight velocity comparison used to discriminate counts must
be accurate on a fine (nearly inverse-size) scale. It's used at true levels.
We prove ticket invariance under resetting to a representative and conduct
the comparison in representative coordinates directly.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge

open Filter
open scoped RealInnerProductSpace
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastVolume OAI.MathematicalPhysics.NewtonianGravity.FastCoord

set_option maxSynthPendingDepth 3

variable {P : Problem}

-- Keep prediction maps etc. abstract once possible for defeq.
attribute [local irreducible] Half.ticket Half.refCount Moderate

section
variable (b : P.Bridge) (s : Side) (n : ℕ)
  (c : Seat P.D.p P.D.d) (η : Key P.D.d)

def repParam : Param P.D :=
  (b.repBase s c, η)

def repSolve : Vars P.D :=
  b.solve s n (b.repEnergy c) (b.repParam s c η)

def reset (g : Gr P.D.d) (x : Vars P.D) : Vars P.D :=
  (x.1, g.resetFull x.2.1, x.2.2)

lemma repBase_eq (hc : c.gr.Positive) :
    b.repBase s c = c.gr.resetFull ((b.q s).ang, c) := by
  simp only [repBase, Gr.resetFull, Gr.resetSeat, Gr.reset_self P.D.hd hc.sigma, Seat.rep]

lemma repArgs_eq (hc : c.gr.Positive) (t : Ticket P.D.d) :
    (b.repEnergy c s, b.repBase s c, t) =
      c.gr.resetView ((b.q s).e, ((b.q s).ang, c), t) := by
  rw [repBase_eq _ _ _ hc]; rfl

variable {b s n c η}

lemma reset_ok (h : b.Pass s n c.gr (b.actual s c η))
    (hk : K.Spec) (hc : c.gr.Positive) :
    b.constraint s n (b.repEnergy c) (b.repBase s c)
      (reset c.gr (b.work s n (b.actual s c η))) = (η, 0) := by
  let u := b.actual s c η
  have m :
      (b.half s.flip).middle n (c.gr.resetView (b.here s.flip n (b.turn s n u))) =
      (b.half s).middle n (c.gr.resetView (b.here s n u)) := by
    rw [Half.middle_def, Half.middle_def, half_dep, half_dep, h.valid.reset,
      h.other.valid.reset, h.endpoint hk]
  rw [h.here_turn] at m
  rw [repBase_eq _ _ _ hc]
  have e := congrArg Prod.fst h.works
  exact Prod.ext e (sub_eq_zero.mpr m)

end

variable {α β : Type} {l : Filter α} {m : Filter β} {r : β → α}
  {b : α → P.Bridge} {g : α → Gr P.D.d} {n : α → ℕ}
  {c : α → Seat P.D.p P.D.d} {η : α → Key P.D.d}

local notation "A" => fun i => Query.a (d (b i))
local notation "W" => fun i => Query.w (d (b i))

local notation "G" => fun i => Seat.gr (c i)
local notation "G₀" => fun i => Seat.gr (Seat.rep (c i))

namespace Range

variable (h : Range l b c)
include h

lemma reindex (hr : Tendsto r m l) : Range m (fun i => b (r i)) (fun i => c (r i)) :=
  ⟨h.toBatch.reindex hr, hr.eventually h.gr, h.xi.comp_tendsto hr, h.beta.comp_tendsto hr⟩

lemma rep : Range l b (fun i => (c i).rep) := by
  refine ⟨h.toBatch, h.gr.mono ?_, h.xi, h.beta⟩
  intro i hi
  apply max_le
  · exact (dist_self _).trans_le (by norm_num)
  · exact max_le ((dist_self _).trans_le (by norm_num))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hi))

lemma positive : ∀ᶠ i in l, (c i).gr.Positive :=
  h.scene.mem.mono fun _ => Half.positive

lemma repRoster (r : Roster l b G n) : Roster l b G₀ n :=
  ⟨h.rep.scene, r.count⟩

lemma resets (hg : Adjacent l A g G) : Gr.Resets l A G G g :=
  Gr.resets P.D.hd h.scene.grBox Adjacent.refl.sub hg.sub

lemma repFuel : Fuel l b (fun i => (b i).repEnergy (c i)) :=
  ⟨fun s => ((h.resets .refl).energy _).trans (h.fuel.energy s),
    .of_forall fun _ => repEnergy_consistent _ _⟩

lemma rep_base (s) :
    Within l A W (fun i => (b i).repBase s (c i)) (fun i => base P ((G₀) i)) :=
  Within.prod (.zero (((h.resets .refl).angular _).trans
    ((h.levels s).snd.trans h.w2))) h.rep.center_le

lemma reset_adj (s) {x} (dx : Adjacent l A x (fun i => (b i).start s ((G) i))) :
    Adjacent l A (fun i => reset ((G) i) (x i)) (fun i => (b i).start s ((G₀) i)) := by
  have dc := dx.snd.fst.snd
  have r := h.resets dc.fst.fst
  exact dx.fst.prod
    ((Adjacent.prod (.zero (r.ang.clm_apply_tiny (by simpa [start, base] using dx.snd.fst.fst.sub)))
      ((Adjacent.prod r.tiny dc.fst.snd).prod dc.snd)).prod dx.snd.snd)

/-- Reset the solution and invoke uniqueness in the representative frame.
Also valid with the control moving around a micro tube. -/
lemma ticket_eq (H : Env P) (s) (r : Roster l b G n) (dη : Tiny l A η) :
    ∀ᶠ i in l, (b i).ticketAt s (n i) (c i) (η i) =
      ((b i).repSolve s (n i) (c i) (η i)).1 := by
  have d : Adjacent l A
      (fun i => (b i).actual s (c i) (η i)) (fun i => origin P ((G) i)) :=
    Adjacent.prod (Within.adj (h.base_le s) h.tiny_w) (.zero dη)
  have d' : Adjacent l A
      (fun i => (b i).repParam s (c i) (η i)) (fun i => origin P ((G₀) i)) :=
    ((h.rep_base s).adj h.tiny_w).prod (.zero dη)
  have pass := r.pass_nhds H s d
  have dx := h.reset_adj s ((r.solution H h.fuel s).adj d)
  have eq := (h.repRoster r).unique H h.repFuel s d' dx
    ((pass.and h.positive).mono fun _ ⟨hp, hg⟩ => reset_ok hp.self_of_nhds H.k hg)
  filter_upwards [eq] with i ei
  have t := congrArg Prod.fst ei
  exact t.symm

lemma terminal_eq (H : Env P) (s) {t} (dt : Adjacent l A t (fun i => (b i).ticket s)) :
    ∀ᶠ i in l, (b i).terminal s (c i) (t i) =
      ((b i).half s).z ((b i).repEnergy (c i) s, (b i).repBase s (c i), t i) := by
  filter_upwards [(H.half.estimates (h.near s dt.sub)).exact, h.positive] with i e hg
  rw [repArgs_eq _ _ _ hg, e.reset_z]; rfl

lemma repNear (s) {t} (dt : Adjacent l A t (fun i => (b i).ticket s)) :
    Half.Near l (fun i => (b i).half s) G₀
      (fun i => ((b i).repEnergy (c i) s, (b i).repBase s (c i), t i)) :=
  h.rep.scene.near s <| ((Adjacent.zero (h.repFuel.tiny h.toBatch s)).prod
    (((h.rep_base s).adj h.tiny_w).prod dt)).sub

lemma repPin_bound (s) {ω} (dω : Within l A W ω (fun i => (b i).ωc (c i))) :
    Within l A W (fun i => (b i).repPin s (c i) (ω i))
      (fun i => (b i).pin0 ((G₀) i)) :=
  dω.prod ((Within.zero ((h.repFuel.energy _).trans h.w2)).prod
    ((h.rep_base s).fst.prod (h.rep_base s).snd.fst))

end Range

attribute [local irreducible] direct ticketAt star

lemma Booked.key_tiny (h : Booked l b n c η) : Tiny l A η :=
  h.tiny_w.of_modLe h.key

/-- In the representative frame the solved flight is an exact trial. Thus
we can compare to the explicit straight solution. -/
lemma Booked.velocity (h : Booked l b n c η) (H : Env P) (s) :
    Tame 2 l A η (fun i z =>
      ((b i).ticketAt s (n i) (c i) z).1 - (b i).star s (c i) ((b i).ωn (n i)))
      (fun i => (b i).d.L⁻¹) := by
  have r := h.repRoster h.roster
  have f := h.repFuel
  have du : Tracks 3 l A η (fun i => (b i).repParam s (c i))
      (fun i => origin P ((G₀) i)) :=
    let da := (h.rep_base s).adj h.tiny_w
    Tracks.prod ⟨.const (da.moderate r.base), da⟩ ⟨.id h.key_tiny.moderate, .zero h.key_tiny⟩
  have t := r.trial H f s du
  have cmp := (t.compare H r.tiny_ε (.refl ..) (r.fits H f s du) (t.pin_tracks H) .refl).fst
  refine cmp.error.congr ?_
  have mf := micro_fst (a := A) (x := η) (l := l)
  have dk := adjacent_micro.trans ((Adjacent.zero h.key_tiny).reindex mf)
  have dk' := dk.sub
  simp only [sub_zero] at dk'
  filter_upwards [(h.reindex mf).ticket_eq H s (h.roster.reindex mf) dk'] with p ep
  rw [ep, ← direct_star]; rfl

lemma Booked.flights (h : Booked l b n c η) (H : Env P) (s) :
    Flights l b s n c η :=
  h.roster.flights H (h.actual_le s) (h.velocity H s)

namespace Range

variable (h : Range l b c) (H : Env P) (s : Side)
include h H

local notation "ω" => fun i => Bridge.ωc (b i) (c i)

lemma axis_out :
    OuterUnit l (fun i => (b i).d.o)
      (fun i => ⟪axis _ 0, ((b i).out0 s ((G₀) i)).2.2⟫) := by
  have σ (i) : (c i).rep.gr.sigma = 1 := rfl
  simp only [out0, pushV, σ, mul_one, rep_Q, real_inner_smul_right]
  refine .of_lim ?_
  filter_upwards [(Axial.axis_ticket h.toBatch H s.flip).fibers, (h.gainCompact s.flip).fibers]
    with p ⟨x, hx, dx⟩ ⟨k, hk, dk⟩
  exact ⟨_, mul_ne_zero hk.2.ne' hx, dk.snd_nhds.mul dx⟩

lemma twist : ModUnit l A (fun i => ⟪axis _ 0,
    fderiv ℝ ((b i).star s (c i)) ((ω) i) 1⟫) := by
  simp only [star_slope]
  exact h.rep.scene.slope_unit H s
    ((h.rep.scene.pack_tracks H s).adj ((h.repPin_bound s .refl).adj h.tiny_w))
    (h.axis_out H s)

lemma stationed : Stationed l b s c := by
  have hr := h.rep.scene
  have ts := hr.direct_tracks H s
  have dp := h.repPin_bound s .refl
  have dp' := dp.adj h.tiny_w
  have est := H.half.estimates (h.near s (Adjacent.refl (x := fun i => (b i).ticket s)).sub)
  refine
    { ticket := h.ticket H s
      star := ?_
      twist := h.twist H s
      star_err := ?_
      terminal := ?_
      iso := ?_ }
  · have rp : Tracks 3 l A ω (fun i => (b i).repPin s (c i))
        (fun i => (b i).pin0 ((G₀) i)) :=
      ⟨(Tame.id (h.scene.wind H)).prod
        (.const (dp'.moderate (hr.pin_moderate H)).snd), dp'⟩
    exact (rp.trans ts).fst.tame.congr (.of_forall fun _ => direct_star ..)
  · have err := (ts.tame.within dp h.tiny_w).trans (.of_eventuallyEq (hr.direct_exact H s))
    simp only [← direct_star]
    exact err.fst.sub
  · have ma : Moderate l A (fun i => (((b i).q s).ang, c i)) :=
      (Within.adj (h.base_le s) h.tiny_w).moderate h.scene.base
    exact ((Tame.const (h.energy s).moderate).prod
      ((Tame.const ma).prod (Tame.id (h.ticket H s)))).trans (est.z.scale (h.subscale s))
  · exact est.dz.scale (h.subscale s)

end Range

/-! ## Computation in the representative frame -/

section

open NC

variable {S : Late P.Outer α} {s : Side}

namespace Known

variable (k : Known b S s c) (h : Range S.l b c) (H : Env P)

include k

lemma aware₀ : Seen S (fun i => (b i).d) := (k.aware .future).toSeen

lemma window : PowerWindow S A W := k.aware₀.window_w

include H

lemma read (j) : Readable S (fun i => (b i).q j) := H.legible (k.aware j).toSeen

lemma read₀ : Readable S (fun i => (b i).d) := k.read H .future

lemma gain (j) : Cheap S (fun i => (b i).gain j) := by
  cases j
  · simp only [gain_future]; exact Cheap.one.pair Cheap.one
  · simp only [gain_past]; exact (k.read₀ H).gain

include h

lemma gain_inv (j) : Cheap S (fun i => ((b i).gain j).2⁻¹) := by
  refine NCFixed.cheap (f := fun x : ℝ => x⁻¹) ?_ k.aware₀.proj (k.gain H j).snd
  filter_upwards [(h.gainCompact j).fibers] with p ⟨r, hr, d⟩
  exact ⟨_, d.snd_nhds, NCAt.id.inv hr.2.ne'⟩

lemma fuel (j) : Cheap S (fun i => (b i).repEnergy (c i) j) := by
  have hf : Cheap S (fun i => (b i).repEnergy (c i) .future) :=
    (((k.gain H s).snd.pow 2).mul k.energy).congr
      (.of_forall fun i => (b i).repEnergy_consistent (c i) s)
  refine (((k.gain_inv h H j).pow 2).mul hf).congr (.of_forall fun i => ?_)
  dsimp only
  rw [← (b i).repEnergy_consistent (c i) j, inv_pow,
    inv_mul_cancel_left₀ (pow_ne_zero 2 ((b i).gain_pos j).2.ne')]

omit H h in
lemma data : Cheap S (fun i => (b i).repBase s (c i)) :=
  k.ang.pair k.rep

lemma ticket (j) : Cheap S (fun i => (b i).ticket j) :=
  H.half.cheap_ticket (k.aware j) (h.active j)

lemma terminal {t} (ct : Cheap S t)
    (dt : Adjacent S.l A t (fun i => (b i).ticket s)) :
    Cheap S (fun i => (b i).terminal s (c i) (t i)) :=
  (H.half.cheap_z (k.aware s) (h.repNear s dt)
    ((k.fuel h H s).pair (k.data.pair ct))).congr
      (EventuallyEq.symm (h.terminal_eq H s dt))

/- Straight velocity via `answer`. -/

lemma stuck : Cheap S (fun i => (b i).rows s (coords ((b i).repBase s (c i)))) := by
  have fit := (H.layouts.fit.reindex (h.tendsto s)).scale (h.subscale s)
  have dx := (h.rep_base s).adj h.tiny_w
  have cY := fit.cheap_encode h.rep.scene.grBox k.window.subscale (k.read H s).y
    (k.data.fst.pair k.data.snd.fst) (dx.fst.prod dx.snd.fst).sub
  have g := k.gain H s
  exact Cheap.pi fun i =>
    (g.fst.smul (cY.apply i).fst).pair (g.snd.smul (cY.apply i).snd)

lemma pack {ω} (cw : Cheap S ω) :
    Cheap S (fun i => (b i).pack s ((b i).repPin s (c i) (ω i))) := by
  have cm : Cheap S (fun _ => (P.sep, P.κ)) := by
    refine NCFixed.cheap (f := fun m => (P.t.sep m, P.t.k m)) ?_ k.aware₀.proj k.aware₀.mass
    exact .of_forall fun _ => ⟨_, tendsto_const_nhds,
      (P.t.ncAt_sep NCAt.id).pair (P.t.ncAt_k NCAt.id P.m_pos)⟩
  have cg : Cheap S (fun i => (b i).guess (G₀ i)) := by
    have e (i) : (G₀ i).sigma = 1 := rfl
    simp only [guess, Gr.timeFactor, e, one_pow, div_one]
    exact k.rep.fst.fst.snd.snd.mul (k.read₀ H).time
  exact cm.pair (((k.fuel h H _).pair cw).pair (cg.pair (k.stuck h H)))

lemma star {ω} (cw : Cheap S ω)
    (dw : Within S.l A W ω (fun i => (b i).ωc (c i))) :
    Cheap S (fun i => (b i).star s (c i) (ω i)) := by
  simp only [star_eq]
  cases isEmpty_or_nonempty α
  · exact Cheap.zero.congr (.of_forall fun i => isEmptyElim i)
  have : Nonempty (Leg P.D.p) := ⟨(b (Classical.ofNonempty)).d.leg⟩
  refine (k.gain_inv h H s).smul
    (NCGuard.cheap (f := fun L => answer L s) ?_ k.aware₀.proj (k.read₀ H).leg
      (k.pack h H cw)).fst
  have r := h.rep.scene
  have dc := (r.pack_tracks H s).adj ((h.repPin_bound s dw).adj h.tiny_w)
  filter_upwards [r.goodLim H s, dc.sub.fibers h.above] with p ⟨L, z, hL, hz, good⟩ d
  exact ⟨_, _, hL, tendsto_of_sub_tendsto d hz.fst_nhds, good.answer_nc⟩

/- Actual velocity etc via Newton. -/

lemma mark {t} (ct : Cheap S t) : Cheap S (fun i => (b i).mark (t i)) := by
  have h1 : 1 < P.D.d := P.D.two_le
  have h0 := Nat.zero_lt_of_lt h1
  simp only [Bridge.mark, inner_axis_left h0, inner_axis_left h1]
  have v := (ct.snd.sub (k.ticket h H .future).snd).ofLp_pi
  exact (v.apply _).pair (v.apply _)

lemma key {x} (cx : Cheap S x) :
    Cheap S (fun i => (b i).key s (x i)) := by
  unfold Bridge.key
  refine cx.snd.fst.snd.snd.pair (k.mark h H ?_)
  split
  · exact cx.fst
  · exact cx.snd.snd

local notation "start₀" => fun i => (base P (G₀ i), start (b i) s (G₀ i))

lemma center : Cheap S start₀ :=
  have cg : Cheap S (fun i => base P (G₀ i)) :=
    Cheap.zero.pair ((k.rep.fst.fst.pair Cheap.zero).pair Cheap.zero)
  cg.pair ((k.ticket h H s).pair (cg.pair (k.ticket h H s.flip)))

/-- Evaluating the representative constraint on the micro tube. -/
lemma constraint (r : Roster S.l b G₀ n) (cn : Free S n)
    {x} (cx : Cheap S x) (dx : Adjacent S.l A x start₀) :
    Cheap S (fun i =>
      (b i).constraint s (n i) ((b i).repEnergy (c i)) (x i).1 (x i).2) := by
  have e (j) := Adjacent.zero (h.repFuel.tiny h.toBatch j)
  have l := H.half.cheap_middle (k.aware s)
    (r.near s ((e s).prod (dx.fst.prod dx.snd.fst)).sub) (r.countNear s)
    ((k.fuel h H s).pair (cx.fst.pair cx.snd.fst)) cn
  have t := H.half.cheap_middle (k.aware s.flip)
    (r.near s.flip ((e s.flip).prod dx.snd.snd).sub) (r.countNear s.flip)
    ((k.fuel h H s.flip).pair cx.snd.snd) cn
  exact (k.key h H cx.snd).pair (t.sub l)

/-- Evaluating the port coordinate via Newton for the augmented
constraint (the system including the supplied base in both
argument and value). -/
lemma z (w : Booked S.l b n c η) (cn : Free S n) (cη : Cheap S η) :
    Cheap S (fun i => (b i).z s (n i) (c i) (η i)) := by
  have r := h.repRoster w.roster
  have du : Within S.l A W (fun i => (b i).repParam s (c i) (η i))
      (fun i => origin P (G₀ i)) :=
    (h.rep_base s).prod (.zero w.key)
  have dx : Within S.l A W
      (fun i => ((b i).repBase s (c i), (b i).repSolve s (n i) (c i) (η i))) start₀ :=
    (h.rep_base s).prod (r.bound H h.repFuel s du)
  have sol := (r.solved H h.repFuel s (du.adj h.tiny_w)).2
  have cx := (r.family H h.repFuel s).augment.cheap_of_map k.window (k.center h H)
    (fun y cy dy => cy.fst.pair (k.constraint h H r cn cy (Within.adj dy h.tiny_w)))
    dx.sub (k.data.pair ((cη.pair Cheap.zero).congr (EventuallyEq.symm sol)))
  have t := k.terminal h H cx.snd.fst ((dx.adj h.tiny_w).snd.fst)
  refine t.congr ?_
  filter_upwards [h.ticket_eq H s w.roster w.key_tiny] with i e
  rw [Bridge.z, e]

lemma available : Available b S s c where
  ticket := k.ticket h H s
  star := k.star h H
  terminal := k.terminal h H
  z := k.z h H

end Known

end

/-! ## Transfer of shape and volume -/

/-- Ideal reparameterization, parameterized also by winding. -/
def model (b : P.Bridge) (x : Booking P.D × ℝ) : Booking P.D :=
  ((b.d.cross (x.1.1.1, x.2), x.1.2.1), x.1.1.2, x.1.2.2)

def modelCenter (b : P.Bridge) (g : Gr P.D.d) : Booking P.D × ℝ :=
  ((Seat.center _ g, 0), b.wind g)

local notation "W₂" => fun i => Query.w (d (b i)) ^ 2
local notation "ω" => fun i => Bridge.ωn (b i) (n i)
local notation "z" => fun i => (c i, η i)
local notation "F" => Side.future

attribute [local irreducible] Query.cross

namespace Booked

variable (h : Booked l b n c η) (H : Env P)
include h

lemma center :
    Within l A W (fun i => (z i, ω i)) (fun i => (b i).modelCenter (G i)) :=
  (Within.prod h.center_le (.zero h.key)).prod h.count

include H

/-- Tame comparison to the zero-level forward transfer at counted
winding, even for the derivative as needed for the Jacobian. -/
lemma shadows : Shadows 2 l A z W₂
    (fun i => (b i).flip F (n i)) (fun i x => (b i).model (x, ω i)) := by
  -- Apply site comparison, also dropping the levels to zero.
  have du := h.roster.actual_tracks (Within.adj (h.actual_le F) h.tiny_w)
  have t := h.roster.trial H h.fuel F du
  have tp : Tracks 3 l A z (fun i x => (ω i, 0, 0, x.1.1))
      (fun i => (b i).pin0 (G i)) :=
    (t.pin_tracks H).fst.prod
      ((Tracks.const (.const _)).prod ((Tracks.const (.const _)).prod du.fst.snd.fst))
  have cmp := t.compare H h.tiny_w2 Batch.ε_le (h.roster.fits H h.fuel F du) tp
    (.prod .refl (.prod (.const (.zero (h.fuel.energy F)))
      (.prod (.const (.zero (h.levels F).snd)) .refl)))
  refine .prod (.prod (cmp.snd.fst.snd.trans ?_) ?_) .refl
  · exact .of_eq (.of_forall fun _ => direct_cross ..)
  · have sol := (h.roster.reindex micro_fst).solved H (h.fuel.reindex micro_fst) F du.adj_micro
    refine .of_eq (sol.2.mono ?_)
    intro x e
    have e' := congrArg (Prod.fst ∘ Prod.fst) e
    exact e'

end Booked

namespace Scene

variable (h : Scene l b g) (H : Env P)
include h H

lemma cross : Crosses l (fun i => (b i).d) g :=
  H.straight.crosses h.query h.grBox

lemma tame :
    Tame 2 l A (fun i => (b i).modelCenter (g i)) (fun i => (b i).model) := by
  have m : Moderate l A (fun i => (b i).modelCenter (g i)) :=
    (h.base.snd.prod (.const _)).prod (h.wind H)
  have t := Tame.id (k := 2) m
  have c := (t.fst.fst.fst.prod t.snd).trans ((h.cross H).tame 2)
  exact (c.prod t.fst.snd.fst).prod (t.fst.fst.snd.prod t.fst.snd.snd)

lemma proj : Tame 2 l A (fun i => (b i).d.crossCenter (g i))
    (fun i => (b i).d.fiberProj) := by
  have t := Tame.id (k := 2) (h.base.snd.fst.prod (h.wind H))
  exact t.fst.snd.prod
    ((t.snd.div t.fst.fst.snd.snd (Gauge.room_box h.grBox).zetaU).sub
      (.const (h.«ω» H)))

omit H in
lemma proj_zero :
    ∀ᶠ i in l, (b i).d.fiberProj ((b i).d.crossCenter (g i)) = 0 := by
  filter_upwards [h.mem] with i hi
  simp only [Query.crossCenter, Query.fiberProj, mul_div_cancel_left₀ _ (Half.positive hi).zeta.ne',
    sub_self]
  rfl

lemma linearize {x} (dx : Within l A W x (fun _ => 0)) :
    Within l A W₂ (fun i => (b i).d.fiberMove (x i)) (fun i => (b i).d.M (x i)) := by
  have t := (H.straight.fiber 2).reindex h.query
  have d := (t.remainder (dx.adj h.tiny_w).sub).trans (show ModLe _ _ _ W₂ from by growth [dx.sub])
  refine d.congr_left ?_
  filter_upwards [h.query.eventually H.straight.zero] with i hi
  simp [hi, Query.M]

end Scene

lemma Booked.shape (h : Booked l b n c η) (H : Env P) :
    ModLt l A (fun i =>
      (b i).d.fiberProj (((b i).across F (n i) (c i) (η i)).1, ω i) -
      (b i).d.M ((b i).d.fiberProj ((c i).1, ω i))) W := by
  -- First replace the actual across seat by its ideal counterpart, then
  -- descend to the quotient and linearize there.
  have cr := h.scene.cross H
  have dx := h.center.fst.fst.fst.prod h.center.snd
  have d := dx.adj h.tiny_w
  have dy := (((cr.tame 1).adj d).trans (.of_eventuallyEq cr.center)).prod d.snd
  have e : Within l A W₂
      (fun i => ((b i).across F (n i) (c i) (η i)).1)
      (fun i => (b i).d.cross ((c i).1, ω i)) := (h.shadows H).fst.fst.error.modLe
  have t := h.scene.proj H
  have e' := ((t.move dy.sub).within (e.prod .refl) h.tiny_w2).trans
    (.of_eventuallyEq (cr.quotient d.sub))
  have lin := h.scene.linearize H
    ((t.within dx h.tiny_w).trans (.of_eventuallyEq h.scene.proj_zero))
  exact (e'.trans lin).sub.trans_lt (by growth [h.tiny_w])

/-! ### Jacobian -/

lemma jac_swap {E B C : Type} [FastBox E] [FastBox B] [FastBox C]
    [FastVolume E] [FastVolume B] [FastVolume C]
    (x : (E × B) × B × C) (f : E → E) (h : DifferentiableAt ℝ f x.1.1) :
    jac (fderiv ℝ (fun y => ((f y.1.1, y.2.1), y.1.2, y.2.2)) x) =
      |(fderiv ℝ f x.1.1).det| := by
  let σ := ContinuousLinearEquiv.prodProdProdComm ℝ E B B C
  have d := (h.hasFDerivAt.prodMap x.1 (hasFDerivAt_id ..)).prodMap x (hasFDerivAt_id ..)
  change jac (fderiv ℝ (σ ∘ Prod.map (Prod.map f id) id) x) = _
  rw [(σ.hasFDerivAt.comp x d).fderiv, jac_comp rfl, jac_prodProdProdComm,
    jac_prodMap, jac_prodMap, jac_id, jac_id, one_mul, mul_one, mul_one, jac_eq_abs_det]

section

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastBoxCLM

variable {E B : Type} [FastBox E] [FastBox B] {a w : α → ℝ}
  {f : α → E → E} {p q : α → E × B} {j : α → E × B → E}

lemma shadow_deriv
    (hj : Tame 2 l a q j) (d : Adjacent l a p q)
    (hw : Tiny l a w)
    (s : Shadows 2 l a (fun i => (p i).1) w f (fun i x => j i (x, (p i).2))) :
    Adjacent l a (fun i => fderiv ℝ (f i) (p i).1)
      (fun i => fderiv ℝ (fun x => j i (x, (q i).2)) (q i).1) := by
  have t := (hj.move d.sub).diff
  refine Adjacent.trans ?_ (hj.partial_left.adj d)
  refine (hw.of_modLe s.error.fderiv.modLe).congr ?_
  filter_upwards [s.error.diff, t] with i ds dj'
  have dj : DifferentiableAt ℝ (fun x => j i (x, (p i).2)) (p i).1 :=
    dj'.comp (p i).1 (f := fun x => (x, (p i).2)) (by fun_prop)
  rw [fderiv_fun_sub _ dj]
  exact (ds.add dj).congr_of_eventuallyEq (.of_forall fun _ => (sub_add_cancel ..).symm)

-- Since the model has moderate unit determinant, the Jacobian is tame here.
lemma shadow_jac [FastVolume E]
    (hj : Tame 2 l a q j) (d : Adjacent l a p q) (hw : Tiny l a w)
    (s : Shadows 2 l a (fun i => (p i).1) w f (fun i x => j i (x, (p i).2)))
    {r} (hr : ModUnit l a r)
    (e : ∀ᶠ i in l, jac (fderiv ℝ (fun x => j i (x, (q i).2)) (q i).1) = r i) :
    Tiny l a (fun i => jac (fderiv ℝ (f i) (p i).1) - r i) := by
  have m := hj.partial_left.moderate
  have h := (Tame.id (k := 1) m).jac (modIso_iff_jac.mpr ⟨m, by growth [hr, e]⟩)
  exact ((h.adj (shadow_deriv hj d hw s)).trans (.of_eventuallyEq e)).sub

end

lemma Booked.transfer (h : Booked l b n c η) (H : Env P) :
    Transfer l b n c η := by
  refine ⟨h.shape H, ?_⟩
  have u := H.straight.iso.jac
  simp only [jac_eq_abs_det] at u
  refine shadow_jac (h.scene.tame H) (h.center.adj h.tiny_w) h.tiny_w2
    (h.shadows H) (u.comp_tendsto h.query) ?_
  have cr := h.scene.cross H
  have d := ((cr.tame 1).section_left (h.scene.base.snd.fst.prod (h.scene.wind H))).diff
  filter_upwards [cr.det, d] with i det hi
  exact (jac_swap ((b i).modelCenter (G i)).1 _ hi).trans (congrArg abs det)

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Bridge

namespace OAI.MathematicalPhysics.NewtonianGravity.One

/-- Paper I §J: specification for gluing successive encounters. -/
public theorem joinSpec (k : K.Spec) (P : Problem) (l : P.Layouts) (e : P.Legible)
    (s : P.Straight) (i : P.GoodInput) (f : P.GoodHalf) : P.GoodJoin := by
  have H : Problem.Bridge.Env P := ⟨k, l, e, s, i, f⟩
  exact
    { stationed := fun _ h => h.stationed H _
      flights := fun _ h => h.flights H _
      transfer := fun h => h.transfer H
      available := fun h a => a.available h H }

end OAI.MathematicalPhysics.NewtonianGravity.One
