module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Rack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Replay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Track
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Veil
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt

/-!
# Linear upgrade: replay tests

We want the pointwise `Swing` estimate. To linearize the nonlinear
error calculation with sharp prices and without having to bound
variations of solutions on entire spacetime domains, we rotate
the core (regular metric and slots) and inspect the equation with
the remainder **frozen**. We use nonlinear local error estimates on
a plot, with symbol masks paying only one rotation derivative. The
rotation satisfies exact slot evolution (not an affine perturbation
there) to let us use these estimates directly.

* `Track` is the qualitative variation of fields along such a
  plot (with UCAt for all orders); `Blend` tracks prices/costs with
  this simple mask. If the zero section is cheaper than the
  full plot, we can work with the cheaper price while paying
  more for the single variation (`recost`).
* Replay: build the rotation on a germ.
* Chart calculus: `push`/`pull` of tracks between lab and aligned variables;
  hence the keys `credit_track` (variation at regular core) and `net_track`
  (variation with non-regular components added to it).
* Supply this replay to the local calculus (`cribs`, `pulse_at`).
* `tide`, `estimated`: repeat the nonlinear estimate of the error
  on the plot; also estimate the equation applied to the frozen sharp
  remainder. The subtlety to getting the quadratic bound is recosting
  the shifted field with no R loss. By the key identities the variation
  is exactly `due`; so we can read off our claim.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft

set_option autoImplicit false

open Filter Topology

open scoped Dominance EvRW

open Wedge Cyl ER Set Aug Gauge
open Source (Config)
open scoped Accelerate

variable {c : Config} [c.Ready] {B : Loft c}

/-! ## Linear residual interface

The **invoice** is the variation of the equation, carried with the
chart (baseline equation vanishes; no advection term). Offset by:

* **credit**, the analogous variation taken at the regular core
  (including advection since this baseline residual needn't vanish)
* main linear wave operator on the variation of the remainder.

What remains **due** is an error we'll be able to absorb at full depth.
-/

section
variable (B : Loft c) (u : ℋ (Feed ℝ)) (x : ℋ (Run c ℝ)) (a : ℋ TenF)

def invoice := (B.ice.linF B.p.g x.g ∘ B.p.phi : ℋ TenF)

def credit := (carry B.p x (B.ice.F B.A) (B.ice.linF B.A a) : ℋ TenF)

def due :=
  (B.invoice x - Pool.lhs (B.desk.eWave B.p.G) (B.drem u x a) - B.credit x a : ℋ TenF)

end

/-- Local linear problem, priced at H.
`x` is the variation in the actual solution; `a` instead extends the
variation of the regular core (in lab variables), with matching trace
on the ray. `drem` the variation of `rem`. -/
structure Swing (P : Room B) (z : P.pool.Spot) (H : ℋ ℝ)
    (u : ℋ (Feed ℝ)) (x : ℋ (Run c ℝ)) (a : ℋ TenF) : Prop extends Actual P z where
  cue : B.Cue u H
  speed : Ev (u.speed = 0)
  seats : B.G.Sym ⊤ x.slots z.t (fun _ => P.R) H
  base (y : ℋ (X 4)) : Chord z y → B.G.Sym ⊤ a (B.p.phi y) (fun _ => P.R) H
  coherent : B.Coherent u x a z.t
  reg : Ev (∀ᶠ y in 𝓝 z.y, CAt 2 (B.drem u x a) y)

variable {P : Room B}

def claim (z : P.pool.Spot) (H : ℋ ℝ) : ℋ ℝ :=
  H * P.R ^ (3 * c.r) * z.d ^ (order c - 1)

section
variable {x : ℋ (Run c ℝ)} {a : ℋ TenF} {y : ℋ (X 4)}

lemma Good.credit_eq (h : B.Good)
    (hf : Ev (B.ice.F B.p.g =ᶠ[𝓝 (B.p.phi y)] 0))
    (hg : Ev (B.A =ᶠ[𝓝 (B.p.phi y)] B.p.g))
    (ha : Ev (a =ᶠ[𝓝 (B.p.phi y)] x.g)) :
    Ev (B.invoice x =ᶠ[𝓝 y] B.credit x a) := by
  evt [hf, hg, ha, h.through_phi (y := y)] with f g e t
  have q := (F_congr g _).trans f
  filter_upwards [t.eventually q.eventually_nhds, t.eventually (lin_congr g e B.ice)]
    with p qp ep
  have q' : B.ice.F B.A =ᶠ[𝓝 (B.p.phi p)] 0 := qp
  rw [invoice, credit, carry, q'.fderiv_eq, ep]
  simp

end

/-! ## Track helpers -/

section
variable {E ι F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {y : ℋ E} {f : ℋ (Pin → E → F)} {a b : ℋ (E → F)}
variable {G : Gauge} {s pc : ℋ ℝ}

/-- Transfer static supply on `a` to the full plot using the price for
its variation `b`. -/
lemma Track.supply [Fintype ι] (h : Track f y a b) {k : ℕ} {R : ℋ ℝ}
    (hr : G.Dom (1 : ℋ ℝ) R) (hs : G.Dom (s * R ^ k) pc)
    (ha : Supplied G k (fun _ : Pin => a) 0 y 1 R .simple)
    (hb : G.Sym ⊤ b y (fun _ => R) s) :
    Supplied G k f 0 y (fun _ => pc) R .simple where
  sym w hw := by
    apply (h.word w).blend (without_expected_type Shell.sym_freeze (ha.sym w hw))
    apply (hb.pds w le_top).mono
    simp only [List.map_const', List.prod_replicate]
    dominance only [hr, hs, hw]
  tame w hw := by
    evrw [h.zero.mono fun e => pds_congr w e]
    exact ha.tame w hw

end

lemma Track.input {f : ℋ (Pin → TenF)} {a b : ℋ TenF} {y : ℋ (X 4)} {i : ℋ Frozen}
    (h : Track f y a b) (hi : Smooth i.data y) :
    Track (fun p => i.input (f p)) y (i.input a) ((0 : Frozen).input b) := by
  apply Track.pi
  intro α
  cases α
  · exact h.coord _
  · exact (h.word [_]).coord _
  · exact (h.word [_, _]).coord _
  · change Track _ _ _ (fun v => (0 : Frozen).data v _)
    simp only [Frozen.data_zero]
    exact (static_test hi).coord _

/-- Cash out the definition of `linF`. -/
lemma Track.frozen {f : ℋ (Pin → TenF)} {a b : ℋ TenF} {y : ℋ (X 4)} {i : ℋ Frozen}
    (h : Track f y a b) (hi : Smooth i.data y)
    (ht : Ev (∀ᶠ v in 𝓝 y, Temporal (unpack (a v)))) :
    Track (fun p => i.F (f p)) y (i.F a) (i.linF a b) := by
  have good : Ev (∀ᶠ v in 𝓝 y, (i.input a v).Good) :=
    ht.mono fun g => g.mono fun _ e => Inp.good_of_temporal e
  have t := (h.input hi).after (static_test (UCAt.of_ev (good.mono fun g =>
    Inp.localF_cAt g.self_of_nhds)))
  refine t.follows (Ev.all .rfl) ?_
  evt [good] with g
  filter_upwards [g] with v e
  rw [Inp.fderiv_localF e, Pi.zero_apply, zero_add]
  rfl

variable {z : P.pool.Spot} {H : ℋ ℝ} {u : ℋ (Feed ℝ)}
  {x : ℋ (Run c ℝ)} {a : ℋ TenF}

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : ℋ (Pin → X 4 → E)} {s t pc qc : ℋ ℝ}

omit [c.Ready] in
lemma unsubtract (hg : (z.hard pc).At ⊤ g s) (hf : (z.hard pc).At ⊤ (f - g) s) :
    (z.hard pc).At ⊤ f s :=
  Sym.congr (Sym.add hf hg) (Ev.all (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm))

lemma resize (h : Scene P) (hf : (z.hard pc).Shifts ⊤ f s) {g : ℋ (X 4 → E)}
    (hg : z.soft.Shifts ⊤ (fun _ => g) t) (he : Ev (f 0 =ᶠ[𝓝 z.y] g))
    (hs : B.G.Dom (s * pc) (t * qc)) : (z.hard qc).Shifts ⊤ f t where
  uc := hf.uc
  bound w hw := Blend.recost (f := fun p => pds w (f p) ∘ z.map)
    (hf.bound w hw) (spot_congr (h.harder (soft_freeze (hg.bound w hw)))
      (he.mono (pds_congr_ev w))) hs

omit [c.Ready] in
lemma read {b d : ℋ (X 4 → E)} (hf : (z.hard pc).At ⊤ f s) (hd : Track f z.y b d) :
    z.At ⊤ d (s * pc) := by
  refine Track.sway (f := fun p => f p ∘ z.map) (a := b ∘ z.map) ?_ hf
  exact ⟨hf.1, (hd.jet.and (tend_map z)).mono fun e => e.2.eventually e.1⟩

end

/-! ## Building the local rotation -/

namespace Swing
variable (h : Swing P z H u x a)
include h

/-- Locally in t, vary the regular core linearly in lab variables;
rotate slot trajectories by exact dynamics. This doesn't change
the rates: we assume zero speed variation. -/
def q (_h : Swing P z H u x a) : ℋ (Pin → Play c) :=
  fun p =>
    let b := B.p.feed + p 0 • u
    let g := B.A + p 0 • a
    ⟨B.p.toStage, b, (g, Source.replay B.ice g b.rates z.t (B.p.slots z.t + p 0 • x.slots z.t))⟩

abbrev D : ℋ (Pin → Wedge.Desk c) := fun p => ⟨B.ice, (h.q p).slots⟩
abbrev mat := (fun p => (h.q p).G : ℋ (Pin → TenF))
abbrev prof := (fun p => (h.q p).profile : ℋ (Pin → Source.Profile))
abbrev pulse := (fun p => (h.D p).cusp (h.mat p) B.b B.p.L (h.prof p) : ℋ (Pin → TenF))

omit [c.Ready] in
lemma qrates : Ev (∀ p, (h.q p).rates = B.b) := by
  evt [h.speed, h.rates] with e r
  intro p; change B.p.rates + p 0 • u.speed = _
  rw [e, smul_zero, add_zero, r]

lemma replay (k : ℕ) (hk : 2 ≤ k) :
    Ev (CAt k (fun w => (h.q w.1).slots w.2) (0, z.t) ∧
      (∀ᶠ w : Pin × ℝ in 𝓝 (0, z.t),
        let p := h.q w.1
        Source.Usable (c.arity + 1) B.ice p.g p.rates w.2 (p.slots w.2) ∧
        HasDerivAt p.slots (p.velocity w.2) w.2) ∧
      (∀ᶠ s in 𝓝 z.t, Source.Run 0 (fun r => (h.q (thread r)).slots s)
        (B.p.slots s) (x.slots s))) := by
  have a' : Smooth a (B.p.ray z.t) := (h.base _ z.soft.on_root).uc
  evt [(h.germ z.t).usable, (h.set_ray z.t).uc (k+c.arity) le_top,
    (h.A_sym (B.p.ray z.t)).uc (k+c.arity) le_top, a' (k+c.arity) le_top,
    h.velocity_all, h.coherent] with g f i b s d
  rw [Nat.cast_add] at f i b
  have snd : CAt (↑k + ↑c.arity) Prod.snd ((0 : ℝ), (B.p.pose z.t).event z.t) := contDiffAt_snd
  obtain ⟨C, U, X⟩ := Source.replay_local (k := k)
    (f := fun _ => B.ice) (g := fun r => B.A + r • a)
    (v := fun r => B.p.rates + r • u.speed)
    (s := B.p.slots) (t := z.t) (ds := x.slots)
    (by exact_mod_cast hk)
    (by simp only [zero_smul, add_zero]
        exact ⟨g.good, g.valid, g.temporal, g.reg.lower le_self_add, g.data.lower le_self_add⟩)
    (snd.thenPost f)
    ((snd.thenPost i).add (contDiffAt_fst.smul (snd.thenPost b)))
    (by unfold CAt; fun_prop)
    (by simp only [zero_smul, add_zero]; exact Eventually.of_forall s)
    (d.mono fun _ => And.right)
  have j : CAt k (fun w : Pin × ℝ => (w.1 0, w.2)) (0, z.t) := by unfold CAt; fun_prop
  exact ⟨j.thenPost C, j.continuousAt.eventually U, X.mono fun _ e => ⟨e.1, e.2⟩⟩

lemma seat_track : Track (fun p => (h.q p).slots) z.t B.p.slots x.slots where
  plot n _ := (h.replay (n + 2) (by omega)).mono fun e => e.1.lower (by simp)
  jet := (h.replay 2 le_rfl).mono fun e => e.2.2

omit h [c.Ready] in
lemma rotated_velocity {p : Play c} {t : ℝ}
    (hu : Source.Usable (c.arity + 1) p.par.base p.g p.rates t (p.slots t))
    (hs : HasDerivAt p.slots (p.velocity t) t)
    (hv : ∀ᶠ s in 𝓝 t, (p.pose s).Valid) :
    HasDerivAt p.slots (Source.velocity p.par.base (p.G ∘ p.psi) p.rates t (p.slots t)) t := by
  have tt : Tendsto (fun y : X 4 => y 0) (𝓝 (p.ray t)) (𝓝 t) :=
    (continuous_apply 0).continuousAt (x := p.ray t)
  have e : p.G ∘ p.psi =ᶠ[𝓝 (p.ray t)] p.g :=
    (tt.eventually hv).mono fun _ g => congrArg p.g (Source.chart_unchart g)
  have hr : CAt (c.arity + 1) p.g (p.ray t) := hu.reg
  have d : Source.velocity p.par.base (p.G ∘ p.psi) p.rates t (p.slots t) = p.velocity t :=
    DataJet.velocity_congr hu (hr.congr_of_eventuallyEq e) (tape_congr e)
  rwa [d]

lemma exact_joint : Ev (∀ᶠ w : Pin × ℝ in 𝓝 (0, z.t),
    (h.D w.1).ExactAt (h.mat w.1) B.b w.2) := by
  evt [(h.replay 2 le_rfl).mono fun g => g.2.1, h.solves, h.qrates] with g s e
  filter_upwards [g.eventually_nhds, g] with w near now
  rw [← e w.1]
  refine ⟨rotated_velocity (p := h.q w.1) now.1 now.2 ?_,
    now.1.valid.scale_cov s.2.1.scale w.2⟩
  have d : Tendsto (fun t => (w.1, t)) (𝓝 w.2) (𝓝 w) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (d.eventually near).mono fun _ v => v.1.valid

/-! ## Reading tracks in moving charts -/

lemma valid : Ev (∀ᶠ w : Pin × ℝ in 𝓝 (0, z.t), ((h.q w.1).pose w.2).Valid) :=
  (h.replay 2 le_rfl).mono fun g => g.2.1.mono fun _ e => e.1.valid

section

variable {y : ℋ (X 4)} (hy : Ev (y 0 = z.t))
include hy

lemma map_plot {d : Source.Pose c → X 3 → X 3}
    (hd : ∀ p, p.Valid → ∀ r, CAt ⊤ (Function.uncurry d) (p, r)) :
    Plot (fun p y => X.cons (y 0) (d ((h.q p).pose (y 0)) (X.tail y))) y := by
  intro n k
  evt [hy, h.seat_track.plot n k, h.valid] with e g v
  rw [← e] at g v
  have t : CAt n (fun w : Pin × X 4 => w.2 0) (0, y) := by unfold CAt; fun_prop
  have r : CAt n (fun w : Pin × X 4 => X.tail w.2) (0, y) := by unfold CAt; fun_prop
  have p := CAt.thenPost (contDiffAt_fst.prodMk t) g.fst.fst
  have u := CAt.thenPost (p.prodMk r) ((hd _ v.self_of_nhds _).lower k)
  exact X.contDiff_cons.contDiffAt.comp _ (t.prodMk u)

/-- Track the chart at any point at the test time. -/
lemma forward : Track (fun p => (h.q p).phi) y B.p.phi (B.p.displace x) where
  plot := h.map_plot hy (fun _ g => g.smooth_fwd)
  jet := by
    evt [hy, h.seat_track.jet, h.charts] with time g c
    rw [← time] at g
    filter_upwards [(continuous_apply 0).continuousAt.eventually g] with v e
    have r := (e.clm (ContinuousLinearMap.fst ..)).clm (ContinuousLinearMap.fst ..)
    refine ⟨?_, Play.dphi_of_pose (c.pose_valid _) r.der r.eq⟩
    exact congrArg (fun w : Source.Pose _ => X.cons (v 0) (w.fwd (X.tail v))) r.eq

lemma pull {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a' b : ℋ (X 4 → F)} {f : ℋ (Pin → X 4 → F)}
    (hf : Track f (B.p.phi y) a' b) :
    Track (fun p => f p ∘ (h.q p).phi) y (a' ∘ B.p.phi) (carry B.p x a' b) :=
  (h.forward hy).after hf

end

omit [c.Ready] in
lemma undo {f g : ℋ TenF}
    (he : Ev (f ∘ B.p.phi =ᶠ[𝓝 z.y] g ∘ B.p.phi)) :
    Ev (f =ᶠ[𝓝 (B.p.phi z.y)] g) := by
  evt [he, h.charts] with e c
  change f =ᶠ[𝓝 (c.homeo z.y)] g
  rw [← c.homeo.map_nhds_eq]
  exact e

lemma round :
    Ev (∀ᶠ w : Pin × X 4 in 𝓝 (0, z.y), (h.q w.1).psi ((h.q w.1).phi w.2) = w.2) := by
  evt [h.valid] with v
  have c : ContinuousAt (fun w : Pin × X 4 => (w.1, w.2 0)) (0, z.y) := by fun_prop
  exact (c.eventually v).mono fun _ => Source.unchart_chart

/-- Invert `pull`. Indeed take any track through the proposed
lab field; pull it back; now we have two tracks through `f`.
So we can identify the zeroth-order term a'. With a' in hand,
pull again; identify the slope b the same way. -/
lemma push {f : ℋ (Pin → TenF)} {a' b : ℋ TenF}
    (hf : Track f z.y (a' ∘ B.p.phi) (carry B.p x a' b)) :
    Track (fun p => f p ∘ (h.q p).psi) (B.p.phi z.y) a' b := by
  have tm : Ev (z.y 0 = z.t) := Ev.all rfl
  let g := (fun p => f p ∘ (h.q p).psi : ℋ (Pin → TenF))
  have e : Ev (Function.uncurry f =ᶠ[𝓝 (0, z.y)]
      Function.uncurry (fun p => g p ∘ (h.q p).phi)) :=
    h.round.mono fun t => t.mono fun _ d => congrArg _ d.symm
  have back : Plot (fun p => (h.q p).psi) (B.p.phi z.y) :=
    h.map_plot (y := B.p.phi z.y) tm (fun _ g => g.smooth_back)
  obtain ⟨_, t⟩ := (back.after hf.plot (by
    evt [h.round, (h.forward tm).zero] with g e
    rw [← e.self_of_nhds]; exact g.self_of_nhds)).tracks
  have ea : Ev (g 0 =ᶠ[𝓝 (B.p.phi z.y)] a') :=
    h.undo ((((h.pull tm t).change e).zero.and hf.zero).mono fun c => c.1.symm.trans c.2)
  refine t.follows ea (h.undo ?_)
  have ev := ((h.pull tm (t.follows ea (Ev.all .rfl))).change e).unique hf
  exact ev.mono fun p => p.mono fun _ d => add_right_cancel d

lemma F_track {f : ℋ (Pin → TenF)} {a' b : ℋ TenF}
    (hf : Track f z.y (a' ∘ B.p.phi) (carry B.p x a' b))
    (ht : Ev (∀ᶠ v in 𝓝 (B.p.phi z.y), Temporal (unpack (a' v)))) :
    Track (fun p => (h.D p).F (f p)) z.y (B.ice.F a' ∘ B.p.phi)
      (carry B.p x (B.ice.F a') (B.ice.linF a' b)) :=
  h.pull (y := z.y) (Ev.all rfl) ((h.push hf).frozen (h.ice_sym (h.in_tube z)).uc ht)

/-! ## Reading the linear residual out of a rotated equation -/

lemma credit_track {f : ℋ (Pin → TenF)} (hf : Track f z.y B.M (B.turn x a)) :
    Track (fun p => (h.D p).F (f p)) z.y (B.ice.F B.A ∘ B.p.phi) (B.credit x a) := by
  exact h.F_track hf (temporal_near (h.A_sym (B.p.phi z.y)).uc (h.core_safe z z.soft.on_y))

lemma net_track {f : ℋ (Pin → TenF)}
    (hf : Track f z.y B.p.G (B.turn x a + dcusp B.p u x)) :
    Track (fun p => (h.D p).F (f p)) z.y (B.ice.F B.p.g ∘ B.p.phi)
      (B.invoice x - Pool.lhs (B.desk.eWave B.p.G) (B.drem u x a)) := by
  -- This is where the wave operator on drem comes from. Our
  -- field is missing drem in its variation. Use linearity for
  -- the lab equation and track calculus for the rest.
  let b := (x.g - B.drem u x a ∘ B.p.psi : ℋ TenF)
  have tf : Track f z.y B.p.G (carry B.p x B.p.g b) := by
    refine hf.follows (Ev.all .rfl) ?_
    evt [h.charts] with c
    exact Eventually.of_forall fun y => by
      simp only [b, drem, carry, Pi.add_apply, Pi.sub_apply, Function.comp_apply, c.psi_phi]
      abel
  refine (h.F_track tf h.lab_temporal).follows (Ev.all .rfl) ?_
  have bg : Smooth (b ∘ B.p.phi) z.y :=
    (h.push tf).slope.comp h.chart.phi.uc
  evt [bg.near 2, h.aligned z.y, h.cut, h.reg, h.eqn, h.through_phi (y := z.y),
    h.charts, h.lab_G, h.cancel b, h.cancel x.g] with r al t vv g p c lab eb ex
  filter_upwards [r, al, t, vv, p.eventually g.eventually_nhds] with y ry ay ty vy eq
  have eq' : B.ice.F B.p.g =ᶠ[𝓝 (B.p.phi y)] 0 := eq
  have s : x.g ∘ B.p.phi = b ∘ B.p.phi + B.drem u x a :=
    funext fun _ => by simp [b, c.psi_phi]
  have e := split_e ay ty (by simpa using ry) vy s
  simp only [Desk.linF, ex, eb, lab] at e
  rw [carry, eq'.fderiv_eq, Pi.sub_apply]
  have d : B.invoice x y = _ := e
  rw [d, add_sub_cancel_right]
  simp
  rfl

/-! ## Supply to local estimates -/

lemma mat_track {y : ℋ (X 4)} (hy : Chord z y) :
    Track h.mat y B.M (B.turn x a) :=
  h.pull hy.time (line_test (h.A_sym _).uc (h.base y hy).uc)

lemma transport {y : ℋ (X 4)} (hy : Chord z y) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g b : ℋ (X 4 → E)}
    (hg : B.G.Sym ⊤ g (B.p.phi y) 1 1)
    (hb : B.G.Sym ⊤ b (B.p.phi y) (fun _ => P.R) H) :
    B.G.Sym ⊤ (carry B.p x g b) y (fun _ => P.R) H := by
  refine h.chart.carry_sym h.pay
    (fun i => (unit_word hg [i]).cost (fun _ => h.pay)) hb ?_
  evrw [hy.time]
  exact h.seats

section
variable {pc : ℋ ℝ} (hp : B.G.Dom (H * P.R ^ c.W) pc)
include hp

lemma charge (k : ℕ) (hk : k ≤ c.N + 4) : B.G.Dom (H * P.R ^ k) pc := by
  dominance only [hp, h.large, hk.trans clocks]

lemma cribs : (z.hard pc).Cribs h.D h.mat where
  slots := h.seat_track.supply h.pay (h.charge hp _ le_rfl) (h.hard_cribs z).slots h.seats
  fields y hy := (h.mat_track hy).supply h.pay (h.charge hp _ le_rfl)
    ((h.hard_cribs z).fields y hy) (h.transport hy (h.A_sym _) (h.base y hy))
  data y hy := by
    have hs := h.ice_sym (h.chord_tube z hy)
    have t := h.pull hy.time (static_test hs.uc)
    exact t.supply h.pay (h.charge hp _ (by omega)) ((h.hard_cribs z).data y hy)
      (h.transport hy hs.of_ordinary Sym.zero)
  pose := by
    have e : Ev ((h.D 0).pose z.t = B.p.pose z.t) :=
      h.seat_track.zero.mono fun g => congrArg (fun v => v.1.1) g.self_of_nhds
    change ordinary.Safe _ ((h.D 0).pose z.t)
    evrw [e]
    exact h.pose _
  temporal y hy := by
    change ordinary.Safe _ (h.mat 0 y)
    evrw [(h.mat_track hy).zero.mono fun g => g.self_of_nhds]
    exact h.core_safe z hy
  germ := h.exact_joint

lemma tuned : (z.hard pc).Plays B.p.L h.prof where
  range := ⟨_, h.cue.stage, Ev.all (Eventually.of_forall fun p =>
    Cue.subset (B := B) (u := u) (p 0))⟩
  sym r := by
    have hs : B.G.Dom H (1 * pc) := by simpa using h.charge hp 0 (by omega)
    have a := h.profile r
    have b := h.cue.variation r
    exact (line_test a.uc b.uc).blend (a.cost (fun _ => h.pay))
      ((b.cost (fun _ => h.pay)).mono hs)

lemma pulse_at : (z.hard pc).At ⊤ h.pulse (P.R ^ c.W * z.d ^ Source.m B.b) :=
  (h.cribs hp).cusp (h.hard z pc) z.lit (h.tuned hp)

end

lemma hub_jet :
    Ev (∀ᶠ t in 𝓝 z.t,
      Source.Run 0 (fun r => hub (h.q (thread r)) t) (hub B.p t) (cog B.p x t)) := by
  evt [(h.mat_track z.soft.on_root).jet, h.seat_track.jet, h.coherent, h.axis_trace] with f g r a
  have tc : ContinuousAt (fun t => X.cons t focus) z.t := by fun_prop
  filter_upwards [tc.eventually f, g, r] with t ft gt rt
  rw [rt.1, a] at ft
  exact ft.pair gt

/-- Cusp: the axis trace matches; so its variation is as in Veil. -/
lemma pulse_track : Track h.pulse z.y B.p.cusp (dcusp B.p u x) where
  plot := (h.pulse_at Dom.refl).aligned
  jet := by
    have hy := h.toScene.closed z h.closed
    evt [h.hub_jet, h.cue.dpage_has hy, h.valid_hub, h.qrates] with g d v e
    filter_upwards [((continuous_apply 0).continuousAt (x := z.y)).eventually g, d] with y gy dy
    refine (cusp_jet B.p u x (q := fun r => h.q (thread r)) (v _) gy
      ⟨page_eq B.p u y, dy⟩).cong (Eventually.of_forall fun l => ?_)
    change (h.q (thread l)).cusp y = h.pulse (thread l) y
    rw [Play.cusp, e]
    rfl

/-! ## Estimating the rotated residual

`pc` is the cost for the single parameter derivative. `size` is
the target bound for the rotated residual at this cost. -/

abbrev pc (_h : Swing P z H u x a) : ℋ ℝ := H * P.R ^ c.r
abbrev size (_h : Swing P z H u x a) : ℋ ℝ := P.R ^ c.r * z.d ^ (order c - 1)
abbrev shell := z.hard h.pc

lemma rate : B.G.Dom (H * P.R ^ c.W) h.pc := by
  unfold pc
  dominance only [h.large, W_small (c := c)]

/-- Application to remainder, which is kept still. -/
lemma still : h.shell.At ⊤ (fun p => (h.D p).linF (h.mat p) B.rem) h.size := by
  have T := h.hard z h.pc
  have d := spot_lift (h.harder h.deep) h.pc
  apply Sym.mono ((h.cribs h.rate).linF T .refl d)
  change B.G.Dom (z.d ^ order c * P.R ^ 2 / z.d) h.size
  unfold size
  dominance only [z.d_pos, h.large, r_big (c := c)]

def field : ℋ (Pin → TenF) := h.mat + (h.pulse + fun _ => B.rem)

omit [c.Ready] in
lemma delta [Cur] : h.field - h.mat = h.pulse + fun _ => B.rem :=
  add_sub_cancel_left _ _

lemma field_track : Track h.field z.y B.p.G (B.turn x a + dcusp B.p u x) := by
  have plot : Plot (fun _ => B.rem) z.y := h.deep.lift.aligned
  refine ((h.mat_track z.soft.on_y).add (h.pulse_track.add (static_test plot.base))).follows
    (Ev.all (EventuallyEq.of_eq ?_)) (Ev.all (EventuallyEq.of_eq (by rw [add_zero])))
  rw [← B.rem_all]
  abel

/-- As for the nonlinear estimate, pay for the two shifts in the quadratic
estimate. The initial bound at cheaper pc loses powers of R on the size.
But at core parameter 0 we have the R-uniform estimate of Rack; so recost. -/
lemma tide : h.shell.Shifts ⊤ (h.field - h.mat) (chip z) := by
  let p := (H * P.R ^ c.W : ℋ ℝ)
  have d : (z.hard p).At (⊤+2) (h.field - h.mat) (P.R ^ c.W * z.d ^ Source.m B.b) := by
    have c := h.pulse_at Dom.refl
    have r := spot_lift (h.harder h.residual) p
    apply Sym.lower _ le_top
    refine Sym.congr (Sym.add c (Sym.mono r (by dominance only [h.large]))) ?_
    exact Ev.all (Eventually.of_forall fun _ => congrFun (congrFun h.delta _) _)
  have t := h.field_track.sub (h.mat_track z.soft.on_y)
  apply resize h.toScene ((h.hard z p).shifts d) h.soft_chips t.zero
  change B.G.Dom (_ * (P.R / z.d) ^ 2 * _) _
  unfold p chip pc
  dominance only [z.d_pos, d_small z, h.large, h.m_range.1, r_big (c := c), W_small (c := c)]

def result : ℋ (Pin → TenF) :=
  (fun p => (h.D p).F (h.field p)) - (fun p => (h.D p).F (h.mat p))

lemma estimated : h.shell.At ⊤ h.result h.size := by
  refine unsubtract h.still ((h.cribs h.rate).residue (h.hard z _) z.lit (h.tuned h.rate)
    h.tide (chip_small z) (Ev.all (congrFun h.delta)) ?_ ?_)
  · change B.G.Dom (chip z ^ 2) h.size
    unfold size
    dominance only [chip_sq z, z.d_pos, d_small z, h.large]
  · change B.G.Dom (P.R ^ (2*c.W) * z.d ^ (Source.m B.b + c.α * c.D / 20)) h.size
    unfold size
    dominance only [z.d_pos, d_small z, h.large, h.quiet_order, W_small (c := c)]

/-- Key linear estimate. -/
lemma claimed : z.At ⊤ (B.due u x a) (claim z H) := by
  have t := (h.net_track h.field_track).sub (h.credit_track (h.mat_track z.soft.on_y))
  apply (read h.estimated t).mono
  unfold size pc claim
  dominance only [h.large]

/-- Hence at this price or worse, we can trade between the actual
linearized equation (offset by its regular comparison) and the main part. -/
lemma balance {fee : ℋ ℝ} (hp : B.G.Dom (claim z H) fee) :
    z.At ⊤ (B.invoice x - B.credit x a) fee ↔
      z.At ⊤ (Pool.lhs (B.desk.eWave B.p.G) (B.drem u x a)) fee :=
  barter (Sym.mono h.claimed hp) (Ev.all (EventuallyEq.of_eq (sub_right_comm _ _ _)))

lemma credit_sym :
    B.G.Sym ⊤ (B.credit x a) z.y (fun _ => P.R) h.pc := by
  have t := h.credit_track (h.mat_track z.soft.on_y)
  simpa only [one_mul] using! t.sway ((h.cribs h.rate).regular_F (h.hard z _))

end Swing

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft
