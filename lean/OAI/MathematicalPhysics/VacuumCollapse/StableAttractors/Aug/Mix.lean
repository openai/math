module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Link
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Game
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PlayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.RestAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDomain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionClosed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriodize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Three paradifferential solves

The analytic heart of augmented evolution. For each trial, the
prepared para-wave inputs give three solves.

* `total`: the equation for the total field (in aligned coordinates).
  If we take in the trial encoded by a slate (part of the Kit),
  and write this new output to a slate, we get **compact**
  regularization; also smooth dependence. This is where the
  rectangle regularity is brought to bear.
* `minus`: the equation for the remainder after cusp subtraction.
  This supports much higher **spatial** regularity. When an actual
  solution is given (also as output from the previous step, if the
  slate is a fixed point), the minus solve allows us to **predict**
  the state at any time, projected back to the canonical extension
  space.
* `blank`: the homogeneous equation with Cauchy data. This gives
  the linear part of the prediction as a function of initial
  remainder data; admissible even at much lower levels. Over
  a full period we get high-frequency contraction for it (after
  taking a power).

This file covers deterministic properties at good kits
(`Engine.StageSet`, `Printed`) and poly estimates (`Mix`,
`SetUp`). The poly estimates are on the negligible monad of
inputs (in particular stability of good properties is proved
there).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastAdditive
@[expose] public section
noncomputable section

open Torus Filter Topology Scale Set
open Wave hiding State
open Source (Config)

variable {c : Config} {s : Stage} {g : Game c} {Q : Film} {K : Scale}

/-! ## A trajectory for the trial cusp

`sprite` tracks a torus extension of the cusp term. Under `SetUp`,
`litSprite` gives agreement on the open π-cube and the regularity
to interpret it as a low-level wave trajectory. Its pulse thus
corresponds to `PS` (the special term from the Tune estimates).
-/

theorem paint_cusp (q : Play c) (t : ℝ) {x : X 3} (hx : ‖x‖ < Real.pi) :
    paint (slice q.cusp t) x = slice q.cusp t x := by
  rcases le_or_gt ‖x‖ 2 with h|h
  · exact paint_eq _ h
  have cut : slice q.cusp t x = 0 := by
    rw [slice, Play.cusp, Source.cusp, X.tail_cons, Source.cut_zero, zero_smul]
    have hf : ‖Cyl.focus‖ = 0.25 := by norm_num [Cyl.focus, X.norm_cons]
    exact le_trans (by linarith only [hf, h, norm_sub_norm_le x Cyl.focus]) (norm_le_len _)
  simp only [paint, roll_eqOn_cube (support_dye _) (mem_cube_of_lt hx), cut, smul_zero]

namespace Engine

variable (e : Engine g Q)

def sprite (u : g.Kit) : LineField (bandwidth c) :=
  fun t => Fld.bundle _ (paint (slice (e.F u).cusp t))

structure LitSprite (u : g.Kit) : Prop where
  reg : COn 2 (e.sprite u) e.I
  field {x : X 4} (ht : x 0 ∈ e.I) (hx : ‖X.tail x‖ < Real.pi) :
    (e.sprite u).field =ᶠ[𝓝 x] (e.F u).cusp

/-- The inputs to the cusp primitive. -/
abbrev Note (g : Game c) := g.Mic × Source.Slots c × ER.Ten ℝ × ℝ

def note (u : g.Kit) (t : ℝ) : Note g :=
  (u.1, (e.F u).slots t, (e.F u).G (X.cons t Cyl.focus), t)

def tune (v : Note g) (x : X 3) := g.song e.p (v, x)

namespace SetUp

variable [c.Ready] {e : ℋ (Engine g Q)} (h : SetUp K e) {t : ℋ ℝ}
include h

theorem within_tune (ht : Ev (t ∈ e.I)) :
    Within K (9*c.r/10 : ℕ) e.tune (e.note e.center t) := by
  have he : Ev ((0, e.p.slots t, e.p.G (X.cons t Cyl.focus), t) = e.note e.center t) := by
    evt [ht, h.self_chime] with ht hc
    rw [hc.slots ht, hc.G ⟨h.valid.ray _, ht⟩]
    rfl
  exact fun y _ hy => (h.song t ht y (Modt.of_cv hy)).at_eq
    (he.mono fun h => Prod.ext h.symm rfl)

theorem poly_note (ht : Ev (t ∈ e.I)) :
    K.PolyAt (9*c.W : ℕ) (Function.uncurry e.note) (e.center, t) := by
  have i := PolyAt.id (n := (9*c.W : ℕ)) (h.modt_kit.prodMk (h.time_modt ht))
  exact i.fst.fst.prodMk ((h.poly_slots _ ht).prodMk
    (((h.poly_G_ray ht).lower (by costs c [])).prodMk i.snd))

theorem poly_sprite (ht : Ev (t ∈ e.I)) :
    K.PolyAt (9*c.W : ℕ) (Function.uncurry e.sprite) (e.center, t) := by
  have b := h.poly_note ht
  exact b.thenPost ((h.within_tune ht).bundle (l := bandwidth c) b.val le_rfl
    (by costs c []) (by costs c [])) (by costs c [])

theorem poly_sprite_tape (ht : Ev (t ∈ e.I)) :
    K.PolyAt (layers c) (fun z => (e.sprite z.1).tape z.2) (e.center, t) :=
  (((h.poly_sprite ht).lower (by costs c [])).prodMk
    ((h.poly_sprite ht).derive_right (by costs c []))).fixL (LineField.tapeMap _)

theorem litSprite {u : ℋ g.Kit} (hu : K.Negl (u-e.center)) :
    Ev (e.LitSprite u) := by
  have hc : Ev (COn 2 (e.sprite u) e.I) :=
    Ev.forall_dep.mpr fun t => Ev.imp_iff.mpr fun ht =>
      ((h.poly_sprite ht).transfer (y := (u, t)) (hu.prodMk .refl)).fix_left.reg 2 (by costs c [])
  have he : Ev (∀ t ∈ e.I, ∀ᶠ r in 𝓝 t,
      (e.sprite u r).val = paint (slice (e.F u).cusp r)) := by
    refine Ev.forall_dep.mpr fun t => Ev.imp_iff.mpr fun ht => monad_nhds (K := K) fun r hr => ?_
    have hb := (h.within_tune ht).has (l := bandwidth c) le_rfl (by costs c [])
      ((h.poly_note ht).negl (y := (u, r)) (by costs c []) (hu.prodMk hr))
    exact hb.mono Fld.val_bundle
  evt [hc, he] with hc he
  refine ⟨hc, fun {x} ht hx => ?_⟩
  filter_upwards [((continuous_apply 0).tendsto x).eventually (he _ ht),
    X.continuous_tail.norm.continuousAt.eventually (gt_mem_nhds hx)] with y he hy
  rw [LineField.field, he, paint_cusp _ _ hy, slice, X.cons_tail]

end SetUp

def PS (u : g.Kit) := (e.F u).PS e.mode (e.eqn u)

namespace LitSprite

private theorem fc_eq {f g : X 3 → ER.Ten ℝ}
    (he : ∀ x, ‖x‖ < Real.pi → f x = g x) : fcrPi f = fcrPi g := by
  funext i
  apply fc_congr
  exact ae_μ_iff.mpr ((cube_ae_ball 3).mono fun x eq hx =>
    congrArg (fun v => (v i : ℂ)) (he x (mem_ball_zero_iff.mp (Eq.mp eq hx))))

variable [c.Ready] {e : Engine g Q} {u : g.Kit} (h : e.LitSprite u) {t : ℝ}
include h

theorem good : Take.Good e.I (e.sprite u).take :=
  LineField.good (by costs c []) h.reg ordConnected_Icc

theorem PS_eq (ht : t ∈ e.I) :
    ((e.sprite u).take.delta (e.eqn u) e.mode t).2 = e.PS u t := by
  have he (x : X 3) (hx : ‖x‖ < Real.pi) :=
    h.field (x := X.cons t x) ht (by simpa)
  have hn : (21:ℝ) ≤ bandwidth c := by costs c []
  change (e.sprite u).take.accel t -
    e.mode.acc _ ((e.sprite u).take.y t) = _
  obtain ⟨p, v, a⟩ := LineField.components hn (h.reg t ht)
  refine congrArg₂ (· - ·) (fc_eq fun x hx => (congrFun a x).trans (pds_congr [0, 0] (he x hx)))
    (congrArg _ (Prod.ext (fc_eq fun x hx => (congrFun p x).trans (he x hx).self_of_nhds)
      (fc_eq fun x hx => (congrFun v x).trans (pd_congr 0 (he x hx)))))

end LitSprite

end Engine

open HScale

/-! ## Polynomial families at scale levels

`Ply` = poly smooth into given Hilbert level: on the negligible monad
we have membership, and after bundling the family is poly smooth.
We do the algebra here (including with slots), to be used later in
`Mix`. For example `leaf` packs a real part as a family in a real
Banach space, so we can use it in an implicit function problem.
`Supply` specializes the concept to inputs for the para-wave press.
-/

/-- Augment real wave data. -/
def seat (z : Desk c ℝ) (w : Rush) : State c := (Desk.ofReal z, w)

theorem seat_real (z : Desk c ℝ) {w : Rush} (hw : Wv.bar w = w) :
    (seat z w).Real := Prod.ext
      (Prod.ext (Prod.ext (funext fun _ => Complex.conj_ofReal _) (Complex.conj_ofReal _))
        (funext fun _ => Complex.conj_ofReal _))
      hw

theorem State.real_wave {w : State c} (hr : w.Real) :
    Wv.bar w.wave = w.wave := congrArg Prod.snd hr

def slotMap (c : Config) (k : ℕ) : Space c k →L[ℝ] Desk c ℝ :=
  Desk.mapL Complex.reCLM ∘L ContinuousLinearMap.fst .. ∘L (State.splitSpace c k).toContinuousLinearMap

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ℋ E} {k : ℕ}

section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- PolyAt after lifting a family to a Hilbert level. -/
structure Ply (K : Scale) (S : HScale V) (k : ℕ) (n : ℕ∞)
    (f : ℋ (E → V)) (x : ℋ E) : Prop where
  mem (y : ℋ E) : K.Negl (y-x) → Ev (S.Has k (f y))
  poly : K.PolyAt n (fun y => S.pack k (f y)) x

namespace Ply
variable {S : HScale V} {n : ℕ∞} {f g : ℋ (E → V)} {y : ℋ E}

theorem val (h : Ply K S k n f x) (hy : K.Negl (y-x)) :
    Ev ((S.pack k (f y)).val = f y) :=
  (h.mem y hy).mono HScale.Has.pack_val

theorem leaf (h : Ply K S k n f x) :
    K.PolyAt n (fun y => Leaf.pack S k (f y)) x :=
  h.poly.fixL Leaf.re

theorem lift {F : ℋ (E → S.Space k)} (h : K.PolyAt n F x)
    (he : ∀ y : ℋ E, K.Negl (y-x) → Ev ((F y).val = f y)) :
    Ply K S k n f x where
  mem y hy := (he y hy).mono fun he => he ▸ (F y).property
  poly := h.congr fun y hy => (he y hy).mono fun he => he ▸ (pack_of_val (F y)).symm

theorem of_space {f : ℋ (E → S.Space k)} (h : K.PolyAt n f x) :
    Ply K S k n (fun y => (f y).val) x :=
  lift h (fun _ _ => Ev.all rfl)

theorem of_leaf {f : ℋ (E → Leaf S k)} (h : K.PolyAt n f x) :
    Ply K S k n (fun y => (f y).val) x :=
  of_space (h.fixL Leaf.inc)

theorem lower (h : Ply K S k n f x) {j m} (hj : j ≤ k) (hm : m ≤ n) :
    Ply K S j m f x :=
  lift ((h.poly.lower hm).fixL ((S.incl (by exact_mod_cast hj)).restrictScalars ℝ))
    fun _ hy => h.val hy

theorem add (hf : Ply K S k n f x) (hg : Ply K S k n g x) :
    Ply K S k n (fun y => f y + g y) x :=
  lift (hf.poly.add hg.poly) fun _ hy =>
    ((hf.val hy).and (hg.val hy)).mono fun h => congrArg₂ (· + ·) h.1 h.2

theorem sub (hf : Ply K S k n f x) (hg : Ply K S k n g x) :
    Ply K S k n (fun y => f y - g y) x :=
  lift (hf.poly.sub hg.poly) fun _ hy =>
    ((hf.val hy).and (hg.val hy)).mono fun h => congrArg₂ (· - ·) h.1 h.2

theorem const {v : ℋ V} (h : Mild K S k v) : Ply K S k n (fun _ => v) x :=
  ⟨fun _ _ => h.has, PolyAt.const <| mild_space.mp <|
    h.congr (h.has.mono fun h => h.pack_val.symm)⟩

theorem mild (h : Ply K S k n f x) (hy : K.Negl (y-x)) :
    Mild K S k (f y) :=
  (mild_space.mpr (h.poly.transfer hy).val).congr (h.val hy)

theorem tiny (h : Ply K S k n f x) (hn : 1 ≤ n) (hy : K.Negl (y-x)) :
    Tiny K S k (f y - f x) :=
  (tiny_space.mpr (h.poly.negl hn hy)).congr
    (((h.val hy).and (h.val .refl)).mono fun h => congrArg₂ (· - ·) h.1 h.2)

variable {w : ℋ (E → State c)}

theorem slots (h : Ply K (level c) k n w x) :
    K.PolyAt n (fun y => Desk.re (w y).slots) x :=
  (h.poly.fixL (slotMap c k)).congr fun _ hy =>
    (h.val hy).mono fun e => congrArg (fun v : State c => Desk.re v.slots) e

theorem wave (h : Ply K (level c) k n w x) :
    Ply K Wv k n (fun y => (w y).wave) x :=
  lift (h.poly.fixL (State.splitSpace c k).toContinuousLinearMap).snd
    fun _ hy => (h.val hy).mono fun e => congrArg State.wave e

theorem seat {z : ℋ (E → Desk c ℝ)} {v : ℋ (E → Rush)}
    (hz : K.PolyAt n z x) (hv : Ply K Wv k n v x) :
    Ply K (level c) k n (fun y => seat (z y) (v y)) x :=
  lift (((hz.fixL (Desk.mapL Complex.ofRealCLM)).prodMk hv.poly).fixL
    (State.splitSpace c k).symm.toContinuousLinearMap)
    fun _ hy => (hv.val hy).mono fun e => Prod.ext rfl e

end Ply
end

theorem Mild.seat {z : ℋ (Desk c ℝ)} {v : ℋ Rush}
    (hz : K.Modt z) (hv : Mild K Wv k v) :
    Mild K (level c) k (seat z v) :=
  (Ply.seat (x := (0:ℋ ℝ)) (n := 0) (PolyAt.const hz) (.const hv)).mild (y := 0) .refl

theorem MildOp.project (hs : s.Valid) (t : ℋ ℝ) :
    MildOp K (level c) k (s.project t) :=
  let ⟨_, h⟩ := hs.project_op c k
  ⟨_, (K.const_bd _).modt, Ev.all (h t)⟩

theorem Press.Family.ply {a t : ℋ ℝ} {b : ℋ ℕ} {p : ℋ (E → Press)} {d : ℕ}
    (h : Press.Family K s a b k d p x) (ht : Ev (t ∈ Icc a (a+s.L)))
    {j n : ℕ} (hj : 2 ≤ j) (hl : j+n+1 ≤ k) (hn : n+1 ≤ d) :
    Ply K Wv j n (fun y => (p y).restrict s a b t) x :=
  .lift (h.ply_view ht hn hj hl) fun _ hy => h.projected ht (by omega) hy

end

/-! ## Source terms -/

namespace Press
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Sufficient regularity of an input. -/
abbrev Supply (K : Scale) (k d : ℕ)
    (f : ℋ (U → ℝ → Drop)) (x : ℋ U) (t : ℋ ℝ) : Prop :=
  Ply K Ac k d (Function.uncurry f) (x, t)

namespace Supply
variable {f : ℋ (U → ℝ → Drop)} {k d : ℕ} {x : ℋ U} {t : ℋ ℝ}

theorem wide (h : Supply K k d f x t) (hd : 1 ≤ d)
    {u : ℋ U} (hu : K.Negl (u-x)) :
    Ev (∀ᶠ r in 𝓝 t, Ac.Lim k (f u) (𝓝 r) (f u r)) := by
  have e : Ev (∀ᶠ r in 𝓝 t, Ac.Has k (f u r)) :=
    monad_nhds (K := K) fun r hr => h.mem (u, r) (hu.prodMk hr)
  evt [e, (h.poly.transfer (y := (u, t)) (hu.prodMk .refl)).fix_left.reg 1
    (by exact_mod_cast hd)] with e c
  filter_upwards [e.eventually_nhds, c.eventually (by simp)] with r e c
  exact lim_of_pack e e.self_of_nhds c.continuousAt

theorem timedLift {F : ℋ (U → ℝ → Ac.Space k)} {j : ℕ}
    (h : Fluid K d j F x t)
    (e : ∀ u : ℋ U, K.Negl (u-x) → ∀ r : ℋ ℝ,
      K.Negl (r-t) → Ev ((F u r).val = f u r)) :
    Supply K k d f x t ∧ TimeAt K d j (fun u r => Ac.pack k (f u r)) x t :=
  ⟨Ply.lift h.both (fun _ hy => e _ hy.fst _ hy.snd),
    (h.congr (v := fun u r => Ac.pack k (f u r)) fun u hu r hr =>
      (e _ hu _ hr).mono fun e => e ▸ (pack_of_val (F u r)).symm).time⟩

end Supply
end Press

/-! ## The three solves -/

def Game.cap (g : Game c) := min (high c) (g.h - 100)

namespace Engine

variable (e : Engine g Q) (u : g.Kit)

/-- Total solve for rewriting a slate. -/
def total (w : State c) : Press :=
  ⟨e.eqn u, w.wave + (e.sprite u).take.y e.a, e.source u⟩

/-- With cusp subtracted; the solve for predicting remainder data. -/
def minus (w : State c) : Press :=
  ⟨e.eqn u, w.wave, e.source u - e.PS u⟩

/-- With no forces. -/
def blank (w : State c) : Press :=
  ⟨e.eqn u, w.wave, 0⟩

/-- The slate output. -/
def rewrite (w : State c) : g.Pad :=
  Slate.write g.s _ _ e.a ((e.total u w).field g.s e.a e.b)

/-- Data output. -/
def predict (t : ℝ) (w : State c) : State c :=
  seat ((e.F u).slots t) ((e.minus u w).restrict g.s e.a e.b t)

def waveProp (t : ℝ) : Rush → Rush :=
  Boundary.out.proj g.s.cover (g.s.slice t) ∘ (e.eqn u).U e.mode t e.a

/-- Linear part. -/
def prop (t : ℝ) (w : State c) : State c := (0, e.waveProp u t w.wave)

/-- Trial remainder trajectory. -/
def tail : Take := u.2.2.take - (e.sprite u).take

/-- Data at each time by direct read-off from the trial.
This only uses wave data of low regularity. -/
def direct (t : ℝ) : State c :=
  g.s.project t (seat ((e.F u).slots t) ((e.tail u).y t))

/-- Trial solves (with anchor frozen reads if free). -/
def Happy : Prop := EqOn (e.p.defect g.free (e.F u)) 0 e.D

/-- Cauchy agreement. -/
def Starts (w : State c) :=
  Snap.Agree (g.s.slice e.a) ((e.F u).snap e.a).ofReal w.decode

/-- Deterministic regime. -/
structure StageSet : Prop where
  capacity : bandwidth c ≤ g.cap
  nice : Q.Nice
  clear : Play.Clear g.s e.a (9*c.W) (e.F u)
  slots : (e.F u).slots e.a = u.2.1
  exact : ∀ t ∈ e.I, HasDerivAt (e.F u).slots ((e.F u).velocity t) t
  aim : ∀ x ∈ e.D, e.Aim u (e.F u) (g.ice e.p (e.F u)) x
  aim_match : ∀ q, g.Match e.p e.a u q → ∀ x ∈ e.D, e.Aim u q (g.ice e.p q) x
  chime : ∀ q, g.Match e.p e.a u q → Play.Chime g.s e.I q (e.F u)
  push : ∀ t ∈ e.I, Torus.Has 20 (e.push u t)
  fits : Take.Fits g.s e.a (e.eqn u) e.mode
  sprite : e.LitSprite u
  trackable : Press.Trackable g.s e.a (e.eqn u)
  total_pour : Press.Pour e.I (bandwidth c) (e.source u)
  minus_pour : Press.Pour e.I g.cap (e.source u - e.PS u)

namespace SetUp

variable [c.Ready] {e : ℋ (Engine g Q)} (h : SetUp K e) {t : ℋ ℝ}
include h

theorem base_cap : base c ≤ g.cap := by unfold Game.cap; costs c [h.budget]

theorem bandwidth_cap : bandwidth c ≤ g.cap :=
  le_trans (by costs c []) h.base_cap

/-- The total source has two budgets. Through bandwidth, we will need
d layers of dependence, also d layers of time derivatives through j-1.
Through high (or as far as the game's input regularity permits) we
will need dependence through ~30 and no extra time. -/
theorem source_reg (ht : Ev (t ∈ e.I)) {m n k : ℕ} (hm : 1 ≤ m)
    (hm' : m ≤ layers c) (hn : n ≤ depth c-1)
    (hk : 2 ≤ k) (kh : k ≤ high c) (hs : m+n+1+k < g.h) :
    Press.Supply K k m e.source e.center t ∧
    TimeAt K m n (fun u r => Ac.pack k (e.source u r)) e.center t := by
  have hf := ((h.fluid_rest ht).lower hm' hn).fixL
    ((Ac.incl (by exact_mod_cast kh : (k:ℝ) ≤ high c)).restrictScalars ℝ) hm
  have hp := (h.fluid_push ht hm hm' hn hk hs).fixL fcrPiCLM hm
  let L : Ac.Space k × Ac.Space k →L[ℝ] Ac.Space k :=
    ContinuousLinearMap.fst .. + ContinuousLinearMap.snd ..
  apply Press.Supply.timedLift ((hf.prodMk hp).fixL L hm)
  intro u hu r hr
  evt [h.has_push ht hu hr (by omega : k < g.h)] with h
  exact congrArg (_ + ·) (congrArg fcrPi (Fld.val_bundle h))

theorem total_reg (ht : Ev (t ∈ e.I)) :
    Press.Supply K (bandwidth c) (layers c) e.source e.center t ∧
    TimeAt K (layers c) (depth c - 1)
      (fun u r => Ac.pack (bandwidth c) (e.source u r)) e.center t :=
  h.source_reg ht (by costs c []) le_rfl le_rfl (by costs c []) (by costs c [])
    (by costs c [h.budget])

theorem minus_reg (ht : Ev (t ∈ e.I)) :
    Press.Supply K g.cap 32 (fun u => e.source u - e.PS u) e.center t := by
  have ps := h.PS h.hears h.cheap t ht
  have p : Press.Supply K (high c) 32 e.PS e.center t :=
    ⟨fun _ hy => ps.1 _ hy.fst _ hy.snd, ps.2⟩
  have le : g.cap ≤ high c := min_le_left ..
  exact (h.source_reg (n := 0) ht (by decide) (by costs c []) (Nat.zero_le _)
    (by costs c [h.base_cap]) le (by unfold Game.cap; costs c [h.budget])).1.sub
    (p.lower le le_rfl)

variable {u : ℋ g.Kit}

theorem stageSet (hu : K.Negl (u-e.center)) :
    Ev (e.StageSet u) := by
  have hp : Ev (∀ t ∈ e.I, Torus.Has 20 (e.push u t)) := by
    exact_mod_cast Ev.forall_dep.mpr fun t => Ev.imp_iff.mpr fun ht =>
      h.has_push (k := 20) ht hu .refl (by costs c [h.budget])
  have ht : Ev (Press.Pour e.I (bandwidth c) (e.source u)) :=
    Ev.forall_dep.mpr fun t => Ev.imp_iff.mpr fun ht =>
      (h.total_reg ht).1.wide (by costs c []) hu
  have hm : Ev (Press.Pour e.I g.cap (e.source u - e.PS u)) :=
    Ev.forall_dep.mpr fun t => Ev.imp_iff.mpr fun ht =>
      (h.minus_reg ht).wide (by decide) hu
  evt [h.clear hu, h.init _ hu, h.aim hu, h.chime hu, hp, h.fits hu,
    h.litSprite hu, h.trackable hu, ht, hm] with hc hi ha hh hp hf hs hk ht hm
  exact ⟨h.bandwidth_cap, h.nice, hc, hi.1, hi.2, ha.1, ha.2, fun q h => (hh q h).symm,
    hp, hf, hs, hk, ht, hm⟩

end SetUp

theorem real_PS (t : ℝ) : Ac.bar (e.PS u t) = e.PS u t := by
  rw [PS, Play.PS, bar_sub, bar_fcrPi, Mode.bar_acc]
  exact congrArg _ (congrArg _ (Prod.ext (bar_fcrPi _) (bar_fcrPi _)))

theorem slate [c.Ready] (v : g.Pad) : Take.Good e.I v.take :=
  Slate.good (by costs c []) (by costs c []) v ordConnected_Icc

namespace StageSet
variable {e : Engine g Q} {u : g.Kit} (h : e.StageSet u)
    {w : State c} {k : ℕ} {t : ℝ}
include h

theorem valid : g.s.Valid := h.clear.valid

theorem first : e.a ∈ e.I := left_mem_Icc.mpr h.clear.lt.le

theorem total_ready (hw : w.Has (bandwidth c)) :
    Press.Ready g.s e.a (bandwidth c) (e.total u w) :=
  ⟨h.trackable, (State.has_wave hw).add ((e.sprite u).tape _).property, h.total_pour⟩

theorem minus_ready (hw : w.Has k) (hk : k ≤ g.cap) :
    Press.Ready g.s e.a k (e.minus u w) :=
  ⟨h.trackable, State.has_wave hw, h.minus_pour.lower hk⟩

theorem blank_ready (hw : w.Has k) :
    Press.Ready g.s e.a k (e.blank u w) :=
  ⟨h.trackable, State.has_wave hw,
    fun _ _ => Eventually.of_forall fun _ => (Ac.has_zero _).lim_const⟩

theorem predict_has (hw : w.Has k) (hk : k ≤ g.cap) (ht : t ∈ e.I) :
    (e.predict u t w).Has k :=
  State.has_iff_wave.mpr ((h.minus_ready hw hk).restrict_has _ ht)

theorem blank_out (ht : t ∈ e.I) (w : State c) :
    (e.blank u w).out g.s e.a e.b t = (e.eqn u).U e.mode t e.a w.wave :=
  LinearEq.run_zero h.fits.valid h.first ht w.wave

theorem waveProp_eq (t : ℝ) (ht : t ∈ e.I) (w : State c) :
    e.waveProp u t w.wave = (e.blank u w).restrict g.s e.a e.b t :=
  congrArg (Boundary.out.proj g.s.cover (g.s.slice t)) (h.blank_out ht w).symm

theorem prop_real (ht : t ∈ e.I) : RealOp (level c) k (e.prop u t) := by
  intro x hx
  refine Prod.ext (bar_zero (deskScale c)).symm ?_
  have hv := h.trackable.eq_valid.para g.s.cover e.b k
  have hw := State.has_wave hx
  obtain ⟨_, op⟩ := hv.op_U
  have pr := Boundary.isProj ER.IdS .out (h.valid.cover t)
  exact ((pr.real ((op _ ht _ h.first).has hw).reg).trans
    (congrArg (Boundary.out.proj g.s.cover (g.s.slice t)) (hv.bar_U ht h.first hw))).symm

/-- Dependence on data is affine (for fixed kit). -/
theorem predict_add {v : State c} (hw : w.Has k) (hv : v.Has k) (hk : k ≤ g.cap)
    (ht : t ∈ e.I) :
    e.predict u t (v + w) = e.prop u t v + e.predict u t w := by
  rw [prop, predict, predict, seat, seat, Prod.mk_add_mk 0, zero_add]
  refine congrArg _ ?_
  have hp := h.minus_ready hw hk
  rw [Press.restrict, hp.affine _ (e.minus u (v+w)) rfl rfl rfl (State.has_wave hv) ht]
  obtain ⟨_, op⟩ := (Boundary.isProj ER.IdS .out (h.valid.cover t)).bounded k
  apply op.add _ (hp.has _ ht)
  exact (h.blank_out ht v) ▸ (h.blank_ready hv).has _ ht

variable [c.Ready]

theorem total_real (hr : w.Real) : (e.total u w).Real where
  init := (bar_add _ _ _).trans
    (congrArg₂ _ (State.real_wave hr) (h.sprite.good.real_y _ h.first))
  force t := e.real_source h.nice u t

theorem minus_real (hr : w.Real) : (e.minus u w).Real where
  init := State.real_wave hr
  force t := (Ac.bar_sub _ _).trans
    (congrArg₂ _ (e.real_source h.nice u t) (e.real_PS u t))

theorem predict_real (hr : w.Real) (hw : w.Has k) (hk : k ≤ g.cap)
    (ht : t ∈ e.I) : (e.predict u t w).Real :=
  seat_real _ ((h.minus_ready hw hk).restrict_real _ (h.minus_real hr) ht)

/-! ### Snapshot comparison

Subtract the sprite from the current slate to get a low-regularity
torus trajectory `tail`. It agrees with the actual remainder of
the trial in the required jets; this already justifies the direct
low-level reading of state.
-/

theorem tail_good : Take.Good e.I (e.tail u) :=
  (e.slate u.2.2).sub h.sprite.good

theorem snap_formula (ht : t ∈ e.I) {y : X 3} (hy : y ∈ g.s.slice t) :
    ((e.F u).snap t).pair y =
      picture (u.2.2.take.y t) y - picture ((e.sprite u).take.y t) y := by
  let x := X.cons t y
  have hx : x ∈ e.D := ⟨hy, ht⟩
  have hw := (h.aim _ hx).render
  have hf := h.sprite.reg _ ht
  have he := h.sprite.field (x := x) ht (by
    simpa [x] using (norm_slice h.valid.small hy).trans_lt (lt_trans (by norm_num) Real.pi_gt_three))
  have hv := JEq.of_eq
    (LineField.reg_field (by costs c []) (x := x) hf) he
  have hl := Slate.reg_line (by costs c []) u.2.2 t
  rw [Slate.take, LineField.picture (by costs c []) hl, LineField.picture (by costs c []) hf]
  change ((e.F u).G x - (e.F u).cusp x, pd 0 (fun z => (e.F u).G z - (e.F u).cusp z) x) = _
  rw [pd_sub 0 (hw.right.diff (by decide)) (hv.right.diff (by decide))]
  exact Prod.ext
    (congrArg₂ (· - ·) hw.symm.value hv.symm.value)
    (congrArg₂ (· - ·) (hw.symm.jets [0] (by decide)) (hv.symm.jets [0] (by decide)))

theorem tail_picture (ht : t ∈ e.I) :
    EqOn ((e.F u).snap t).pair (picture ((e.tail u).y t)) (g.s.slice t) := fun x hx =>
  (h.snap_formula ht hx).trans
    (((e.slate u.2.2).bright ht).picture_sub (h.sprite.good.bright ht) x).symm

omit h [c.Ready] in
private theorem holds_picture (hs : g.s.Valid) (hk : 5 ≤ k)
    {v : Rush} (hv : Wv.Has k v) (hr : Wv.bar v = v)
    {snap : Snap c ℝ} (he : EqOn snap.pair (picture v) (g.s.slice t)) :
    g.s.Holds k t snap.ofReal (g.s.project t (seat snap.slots v)) :=
  let hx : (seat snap.slots v).Has k := State.has_iff_wave.mpr hv
  (hs.holds_project hk hx).congr
    ((Snap.agree_decode (w := snap) hx (seat_real _ hr) hk).mpr ⟨rfl, he⟩).symm

theorem direct_holds (ht : t ∈ e.I) :
    g.s.Holds 20 t ((e.F u).snap t).ofReal (e.direct u t) :=
  holds_picture h.valid (by decide) (by exact_mod_cast (h.tail_good.bright ht).has)
    (h.tail_good.bright ht).real (h.tail_picture ht)

/-! ### Defect identities -/

theorem defect {x : X 4} (hx : x ∈ e.D) :
    e.p.defect g.free (e.F u) x =
      u.2.2.take.pulse (e.eqn u) e.mode x - synrPi (e.source u (x 0)) (X.tail x) :=
  (h.aim _ hx).link h.nice (h.push _ hx.2)

theorem happy_match {q : Play c}
    (hq : g.Match e.p e.a u q) (hf : g.free → q = e.p) : e.Happy u := by
  intro x hx
  rw [h.defect hx, ← (h.aim_match _ hq _ hx).link h.nice (h.push _ hx.2)]
  have hy : q.phi x ∈ q.lab univ := ⟨x, by rw [hq.1]; exact ⟨hx.1, trivial⟩, rfl⟩
  rw [Play.defect, show (if g.free then e.p.frozen.F q.g else q.law.F q.g) = q.law.F q.g by
    split; · rw [hf ‹_›]; rfl
    rfl]
  exact sub_eq_zero.mpr (hq.2.1.sol.wave hy)

theorem sol (hp : e.Happy u) (hf : g.free = false) :
    (e.F u).Sol e.I where
  reg := (h.clear.lower (by costs c [])).reg
  ok := h.clear.ok
  wave := by
    rintro _ ⟨x, hx, rfl⟩
    rw [h.clear.stage] at hx
    have d := hp hx
    rw [Play.defect, ite_eq_right (by simp [hf])] at d
    exact sub_eq_zero.mp d
  slots := h.exact

theorem tail_pulse (hp : e.Happy u) (w : State c) :
    EqOn ((e.tail u).pulse (e.eqn u) e.mode)
      (((e.minus u w).take g.s e.a e.b).pulse (e.eqn u) e.mode) e.D := by
  intro x hx
  have hh := hp hx
  rw [h.defect hx] at hh
  have ht := hx.2
  have hs : Ac.Has 20 (e.source u (x 0)) :=
    (h.total_pour.has ht).lower (by costs c [])
  have hr : Ac.Has 20 (e.PS u (x 0)) :=
    sub_sub_cancel (e.source u (x 0)) (e.PS u (x 0)) ▸
      hs.sub ((h.minus_pour.has ht).lower (by costs c [h.capacity]))
  rw [tail, (e.slate u.2.2).pulse_sub h.sprite.good h.fits.valid ht, sub_eq_zero.mp hh]
  refine Eq.trans ?_ ((e.minus u w).pulse g.s e.a e.b x).symm
  change _ - synrPi (((e.sprite u).take.delta _ _ _).2) _ =
    synrPi (e.source u (x 0) - e.PS u (x 0)) _
  rw [h.sprite.PS_eq ht, synrPi_sub hs hr]

/-- Once the trial solves and the initial data agree, the high-regularity
prediction holds for the trial snapshot at all times. -/
theorem predict_holds (hp : e.Happy u) (hi : e.Starts u w)
    (hr : w.Real) (hw : w.Has k) (hk : 21 ≤ k) (hl : k ≤ g.cap)
    (ht : t ∈ e.I) :
    g.s.Holds k t ((e.F u).snap t).ofReal (e.predict u t w) := by
  have r := h.minus_ready hw hl
  have b := r.good e.b (h.minus_real hr) hk
  have y : ((e.minus u w).take g.s e.a e.b).y e.a = w.wave :=
    r.initial _
  have un := h.tail_good.unique b h.fits
    (by
      rw [y]
      exact (h.tail_picture h.first).symm.trans
        ((Snap.agree_decode hw hr (by omega)).mp hi).2)
    (h.tail_pulse hp w)
  exact holds_picture h.valid (by omega) (r.has e.b ht) (b.real_y _ ht)
    ((h.tail_picture ht).trans (h.tail_good.picture_eq b h.valid un ht))

end StageSet

/-! ### Rewriting a slate

The defect and initial discrepancies can both be expressed in terms
of differences between current and rewritten slates. In particular,
at a fixed point of rewriting, both vanish.
-/

/-- Hypotheses on data and total output. -/
structure Printed (w : State c) : Prop extends e.StageSet u where
  data : w.Has (bandwidth c)
  real : w.Real
  same : u.2.1 = Desk.re w.slots
  print : Printable g.s (letters c) (depth c) e.a ((e.total u w).field g.s e.a e.b)

namespace Printed

variable [c.Ready] {e : Engine g Q} {u : g.Kit} {w : State c}
    (h : e.Printed u w)
include h

omit [c.Ready] in
theorem ready : Press.Ready g.s e.a (bandwidth c) (e.total u w) :=
  h.total_ready h.data

theorem good : Take.Good e.I ((e.total u w).take g.s e.a e.b) :=
  h.ready.good _ (h.total_real h.real) (by costs c [])

theorem rewrite_track :
    EqOn (e.rewrite u w).take.track ((e.total u w).take g.s e.a e.b).track e.D := by
  rw [Slate.track (by costs c [])]
  exact Slate.render_write h.valid (by costs c []) (by costs c []) h.print

theorem defect_diff {x} (hx : x ∈ e.D) :
    e.p.defect g.free (e.F u) x =
      u.2.2.take.pulse (e.eqn u) e.mode x - (e.rewrite u w).take.pulse (e.eqn u) e.mode x := by
  rw [(e.slate _).pulse_eq h.good h.fits h.rewrite_track hx, h.defect hx]
  exact congrArg _ ((e.total u w).pulse g.s e.a e.b x).symm

theorem snap_diff {y} (hy : y ∈ g.s.slice e.a) :
    ((e.F u).snap e.a).pair y - picture w.wave y =
      picture (u.2.2.take.y e.a) y - picture ((e.rewrite u w).take.y e.a) y := by
  have he : ((e.total u w).take g.s e.a e.b).y e.a - (e.sprite u).take.y e.a = w.wave :=
    (congrArg (· - (e.sprite u).take.y e.a) (h.ready.initial e.b)).trans (add_sub_cancel_right ..)
  rw [h.snap_formula h.first hy,
    (e.slate _).picture_eq h.good h.valid h.rewrite_track h.first hy, ← he,
    (h.good.bright h.first).picture_sub (h.sprite.good.bright h.first), sub_sub_sub_cancel_right]

theorem fixed (he : u.2.2 = e.rewrite u w) : e.Happy u ∧ e.Starts u w := by
  refine ⟨fun x hx => ?_, (Snap.agree_decode h.data h.real (by costs c [])).mpr
    ⟨h.slots.trans h.same, fun y hy => sub_eq_zero.mp ?_⟩⟩
  · rw [h.defect_diff hx, he, sub_self]
    rfl
  · change _ - picture w.wave y = _
    rw [h.snap_diff hy, he, sub_self]

theorem fixed_of_match {q : Play c}
    (hq : g.Match e.p e.a u q) (hf : g.free → q = e.p) (hi : e.Starts u w) :
    u.2.2 = e.rewrite u w := by
  have y := ((Snap.agree_decode h.data h.real (by costs c [])).mp hi).2
  have hu : EqOn u.2.2.take.track (e.rewrite u w).take.track e.D :=
    (e.slate u.2.2).unique (e.slate _) h.fits
      (fun _ hy => sub_eq_zero.mp ((h.snap_diff hy).symm.trans (sub_eq_zero.mpr (y hy))))
      (fun _ hx => sub_eq_zero.mp ((h.defect_diff hx).symm.trans (h.happy_match hq hf hx)))
  rw [Slate.track (by costs c []) u.2.2] at hu
  exact hq.2.2.2.2.symm.trans
    (Slate.write_congr h.valid hq.printable h.print
      ((hq.render h.valid).symm.trans (hu.trans h.rewrite_track)))

end Printed
end Engine

/-! ## Applying the polynomial family estimates -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ℋ E} {k : ℕ}

namespace Engine

/-- Smoothly parametrized inputs to the solves. -/
structure Mix (K : Scale) (e : ℋ (Engine g Q)) (d k : ℕ)
    (u : ℋ (E → g.Kit)) (w : ℋ (E → State c)) (x : ℋ E) : Prop extends SetUp K e where
  lo : 1 ≤ d
  hi : d ≤ layers c
  kit : K.PolyAt d u x
  near : K.Negl (u x - e.center)
  data : Ply K (level c) k d w x

namespace Mix

variable {e : ℋ (Engine g Q)} {u : ℋ (E → g.Kit)} {w : ℋ (E → State c)}
    {t : ℋ ℝ} {d : ℕ}

section

variable (h : Mix K e d k u w x)
include h

theorem pos : (1:ℕ∞) ≤ d := by exact_mod_cast h.lo

theorem hit {y : ℋ E} (hy : K.Negl (y-x)) :
    K.Negl (u y - e.center) :=
  (h.kit.negl h.pos hy).trans h.near

theorem use_poly {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (g.Kit → F)} {m : ℕ∞} (hf : K.PolyAt m f e.center) (hm : d ≤ m) :
    K.PolyAt d (fun y => f (u y)) x :=
  h.kit.thenPost ((hf.transfer h.near).lower hm) h.pos

variable [c.Ready]

theorem coeff_poly (ht : Ev (t ∈ e.I)) :
    K.PolyAt d (fun y => e.coeff (u y) t) x :=
  h.use_poly (h.fluid_coeff ht).both.fix_right (by exact_mod_cast h.hi)

theorem kit_ready {y : ℋ E} (hy : K.Negl (y-x)) :
    Ev (e.StageSet (u y) ∧ (w y).Has k) :=
  (h.stageSet (h.hit hy)).and (h.data.mem _ hy)

theorem blank_family :
    Press.Family K g.s e.a e.b k d (fun y => e.blank (u y) (w y)) x where
  cost := h.cheap
  ready _ hy := (h.kit_ready hy).mono fun hw => hw.1.blank_ready hw.2
  quiet _ hy := h.quiet (h.hit hy)
  coeff _ ht := h.coeff_poly ht
  init := h.data.wave.poly
  force _ _ := show K.PolyAt d (fun _ => Ac.pack k 0) x from PolyAt.const (K.const_bd _).modt

theorem minus_family (hk : k ≤ g.cap) (hd : d ≤ 32) :
    Press.Family K g.s e.a e.b k d (fun y => e.minus (u y) (w y)) x where
  cost := h.cheap
  ready _ hy := (h.kit_ready hy).mono fun hw => hw.1.minus_ready hw.2 hk
  quiet _ hy := h.quiet (h.hit hy)
  coeff _ ht := h.coeff_poly ht
  init := h.data.wave.poly
  force _ ht := h.use_poly ((h.minus_reg ht).lower hk le_rfl).poly.fix_right (by exact_mod_cast hd)

theorem prop_ply (ht : Ev (t ∈ e.I))
    {j n : ℕ} (hj : 2 ≤ j) (hl : j+n+1 ≤ k) (hn : n+1 ≤ d) :
    Ply K (level c) j n (fun y => e.prop (u y) t (w y)) x := by
  change Ply K (level c) j n (fun y => seat (0 : Desk c ℝ) (e.waveProp (u y) t (w y).wave)) x
  apply Ply.seat (PolyAt.const Modt.zero)
  have hb := h.blank_family.ply ht hj hl hn
  apply Ply.lift hb.poly
  intro y hy
  evt [hb.val hy, h.kit_ready hy, ht] with he hh ht
  exact he.trans (hh.1.waveProp_eq t ht (w y)).symm

theorem slots_poly (ht : Ev (t ∈ e.I)) :
    K.PolyAt d (fun y => (e.F (u y)).slots t) x :=
  h.use_poly (h.poly_slots t ht).fix_right (by costs c [h.hi])

theorem predict_ply (ht : Ev (t ∈ e.I)) (hk : k ≤ g.cap) (hd : d ≤ 32)
    {j n : ℕ} (hj : 2 ≤ j) (hl : j+n+1 ≤ k) (hn : n+1 ≤ d) :
    Ply K (level c) j n (fun y => e.predict (u y) t (w y)) x :=
  Ply.seat ((h.slots_poly ht).lower (by exact_mod_cast (by omega : n ≤ d)))
    ((h.minus_family hk hd).ply ht hj hl hn)

theorem predict_mild (ht : Ev (t ∈ e.I)) (hl : 2 ≤ k) (hk : k ≤ g.cap) (hd : d ≤ 32) :
    Mild K (level c) k (e.predict (u x) t (w x)) := by
  have hp := h.minus_family hk hd
  exact Mild.seat (h.slots_poly ht).val ((mild_space.mpr
    (hp.mild hl le_rfl .refl ht)).congr (hp.projected ht le_rfl .refl))

end

variable [c.Ready] (h : Mix K e (layers c) (bandwidth c) u w x)
include h

theorem total_family :
    Press.Family K g.s e.a e.b (bandwidth c) (layers c)
      (fun y => e.total (u y) (w y)) x where
  cost := h.cheap
  ready _ hy := (h.kit_ready hy).mono fun hw => hw.1.total_ready hw.2
  quiet _ hy := h.quiet (h.hit hy)
  coeff _ ht := h.coeff_poly ht
  init := (h.data.wave.add (Ply.of_space
    (h.use_poly (h.poly_sprite_tape h.first).fix_right le_rfl))).poly
  force _ ht := h.use_poly (h.total_reg ht).1.poly.fix_right le_rfl

theorem total_time :
    Press.Timed K g.s e.a (bandwidth c) (layers c) (depth c)
      (fun y => e.total (u y) (w y)) x where
  coeff _ ht := ((h.fluid_coeff ht).time.recenter h.near).pre h.kit h.lo
  force _ ht := ((h.total_reg ht).2.recenter h.near).pre h.kit h.lo

/-- Smooth compact-regularizing map into slates. The kernel-test clause
suffices for showing approximate kernel elements on path space are tiny
if their renderings are tiny. -/
structure Pressed (K : Scale) (a : ℋ ℝ) (f : ℋ (E → g.Pad)) (x : ℋ E) : Prop where
  poly : K.PolyAt (7*c.W : ℕ) f x
  compact : Ev (IsCompactOperator (fderiv ℝ f x))
  kernel {v : ℋ E} (hv : K.Modt v)
    (he : ∀ z : ℋ (X 4), Ev (z ∈ g.s.slab (g.I a)) →
      K.Negl ((fderiv ℝ f x v).render z)) : K.Negl (fderiv ℝ f x v)

theorem script :
    Slate.Script K g.s (letters c) (depth c) (7*c.W) e.a
      (fun y => (e.total (u y) (w y)).field g.s e.a e.b) x :=
  h.total_family.script h.total_time
    (by costs c []) (by costs c []) (by costs c []) (by costs c []) (by costs c [])

theorem pressed : Pressed K e.a (fun y => e.rewrite (u y) (w y)) x :=
  ⟨h.script.poly, h.script.compact, h.script.kernel⟩

theorem printed {y : ℋ E} (hy : K.Negl (y-x)) :
    Ev ((w y).Real → (u y).2.1 = Desk.re (w y).slots → e.Printed (u y) (w y)) := by
  evt [h.kit_ready hy, h.script.printable hy] with hk hp
  exact fun hr hs => ⟨hk.1, hk.2, hr, hs, hp⟩

end Mix

namespace SetUp

variable [c.Ready] {e : ℋ (Engine g Q)} (h : SetUp K e)
    {t : ℋ ℝ} {u : ℋ g.Kit}
include h

theorem predict_mild (hu : K.Negl (u-e.center)) (ht : Ev (t ∈ e.I))
    {w : ℋ (State c)} (hw : Mild K (level c) k w) (hl : 2 ≤ k) (hk : k ≤ g.cap) :
    Mild K (level c) k (e.predict u t w) :=
  let m : Mix K e 1 k (fun _ => u) (fun _ => w) (0 : ℋ ℝ) :=
    ⟨h, le_rfl, by costs c [], PolyAt.const (h.modt_kit.transfer hu), hu, .const hw⟩
  m.predict_mild ht hl hk (by decide)

theorem seat_ply (ht : Ev (t ∈ e.I)) :
    Ply K (level c) 20 1
      (fun v => seat ((e.F v).slots t) ((e.tail v).y t)) e.center := by
  refine Ply.seat ((h.poly_slots _ ht).fix_right.lower (by costs c [])) (Ply.sub ?_ ?_)
  · have hw := (Slate.fluid_tape (t := t) h.modt_pad le_rfl (by costs c [])).both.fix_right
    have p := (PolyAt.id (n := 1) h.modt_kit).snd.snd.thenPost hw le_rfl
    exact (Ply.of_space p).lower (by costs c []) le_rfl
  · exact (Ply.of_space (h.poly_sprite_tape ht).fix_right).lower (by costs c []) (by costs c [])

theorem direct_mild (hu : K.Negl (u-e.center)) (ht : Ev (t ∈ e.I)) :
    Mild K (level c) 20 (e.direct u t) :=
  (MildOp.project h.valid t).mild ((h.seat_ply ht).mild hu)

theorem direct_tiny (hu : K.Negl (u-e.center)) (ht : Ev (t ∈ e.I)) :
    Tiny K (level c) 20 (e.direct u t - e.direct e.center t) := by
  have p := h.seat_ply ht
  have q := MildOp.project (K := K) (c := c) (k := 20) h.valid t
  apply (q.tiny (p.tiny le_rfl hu)).congr
  evt [q.ev, p.mem u hu, p.mem e.center .refl] with hq hu he
  exact hq.choose_spec.sub hu he

end SetUp

end Engine

/-! ## The contracting principal part

`waveProp` already has the desired contraction by the poly-wave
hypotheses (robust para estimates) and stability of the coefficients
(`nearby`). Transfer to states just by inserting zero slots (`hole`).
-/

def hole (c : Config) (v : Rush) : State c := (0, v)

theorem hole_bd {v : Rush} {r} (h : Wv.Bd k v r) :
    (level c).Bd k (hole c v) r :=
  ((HScale.bd_zero (deskScale c) k).prod h).mono (zero_add _).le

theorem MildOp.hole {p : ℋ (Rush → Rush)} (h : MildOp K Wv k p) :
    MildOp K (level c) k (fun v => hole c (p v.wave)) := by
  obtain ⟨_, hm, h⟩ := h
  refine ⟨_, hm, h.mono fun h => ?_⟩
  exact
    { add := fun hx hy => Prod.ext (add_zero (0 : Desk c ℂ)).symm (h.add hx.snd hy.snd)
      smul := fun z _ hx => Prod.ext (smul_zero z).symm (h.smul z hx.snd)
      bd := fun hx => hole_bd (h.bd hx.snd) }

theorem hole_iterate (p : Rush → Rush) (x : State c) {n : ℕ} (hn : 1 ≤ n) :
    (fun v => hole c (p v.wave))^[n] x = hole c (p^[n] x.wave) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' p]
    rfl

theorem Tiny.wave {x : ℋ (State c)} (hx : Tiny K (level c) k x) :
    Tiny K Wv k x.wave :=
  Tiny.bd (hx.has.mono fun h => h.bd.snd) hx.norm

theorem Contract.hole {p : ℋ (Rush → Rush)} (h : Contract K Wv k p) :
    Contract K (Aug.level c) k (fun v => hole c (p v.wave)) where
  level := h.level
  op := h.op.hole
  hf he := by
    filter_upwards [h.hf he, eventually_ge_atTop 1] with n hn hpos
    intro x hx ht
    evt [hn _ (hx.mono fun hx => hx.snd) ht.wave] with h
    rw [hole_iterate p x hpos]
    exact hole_bd h

namespace Engine.SetUp
open scoped EvRW
variable [c.Ready] {e : ℋ (Engine g Q)} (h : SetUp K e)
    {t : ℋ ℝ} {u : ℋ g.Kit}
include h

theorem mild_waveProp (hu : K.Negl (u-e.center)) (ht : Ev (t ∈ e.I)) (hk : 2 ≤ k) :
    MildOp K Wv k (e.waveProp u t) := by
  obtain ⟨_, hm, hp⟩ := (h.quiet hu).poly k hk
  refine ⟨_, hm, ?_⟩
  evt [hp, h.first, ht] with hp ha ht
  exact hp _ ha _ ht ht.1

theorem mild_prop (hu : K.Negl (u-e.center)) (ht : Ev (t ∈ e.I)) (hk : 2 ≤ k) :
    MildOp K (level c) k (e.prop u t) :=
  (h.mild_waveProp hu ht hk).hole

theorem contract (ha : Ev (e.a = 0)) (hu : K.Negl (u-e.center)) (hk : k ∈ testLevels c) :
    Contract K (level c) k (e.prop u g.s.L) := by
  have hk' : 2 ≤ k := by costs c [hk.1]
  suffices hw : Contract K Wv k (e.waveProp u g.s.L) from hw.hole
  have p := h.nearby hu
  have he : Ev (e.I = Icc 0 g.s.L) := ha.mono fun ha => by rw [I, Game.I, ha, zero_add]
  have pp : Robust.Nearby K g.s.slice (Icc 0 g.s.L) e.p.alignedEqn (e.eqn u) :=
    { valid := by evrw [← he]; exact p.valid
      out := by evrw [← he]; exact p.out
      reg := by evrw [← he]; exact p.reg
      close := fun x hx => p.close x (by evrw [he]; exact hx) }
  refine ⟨by omega, h.mild_waveProp hu (h.last ha) hk', fun hp => ?_⟩
  filter_upwards [h.dies k hk _ hp] with n hn
  intro x hx ht
  have ht' := ht.raise (.bd hx (K.const_bd _).modt) (by omega : k-1 < k)
  have hb := hn _ pp x hx (by simpa [Nat.cast_sub (by omega : 1 ≤ k)] using ht'.norm)
  evt [ha, hb] with ha hb
  have hL : g.s.slice g.s.L = g.s.slice 0 := by simpa using h.valid.echo 0
  rw [waveProp, ha, hL]
  exact hb

end Engine.SetUp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
