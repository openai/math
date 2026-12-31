module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Press
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Barrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.RestAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDomain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionClosed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGenerator
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsPara
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochCarrierDefs

/-!
# Trajectories and residuals

In passing between physical fields and solutions of para-wave
equations, we frequently transport Cauchy values and equation
residuals between two descriptions of the same field. We develop
a small common language at a low level (order 20), for real
trajectories (`Take`).

We then perform the main paralinearization. With a prepared Engine, we use the global
quasilinear symbol Q (wave equation in aligned coordinates), on
the environment and the trajectory read from the trial slate.
This defines the para coefficients (`eqn`) and the source to be
used in computing the next slate. Results:
* `Aim.link`: current trial has defect given by para residual
  minus this source.
* `fluid_coeff`, `poly_eqn`, `fluid_rest`: regularity of para
  coefficients; regularity/smoothing of sources.
* `hears`: coefficients also meet cusp PS estimate hypotheses.
* `nearby`, `quiet`: on domain outflow properties and evolution
  bounds for para-wave solve with these coefficients.
* `Press.Ready.good`: solve provides a good trajectory.
* `poly_pulse`: para residual is differentiable as a function of
  the slate and of the kit preparing the coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastAdditive
@[expose] public section
noncomputable section

open scoped Price

open Torus Set Filter Topology HScale
open Wave hiding State
open Source (Config)

variable {s : Stage} {a t : ℝ}

/-! ## Reading pictures on a slice -/

/-- Real-space picture of pair (physical field).
Corresponding complex notion: `Wave.State.value`. -/
def picture (y : Rush) (x : X 3) : Pair ER.IdS ℝ :=
  (y.phys.1 x, y.phys.2 x)

def pictureMap {r : ℝ} (hr : 2.5 < r) (x : X 3) :
    Wv.Space r →L[ℝ] Pair ER.IdS ℝ :=
  ((Fld.eval (by price only [hr]) x).prodMap
    (Fld.eval (by price only [hr]) x)) ∘L Y.toPhys hr

section

variable {r : ℝ} {y z : Rush}

theorem pictureMap_apply (hr : 2.5 < r) (w : Wv.Space r) (x : X 3) :
    pictureMap hr x w = picture w.val x := rfl

theorem Snap.agree_decode {c : Config} {v : State c} {k : ℕ} {w : Snap c ℝ} {d}
    (hv : v.Has k) (hr : v.Real) (hk : 5 ≤ k) :
    Snap.Agree d w.ofReal v.decode ↔ Snap.Agree d w v.decode.re := by
  symm; rw [← Snap.agree_real, State.decode_real hk hv hr]

/-- Classical states in our comparison scale, real. -/
structure Bright (y : Rush) : Prop where
  has : Wv.Has 20 y
  real : Wv.bar y = y

theorem Bright.sub (hy : Bright y) (hz : Bright z) : Bright (y-z) :=
  ⟨hy.has.sub hz.has, by rw [bar_sub, hy.real, hz.real]⟩

theorem Bright.picture_sub (hy : Bright y) (hz : Bright z) (x : X 3) :
    picture (y-z) x = picture y x - picture z x :=
  map_sub (pictureMap (by norm_num : (2.5:ℝ) < 20) x) ⟨_, hy.has⟩ ⟨_, hz.has⟩

theorem Bright.picture_cont (hy : Bright y) : Continuous (picture y) :=
  let p := Wave.State.phys_has hy.has (by norm_num)
  p.1.cont.prodMk p.2.cont

theorem Bright.eqIn_picture (hy : Bright y) (hz : Bright z) (hs : s.Valid) :
    y.EqIn z (s.slice t) ↔ EqOn (picture y) (picture z) (s.slice t) := by
  -- Both are the restriction relation. Use the augmented-state
  -- projection identity (attach zero slots at an arbitrary config).
  let c : Config := ⟨0, 0, 0, 0, 0⟩
  let v : State c := (0, y)
  let w : State c := (0, z)
  have hv : v.Has 20 := State.has_iff_wave.mpr (by exact_mod_cast hy.has)
  have hw : w.Has 20 := State.has_iff_wave.mpr (by exact_mod_cast hz.has)
  have hrv : v.Real := Prod.ext (bar_zero (deskScale c)) hy.real
  have hrw : w.Real := Prod.ext (bar_zero (deskScale c)) hz.real
  rw [← Boundary.out_eq_iff (hs.cover t) hy.has.reg hz.has.reg]
  calc
    _ ↔ s.project t v = s.project t w := ⟨fun h => Prod.ext rfl h, congrArg Prod.snd⟩
    _ ↔ Snap.Agree _ _ _ := hs.project_eq_iff (by decide) hv hw
    _ ↔ Snap.Agree _ v.decode.re w.decode.re := by
          rw [← Snap.agree_decode hw hrw (by decide), State.decode_real (by decide) hv hrv]
    _ ↔ _ := ⟨And.right, fun h => ⟨rfl, h⟩⟩

end

/-! ## Classical trajectories -/

/-- One take of the show: a wave trajectory. Displacement, velocity
and acceleration on the Fourier side. The trajectory equations will
depend on the choice of coefficients and mode. -/
structure Take where
  y : ℝ → Rush
  accel : ℝ → Drop

namespace Take

variable (u : Take)

/-- Candidate derivative. -/
def turn (t : ℝ) : Rush := ((u.y t).2, u.accel t)

/-- Displacement field on spacetime. -/
def track : Tensor ℝ :=
  fun x => (picture (u.y (x 0)) (X.tail x)).1

def delta (A : LinearEq ER.IdS) (m : Mode) (t : ℝ) : Rush :=
  u.turn t - A.gen m t (u.y t)

/-- The physical source of the wave equation. -/
def pulse (A : LinearEq ER.IdS) (m : Mode) (x : X 4) :=
  (picture (u.delta A m (x 0)) (X.tail x)).2

instance : Sub Take := ⟨fun u v => ⟨u.y-v.y, u.accel-v.accel⟩⟩

theorem track_cons (t : ℝ) (x : X 3) :
    u.track (X.cons t x) = (picture (u.y t) x).1 := by simp [track]

/-- A real trajectory with continuous derivative. -/
structure Good (I : Set ℝ) (u : Take) : Prop where
  path : Wv.ContOn 21 u.y I
  rate : Wv.ContOn 20 u.turn I
  prim : Wv.Prim u.y u.turn I
  real_y : ∀ t ∈ I, Wv.bar (u.y t) = u.y t
  real_turn : ∀ t ∈ I, Wv.bar (u.turn t) = u.turn t

structure Fits (s : Stage) (a : ℝ) (A : LinearEq ER.IdS) (m : Mode) : Prop where
  stage : s.Valid
  valid : A.Valid m (Icc a (a+s.L)) 21
  loc (t : ℝ) : m.Local (s.slice t)
  out : Outflow A.wp (Icc a (a+s.L)) s.slice

namespace Good

variable {u} {v : Take} {I : Set ℝ}
    {A : LinearEq ER.IdS} {m : Mode}

theorem sub (hu : Good I u) (hv : Good I v) : Good I (u-v) where
  path := hu.path.sub hv.path
  rate := hu.rate.sub hv.rate
  prim := without_expected_type hu.prim.sub hv.prim
  real_y t ht := (Wv.bar_sub _ _).trans (congrArg₂ _ (hu.real_y t ht) (hv.real_y t ht))
  real_turn t ht := (Wv.bar_sub _ _).trans (congrArg₂ _ (hu.real_turn t ht) (hv.real_turn t ht))

theorem bright (hu : Good I u) (ht : t ∈ I) : Bright (u.y t) :=
  ⟨(hu.path t ht).has.lower (by norm_num), hu.real_y t ht⟩

theorem bright_turn (hu : Good I u) (ht : t ∈ I) : Bright (u.turn t) :=
  ⟨(hu.rate t ht).has, hu.real_turn t ht⟩

theorem bright_gen (hu : Good I u) (h : A.Valid m I 21) (ht : t ∈ I) :
    Bright (A.gen m t (u.y t)) := by
  refine ⟨?_, ?_⟩
  · exact_mod_cast (h.cont_gen hu.path t ht).has
  rw [LinearEq.bar_gen, hu.real_y _ ht]

theorem bright_delta (hu : Good I u) (h : A.Valid m I 21) (ht : t ∈ I) :
    Bright (u.delta A m t) :=
  (hu.bright_turn ht).sub (hu.bright_gen h ht)

theorem picture_delta (hu : Good I u) (h : A.Valid m I 21) (ht : t ∈ I) (x : X 3) :
    picture (u.delta A m t) x = (0, u.pulse A m (X.cons t x)) := by
  refine Prod.ext ?_ (by simp [pulse])
  rw [delta, (hu.bright_turn ht).picture_sub (hu.bright_gen h ht)]
  exact sub_self _

theorem pulse_sub (hu : Good I u) (hv : Good I v) (h : A.Valid m I 21)
    {x : X 4} (hx : x 0 ∈ I) :
    (u-v).pulse A m x = u.pulse A m x - v.pulse A m x := by
  have hm : (u-v).delta A m (x 0) = u.delta A m (x 0) - v.delta A m (x 0) := by
    obtain ⟨_, hp⟩ := h.op_gen
    unfold delta
    rw [sub_sub_sub_comm _ (A.gen _ _ _) _ _, ← (hp _ hx).sub
      (hu.path _ hx).has (hv.path _ hx).has]
    rfl
  rw [pulse, hm, (hu.bright_delta h hx).picture_sub (hv.bright_delta h hx)]
  rfl

theorem picture_deriv (hu : Good I u) (hi : OrdConnected I) (ht : t ∈ I) (x : X 3) :
    HasDerivWithinAt (fun τ => picture (u.y τ) x) (picture (u.turn t) x) I t := by
  let B := pictureMap (show 2.5 < (20:ℝ) by norm_num) x
  have hd := B.hasFDerivAt.comp_hasDerivWithinAt t
    (hu.prim.deriv hu.rate hi ht (hu.bright ht).has)
  simp only [B, pictureMap_apply] at hd
  rw [(hu.bright_turn ht).has.pack_val] at hd
  exact hd.congr_of_mem (fun _ hr => ((hu.bright hr).has.pack_val ▸ rfl)) ht

local notation "J" => Icc a (a+s.L)
variable (hu : Good (Icc a (a+s.L)) u) (hv : Good (Icc a (a+s.L)) v)
include hu hv

-- At an interior spatial point one can vary time locally. We can
-- differentiate any picture identity there (including at an endpoint).

omit hu hv in
private theorem derive {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : s.Valid) (ht : t ∈ J)
    {f g : ℝ → X 3 → E} {f' g' : X 3 → E}
    (hf : ∀ x, HasDerivWithinAt (fun t => f t x) (f' x) J t)
    (hg : ∀ x, HasDerivWithinAt (fun t => g t x) (g' x) J t)
    (he : ∀ t ∈ J, EqOn (f t) (g t) (s.slice t))
    (cf : Continuous f') (cg : Continuous g') :
    EqOn f' g' (s.slice t) := by
  have hi : EqOn f' g' (interior (s.slice t)) := by
    intro x hx
    apply (uniqueDiffOn_Icc (lt_add_of_pos_right a hs.pos) t ht).eq_deriv _ _ (hg x)
    rw [hs.interior_slice] at hx
    have hi := mem_interior_iff_mem_nhds.mp hx
    apply (hf x).congr_of_eventuallyEq_of_mem _ ht
    filter_upwards [self_mem_nhdsWithin, (X.continuous_cons.comp
      (continuous_id.prodMk continuous_const)).continuousWithinAt hi] with τ hτ hx
    exact (he τ hτ hx).symm
  exact (hi.closure cf cg).mono (by rw [(hs.lip_slice t).closure_interior]; exact subset_closure)

/-- The field determines the Cauchy values on the domain. -/
theorem picture_eq (hs : s.Valid) (he : EqOn u.track v.track (s.slab J))
    (ht : t ∈ J) : EqOn (picture (u.y t)) (picture (v.y t)) (s.slice t) := by
  have fst (t) (ht : t ∈ J) : EqOn
      (fun x => (picture (u.y t) x).1) (fun x => (picture (v.y t) x).1) (s.slice t) :=
    fun x hx => by
      dsimp only
      rw [← track_cons, ← track_cons]
      exact he ⟨hx, ht⟩
  have snd := derive hs ht
    (fun x => (hu.picture_deriv ordConnected_Icc ht x).fst)
    (fun x => (hv.picture_deriv ordConnected_Icc ht x).fst) fst
    (hu.bright_turn ht).picture_cont.fst
    (hv.bright_turn ht).picture_cont.fst
  exact fun _ hx => Prod.ext (fst _ ht hx) (snd hx)

/-- It also determines the equation residual, by locality. -/
theorem pulse_eq (h : Fits s a A m) (he : EqOn u.track v.track (s.slab J)) :
    EqOn (u.pulse A m) (v.pulse A m) (s.slab J) := by
  have hf := fun t ht => hu.picture_eq hv h.stage he (t := t) ht
  intro x hx
  have ht := hx.2
  have hz : X.tail x ∈ s.slice (x 0) := by
    simpa [Stage.slice] using hx.1
  have dt := derive h.stage ht
    (hu.picture_deriv ordConnected_Icc ht)
    (hv.picture_deriv ordConnected_Icc ht) hf
    (hu.bright_turn ht).picture_cont
    (hv.bright_turn ht).picture_cont
  have hi := ((hu.bright ht).eqIn_picture (hv.bright ht) h.stage).mpr (hf _ ht)
  obtain ⟨_, hl⟩ := h.valid.low
  have hs := (hl.bd _ ht).has
  have hg := ((hu.bright_gen h.valid ht).eqIn_picture
    (hv.bright_gen h.valid ht) h.stage).mp
    (LinearEq.local_gen (by intro; norm_num) hs hs (fun _ _ => rfl)
      (hu.bright ht).has (hv.bright ht).has hi (h.loc _))
  unfold pulse delta
  rw [(hu.bright_turn ht).picture_sub (hu.bright_gen h.valid ht),
    (hv.bright_turn ht).picture_sub (hv.bright_gen h.valid ht),
    dt hz, hg hz]

open MeasureTheory

omit hv in
theorem duhamel (h : Fits s a A m) (ht : t ∈ J) :
    Wv.Intble 20 (u.delta A m) (volume.restrict J) ∧
    u.y t = A.run m a (u.y a) (u.delta A m) t := by
  have hc : Wv.ContOn 20 (u.delta A m) J := by
    apply hu.rate.sub
    exact_mod_cast h.valid.cont_gen hu.path
  have hp : A.Solves m J u.y (u.delta A m) := by
    simpa [LinearEq.Solves, delta] using hu.prim
  have hi := hc.intble isCompact_Icc (μ := volume)
  exact ⟨hi, (h.valid.lower (by norm_num) (by intro; norm_num)).duhamel
    (hu.path.lower (by norm_num)) hp hi ⟨le_rfl, ht.1.trans ht.2⟩ ht⟩

/-- Domain uniqueness. -/
theorem unique (h : Fits s a A m)
    (he : EqOn (picture (u.y a)) (picture (v.y a)) (s.slice a))
    (hp : EqOn (u.pulse A m) (v.pulse A m) (s.slab J)) :
    EqOn u.track v.track (s.slab J) := by
  intro x hx
  have ht := hx.2
  have ha : a ∈ J := ⟨le_rfl, ht.1.trans ht.2⟩
  have hz : X.tail x ∈ s.slice (x 0) := by
    simpa [Stage.slice] using hx.1
  suffices hh : (u.y (x 0)).EqIn (v.y (x 0)) (s.slice (x 0)) from
    congrArg Prod.fst (((hu.bright ht).eqIn_picture (hv.bright ht) h.stage).mp hh hz)
  obtain ⟨iu, eu⟩ := hu.duhamel h ht
  obtain ⟨iv, ev⟩ := hv.duhamel h ht
  rw [eu, ev]
  apply (h.valid.lower (by norm_num) (by intro; norm_num)).run_out h.out
    (fun _ _ => h.loc _) (fun _ _ => ⟨_, h.stage.cover _⟩) ha ht ht.1
    (hu.bright ha).has (hv.bright ha).has (((hu.bright ha).eqIn_picture (hv.bright ha)
      h.stage).mpr he) iu iv
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  apply ((hu.bright_delta h.valid hr).eqIn_picture (hv.bright_delta h.valid hr) h.stage).mpr
  intro x hx
  rw [hu.picture_delta h.valid hr, hv.picture_delta h.valid hr, hp ⟨hx, hr⟩]

end Good
end Take

/-! ## Field-generated trajectories -/

open Scale

namespace LineField

variable {r : ℝ} (u : LineField r)

/-- Pair of physical fields to state. -/
def tapeMap (r : ℝ) : Fld 3 r (ER.Ten ℝ) × Fld 3 r (ER.Ten ℝ) →L[ℝ] Wv.Space r :=
  Y.ofPhys ∘L ((ContinuousLinearMap.id ℝ _).prodMap (Fld.lower (by linarith)))

/-- Wave state obtained from the pair (field, velocity field). -/
def tape (t : ℝ) := tapeMap r (u t, deriv u t)

def take : Take :=
  ⟨fun t => (u.tape t).val, fun t => (tape (deriv u) t).val.2⟩

theorem real_tape (t : ℝ) : Wv.bar (u.tape t).val = (u.tape t).val :=
  YData.bar_realState ((u t).val, (deriv u t).val)

variable (hr : 21 ≤ r)
include hr

theorem tape_eq (t : ℝ) :
    (u.tape t).val.phys = ((u t).val, (deriv u t).val) :=
  YData.phys_realState (p := ((u t).val, (deriv u t).val)) (u t).has
    ((deriv u t).has.lower (by linarith)) (by linarith)

theorem track : u.take.track = u.field :=
  funext fun _ => congrFun (congrArg Prod.fst (tape_eq u hr _)) _

variable {u}

theorem reg_field {x : X 4} (h : CAt 2 u (x 0)) : CAt 2 u.field x :=
  climb (j := 2) (by push_cast; linarith) h

omit hr in
private theorem dt {k : ℕ∞} (h : CAt (k+1) u t) : CAt k (deriv u) t :=
  h.pd () le_rfl

lemma components (h : CAt 2 u t) :
    (u t).val = slice u.field t ∧
    (deriv u t).val = slice (pd 0 u.field) t ∧
    (deriv (deriv u) t).val = slice (pd 0 (pd 0 u.field)) t := by
  have hb : 4 ≤ r := by linarith
  have hd : CAt 1 u t := h.lower (by decide)
  refine ⟨slice_field.symm, funext fun x => (pd_time hb hd x).symm, funext fun x => ?_⟩
  exact ((pd_congr 0 (dt_germ (z := X.cons t x) hb hd)).trans (pd_time hb (dt h) x)).symm

omit hr in
lemma tape_rate (h : CAt 2 u t) : HasDerivAt u.tape (tape (deriv u) t) t :=
  (tapeMap r).hasFDerivAt.comp_hasDerivAt _
    ((h.diff (by decide)).hasDerivAt.prodMk (dt (k := 1) h).diff1.hasDerivAt)

theorem good {I : Set ℝ} (h : COn 2 u I) (hi : OrdConnected I) :
    Take.Good I u.take := by
  have hd (t) (ht : t ∈ I) := dt (k := 1) (h t ht)
  have hc : ContinuousOn (tape (deriv u)) I :=
    fun t ht => ((tapeMap r).continuous.continuousAt.comp
      ((hd t ht).continuousAt.prodMk (dt (k := 0) (hd t ht)).continuousAt)).continuousWithinAt
  have hy (t) (ht : t ∈ I) := tape_rate (h t ht)
  exact
    { path := (contOn_val_iff.mpr (fun t ht => (hy t ht).continuousAt.continuousWithinAt)).lower hr
      rate := (contOn_val_iff.mpr hc).lower (by linarith)
      prim := without_expected_type Wv.prim_of_deriv hi
        (fun i => (Wv.coord r i).continuous.comp_continuousOn hc)
        (fun i t ht => (((Wv.coord r i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _
          (hy t ht)).hasDerivWithinAt)
      real_y := fun t _ => real_tape u t
      real_turn := fun t _ => real_tape (deriv u) t }

lemma tape_phys (h : CAt 2 u t) : (u.tape t).val.phys = ydata u.field t :=
  let ⟨a, b, _⟩ := components hr h
  (tape_eq u hr _).trans (Prod.ext a b)

/-- Read the two-jet data of the spacetime field on the trajectory. -/
theorem screen {x : X 4} (h : CAt 2 u (x 0)) :
    (u.take.y (x 0)).phys.slots (X.tail x) = Engine.ports u.field x ∧
    synrPi (u.take.accel (x 0)) (X.tail x) = pd 0 (pd 0 u.field) x := by
  constructor
  · have hf := reg_field hr (x := X.cons (x 0) (X.tail x)) h
    change (u.tape (x 0)).val.phys.slots _ = _
    rw [tape_phys hr h, slot_slice hf, X.cons_tail]
    rfl
  · have ha := congrArg Prod.snd (tape_eq (deriv u) hr (x 0))
    have he := congrFun (ha.trans (components hr h).2.2) (X.tail x)
    rw [slice, X.cons_tail] at he
    exact he

theorem picture (h : CAt 2 u t) (x : X 3) :
    Aug.picture (u.take.y t) x = (u.field (X.cons t x), pd 0 u.field (X.cons t x)) := by
  change ((u.tape t).val.phys.1 x, (u.tape t).val.phys.2 x) = _
  rw [tape_phys hr h]
  rfl

end LineField

/-! ## Slate trajectories and parameter regularity -/

section

variable {K : Scale} {t : ℋ ℝ} {d j : ℕ}

namespace Slate

variable {l : ℕ}

def line (u : Slate s l j) : LineField l :=
  fun t => atTime s l j t u

abbrev take (u : Slate s l j) : Take := u.line.take

theorem fluid {u : ℋ (Slate s l j)} (hu : K.Modt u) (hd : d < j) :
    Fluid K d j line u t :=
  ⟨poly hd hu, time hu⟩

theorem fluid_tape {u : ℋ (Slate s l j)} (hu : K.Modt u)
    (hd : 1 ≤ d) (hd' : d+2 ≤ j) :
    Fluid K d (j-1) (fun u => u.line.tape) u t :=
  let h := fluid (t := t) hu (by omega : d+1 < j)
  ((h.lower (by omega) (by omega)).prodMk (h.dt le_rfl (by omega))).fixL (LineField.tapeMap _) hd

theorem reg_line (hj : 2 ≤ j) (u : Slate s l j) (t : ℝ) :
    CAt 2 u.line t :=
  (Ev.const_iff.mp ((time (t := t) (d := 0) (Ep.K.const_bd u).modt).reg u .refl)).self_of_nhds.lower
    (by exact_mod_cast hj)

theorem good (hl : 21 ≤ l) (hj : 2 ≤ j) (u : Slate s l j) {I : Set ℝ} (hi : OrdConnected I) :
    Take.Good I u.take :=
  LineField.good (by exact_mod_cast hl) (fun t _ => reg_line hj u t) hi

theorem track (hl : 21 ≤ l) (u : Slate s l j) : u.take.track = u.render :=
  u.line.track (by exact_mod_cast hl)

end Slate

theorem poly_picture {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {u : ℋ (E → Wv.Space r)} {x : ℋ E}
    (hu : K.PolyAt d u x) (hr : 2.5 < r) (z : ℋ (X 3)) :
    K.PolyAt d (fun y => picture (u y).val z) x := by
  have he {r : ℝ} (hr : (3:ℕ)/2 < r) :
      K.Modt (Fld.eval (E := ER.Ten ℝ) hr z) :=
    (K.const_bd _).modt.mono_norm (Ev.all (Fld.norm_eval_le _ _))
  have hp := hu.fixL (Y.toPhys hr)
  exact (hp.fst.clm (he (by price only [hr]))).prodMk
    (hp.snd.clm (he (by price only [hr])))

theorem Slate.poly_picture {l : ℕ} (hl : 21 ≤ l) (hj : 3 ≤ j)
    {u : ℋ (Slate s l j)} (hu : K.Modt u) (t : ℋ ℝ) (z : ℋ (X 3)) :
    K.PolyAt 1 (fun v => picture (v.take.y t) z) u :=
  Aug.poly_picture (fluid_tape (t := t) hu le_rfl hj).both.fix_right (by price only [hl]) z

end

/-! ## Trajectories from the solve -/

namespace Press

variable (s : Stage) (a : ℝ) (b : ℕ) (p : Press)

local notation "m" => Mode.para s.cover b
local notation "I" => Icc a (a+s.L)

/-- Trajectory from the wave solve. -/
def take : Take :=
  ⟨p.out s a b, fun t => (p.eqn.gen m t (p.out s a b t)).2 + p.force t⟩

structure Real : Prop where
  init : Wv.bar p.init = p.init
  force (t : ℝ) : Ac.bar (p.force t) = p.force t

theorem pulse (x : X 4) :
    (take s a b p).pulse p.eqn m x = synrPi (p.force (x 0)) (X.tail x) := by
  change synrPi (_ + _ - _) _ = _
  dsimp only [take]
  rw [add_sub_cancel_left]

namespace Ready

variable {s a p} {k : ℕ} (h : Ready s a k p)
include h

/-- Dependence on data is affine. -/
theorem affine (q : Press) (he : q.eqn = p.eqn) (hf : q.force = p.force)
    {y : Rush} (hi : q.init = y + p.init) (hy : Wv.Has k y) (ht : t ∈ I) :
    q.out s a b t = p.eqn.U m t a y + p.out s a b t := by
  obtain ⟨_, op⟩ := (h.valid b k).op_U
  rw [out, he, hi, hf, LinearEq.run, (op _ ht _ h.first).add hy h.init, add_assoc]
  rfl

variable (hr : p.Real)
include hr

theorem real (ht : t ∈ I) : Wv.bar (p.out s a b t) = p.out s a b t := by
  have e (r) : Wv.bar (0, p.force r) = (0, p.force r) :=
    Prod.ext (bar_zero Ac) (hr.force r)
  rw [out, (h.valid b k).bar_run h.first ht h.init h.force_i,
    hr.init, funext e]

theorem restrict_real (ht : t ∈ I) :
    Wv.bar (p.restrict s a b t) = p.restrict s a b t := by
  have pr := Boundary.isProj ER.IdS .out (h.env.valid.cover t)
  rw [restrict, pr.real (h.has b ht).reg, h.real b hr ht]

theorem good (hk : 21 ≤ k) : Take.Good I (take s a b p) := by
  have c := h.lower hk
  have hy := c.cont b le_rfl
  have hg := (c.valid b 21).cont_gen hy
  have ht : (take s a b p).turn =
      fun t => p.eqn.gen m t (p.out s a b t) + (0, p.force t) :=
    funext fun _ => Prod.ext (add_zero _).symm rfl
  refine ⟨by exact_mod_cast hy, ?_, ?_, fun _ ht => h.real b hr ht, ?_⟩
  · rw [ht]
    apply ContOn.add
    · exact_mod_cast hg
    exact c.feed_cont.lower (by norm_num)
  · rw [ht]
    exact c.prim b
  · rw [ht]
    intro t ht
    rw [bar_add, LinearEq.bar_gen, h.real b hr ht]
    exact congrArg _ (Prod.ext (bar_zero Ac) (hr.force _))

end Ready
end Press

/-! ## The para coefficients and smoothing sources -/

theorem safe_wave {c : Config} [c.Ready] {p : ℋ (Play c)} (hv : s.Valid)
    (he : Ev (p.toStage = s)) (hp : Ev p.Settings) (h : Ev p.Solves) :
    Ev (Cyl.Periodic p.alignedEqn s.L ∧ COn 6 p.alignedEqn s.D ∧
      ∀ x ∈ s.D, (p.alignedEqn x).p.Good) := by
  evt [he, hp, h] with he hp h
  subst s
  exact ⟨h.periodic.alignedEqn hv hp, (h.alignedEqn_reg hv hp).lower (by costs c []),
    fun _ => h.alignedEqn_good hv hp⟩

namespace Engine

variable {c : Config} {g : Game c} {Q : Film} (e : Engine g Q)

/-- Environment and Slate trajectory data. -/
def inputs (u : g.Kit) (t : ℝ) : QSym.Input ER.IdS Env (high c) (letters c) :=
  (e.env u t, u.2.2.line.tape t)

/-- Wave coefficients: evaluate linearization on each slice. -/
def eqn (u : g.Kit) : LinearEq ER.IdS :=
  fun x => Q.lin (e.env u (x 0)).val (u.2.2.take.y (x 0)) (X.tail x)

-- Two views as torus fields. High regularity for evaluating the
-- coefficients as functions of spacetime; low regularity on the
-- slice as input to the wave solve. The latter uses the same bundle
-- convention as Press.coeff.

def band (u : g.Kit) (t : ℝ) : Fld 3 (letters c - 2) (Coeff ER.IdS) :=
  Q.linMap _ _ _ (e.inputs u t)

def coeff (u : g.Kit) (t : ℝ) : Fld 3 5 (Coeff ER.IdS) :=
  Fld.bundle 5 (slice (e.eqn u) t)

/-- Smoothing remainder in the para linearization formula. -/
def rest (u : g.Kit) (t : ℝ) : Ac.Space (high c) :=
  Q.restMap g.s.cover e.b _ _ _ (e.inputs u t)

/-- Force for the para-solve giving updated Slate. -/
def source (u : g.Kit) (t : ℝ) : Drop :=
  (e.rest u t).val + fcrPi (e.push u t)

-- Several uses in the QSym API; shortcut the search.

local instance : FiniteDimensional ℝ Env := inferInstance

variable [c.Ready]

private theorem gain : QSym.Gain (high c) (letters c) (letters c - 2) (high c) := by
  refine ⟨⟨?_, ?_, le_rfl⟩, le_rfl, ?_⟩ <;> costs c []

omit [c.Ready] in
theorem slice_eqn (u : g.Kit) (t : ℝ) :
    slice (e.eqn u) t = Q.lin (e.env u t).val (u.2.2.take.y t) := by
  funext x; simp [slice, eqn]

theorem band_val (nice : Q.Nice) (u : g.Kit) (t : ℝ) :
    (e.band u t).val = slice (e.eqn u) t :=
  (nice.val_linMap gain.toLevel _).trans (slice_eqn e u t).symm

theorem coeff_val (nice : Q.Nice) (u : g.Kit) (t : ℝ) :
    (e.coeff u t).val = slice (e.eqn u) t := by
  rw [coeff, ← e.band_val nice]
  exact Fld.val_bundle ((e.band u t).has.lower gain.low)

theorem rest_val (nice : Q.Nice) (u : g.Kit) (t : ℝ) :
    (e.rest u t).val = Q.rest g.s.cover e.b (e.env u t).val (u.2.2.take.y t) :=
  nice.val_restMap _ _ gain _

theorem real_source (nice : Q.Nice) (u : g.Kit) (t : ℝ) :
    Ac.bar (e.source u t) = e.source u t := by
  rw [source, rest_val e nice, bar_add, Q.bar_rest, bar_fcrPi]

lemma synrPi_sub {x y : Drop} (hx : Ac.Has 20 x) (hy : Ac.Has 20 y) (z : X 3) :
    synrPi (x-y) z = synrPi x z - synrPi y z := by
  have h := congrArg (fun v : Fld 3 20 (ER.Ten ℝ) => v.val z)
    (map_sub (synrPiCLM (by norm_num)) ⟨x, hx⟩ ⟨y, hy⟩)
  exact h

section Interpretation

variable (u : g.Kit)

theorem eqn_eq (x : X 4) : e.eqn u x =
    Q.coeff ((e.env u (x 0)).val (X.tail x)) (ports u.2.2.render x) :=
  congrArg _ (LineField.screen (x := x) (by costs c [])
    (Slate.reg_line (by costs c []) u.2.2 _)).1

variable {e u} {x : X 4} {q : Play c}

/-- Fundamental defect identity. -/
theorem Aim.link (h : e.Aim u q (g.ice e.p q) x)
    (nice : Q.Nice) (hp : Torus.Has 20 (e.push u (x 0))) :
    e.p.defect g.free q x =
      u.2.2.take.pulse (e.eqn u) e.mode x - synrPi (e.source u (x 0)) (X.tail x) := by
  let t := x 0
  let z := X.tail x
  let v := u.2.2.take
  have hline := Slate.reg_line (by costs c []) u.2.2 t
  let f := Q.act (e.env u t).val (v.y t)
  have hf : Torus.Has 20 f :=
    (nice.has_act gain.toLevel (e.env u t).has (u.2.2.line.tape t).property).lower
      (by costs c [])
  have ha : Ac.Has 20 (v.accel t) :=
    (deriv (deriv u.2.2.line) t).has.fcrPi.lower (by costs c [])
  have hr := (e.rest u t).property.lower (by costs c [] : (20:ℝ) ≤ high c)
  -- At x we're using the slate's own slots and acceleration.
  obtain ⟨he, ha'⟩ := LineField.screen (x := x) (by costs c []) hline
  have hrhs : f z = Q.rhs ((e.env u t).val z) (ports u.2.2.render x) :=
    congrArg (Q.rhs ((e.env u t).val z)) he

  -- In Fourier space: delta = acceleration − act + rest,
  -- since rest = act − para action.
  have hd : (v.delta (e.eqn u) e.mode t).2 = v.accel t - fcrPi f + (e.rest u t).val := by
    change v.accel t - e.mode.acc _ (v.y t) = _
    rw [slice_eqn, rest_val e nice, QSym.rest, re_of_bar (x := v.y t) (u.2.2.line.real_tape t)]
    exact (sub_add_sub_cancel _ _ _).symm

  -- Subtract source = rest + push and read in physical space.
  have hv : synrPi (v.accel t) z = pd 0 (pd 0 u.2.2.render) x := ha'
  rw [h.defect rfl]
  change _ = synrPi ((v.delta (e.eqn u) e.mode t).2) z - synrPi (e.source u t) z
  rw [hd, source, ← synrPi_sub ((ha.sub hf.fcrPi).add hr) (hr.add hp.fcrPi),
    add_comm (e.rest u t).val, add_sub_add_right_eq_sub,
    synrPi_sub (ha.sub hf.fcrPi) hp.fcrPi, synrPi_sub ha hf.fcrPi,
    hv, hf.synrPi_fcrPi (by norm_num), hp.synrPi_fcrPi (by norm_num), hrhs]

end Interpretation

namespace SetUp

variable {K : Scale} {e : ℋ (Engine g Q)} (h : SetUp K e) {t : ℋ ℝ}
include h

/-! ## Regularity in the negligible monad -/

theorem fluid_inputs (ht : Ev (t ∈ e.I)) :
    Fluid K (layers c) (depth c - 1) e.inputs e.center t :=
  (h.fluid_env ht).prodMk ((Slate.fluid_tape h.modt_pad (by costs c []) (by costs c [])).pre
    (f := fun z : g.Kit => z.2.2) (x := e.center)
    (PolyAt.id h.modt_kit).snd.snd (h.time_modt ht) (by costs c []))

theorem fluid_rest (ht : Ev (t ∈ e.I)) :
    Fluid K (layers c) (depth c - 1) e.rest e.center t :=
  (h.fluid_inputs ht).post ((h.nice.poly_restMap gain K
    (fun _ => (K.const_bd _).modt) h.cheap (h.fluid_inputs ht).val).lower le_top)
    (by costs c [])

theorem fluid_band (ht : Ev (t ∈ e.I)) :
    Fluid K (layers c) (depth c - 1) e.band e.center t :=
  (h.fluid_inputs ht).post ((h.nice.poly_linMap gain.toLevel K
    (h.fluid_inputs ht).val).lower le_top) (by costs c [])

theorem fluid_coeff (ht : Ev (t ∈ e.I)) :
    Fluid K (layers c) (depth c - 1) e.coeff e.center t := by
  apply ((h.fluid_band ht).fixL (Fld.lower gain.low) (by costs c [])).congr
  intro u _ r _
  evt []
  exact Fld.val_injective ((e.band_val h.nice u r).trans (e.coeff_val h.nice _ _).symm)

/-- Coefficients are jointly regular in parameters and spacetime. -/
theorem poly_eqn {z : ℋ (X 4)} (hz : Ev (z 0 ∈ e.I)) :
    K.PolyAt (layers c) (fun x => e.eqn x.1 x.2) (e.center, z) := by
  apply ((h.fluid_band hz).both.spacetime (z := z) (by costs c [])).congr
  intro x _
  evt []
  change (e.band x.1 (x.2 0)).val (X.tail x.2) = _
  rw [e.band_val h.nice, slice, X.cons_tail]

/-- To compare the input pad with the rewritten pad even after
linearization, we use this regularity of the residual. -/
theorem poly_pulse {x : ℋ (X 4)} (hx : Ev (x ∈ e.D)) :
    K.PolyAt 1 (fun z : g.Kit × g.Pad => z.2.take.pulse (e.eqn z.1) e.mode x)
      (e.center, e.center.2.2) := by
  let t : ℋ ℝ := x 0
  let w : ℋ (g.Kit × g.Pad) := (e.center, e.center.2.2)
  have f := (Slate.fluid_tape (t := t) h.modt_pad le_rfl (by costs c [])).time
  have y := (f.p0.via_snd (x := w)).fixL (Press.down (by costs c [] : 20+1 ≤ letters c))
  have r := (((f.dt (k := 0) (by costs c [])).p0).via_snd (x := w)).fixL
    (Press.down (by costs c [] : 20 ≤ letters c))
  have hc : K.PolyAt 1 (fun z => e.coeff z.1 t) w :=
    PolyAt.via_fst (x := w) (f := fun z => e.coeff z t)
      ((h.fluid_coeff (hx.mono fun hx => hx.2)).both.fix_right.lower (by costs c []))
  have gen := (Press.gen_poly (m := 20) (s := g.s) h.cheap hc).clm_apply y
  apply (poly_picture (r.sub gen) (by norm_num) (X.tail x)).snd.congr
  intro z _
  evt []
  have hd := Slate.reg_line (by costs c []) z.2 t
  rw [Space.val_sub, Press.gen_val, e.coeff_val h.nice, (LineField.tape_rate hd).deriv]
  rfl

omit [c.Ready] in
theorem eqn_good : Ev (∀ u x, (e.eqn u |>.wp x).Good) :=
  Ev.all (fun [_] _ _ => h.good _)

theorem per_eqn : Ev (∀ u t, Per (slice (e.eqn u) t)) := Ev.all (by
  intro _ u t
  rw [← e.band_val h.nice]
  exact (e.band u t).has.per)

/-- Eligibility for PS. -/
theorem hears : g.Hears K e.p e.a e.Z e.eqn where
  poly _ ht := (h.poly_eqn ht).lower (by costs c [])
  per _ ht u hu r hr := by
    evt [h.per_eqn, h.ray_aim hu ht hr] with he ha
    refine ⟨he _ _, ha.mono fun y ha => ?_⟩
    exact (e.eqn_eq _ _).trans ha.coeff

/-! ## Eligibility for the solve -/

variable {u : ℋ g.Kit}

theorem trackable (hu : K.Negl (u-e.center)) :
    Ev (Press.Trackable g.s e.a (e.eqn u)) := by
  have he : Ev (∀ t ∈ e.I, ∀ᶠ r in 𝓝 t, ∀ x, CAt 6 (e.eqn u) (X.cons r x)) := by
    refine Ev.forall_dep.mpr fun t => Ev.imp_iff.mpr fun ht =>
      monad_nhds (K := K) fun r hr => Ev.forall_dep.mpr fun x => ?_
    have hw := negl_cons hr x
    exact_mod_cast ((h.poly_eqn (z := X.cons t x) ht).transfer
      (y := (u, X.cons r x)) (hu.prodMk hw)).fix_left.reg 6 (by costs c [])
  evt [h.eqn_good, h.per_eqn, he] with hg hp he
  exact ⟨h.valid, ordConnected_Icc, isCompact_Icc, Subset.rfl, hg u, hp u, he⟩

theorem outflow (hu : K.Negl (u-e.center)) :
    Ev (Outflow (e.eqn u).wp e.I g.s.slice) := by
  evt [h.barrier hu, h.per_eqn, h.aim hu] with hb hp ha
  refine outflow_barrier (fun t _ => h.valid.interior_slice t) (fun t _ => ?_) ?_
  · intro x k
    exact congrArg Prod.fst (hp u t x k)
  · intro x hx ht
    obtain ⟨r, hr, he⟩ := (ha.1 x ⟨h.valid.closed.frontier_subset hx, ht⟩).cone
    rw [LinearEq.wp, e.eqn_eq, he]
    obtain ⟨f, h₁, h₂, h₃⟩ := hb x hx ht
    exact ⟨f, h₁, h₂, fun _ hv => h₃ _ ((timelike_smul hr).mp hv)⟩

theorem eqn_match (hu : K.Negl (u-e.center)) :
    Ev (∀ q, g.Match e.p e.a u q → (g.free → q = e.p) →
      COn 6 q.alignedEqn g.s.D →
      ∀ x ∈ e.D, JEq x 6 (e.eqn u) q.alignedEqn) := by
  evt [h.aim hu, h.trackable hu] with ha ht
  intro q hq hf hr y hy
  refine h.valid.jet hy (ht.reg y hy.2) (hr y hy.1) ?_
  intro x hx
  have hi : g.ice e.p q = q.frozen := by
    unfold Game.ice
    split
    · rw [hf ‹_›]
    · rfl
  rw [e.eqn_eq, (ha.2 _ hq x hx).coeff, hi]
  rfl

theorem base_reg : Ev (COn 6 e.p.alignedEqn g.s.D) :=
  (safe_wave h.valid h.stage h.settings h.solved).mono fun h => h.2.1

theorem eqn_negl (hu : K.Negl (u-e.center))
    {x : ℋ (X 4)} (hx : Ev (x ∈ e.D)) {w : List (Fin 4)} (hw : w.length ≤ 6) :
    K.Negl (pds w (e.eqn u) x - pds w e.p.alignedEqn x) := by
  have hp := (h.poly_eqn (hx.mono fun hx => hx.2)).pds_right (m := 1) w (by costs c [hw])
  apply (hp.fix_right.negl le_rfl hu).congr
  evt [h.eqn_match .refl, h.base_reg, h.match_kit, hx] with he hr hm hx
  exact congrArg _ ((he _ hm (fun _ => rfl) hr x hx).jets w (by exact_mod_cast hw))

/-- A negligible perturbation of the equation in the slab, with
outflow as required for robust para-wave evolution. -/
theorem nearby (hu : K.Negl (u-e.center)) :
    Robust.Nearby K g.s.slice e.I e.p.alignedEqn (e.eqn u) := by
  have ht := h.trackable hu
  have a : Amendment K (Robust.region g.s.slice e.I) e.p.alignedEqn (e.eqn u) := by
    simp only [g.s.region_eq]
    exact .by_jets (h.base_reg.mono fun hr _ hx => hr _ hx.1)
      (ht.mono fun ht _ hx => ht.reg _ hx.2)
      (fun _ hx _ hw => h.eqn_negl hu hx hw)
  exact ⟨ht.mono fun ht => ht.eq_valid, h.outflow hu, a.reg, a.close⟩

theorem quiet (hu : K.Negl (u-e.center)) : Press.Quiet K g.s e.a e.b (e.eqn u) :=
  ⟨h.outflow hu, h.robust_poly _ (h.nearby hu)⟩

theorem fits (hu : K.Negl (u-e.center)) :
    Ev (Take.Fits g.s e.a (e.eqn u) e.mode) := by
  evt [h.nearby hu |>.valid, h.outflow hu] with hv ho
  exact ⟨h.valid, hv.para .., fun t => (h.valid.cover t).samples_self, ho⟩

end SetUp
end Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
