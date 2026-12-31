module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Show
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Pantry
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StabilityOfProbeSpectra
import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialAlgebra
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.AnalyticInfrastructure
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Gate

/-!
# Resonant modal summation

Apply the beat at frequency `n + 1` to the corresponding component
of the input (the zero mode is absent), and sum. There is no fee for
either projection or summation, by the ultrametric bounds.

For preservation of probe grading, note the beats need not satisfy any
equivariance hypothesis. They act one absolute frequency at a time;
the rules on allowed powers for that frequency are preserved simply
by bounded linearity on the domain.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.GaugeSpace
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.ShearAmplifier.Apt

open Analysis.AsymptoticField Asymptotic.Prism NonlinearStack FinalInsertion SymbolAlgebra
open DifferentialLayer Filter Topology
open scoped FastCol

/-! ## Inputs

The mode projections split the domain of the resonant Lag problem
without increasing fees. In particular the finite alias sums respect
the gate by cylindricity (shifts only in the final slot).
-/

section Inputs

variable [Scale]

/-- Linear homogeneous constraint. -/
structure Condition {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (P : X → Prop) : Prop where
  zero : P 0
  add {x y} : P x → P y → P (x + y)
  smul (a : 𝓡) {x} : P x → P (a • x)
  closed : IsClosed {x | P x}

namespace Condition
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {P : X → Prop} {Q : Y → Prop}

lemma prod (h : Condition P) (k : Condition Q) :
    Condition (fun x : X × Y => P x.1 ∧ Q x.2) where
  zero := ⟨h.zero, k.zero⟩
  add u v := ⟨h.add u.1 v.1, k.add u.2 v.2⟩
  smul a _ u := ⟨h.smul a u.1, k.smul a u.2⟩
  closed := h.closed.prod k.closed

lemma vec (h : Condition P) : Condition (DifferentialLayer.VPred P) where
  zero _ := h.zero
  add u v i := h.add (u i) (v i)
  smul a _ u i := h.smul a (u i)
  closed := by
    simp only [DifferentialLayer.VPred, Set.ofPred_forall]
    exact isClosed_iInter fun i => h.closed.preimage (continuous_apply i)

lemma state (h : Condition P) : Condition (DifferentialLayer.SPred P) := h.vec.prod h

lemma knob (h : Condition P) : Condition (KPred P) := h.vec.prod h.state

lemma limit (h : Condition P) {f : ℕ → X} {g} (e : Tendsto f atTop (𝓝 g))
    (u : ∀ n, P (f n)) : P g :=
  h.closed.mem_of_tendsto e (.of_forall u)

lemma series (h : Condition P) {f : ℕ → X} {g} (e : HasSum f g)
    (u : ∀ n, P (f n)) : P g :=
  h.closed.mem_of_tendsto e (.of_forall (fun _ =>
    Finset.sum_induction _ P (fun _ _ => h.add) h.zero (fun i _ => u i)))

end Condition

variable [p : Params] [Room]

omit p in
lemma pure_tint (n) : Pure n = Tint probeAxis {n} := by
  ext f
  unfold Pure
  rw [path_iff probeAxis (Asymptotic.Monochrome n) f]
  simp only [Tint, Spectrum.single]

lemma pure_cond [InsertionBounds] [Opened] (n) : Condition (Pure n) := by
  rw [pure_tint]
  let g := grade Opened.ok probeAxis
  exact ⟨g.zero, g.add, (fun a => g.smul a), g.closed _⟩

omit p in
public lemma Pure.safe {n f} (h : Pure n f) :
    Room.world.Safe probeAxis f :=
  tint_safe probeAxis (s := {n}) (by rwa [← pure_tint])

public lemma pure_zero [InsertionBounds] [Opened] (n) : Pure n 0 :=
  (pure_cond n).zero

omit p in
lemma osc_cond : Condition Osc where
  zero := map_zero _
  add h k := by rw [Osc, map_add, h, k, add_zero]
  smul a f h := by
    change A.avg _ (A.const a * f) = 0
    rw [(A.indep_const ..).avg_mul, h, mul_zero]
  closed := isClosed_eq (A.continuous_avg _) continuous_const

variable [Stage] [Gates]

lemma keep_cond : Condition keep where
  zero := ⟨Score.pref_const _ _ 0, Score.seal_zero _⟩
  add h k := ⟨Score.pref_add h.1 k.1, Score.Seal.add h.2 k.2⟩
  smul a _ h := ⟨Score.pref_mul (Score.pref_const _ _ a) h.1, Score.Seal.mul _ h.2⟩
  closed := Score.isClosed_pref.inter Score.isClosed_seal

variable [InsertionBounds] [Opened] [PantryAPI]

omit [Stage] [Gates] in
lemma pantry_kit : (pantry false).Kit := (Opened.pantry_ok _).kit

namespace Heard
variable {x y : LoudState} {r s : ℝ}

section
omit [Opened] [PantryAPI]
lemma zero (r) : Heard 0 r where
  osc := osc_cond.state.zero
  through := keep_cond.state.zero
  fee := Gauge.zero ..

lemma mono (h : Heard x r) (e : r ≤ s) : Heard x s :=
  { h with fee := h.fee.mono e }

lemma add (h : Heard x r) (k : Heard y r) : Heard (x + y) r where
  osc := osc_cond.state.add h.osc k.osc
  through := keep_cond.state.add h.through k.through
  fee := h.fee.add k.fee

end

lemma smul (h : Heard x r) {a : 𝓡} (e : ‖a‖ ≤ Real.exp s) :
    Heard (a • x) (r + s) where
  osc := osc_cond.state.smul a h.osc
  through := keep_cond.state.smul a h.through
  fee := pantry_kit.stockOK.pay_X.smul h.fee e

lemma multiple (h : Heard x r) (a : 𝓡) : ∃ s, Heard (a • x) s :=
  ⟨_, h.smul ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp ‖a‖))⟩

lemma limit {u : ℕ → LoudState} (e : Tendsto u atTop (𝓝 x))
    (h : ∀ n, Heard (u n) r) : Heard x r where
  osc := osc_cond.state.limit e (fun i => (h i).osc)
  through := keep_cond.state.limit e (fun i => (h i).through)
  fee := pantry_kit.stockOK.pay_X.limit e (.of_forall (fun i => (h i).fee))

lemma safe (h : Heard x r) : DifferentialLayer.SPred (Room.world.Safe probeAxis) x :=
  ⟨fun i => (pantry_kit.test.mp (h.fee.1 i)).tame, (pantry_kit.test.mp h.fee.2).tame⟩

variable [Tuned]

lemma rotate (h : Heard x r) (a : 𝓡) :
    Heard (DifferentialLayer.mapS (move Room.world probeAxis a) x) r := by
  let b : FinalInsertion.Ang := Pi.single probeAxis a
  have osc (f) (hf : Osc f) : Osc (Room.world.shift b f) := by
    rw [Osc, ← Room.world.shift_avg, hf, map_zero]
  have through (f) (hf : keep f) : keep (Room.world.shift b f) := by
    have ok := Tuned.ok false
    refine ⟨ok.pref_shift (i := 16) hf.1 b ?_, Score.Seal.shift ok hf.2 b⟩
    intro k hk
    have : (score false).slot probeAxis = 16 := rfl
    exact Pi.single_eq_of_ne (fun (e : k = probeAxis) => hk.ne (e ▸ this)) _
  have fee {i j f} (hf : ((stock false).test i j).B f r) :
      ((stock false).test i j).B (Room.world.shift b f) r :=
    (pantry_kit.shift i j b hf).mono (by simp)
  exact
    ⟨⟨fun i => osc _ (h.osc.1 i), osc _ h.osc.2⟩,
     ⟨fun i => through _ (h.through.1 i), through _ h.through.2⟩,
     ⟨fun i => fee (h.fee.1 i), fee h.fee.2⟩⟩

end Heard

/-- Finite alias sum on inputs. -/
def modeGrid (n N : ℕ) : LoudState →L[𝓡] LoudState :=
  let F := filterMode (w := Room.world) probeAxis n N
  (ContinuousLinearMap.piMap (fun _ => F)).prodMap F

/-- Absolute probe component of an input. -/
def mode (n : ℕ) : LoudState → LoudState :=
  DifferentialLayer.mapS (project probeAxis n)

namespace Heard
variable {x y : LoudState} {r : ℝ}

open DFT

lemma grid [Tuned] (h : Heard x r) (n N) : Heard (modeGrid n N x) r := by
  have e : modeGrid n N x = ∑ j ∈ Finset.range (count N),
      weight {n} N (0 - node N j) • DifferentialLayer.mapS
        (move Room.world probeAxis (node N j)) x := by
    apply Prod.ext
    · funext i
      rw [Prod.fst_sum, Finset.sum_apply]
      exact filterMode_apply probeAxis n N (x.1 i)
    · rw [Prod.snd_sum]
      exact filterMode_apply probeAxis n N x.2
  rw [e]
  refine Finset.sum_induction _ (fun x => Heard x r) (fun _ _ => add) (zero _) (fun j _ =>
    ((h.rotate _).smul (s := 0) (by rw [Real.exp_zero]; exact norm_weight ..)).mono (by simp))

lemma grid_limit (h : Heard x r) (n) :
    Tendsto (fun N => modeGrid n N x) atTop (𝓝 (mode n x)) := by
  have v : Tendsto (fun N => (modeGrid n N x).1) atTop (𝓝 (mode n x).1) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_project Opened.ok _ (h.safe.1 i) n)
  exact v.prodMk_nhds (tendsto_project Opened.ok _ h.safe.2 n)

lemma mode_heard [Tuned] (h : Heard x r) (n) : Heard (mode n x) r :=
  limit (h.grid_limit n) (h.grid n)

lemma mode_pure (h : Heard x r) (n) : DifferentialLayer.SPred (Pure n) (mode n x) := by
  rw [pure_tint]
  exact ⟨fun i => project_tint Opened.ok _ (h.safe.1 i) n,
    project_tint Opened.ok _ h.safe.2 n⟩

lemma mode_add (h : Heard x r) (k : Heard y r) (n) :
    mode n (x + y) = mode n x + mode n y :=
  tendsto_nhds_unique ((h.add k).grid_limit n) (((h.grid_limit n).add (k.grid_limit n)).congr
    (fun _ => (map_add ..).symm))

lemma mode_smul (h : Heard x r) (n) (a : 𝓡) : mode n (a • x) = a • mode n x := by
  obtain ⟨_, g⟩ := h.multiple a
  exact tendsto_nhds_unique (g.grid_limit n) ((tendsto_const_nhds.smul (h.grid_limit n)).congr
    (fun _ => (map_smul ..).symm))

lemma modes [Tuned] (h : Heard x r) : HasSum (fun n => mode (n + 1) x) x := by
  have pure := h.mode_pure 0
  rw [pure_tint] at pure
  have osc := (h.mode_heard 0).osc
  have vanish (f) (ho : Osc f) (hp : Tint probeAxis {0} f) : f = 0 := by
    have hi := (indep_tint _ Opened.ok).mpr hp
    exact (Eq.symm hi).trans ho
  have e : mode 0 x = 0 :=
    Prod.ext (funext (fun i => vanish _ (osc.1 i) (pure.1 i))) (vanish _ osc.2 pure.2)
  apply (hasSum_nat_add_iff (f := fun n => mode n x) 1).mpr
  simp only [Finset.sum_range_one, e, add_zero]
  suffices hv : HasSum (fun n => (mode n x).1) x.1 from
    hv.prodMk (reconstruct Opened.ok _ h.safe.2)
  exact tendsto_pi_nhds.mpr (fun i => Tendsto.congr
    (fun _ => (Finset.sum_apply i _ (fun n => (mode n x).1)).symm)
    (reconstruct Opened.ok _ (h.safe.1 i)))

end Heard

end Inputs

/-! ## Solutions

We can sum Lag solutions. All the constraints are closed and additive,
including the Lag equation itself.
-/

section Solutions

section
open Matrix

lemma lagZ_add {A : Type} [CommRing A]
    (D : DifferentialLayer.Vec (DifferentialLayer.Der A))
      (prim : A →+ A) (G B : DifferentialLayer.Mat3 A) (x y) :
    DifferentialLayer.lagZ D prim G B (x + y) =
      DifferentialLayer.lagZ D prim G B x + DifferentialLayer.lagZ D prim G B y := by
  have e : prim ∘ (x.1 + y.1) = prim ∘ x.1 + prim ∘ y.1 :=
    funext (fun _ => map_add prim ..)
  apply Prod.ext
  · simp only [DifferentialLayer.lagZ, Prod.fst_add,
      Prod.snd_add, e, mulVec_add, DifferentialLayer.grad_add]
    abel
  · simp only [DifferentialLayer.lagZ, Prod.fst_add,
      Prod.snd_add, DifferentialLayer.jacobian_add, trace_add]

lemma continuous_lagZ {A : Type} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (D : DifferentialLayer.Vec (DifferentialLayer.Der A))
      (prim : A →+ A) (G B : DifferentialLayer.Mat3 A)
    (d : ∀ i, Continuous (D i)) (p : Continuous prim) :
    Continuous (DifferentialLayer.lagZ D prim G B) := by
  unfold DifferentialLayer.lagZ
  refine Continuous.prodMk ((Continuous.add ?_ ?_).sub ?_) ?_
  · exact continuous_const.matrix_mulVec continuous_fst
  · exact continuous_const.matrix_mulVec (continuous_pi fun i =>
      p.comp ((continuous_apply i).comp continuous_fst))
  · exact continuous_pi (fun i => (d i).comp continuous_snd)
  · exact Continuous.matrix_trace (continuous_matrix fun i j =>
      (d j).comp ((continuous_apply i).comp continuous_fst))

end

variable [Scale] [p : Params] [Room] [Stage] [Gates] [InsertionBounds] [Shelf]

omit [InsertionBounds] in
lemma lag_add (x y) : lag (x + y) = lag x + lag y :=
  lagZ_add ..

lemma lag_continuous [Tuned] : Continuous lag :=
  continuous_lagZ _ _ _ _ (fun i => ((Tuned.ok false).curved_fast 16 i).continuous)
    A.continuous_prim

namespace Sound

variable {x : LoudState} {u : Button} {r s : ℝ}

lemma mono (h : Sound x u r) (e : r ≤ s) : Sound x u s :=
  { h with fee := h.fee.mono e }

variable [Opened] [Tuned] [PantryAPI]

lemma series {f : ℕ → LoudState} {g : ℕ → Button}
    (e : HasSum f x) (d : HasSum g u)
    (h : ∀ n, Sound (f n) (g n) r) : Sound x u r := by
  let lift := ContinuousLinearMap.single 𝓡 (fun _ : Fin 3 => Room.world.Sym) 2
  have m := (ContinuousLinearMap.fst 𝓡 _ _).hasSum d
  have v := (ContinuousLinearMap.snd 𝓡 _ _).hasSum d
  have c := (ContinuousLinearMap.proj (R := 𝓡) 2).hasSum m
  exact
    { osc := osc_cond.knob.series d (fun n => (h n).osc)
      through := keep_cond.knob.series d (fun n => (h n).through)
      fee := pantry_kit.stockOK.pay_knob.limit d (.of_forall
        (fun _ => Gauge.sum_bound _ (fun n _ => (h n).fee)))
      solved := (v.map (AddMonoidHom.mk' lag lag_add) lag_continuous).unique
        ((e.add (m.prodMk hasSum_zero)).congr_fun (fun n => (h n).solved))
      launch := m.unique ((lift.hasSum c).congr_fun (fun n => (h n).launch))
      static := (c.map A.start A.continuous_start).unique
        (c.congr_fun (fun n => (h n).static))
      primary := (pure_cond _).series c (fun n => (h n).primary) }

end Sound

end Solutions

/-! ## Summation -/

namespace Chorus

variable [Scale] [p : Params] [Room] [Stage] [Gates] [InsertionBounds] [Shelf]
variable [Beats]

/-- Beat at absolute frequency `n + 1`. -/
def solo (n : ℕ) : LoudState → Button :=
  (Beats.one (n + 1) (Nat.succ_pos _)).choose

lemma solo_tap (n) : Tap (DifferentialLayer.SPred (Pure (n + 1))) (solo n) (p.B 812.56) :=
  (Beats.one _ (Nat.succ_pos _)).choose_spec.1

lemma solo_bound {x r n} (hx : DifferentialLayer.SPred (Pure (n + 1)) x) (h : Heard x r) :
    KPred (Pure (n + 1)) (solo n x) ∧ ‖solo n x‖ ≤ cap 812.56 * ‖x‖ :=
  (Beats.one _ (Nat.succ_pos _)).choose_spec.2 hx h

def part (n : ℕ) (x : LoudState) := solo n (mode (n + 1) x)

def ensemble (x : LoudState) := ∑' n, part n x

variable [Opened] [PantryAPI] [Tuned]
variable {x : LoudState} {r : ℝ}

lemma summable (h : Heard x r) : Summable (fun n => part n x) := by
  have e := h.modes.summable.tendsto_cofinite_zero.norm.const_mul (cap 812.56)
  rw [norm_zero, mul_zero] at e
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  exact squeeze_zero_norm
    (fun n => (solo_bound (h.mode_pure (n + 1)) (h.mode_heard _)).2) e

lemma ensemble_tap {fee} (hf : p.B 812.56 ≤ fee) : Tap (fun _ => True) ensemble fee where
  hit _ h := Sound.series h.modes (summable h).hasSum (fun n =>
    ((solo_tap n).hit (h.mode_pure _) (h.mode_heard _)).mono (by gcongr))
  add _ h _ k := by
    rw [ensemble, ensemble, ensemble, ← (summable h).tsum_add (summable k)]
    refine tsum_congr (fun n => ?_)
    rw [part, h.mode_add k]
    exact (solo_tap n).add (h.mode_pure _) (h.mode_heard _) (k.mode_pure _) (k.mode_heard _)
  smul a _ _ _ h := by
    rw [ensemble, ensemble, ← (summable h).tsum_const_smul]
    refine tsum_congr (fun n => ?_)
    rw [part, h.mode_smul]
    exact (solo_tap n).smul a (h.mode_pure _) (h.mode_heard _)

/-! ## Preserving analytic marks

First, it suffices to check preservation for each summand.
Each summand consists of two operations. Projection is a limit of
finite-grid operations, which already act on the whole space (they are
continuous linear and commute with probe shifts, so also
respect grading). The second operation, application of `solo`, is
well behaved only on the subspace of pure inputs heard at some fee.
On this subspace it has a norm bound; hence the same bound between
output coefficients and input coefficients when applied to discs
lying in this subspace (`Disc.graph`). In particular, when the disc
respects grading, a forbidden power still always has coefficient zero.
-/

lemma retains {M : Mark Room.world.Sym} (l : M.Laws) (h : ∀ n, Retains M (part n)) :
    Retains M ensemble :=
  fun ok e => l.knob.tsum (fun n => h n ok e) (fun z hz => summable (e z hz))

/-- Graph of the single-mode operator on its linear domain. -/
def graph (n : ℕ) : Submodule 𝓡 (LoudState × Button) where
  carrier := {d | ∃ r, DifferentialLayer.SPred (Pure (n + 1)) d.1 ∧ Heard d.1 r ∧ solo n d.1 = d.2}
  zero_mem' := by
    have p := (pure_cond (n + 1)).state.zero
    refine ⟨0, p, .zero _, ?_⟩
    change solo n 0 = 0
    simpa using (solo_tap n).smul 0 p (.zero 0)
  add_mem' := by
    rintro ⟨x, u⟩ ⟨y, v⟩ ⟨r, p, h, e⟩ ⟨s, q, k, f⟩
    replace h := h.mono (le_max_left r s)
    replace k := k.mono (le_max_right r s)
    exact ⟨_, (pure_cond _).state.add p q, h.add k,
      ((solo_tap n).add p h q k).trans (congrArg₂ _ e f)⟩
  smul_mem' := by
    rintro a d ⟨_, p, h, e⟩
    obtain ⟨_, g⟩ := h.multiple a
    exact ⟨_, (pure_cond _).state.smul a p, g,
      ((solo_tap n).smul a p h).trans (congrArg (a • ·) e)⟩

lemma modal_disc (n) {f : 𝓡 → LoudState} (d : Disc (mode (n + 1) ∘ f))
    (h : ∀ z, ‖z‖ < 1 → Heard (f z) r) :
    Disc (part n ∘ f) ∧ ∀ j, ‖dcoeff (part n ∘ f) j‖ ≤
      cap 812.56 * ‖dcoeff (mode (n + 1) ∘ f) j‖ := by
  refine d.graph (graph n) ?_ (fun z hz =>
    ⟨_, (h z hz).mode_pure _, (h z hz).mode_heard _, rfl⟩)
  rintro d ⟨_, p, g, e⟩
  rw [← e]
  exact (solo_bound p g).2

lemma analytic : Retains (Mark.analytic _) ensemble := by
  refine retains Mark.laws_analytic ?_
  intro n f r d h
  have dm : Disc (mode (n + 1) ∘ f) := Disc.of_tendsto
    (fun N => (Mark.ana.state.mp d).map (modeGrid _ N))
    (fun z hz => (h z hz).grid_limit _)
  exact Mark.ana.knob.mpr (modal_disc n dm h).1

lemma graded : Retains (Room.world.prism probeAxis) ensemble := by
  refine retains (laws _) ?_
  intro n f r d h
  have aliasGrid (N) : (Room.world.prism probeAxis).state.ok (fun z => modeGrid (n + 1) N (f z)) :=
    ⟨fun i => (flow _ Opened.ok).map _ (filterMode_comm probeAxis (n + 1) N) (d.1 i),
      (flow _ Opened.ok).map _ (filterMode_comm probeAxis (n + 1) N) d.2⟩
  have m : (Room.world.prism probeAxis).state.ok (mode (n + 1) ∘ f) :=
    (laws _).state.limit aliasGrid (fun z hz => (h z hz).grid_limit _)
  rw [ok_state _ Opened.ok] at m
  obtain ⟨disc, b⟩ := modal_disc n m.1 h
  rw [ok_knob _ Opened.ok]
  refine Grading.marked_pure _ _ m disc b (n + 1) ?_ ?_
  · intro z hz
    have := (h z hz).mode_pure (n + 1)
    rw [pure_tint] at this
    exact this
  · intro z hz
    have := (solo_bound ((h z hz).mode_pure (n + 1)) ((h z hz).mode_heard _)).1
    rw [pure_tint] at this
    exact this

lemma assemble (e : p.B 812.56 ≤ p.B 812.57) : Chorus :=
  ⟨_, ensemble_tap e, analytic, graded⟩

end Chorus

public theorem chorusStep [PantryAPI] :
    WStep (Beats Opened Tuned) (: Chorus) := by
  have h : Earlier 812.57 (fun p => p.B 812.56) := by
    intro a b hab
    simp [Params.B, Params.K, hab _ (show (812.56 : ℚ) < 812.57 by norm_num)]
  filter_upwards [h.eventually_lt_B] with p hp
  intros
  exact Chorus.assemble hp.le

end PressureFeedback.ShearAmplifier.Apt

end

end OAI.MathematicalPhysics.NavierStokes
