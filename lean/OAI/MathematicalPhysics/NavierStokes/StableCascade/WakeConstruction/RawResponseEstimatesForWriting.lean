module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstruction.Wizard
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CriterionForStableStages
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Cube
import OAI.Analysis.VectorCalculus.Complex
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Space
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ClimateBasic

/-!
# Raw response estimates for writing

We get real secant estimates by qualifying complex disk tests in
two regimes: a simple Pulse, and finer time prices in the Stripe.
In particular the notch in allowed incoming signal strength
helps compensate for the early-time gain needed by the slot bills.

## Reading on a program line

To control the response we use analytic estimates on a
complex line in the writer-valid regime, with Cauchy applied to
different linear readings. These include both the size profile
and the memory *error*, a normalized pitch-cube mean minus the
desired affine target. Using the memory itself instead of its error
would give the wrong estimates for many probes.

Recall that a `Lens` records real-duty bounds from a complex
disk; here we extract actual undotted and dotted reading
certificates from it.
-/

open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.WakeConstruction.Art

open Set _root_.MeasureTheory Activation Armor LocalizedVorticity MemoryGeometry
open LocalizedVorticity.SDK PacketWriting Analysis.AsymptoticField
open scoped ContDiff FastVector

/-- Real secant fee, with step size rescaled. -/
public theorem secScale {G : Type} [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    {S d t : ℝ} {f : ℝ → G} (h : Lens S f) (hd : 0 < d) (ht : |t * d| < 1) :
    ‖t⁻¹ • (f (t * d) - f 0)‖ ≤ d * (2 * S) := by
  rw [show t⁻¹ = d * (t * d)⁻¹ by rw [mul_inv_rev, mul_inv_cancel_left₀ hd.ne'],
    mul_smul, norm_smul, Real.norm_of_nonneg hd.le]
  exact mul_le_mul_of_nonneg_left (h.sec ht) hd.le

variable {d : Dim}

private abbrev Field := Sm memoryOrder
private abbrev Copy (d : Dim) := ℝ × (d.Z → ℝ) × Field

section
/-! ### Linear readings -/

variable (x : Root) (s : Spec d) (b : Station) (j : d.Raw b)

private def evalAt (y : R3) : Copy d →ₗ[ℝ] R3 where
  toFun v := v.2.2 y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def spinAt (y : R3) : Copy d →ₗ[ℝ] R3 where
  toFun v := x.h (x.E b) • curl v.2.2 y
  map_add' v w := by
    rw [← smul_add]
    exact congrArg _ (curl_op.add (v.2.2.differentiable y) (w.2.2.differentiable y))
  map_smul' r v := by
    rw [RingHom.id_apply, smul_comm r]
    exact congrArg _ (curl_op.const_smul r _ _)

private lemma ih (f : Field) : IntegrableOn f (R.cube x b j) :=
  f.continuous.continuousOn.integrableOn_compact (LayerGeneration.isCompact_cube ..)

private def meanAt : Copy d →ₗ[ℝ] R3 where
  toFun v := (scale x b)⁻¹ • ∫ y in R.cube x b j, v.2.2 y
  map_add' v w := by
    rw [← smul_add]
    exact congrArg _ (integral_add (ih x b j v.2.2) (ih x b j w.2.2))
  map_smul' r v := by
    rw [RingHom.id_apply, smul_comm r]
    exact congrArg _ (integral_smul r v.2.2)

private lemma target_add (a a' : ℝ) (z z') :
    s.target (a + a') (z + z') b j = s.target a z b j + s.target a' z' b j := by
  cases b
  · simp only [Spec.target, add_smul, Pi.add_apply, Finset.sum_add_distrib]
    exact add_add_add_comm ..
  · exact add_smul ..

private lemma target_smul (r a : ℝ) (z) :
    s.target (r * a) (r • z) b j = r • s.target a z b j := by
  cases b
  · simp only [Spec.target, smul_add, Pi.smul_apply, Finset.smul_sum, smul_smul, smul_eq_mul]
  · exact mul_smul ..

private def targetAt : Copy d →ₗ[ℝ] R3 where
  toFun v := s.target v.1 v.2.1 b j
  map_add' _ _ := target_add ..
  map_smul' _ _ := target_smul ..

private lemma mean_eq {v : Copy d} {F : LocalizedVorticity.VF}
    (h : ∀ y, F y = ofRealVec ℂ (v.2.2 y)) :
    ofRealVec ℂ (meanAt x b j v) = mean x F b j := by
  change ofRealVec ℂ ((scale x b)⁻¹ • ∫ y in _, _) = _
  rw [mean, map_smul, ← (ofRealVec ℂ).integral_comp_comm (ih ..), funext h]

private lemma target_eq {z : d.Z → ℝ} {z' : d.Z → ℂ} {f}
    (h : ∀ k, z' k = (z k : ℂ)) :
    ofRealVec ℂ (targetAt s b j (1, z, f)) = s.eval z' b j := by
  change ofRealVec ℂ (s.target 1 z b j) = _
  cases b <;> simp [Spec.target, Spec.eval, h]

end

public structure DiskPrice (x : Root) (s : Spec d)
    (Z : ℝ → d.Z → ℝ) (M : ℝ → Sm memoryOrder)
    (z : ℂ → d.Z → ℂ) (F : ℂ → LocalizedVorticity.VF) : Prop where
  color : ∀ w ∈ disk, Color x s (z w) (F w)
  test : TestColor .hol F
  cue j : Test .hol (fun w => z w j)
  input (t : ℝ) : |t| < 1 → ∀ j, z t j = Z t j
  match_out (t : ℝ) : |t| < 1 → ∀ y, F t y = ofRealVec ℂ (M t y)

private lemma vector {S} {f} {F : ℂ → V 3 ℂ}
    (d : DifferentiableOn ℂ F disk) (b : ∀ w ∈ disk, ‖F w‖ ≤ S)
    (h : ∀ t : ℝ, |t| < 1 → ofRealVec ℂ (f t) = F t) :
    Lens S f :=
  Lens.of_isometry ⟨(ofRealVec ℂ).toLinearMap, norm_ofRealVec⟩ ((Lens.hol d b).congr h)

namespace DiskPrice

variable {x : Root} {s : Spec d} {Z M z F} (h : DiskPrice x s Z M z F)
include h

public theorem lens : Lens (x.high 899) M :=
  Lens.sm h.test.val (fun _ hw => (h.color _ hw).jet.order (by decide)) h.match_out

variable (b : Station) (j : d.Raw b)

/-! ### Site lenses -/

private lemma d_mean :
    DifferentiableOn ℂ (fun w => mean x (F w) b j) disk :=
  (Holo.differentiableOn_integral (μ := volume.restrict (R.cube x b j)) Metric.isOpen_ball
    (.of_forall (TestVF.hol_iff.mp h.test.val))
    (fun _ hw => (h.color _ hw).smooth.continuous.continuousOn.integrableOn_compact
      (LayerGeneration.isCompact_cube ..))
    (.of_forall fun _ _ hw => ((h.color _ hw).jet _ trivial).norm_le)
    (integrableOn_const (LayerGeneration.volume_cube_lt_top ..).ne)).const_smul (scale x b)⁻¹

private lemma d_cue :
    DifferentiableOn ℂ (fun w => s.eval (z w) b j) disk := by
  cases b
  · apply (differentiableOn_const _).add
    exact DifferentiableOn.fun_sum fun k _ =>
      DifferentiableOn.smul (h.cue k) (differentiableOn_const _)
  · exact differentiableOn_const _

local notation "trail" => fun t => (1, Z t, M t)

private lemma memory (hj : s.live b j = true) :
    Lens (x.E b ^ (-0.0047 : ℝ))
      (fun t => (meanAt x b j - targetAt s b j) ((trail) t)) := by
  refine vector ((h.d_mean b j).sub (h.d_cue b j))
    (fun _ hw => (h.color _ hw).reading _ _ hj) ?_
  intro t ht
  rw [LinearMap.sub_apply, map_sub, mean_eq x b j (v := (trail) t) (h.match_out t ht),
    target_eq s b j (f := M t) (h.input t ht)]
  rfl

private lemma val (hj : s.live b j = true) {y} (hy : y ∈ R.cube x b j) :
    Lens (fee x b) (fun t => evalAt y ((trail) t)) :=
  vector (TestVF.hol_iff.mp h.test.val y)
    (fun _ hw => (max_le_iff.mp ((h.color _ hw).size _ _ hj y hy)).1)
    (fun t ht => (h.match_out t ht y).symm)

private lemma spin (hj : s.live b j = true) {y} (hy : y ∈ R.cube x b j)
    (hn : 0 ≤ x.h (x.E b)) :
    Lens (fee x b) (fun t => spinAt x b y ((trail) t)) := by
  refine vector ((TestVF.hol_iff.mp h.test.curl y).const_smul (x.h (x.E b))) ?_ ?_
  · intro w hw
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hn]
    exact (max_le_iff.mp ((h.color _ hw).size _ _ hj y hy)).2
  intro t ht
  rw [Pi.smul_apply, funext (h.match_out t ht), curl_ofRealVec, ← map_smul]
  rfl

/-! ### Reading base and secant -/

variable [x.Tuned]

local notation "P" => x.big 998.7

private lemma transfer (v : Copy d)
    (charge : ∀ {G : Type} [SeminormedAddCommGroup G] [NormedSpace ℝ G]
      (L : Copy d →ₗ[ℝ] G) {S}, Lens S (fun t => L ((trail) t)) →
        ‖L v‖ ≤ P * (2 * S)) :
    R.Reads x s v.1 v.2.1 v.2.2 1 where
  jet := v.2.2.bound.weaken <| by
    let proj : Copy d →ₗ[ℝ] Field :=
      (LinearMap.snd ..).comp (LinearMap.snd ..)
    exact (charge proj h.lens).trans (by weave)
  size b j hj y hy := by
    have hn : 0 ≤ x.h (x.E b) := by cases b <;> weave
    have hv := charge _ (h.val b j hj hy)
    have hc := charge _ (h.spin b j hj hy hn)
    change ‖x.h (x.E b) • (_ : R3)‖ ≤ _ at hc
    rw [norm_smul, Real.norm_of_nonneg hn] at hc
    have hs := x.strength_min b
    exact (max_le hv hc).trans (by cases b <;> weave [hs])
  mean b j hj := (charge _ (h.memory b j hj)).trans (by cases b <;> weave)

public theorem reads : R.Reads x s 1 (Z 0) (M 0) 1 :=
  h.transfer ((trail) 0) fun _ _ hy =>
    (hy.value (t := 0) (by simp)).trans (by weave [hy.nonneg])

public theorem reads_sec (t) (ht : |t * P| < 1) :
    R.Reads x s 0 (t⁻¹ • (Z (t * P) - Z 0)) (t⁻¹ • (M (t * P) - M 0)) 1 := by
  let v : Copy d := t⁻¹ • ((trail) (t * P) - (trail) 0)
  have e : v.1 = 0 := by simp [v]
  suffices R.Reads x s v.1 v.2.1 v.2.2 1 by
    rw [e] at this
    exact this
  apply h.transfer
  intro _ _ _ L _ hl
  have hp : 0 < P := by weave
  unfold v
  rw [map_smul, map_sub]
  exact secScale hl hp ht

end DiskPrice
end StableCascade.WakeConstruction.Art

/-!
## Writer pulse

The natural analyticity radii of the Writer on real inputs, and
the charges on the associated disks. `Coord` uses exactly the
weather space(s) defining our model weather; here we never need
a complexified weather space.
-/

namespace StableCascade.WakeConstruction.Wizard

open Set _root_.MeasureTheory Activation LocalizedVorticity MemoryGeometry LocalizedVorticity.SDK
open PacketWriting Analysis.AsymptoticField CapsuleExposure
open scoped ContDiff FastVector

open Armor

@[expose] public section

section
variable {d : Dim} (W : Wizard d)

abbrev Coord := Hangar.Cause W.c × (d.Wand → ℝ) × (d.Z → ℝ)

abbrev input (u : W.Coord) :=
  W.ticket u.1 (fun j => u.2.1 j) (fun j => u.2.2 j)

abbrev line (u v : W.Coord) (z : ℂ) : Input d where
  e := Hangar.mainLine W.c u.1 v.1 z
  w j := u.2.1 j + z * v.2.1 j
  z j := u.2.2 j + z * v.2.2 j

structure Clear (u : W.Coord) : Prop where
  toll : W.Toll 1 u.1
  wand : ‖u.2.1 - W.signs‖ ≤ W.x.Eo ^ (-0.0107 : ℝ)
  cue : ‖u.2.2‖ ≤ 10

structure Pulse (v : W.Coord) : Prop where
  toll : W.Toll 0 v.1
  wand : ‖v.2.1‖ ≤ W.x.Eo ^ (-0.0107 : ℝ)
  cue : ‖v.2.2‖ ≤ 10

lemma factor_span (u : Hangar.Cause W.c) {t} (ht : t ∈ span) :
    Hangar.factor u t = u.2.2 :=
  ite_eq_right (not_lt.mpr (le_trans (by norm_num) ht.1))

variable {W} {u v : W.Coord}

section
variable [W.x.Tuned]

lemma Toll.of_bounds {a : ℝ} {s : Hangar.Cause W.c}
    (hv : ∀ t ∈ Wizard.span, ‖s.1 t‖ ≤ Hangar.fee (W.E t) / W.c.V)
    (hr : ‖s.2.2 - a‖ ≤ Hangar.fee W.x.Et) :
    W.Toll a s where
  span := {
    wind := fun t ht => (hv t ht).trans (by unfold E; split <;> weave)
    visc := fun t ht => by rw [W.factor_span s ht]; exact hr.trans (by weave)
  }
  spectator := {
    wind := fun t ht => by
      have eq : W.E t = W.x.Et := ite_eq_left ht
      rw [← eq]
      exact hv t (act_sub _ ht)
    visc := fun t ht => by rw [W.factor_span s (act_sub _ ht)]; exact hr
  }

lemma Pulse.small (h : ‖v‖ ≤ (W.x.high 899)⁻¹) : W.Pulse v := by
  simp only [Prod.norm_def, max_le_iff] at h
  refine ⟨Toll.of_bounds ?_ ?_, h.2.1.trans (by weave), h.2.2.trans (by weave)⟩
  · intro t _
    exact (v.1.1.norm_apply_le t).trans (h.1.1.trans (by unfold E; split <;> weave))
  rw [sub_zero]
  exact h.1.2.2.trans (by weave)

lemma Pulse.zero : W.Pulse 0 :=
  small (by rw [norm_zero]; weave)

end

lemma Clear.bit (h : W.Clear u) j :
    ‖(u.2.1 j : ℂ) - W.signs j‖ ≤ W.x.Eo ^ (-0.0107 : ℝ) := by
  rw [← Complex.ofReal_sub, Complex.norm_real]
  exact (norm_le_pi_norm (u.2.1 - W.signs) j).trans h.wand

lemma real_input (u : W.Coord) : RealInput (W.input u) :=
  ⟨Hangar.main_real .., fun _ => rfl, fun _ => rfl⟩

lemma hol_line (u v : W.Coord) : Tested .hol (W.line u v) :=
  ⟨Hangar.main_hol ..,
   fun _ => (differentiableOn_const _).add (differentiableOn_id.mul_const _),
   fun _ => (differentiableOn_const _).add (differentiableOn_id.mul_const _)⟩

lemma real_line (u v : W.Coord) (t : ℝ) :
    W.line u v t = W.input (u + t • v) := by
  unfold line input ticket
  apply Input.ext (Hangar.mainLine_real ..) <;>
    simp

variable [W.x.Tuned]

lemma Clear.disk_good (h : W.Clear u) (p : W.Pulse v)
    {z} (hz : z ∈ disk) : W.Good (W.line u v z) := by
  have hL : 0 < W.c.L := by weave
  have hV : 1 ≤ W.c.V := by weave
  have add (a : ℂ) (b : ℝ) : ‖a + z * b‖ ≤ ‖a‖ + ‖b‖ := by
    apply (norm_add_le ..).trans
    rw [norm_mul, Complex.norm_real]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) (show ‖z‖ < 1 by simpa [disk] using hz).le
  exact {
    fits := (Hangar.main_seal hL hV (by weave) h.toll.span p.toll.span hz).fits
    spectator := (Hangar.main_seal hL hV (by weave) h.toll.spectator p.toll.spectator hz).fits
    wand := fun j => by
      change ‖_ + z * _ - _‖ ≤ _
      rw [add_sub_right_comm]
      exact (add ..).trans <| (add_le_add (h.bit _) ((norm_le_pi_norm _ _).trans p.wand)).trans
        (by weave)
    cue := fun j => by
      apply (add ..).trans
      rw [Complex.norm_real]
      exact (add_le_add ((norm_le_pi_norm _ _).trans h.cue)
        ((norm_le_pi_norm _ _).trans p.cue)).trans (by norm_num)
  }

lemma Clear.step (h : W.Clear u) (p : W.Pulse v)
    {t : ℝ} (ht : |t| < 1) : W.Good (W.input (u + t • v)) := by
  rw [← real_line]
  exact h.disk_good p (by simpa [disk])

lemma Clear.good (h : W.Clear u) : W.Good (W.input u) := by
  simpa using h.step Pulse.zero (t := 0) (by simp)

lemma Clear.permit (h : W.Clear u) :
    W.Permit u.1 (fun j => u.2.1 j) (fun j => u.2.2 j) :=
  ⟨h.toll, h.bit,
    fun _ => (Complex.norm_real _).le.trans ((norm_le_pi_norm ..).trans h.cue), h.good, real_input _⟩

variable (k : W.Kit)

/-! ### Lenses at pulse directions -/

include k

lemma proxy_lens (h : W.Clear u) (p : W.Pulse v) (t) :
    Lens (Feedback.price W.c (W.E t)) (fun r => W.send (W.input (u + r • v)) t) := by
  refine Lens.sol
    ((k.test (hol_line u v) (fun _ hz => h.disk_good p hz)).emit t trivial)
    (fun _ hz => ((k.issue (h.disk_good p hz)).bill t).jets) ?_
  intro r hr y
  dsimp only
  rw [real_line]
  exact (k.real (h.step p hr) (real_input _)).emit t y

lemma proxy_base (h : W.Clear u) (t) :
    ‖W.send (W.input u) t‖ ≤ Feedback.price W.c (W.E t) := by
  simpa using (proxy_lens k h Pulse.zero t).value (t := 0) (by simp)

end

variable [Scale] [Params] [Screens]
variable [Width] [Rental] [Roster] [Fleet]
variable [Grimoire] [Album] [Script] [Easel]

abbrev pair (i : ℕ) (u : (now i).Coord) :=
  ((now i).send ((now i).input u), mesh i ((now i).input u))

section
variable {i : ℕ}

local notation "W" => now i

variable [(now i).x.Tuned] {u v : (now i).Coord} (k : Enabled i)
include k

lemma diskPrice (h : (W).Clear u) (p : (W).Pulse v) :
    Art.DiskPrice (W).x (W).spec (fun t => (u + t • v).2.2)
      (fun t => (pair i (u + t • v)).2.toSm)
      (fun z => ((W).line u v z).z)
      (fun z => (W).M ((W).line u v z)) where
  color _ hz := (k.issue (h.disk_good p hz)).color
  test := (k.test (hol_line u v) (fun _ hz => h.disk_good p hz)).color
  cue := (hol_line u v).z
  input t _ j := by rw [real_line]
  match_out t ht y := by
    have g := h.step p ht
    change _ = ofRealVec ℂ (mesh _ _ y)
    rw [real_line, k.pack g]
    exact (k.real g (real_input _)).M y

lemma pulse_lens (h : (W).Clear u) (p : (W).Pulse v) :
    Lens ((W).x.high 899) (fun t => pair i (u + t • v)) :=
  Lens.prod
    (Lens.smTime fun t => (proxy_lens k.toKit h p t).weaken (by unfold E; split <;> weave))
    (Lens.of_isometry Sm.incl (diskPrice k h p).lens)

lemma awake (h : (W).Clear u) :
    R.Reads (W).x (W).spec 1 u.2.2 (pair i u).2 1 := by
  simpa using (diskPrice k h Pulse.zero).reads

end

end

/-!
## Early and late charges for writing

A gain estimate across a change of memory scale. The fee on the
ordinary opening act itself must *already* meet the spectator
gain constraint. So do the secant estimate twice, one time
truncating at that cut (and dropping the cue). Here we also
check the through-zero claim, by the same clipping logic.
-/

@[expose] public section

variable {d : Dim} (W : Wizard d)

abbrev gainExp (t : ℝ) :=
  @Expo.visc W.x.p +
    6 * if t < 0.173 then @Expo.memSpec W.x.p else @Expo.memOrd W.x.p

structure Stripe (v : W.Coord) : Prop where
  wand : ‖v.2.1‖ ≤ W.x.power (7 * @Expo.memOrd W.x.p - 6 * @Expo.memSpec W.x.p)
  cue : ‖v.2.2‖ ≤ W.x.big 998
  wind t : t ∈ span → ‖v.1.1 t‖ ≤ W.x.power (W.x.p.B 998.7 - W.gainExp t)
  visc : ‖v.1.2.2‖ ≤ W.x.power (-0.003 * @Expo.visc W.x.p)

structure Hushed (v : W.Coord) : Prop where
  wind (t) : t ∈ span → v.1.1 t = 0
  visc : v.1.2.2 = 0
  payload : v.2 = 0

abbrev P := W.x.big 998.7

abbrev net (t) := W.x.power (-W.x.p.B 589 - W.gainExp t)

end

section
variable {d : Dim} {W : Wizard d} {u v : W.Coord}

private lemma clip_same {I : Set ℝ} (sub : I ⊆ span)
    (hv : ∀ t ∈ I, u.1.1 t = v.1.1 t) (hn : u.1.2.2 = v.1.2.2) :
    W.c.clip I (W.input u).e = W.c.clip I (W.input v).e := by
  apply Caps.clip_local
  constructor <;> intro t ht <;> unfold input ticket Hangar.main <;> dsimp only
  · rw [Hangar.draft, Hangar.draft, ite_eq_left (sub ht).2, ite_eq_left (sub ht).2, hv t ht]
  · rw [W.factor_span _ (sub ht), W.factor_span _ (sub ht), hn]

private lemma job_same (v : W.Coord) (h : W.Hushed v) (r : ℝ) :
    W.job (W.input (u + r • v)) = W.job (W.input u) := by
  have he {I} (sub : I ⊆ span) :
      W.c.clip I (W.input (u + r • v)).e = W.c.clip I (W.input u).e :=
    clip_same sub (fun t ht => by simp [h.wind t (sub ht)]) (by simp [h.visc])
  unfold job
  rw [he pre_sub]
  congr 1
  · funext a
    exact he (act_sub a)
  · simp [h.payload]
  · simp [h.payload]

private def early (v : W.Coord) : W.Coord :=
  ((v.1.1.clip 0.147 0.159, v.1.2), v.2.1, 0)

private lemma draft (ws : Solves W.studio W.x.level W.writer) (r : ℝ) :
    EqOn (W.J (W.input (u + r • v))) (W.J (W.input (u + r • early v))) Act.draft.J := by
  have he {I} (sub : I ⊆ Ico 0.147 0.159) :
      W.c.clip I (W.input (u + r • v)).e = W.c.clip I (W.input (u + r • early v)).e :=
    clip_same (sub.trans (Ico_subset_Ico_right (by norm_num)))
      (fun _ ht => by simp [early, sub ht]) rfl
  refine (ws.embargo ?_ ?_ ?_).1
  · change W.forge.profile (W.c.clip pre _) = W.forge.profile (W.c.clip pre _)
    rw [he (Ico_subset_Ico_right (by norm_num))]
  · rfl
  · exact he (Ico_subset_Ico_left (by norm_num [Act.start, start]))

private lemma fax_eq (k : W.Kit) {u v : Input d} (h : W.Good u) (g : W.Good v) {t}
    (e : t ∈ W.score.J → W.J u t = W.J v t) :
    W.send u t = W.send v t := by
  apply DFunLike.ext
  intro y
  rw [(k.issue h).fax, (k.issue g).fax]
  unfold emit
  by_cases ht : t ∈ W.score.J
  · rw [Feedback.emit_mem ht, Feedback.emit_mem ht, e ht]
  rw [Feedback.emit_notMem ht, Feedback.emit_notMem ht]

private abbrev liftFee (W : Wizard d) :=
  W.x.power (8 * @Expo.memOrd W.x.p - 6 * @Expo.memSpec W.x.p)

variable [W.x.Tuned]

private lemma pulse_all (h : W.Stripe v) : W.Pulse (W.P⁻¹ • v) := by
  refine ⟨Toll.of_bounds ?_ ?_, ?_, ?_⟩
  · intro t ht
    change ‖W.P⁻¹ • v.1.1 t‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by weave)]
    have := h.wind _ ht
    unfold gainExp at this
    unfold E
    split at this
    · split <;> weave [this]
    · rename_i hn
      rw [ite_eq_right (fun h => hn h.2)]
      weave [this]
  · rw [sub_zero]
    change ‖W.P⁻¹ • v.1.2.2‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by weave)]
    weave [h.visc]
  · change ‖W.P⁻¹ • v.2.1‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by weave)]
    weave [h.wand]
  · change ‖W.P⁻¹ • v.2.2‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by weave)]
    weave [h.cue]

private lemma pulse_early (h : W.Stripe v) : W.Pulse (W.liftFee⁻¹ • early v) := by
  refine ⟨Toll.of_bounds ?_ ?_, ?_, ?_⟩
  · intro t ht
    change ‖W.liftFee⁻¹ • v.1.1.clip _ _ t‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by weave), SmTime.clip_apply]
    unfold E
    split
    · rename_i hE
      rw [ite_eq_right (fun h => (not_le.mpr hE.2) h.1)]
      have hw := h.wind _ ht
      rw [gainExp, ite_eq_left (hE.2.trans (by norm_num))] at hw
      weave [hw]
    rw [norm_zero, mul_zero]
    split <;> weave
  · rw [sub_zero]
    change ‖W.liftFee⁻¹ • v.1.2.2‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by weave)]
    weave [h.visc]
  · change ‖W.liftFee⁻¹ • v.2.1‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by weave)]
    weave [h.wand]
  · simp [early]

private lemma step_eq {G : Type} [AddCommGroup G] [Module ℝ G] (v : G) (r) {s : ℝ}
    (hs : 0 < s) : (r * s) • s⁻¹ • v = r • v := by
  rw [mul_smul, smul_inv_smul₀ hs.ne']

private lemma once (k : W.Kit) (h : W.Clear u) {r s} (hs : 0 < s)
    (p : W.Pulse (s⁻¹ • v)) (hr : |r * s| < 1) :
    W.Good (W.input (u + r • v)) ∧ ∀ t,
    ‖r⁻¹ • (W.send (W.input (u + r • v)) t - W.send (W.input u) t)‖ ≤
      s * (2 * Feedback.price W.c (W.E t)) := by
  refine ⟨?_, fun t => ?_⟩
  · simpa only [step_eq _ _ hs] using h.step p hr
  · simpa only [step_eq _ _ hs, zero_smul, add_zero] using
      Art.secScale (proxy_lens k h p t) hs hr

public lemma stripe_send (k : W.Kit) (ws : Solves W.studio W.x.level W.writer)
    (h : W.Clear u) (p : W.Stripe v) {r} (hr : |r * W.P| < 1) (t) :
    ‖r⁻¹ • (W.send (W.input (u + r • v)) t - W.send (W.input u) t)‖ ≤ W.net t := by
  obtain ⟨hw, b⟩ := once k h (by weave) (pulse_all p) hr
  unfold net gainExp
  by_cases ht : t < 0.159
  · have h' : |r * W.liftFee| < 1 := by
      refine lt_of_le_of_lt ?_ hr
      rw [abs_mul, abs_mul]
      gcongr <;> weave
    obtain ⟨he, c⟩ := once k h (by weave) (pulse_early p) h'
    rw [fax_eq k hw he (fun hi => draft ws r
      ⟨by simpa [k.span.1] using hi.1, ht⟩)]
    rw [ite_eq_left (ht.trans (by norm_num))]
    exact (c t).trans (by unfold E; split <;> weave)

  apply (b t).trans
  simp only [E, and_iff_right (not_lt.mp ht)]
  split <;> weave

end

section
variable [Scale] [Params] [Screens]
variable [Width] [Rental] [Roster] [Fleet]
variable [Grimoire] [Album] [Script] [Easel]
variable {i : ℕ}

local notation "W" => now i

variable {u v : (now i).Coord}

public lemma hushed (h : (W).Hushed v) (r : ℝ) :
    pair i (u + r • v) = pair i u := by
  unfold pair mesh send M J result
  rw [job_same _ h]

variable [(now i).x.Tuned]

public lemma stripe_reads (k : Enabled i)
    (h : (W).Clear u) (p : (W).Stripe v) {r} (hr : |r * (W).P| < 1) (ne : r ≠ 0) :
    R.Reads (W).x (W).spec 0 v.2.2
      (⇑(r⁻¹ • ((pair i (u + r • v)).2 - (pair i u).2))) 1 := by
  have d := (diskPrice k h (pulse_all p)).reads_sec r hr
  rw [zero_smul, add_zero, step_eq _ _ (by weave)] at d
  have eq : r⁻¹ • ((u + r • v).2.2 - u.2.2) = v.2.2 := by
    simp [inv_smul_smul₀ ne]
  rw [eq] at d
  exact d

end

end StableCascade.WakeConstruction.Wizard

end

end OAI.MathematicalPhysics.NavierStokes
