module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.Route
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Pump for symmetric stresses

Implement a Cartesian stress-divergence scheme for the transport pump.
It is dual to finite prolongation of the Killing deformation equation:
adjoin all first derivatives of the Killing covector. The symmetric
polarization formula in `stress` encodes solving for all second derivatives
from derivatives of the Killing deformation. Using the full first jet
avoids even passing to a subbundle for this.

Per patch, this gives smooth kernels for the stress and terminal
error. Here we extend the background connection smoothly (on the
support it will be the physical one).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealLinear
open Pump Ax Track EE.Spot Cal Meridian Filter ContinuousLinearMap
open scoped Topology ContDiff unitInterval Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Press
namespace FastPress

-- Favor the topology projected from the normed group, to save on diamonds
-- in the nested linear maps here.

@[reducible] scoped instance (priority := 1002) (E : Type) [NormedAddCommGroup E] :
    TopologicalSpace E := by infer_instance
end FastPress

open scoped FastPress

abbrev Dir := Fin 4
abbrev Charge := V 4 × (Dir → V 4)
abbrev Flux := Dir → Charge

def stress (i : Dir) (b : Flux) : Mat 4 4 :=
  Matrix.of fun j k => ((b i).2 j k + (b j).2 i k +
    ((b i).2 k j + (b k).2 i j) - ((b j).2 k i + (b k).2 j i)) / 2

def S (i : Dir) : Flux →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := stress i
    map_add' := by intros; ext; simp [stress]; ring
    map_smul' := by intros; ext; simp [stress]; ring }

lemma S_sym (i b) : (S i b).IsSymm := by
  ext
  simp [S, stress]
  ring

def scheme : Scheme 4 Charge (Mat 4 4) (V 4) where
  P := fst ℝ _ _
  Q i := ContinuousLinearMap.proj i ∘L snd ℝ _ _
  S := S
  D i := LinearMap.toContinuousLinearMap {
    toFun M := M i
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

abbrev Motion := Flux →L[ℝ] Charge
abbrev Lift := Lower × (V 4 →L[ℝ] Lower)

def offset : Motion :=
  (0 : Flux →L[ℝ] V 4).prod (pi fun i => -(scheme.P ∘L ContinuousLinearMap.proj i))

def wheel (p : Lift) : Motion :=
  (-(∑ i : Dir, p.2 (Pi.single i 1) ∘L S i)).prod (pi fun i => p.1 ∘L S i)

def wheelL : Lift →L[ℝ] Motion :=
  LinearMap.toContinuousLinearMap {
    toFun := wheel
    map_add' := by
      intros
      ext <;> simp [wheel, Finset.sum_add_distrib]
      exact add_comm ..
    map_smul' := by intros; ext <;> simp [wheel, Finset.smul_sum] }

variable (G : V 4 → Lower)

def drive (x : V 4) : Motion :=
  wheelL (G x, fderiv ℝ G x) + offset

set_option backward.isDefEq.respectTransparency.types false in
lemma compat : scheme.Compat (drive G) G := by
  constructor
  · intro i j b
    ext
    simp [scheme, S, stress]
    ring
  · intro x b
    simp [drive, wheelL, wheel, offset, scheme, pd]
  · intro x b i
    simp [drive, wheelL, wheel, offset, scheme, sub_eq_add_neg]

variable {G}
lemma drive_cd (hg : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (drive G) := by
  have cw : ContDiff ℝ ∞ wheelL := wheelL.contDiff
  have h := (cw.comp (hg.prodMk (hg.fderiv_right (by simp)))).add
    (contDiff_const (c := offset))
  exact h

open Real

lemma fderiv_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {x : V 4} {t : ℝ} (he : ∀ᶠ y in 𝓝 x, f (shiftT t y) = f y) :
    fderiv ℝ f (shiftT t x) = fderiv ℝ f x := by
  rw [shiftT_eq_add_smul, ← fderiv_comp_add_right]
  simp only [shiftT_eq_add_smul] at he
  exact EventuallyEq.fderiv_eq he

def cover (s : ℝ) := smoothTransition (20*(s - 2.4)) * smoothTransition (20*(5 - s))

lemma cover_support {s} (h : cover s ≠ 0) : s ∈ Set.Ioo 2.4 5 := by
  unfold cover at h
  constructor
  · by_contra! he
    exact h (by rw [smoothTransition.zero_of_nonpos, zero_mul]; rlinear [he])
  · by_contra! he
    exact h (by rw [smoothTransition.zero_of_nonpos (x := 20*(5-s)), mul_zero]; rlinear [he])

def ambient (g : FieldM) (x : V 4) :=
  cover (srad x) • lower g x

variable {g : FieldM}

lemma ambient_eq {x} (hx : x ∈ sourceAnn) : ambient g =ᶠ[𝓝 x] lower g := by
  have hi : srad x ∈ Set.Ioo 2.45 4.9 := by rlinear (expand := [sourceAnn]) [hx]
  filter_upwards [continuous_srad.continuousAt.eventually (isOpen_Ioo.eventually_mem hi)] with y hy
  rw [ambient, cover, smoothTransition.one_of_one_le, smoothTransition.one_of_one_le,
    mul_one, one_smul]
  all_goals rlinear [hy]

lemma ambient_cd (hg : Body g) : ContDiff ℝ ∞ (ambient g) := by
  have cw : ContDiff ℝ ∞ cover := by unfold cover; fun_prop
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ belt
  · have cr : ContDiffAt ℝ ∞ srad x := by
      apply contDiffAt_srad
      rlinear (expand := [belt]) [hx]
    exact (cw.contDiffAt.comp x cr).smul (lower_cd (hg.metric _ hx))
  · have cl : IsClosed belt := isClosed_Icc.preimage continuous_srad
    refine (contDiffAt_const (c := (0 : Lower))).congr_of_eventuallyEq ?_
    filter_upwards [cl.isOpen_compl.eventually_mem hx] with y hy
    have hc : cover (srad y) = 0 := by
      by_contra he
      exact hy (by rlinear (expand := [belt]) [cover_support he])
    rw [ambient, hc, zero_smul]

lemma ambient_shift (hg : Body g) (t x) : ambient g (shiftT t x) = ambient g x := by
  rw [ambient, ambient, srad_shiftT]
  by_cases hz : cover (srad x) = 0
  · simp [hz]
  have hb : ∀ᶠ y in 𝓝 x, y ∈ belt := by
    filter_upwards [continuous_srad.continuousAt.eventually
      (isOpen_Ioo.eventually_mem (cover_support hz))] with y hy
    rlinear (expand := [belt]) [hy]
  have hx := hb.self_of_nhds
  have ht : shiftT t x ∈ belt := by simpa [belt, srad_shiftT] using hx
  have he : ∀ᶠ y in 𝓝 x, g (shiftT t y) = g y :=
    hb.mono fun _ hy => (hg.toric _ hy).1 t
  rw [lower_connect (hg.metric _ ht).nice, lower_connect (hg.metric _ hx).nice,
    stamp, stamp, he.self_of_nhds, fderiv_shift he]

lemma drive_shift (hg : Body g) (t x) :
    drive (ambient g) (shiftT t x) = drive (ambient g) x := by
  rw [drive, drive, ambient_shift hg, fderiv_shift (.of_forall (ambient_shift hg t))]

lemma div_act {u : FieldM} (hu : ContDiff ℝ ∞ u) {y} (hy : y ∈ sourceAnn) :
    divDen g u y = act (ambient g y) scheme.D u y := by
  rw [div_eq _ (niceM_real.mpr (.of_contDiff hu)), act, (ambient_eq hy).self_of_nhds, add_comm]
  apply congrArg (_ + ·)
  ext i
  rw [Finset.sum_apply]
  rfl

def seed (d : Dir) : Charge := (Pi.single d 1, 0)

lemma Q_seed (d i) : scheme.Q i (seed d) = 0 := rfl

lemma S_seed (d i v) : scheme.S i (tensor v (seed d)) = 0 := by
  ext
  simp [tensor, scheme, S, stress, seed]

/-! ## Gate-weighted kernels -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Kernel (E : Type) := RayPoint 4 → E

def emboss (θ : ℝ) (i : Index) (A : Kernel E) : Kernel E :=
  Pump.feed A (gate θ i)

def weave (θ : ℝ) (i : Index) (g : FieldM) (r : Ray 4) (d : Dir) : Kernel (Mat 4 4) :=
  emboss θ i (scheme.stress (drive (ambient g)) r (seed d))

def fringe (θ : ℝ) (i : Index) (g : FieldM) (r : Ray 4) (d : Dir) : Kernel (V 4) :=
  emboss θ i (scheme.terminal (drive (ambient g)) r (seed d))

def Static (A : Kernel E) : Prop :=
  ∀ t x z s, A (t, shiftT s x, z) = A (t, x, z)

structure Sound (θ : ℝ) (i : Index) (A : Kernel E) : Prop where
  cd : ContDiff ℝ ∞ A
  small : Small A
  static : Static A
  off : ∀ t x z, 1 < ‖coord θ i x‖ → A (t, x, z) = 0

lemma sound (θ i) {A : Kernel E} (cd : ContDiff ℝ ∞ A) (sm : Small A) (st : Static A) :
    Sound θ i (emboss θ i A) :=
  ⟨cd_feed cd (gate_cd ..), sm.feed _, fun t x z s => by
    simp [emboss, Pump.feed, gate_shift, st t x z s], fun t x z hx => by
    have e : gate θ i x = 0 := by_contra fun h => hx.not_ge (gate_support h)
    simp [emboss, Pump.feed, e]⟩

lemma tail_static (hg : Body g) (r : Ray 4) (c) :
    Static (r.tail (drive (ambient g)) c) := by
  intro t x z s
  simp only [Ray.tail, Ray.coef,
    show ∀ v, shiftT s x + v = shiftT s (x + v) by
      intro v; rw [shiftT_eq_add_smul, shiftT_eq_add_smul]; abel,
    drive_shift hg]

lemma packet_static (hg : Body g) (r : Ray 4) (c) :
    Static (r.packet (drive (ambient g)) c) :=
  fun t x z s => by simp only [Ray.packet, tail_static hg r c t x z s]

lemma Static.dz {A : Kernel E} (h : Static A) (i) : Static (dz i A) := by
  intro t x z s
  change pd i (fun w => A (t, shiftT s x, w)) z = pd i (fun w => A (t, x, w)) z
  rw [show (fun w => A (t, shiftT s x, w)) = _ from funext (fun w => h t x w s)]

lemma Static.flux {A : Kernel E} (h : Static A) (r : Ray 4) : Static (r.flux A) :=
  fun t x z s => by simp only [Ray.flux, h t x z s]

lemma static_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E →L[ℝ] F) (Q : Dir → E →L[ℝ] F) (r : Ray 4) {A D : Kernel E}
    (a : Static A) (d : Static D) : Static (r.applyK P Q A D) := by
  intro t x z s
  have e i := d.dz i t x z s
  simp only [Ray.applyK, a t x z s, e]

lemma weave_sound (hg : Body g) (θ i r d) : Sound θ i (weave θ i g r d) := by
  apply sound
  · apply scheme.cd_stress
    exact drive_cd (ambient_cd hg)
  · apply scheme.small_stress
  · exact static_apply _ _ _ ((packet_static hg _ _).flux _) ((tail_static hg _ _).flux _)

lemma fringe_sound (hg : Body g) (θ i r d) : Sound θ i (fringe θ i g r d) := by
  apply sound
  · apply scheme.cd_terminal
    exact drive_cd (ambient_cd hg)
  · apply scheme.small_terminal
  · exact static_apply _ _ _ (packet_static hg _ _) (tail_static hg _ _)

open MeasureTheory

lemma sym_sum {ι : Type} {s : Finset ι} {f : ι → Mat 4 4} (h : ∀ i ∈ s, (f i).IsSymm) :
    (∑ i ∈ s, f i).IsSymm :=
  (Matrix.transpose_sum ..).trans (Finset.sum_congr rfl h)

lemma sym_int {ι : Type} [MeasurableSpace ι] {μ : Measure ι} {f : ι → Mat 4 4}
    (h : ∀ i, (f i).IsSymm) : (∫ i, f i ∂μ).IsSymm := by
  let T := (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ).toContinuousLinearEquiv
  change T _ = _
  rw [← T.integral_comp_comm, show (fun i => T (f i)) = f from funext h]

lemma weave_sym (θ i g r d p) : (weave θ i g r d p).IsSymm := by
  unfold weave emboss Pump.feed Scheme.stress Ray.applyK
  rw [zero_apply, zero_add]
  exact (sym_sum (fun _ _ => S_sym ..)).smul _

/-! ## Two integration modes

Integrate times or sample the final time. The same spatial packing in either
case; the same estimates will work for both.
-/

def clock (final : Bool) (t : ℝ) := if final then 1 else t

lemma clock_mem (final) {t} (ht : t ∈ I) : clock final t ∈ I := by
  cases final
  · exact ht
  · exact unitInterval.one_mem

def ride (r : Ray 4) (A : Kernel E) (final : Bool) (y : V 4) :=
  ∫ t in I, r.slice A (clock final t) y

section
variable [CompleteSpace E]

lemma ride_true (r : Ray 4) (A : Kernel E) : ride r A true = r.slice A 1 := by
  ext y
  simp [ride, clock]

lemma cd_ride (r : Ray 4) {A : Kernel E} (h : ContDiff ℝ ∞ A) (b) :
    ContDiff ℝ ∞ (ride r A b) := by
  cases b
  · exact r.cd_total h
  · rw [ride_true]
    exact r.cd_slice' h 1

/-- Apply one kernel component to a force field. -/
def fly (r : Ray 4) (A : Kernel E) (final : Bool) (d : Dir) (f : FieldV) : V 4 → E :=
  ride r (Pump.feed A (fun x => f x d)) final

lemma cd_fly (r : Ray 4) {A : Kernel E} (h : ContDiff ℝ ∞ A) (b d)
    {f : FieldV} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fly r A b d f) :=
  cd_ride _ (cd_feed h ((contDiff_apply ℝ ℝ d).comp hf)) _

end

lemma emboss_feed (θ i) (A : Kernel E) (s : V 4 → ℝ) :
    Pump.feed (emboss θ i A) s = Pump.feed A (s * gate θ i) := by
  ext p
  exact (mul_smul _ _ _).symm

lemma fly_solve (hg : Body g) (θ i r d) {f : FieldV} (hf : ContDiff ℝ ∞ f)
    (y : V 4) :
    act (ambient g y) scheme.D (fly r (weave θ i g r d) false d f) y =
      (f y d * gate θ i y) • (Pi.single d 1 : V 4) -
        fly r (fringe θ i g r d) true d f y := by
  simp only [fly, weave, fringe, ride_true, emboss_feed]
  have hc : ContDiff ℝ ∞ ((fun x => f x d) * gate θ i) :=
    ((contDiff_apply ℝ ℝ d).comp hf).mul (gate_cd ..)
  exact Scheme.solve _ _ (compat (ambient g)) (drive_cd (ambient_cd hg))
    (ambient_cd hg) (Q_seed d) (S_seed d) hc y

lemma ride_congr (r : Ray 4) (A B : Kernel E) (b) (y y')
    (h : ∀ t ∈ I, ∀ z ∈ Pump.box 4,
      r.push A (clock b t, y, z) = r.push B (clock b t, y', z)) :
    ride r A b y = ride r B b y' :=
  setIntegral_congr_fun measurableSet_Icc fun t ht =>
    setIntegral_congr_fun (compact 4).measurableSet (h t ht)

lemma ride_zero (r : Ray 4) (A : Kernel E) (b) (y)
    (h : ∀ t ∈ I, ∀ z ∈ Pump.box 4, r.push A (clock b t, y, z) = 0) : ride r A b y = 0 :=
  (ride_congr r A 0 b y y h).trans (by simp [ride, Ray.slice, Ray.push])

lemma fly_static (r : Ray 4) {A : Kernel E} (st : Static A) (b d)
    {f : FieldV} (hs : ∀ t x, f (shiftT t x) = f x) (s y) :
    fly r A b d f (shiftT s y) = fly r A b d f y := by
  apply ride_congr
  intro t _ z _
  have eq (v) : shiftT s y - v = shiftT s (y - v) := by
    rw [shiftT_eq_add_smul, shiftT_eq_add_smul]; abel
  simp only [Ray.push, Pump.feed, eq, hs, st _ _ _ _]

lemma clock_cd (b) : ContDiff ℝ ∞ (clock b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_const

lemma slice_itg (r : Ray 4) {A : Kernel E} (ha : ContDiff ℝ ∞ A) (b y) :
    IntegrableOn (fun t => r.slice A (clock b t) y) I :=
  ((r.cd_slice ha).continuous.comp
    ((clock_cd b).continuous.prodMk continuous_const)).continuousOn.integrableOn_compact isCompact_Icc

lemma push_itg (r : Ray 4) {A : Kernel E} (ha : ContDiff ℝ ∞ A) (t y) :
    IntegrableOn (fun z => r.push A (t, y, z)) (Pump.box 4) :=
  ((r.cd_push ha).continuous.comp (continuous_const.prodMk
    (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact (compact 4)

lemma ride_linear (r : Ray 4) {A B C : Kernel E} {c : ℝ}
    (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B)
    (hc : ∀ p, C p = c • A p + B p) (b y) :
    ride r C b y = c • ride r A b y + ride r B b y := by
  rw [ride, ride, ride, ← integral_smul, ← integral_add _ (slice_itg r hb b y)]
  swap
  · exact (slice_itg r ha b y).integrable.smul c
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp
  rw [Ray.slice, Ray.slice, Ray.slice, ← integral_smul, ← integral_add _ (push_itg r hb _ y)]
  · exact integral_congr_ae (.of_forall fun z => hc _)
  · exact (push_itg r ha _ y).integrable.smul c

lemma input_cd (d : Dir) {A : Kernel E} (ha : ContDiff ℝ ∞ A) {f : FieldV} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Pump.feed A (fun x => f x d)) :=
  cd_feed ha ((contDiff_apply ℝ ℝ d).comp hf)

lemma fly_linear (r : Ray 4) {A : Kernel E} (ha : ContDiff ℝ ∞ A) (b d)
    {f g : FieldV} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (c : ℝ) :
    fly r A b d (c • f + g) = c • fly r A b d f + fly r A b d g := by
  ext y
  apply ride_linear r (input_cd d ha hf) (input_cd d ha hg)
  intro
  simp [Pump.feed, add_smul, mul_smul]

end Press

open Press AxMean

/-! ## Collecting the patches -/

structure Loom where
  h : ℝ
  θ : ℝ
  W : Set (V 4)
  D : Set (V 4)
  g : FieldM

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Loom
variable (l : Loom)

structure SetUp (l : Loom) : Prop where
  body : Body l.g
  basin : Basin l.h l.θ l.W l.D

def line (i : Index) : Ray 4 := ray l.h l.θ l.W l.D i
def net : Finset Index := Track.net l.θ l.W

abbrev Spools (E : Type) := Index → Dir → Kernel E

def warp : Spools (Mat 4 4) := fun i => weave l.θ i l.g (l.line i)
def hem : Spools (V 4) := fun i => fringe l.θ i l.g (l.line i)

def OK (A : Spools E) : Prop := ∀ i d, Sound l.θ i (A i d)

def shuttle (A : Spools E) (b : Bool) (f : FieldV) : V 4 → E :=
  ∑ i ∈ l.net, ∑ d, fly (l.line i) (A i d) b d f

def cloth (f : FieldV) : FieldM := avgM (l.shuttle l.warp false f)
def error (f : FieldV) : FieldV := avgV (l.shuttle l.hem true f)

variable {l} {A : Spools E} {f : FieldV}

lemma SetUp.warp (s : l.SetUp) : l.OK l.warp := fun _ _ => weave_sound s.body ..
lemma SetUp.hem (s : l.SetUp) : l.OK l.hem := fun _ _ => fringe_sound s.body ..

lemma OK.linear (ha : l.OK A) (b) {g : FieldV} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (c : ℝ) :
    l.shuttle A b (c • f + g) = c • l.shuttle A b f + l.shuttle A b g := by
  simp only [shuttle, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ =>
    fly_linear _ (ha i d).cd _ _ hf hg _

lemma smooth_sum {ι : Type} {s : Finset ι} {u : ι → V 4 → E}
    (hu : ∀ i ∈ s, ContDiff ℝ ∞ (u i)) : ContDiff ℝ ∞ (∑ i ∈ s, u i) :=
  (show (∑ i ∈ s, u i) = fun x => ∑ i ∈ s, u i x from
    funext (fun _ => Finset.sum_apply ..)) ▸ ContDiff.sum hu

lemma OK.cd [CompleteSpace E] (ha : l.OK A) (b) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (l.shuttle A b f) :=
  smooth_sum fun i _ => smooth_sum fun d _ => cd_fly _ (ha i d).cd _ _ hf

lemma OK.time (ha : l.OK A) (b) (hf : SourceV f) (x) :
    StationaryAt (l.shuttle A b f) x := by
  intro t
  simp only [shuttle, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ =>
    fly_static _ (ha i d).static _ _ (fun t y => hf.time y t) _ _

lemma OK.support (ha : l.OK A) (b) (s : l.SetUp) (hf : Function.support f ⊆ l.W) :
    Function.support (l.shuttle A b f) ⊆ if b then l.D else l.W := by
  intro y hy
  by_contra he
  apply hy
  simp only [shuttle, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun d _ => ?_
  apply ride_zero
  intro t ht z hz
  let x := y - (l.line i).shift (clock b t) z
  have eq : x + (l.line i).shift (clock b t) z = y := sub_add_cancel ..
  change f x d • A i d (clock b t, x, z) = 0
  by_cases h : f x = 0
  · simp [h]
  by_cases hx : ‖coord l.θ i x‖ ≤ 1
  · exfalso
    apply he
    rw [← eq]
    cases b
    · exact ray_through s.basin hi (hf h) hx ht hz
    · exact ray_finish s.basin hi hx hz
  · rw [(ha i d).off _ _ _ (not_le.mp hx), smul_zero]

lemma warp_sym (l) (f) (x) : (shuttle l l.warp false f x).IsSymm := by
  simp only [shuttle, Finset.sum_apply]
  refine sym_sum fun i _ => sym_sum fun d _ => sym_int fun t => sym_int fun z => ?_
  exact (weave_sym ..).smul _

lemma region_ann {W} (h : Region W) : W ⊆ sourceAnn := by
  intro x hx
  rlinear (expand := [sourceAnn]) [h.radial x hx]

namespace SetUp
variable (s : l.SetUp)
include s

lemma cloth_good (hf : SourceV f) (hw : Function.support f ⊆ l.W) :
    SourceM (l.cloth f) ∧ Function.support (l.cloth f) ⊆ l.W := by
  have hp := s.warp.support false s hw
  exact ⟨avgM_source (s.warp.cd _ hf.cd) (s.warp.time _ hf) (warp_sym l f)
      (hp.trans (region_ann s.basin.toRegion)),
    avgM_support s.basin.axial s.basin.rev hp⟩

lemma error_good (hf : SourceV f) (hw : Function.support f ⊆ l.W) :
    SourceV (l.error f) ∧ Function.support (l.error f) ⊆ l.D := by
  have hp := s.hem.support true s hw
  have hd := s.basin.terminal.toRegion
  exact ⟨avgV_source (s.hem.cd _ hf.cd) (s.hem.time _ hf) (hp.trans (region_ann hd)),
    avgV_support hd.axial hd.rev hp⟩

end SetUp

lemma act_sum {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E →L[ℝ] F) (Q : Dir → E →L[ℝ] F) {ι : Type} {s : Finset ι} {u : ι → V 4 → E}
    (hu : ∀ i ∈ s, ContDiff ℝ ∞ (u i)) (y) :
    act P Q (∑ i ∈ s, u i) y = ∑ i ∈ s, act P Q (u i) y := by
  simp only [act, pd, Finset.sum_apply, map_sum,
    fderiv_sum (fun i h => (hu i h).differentiable (by simp) y),
    sum_apply, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

lemma sum_seed (s : l.SetUp) (hw : Function.support f ⊆ l.W) (y) :
    ∑ i ∈ l.net, ∑ d, (f y d * gate l.θ i y) • (Pi.single d 1 : V 4) = f y := by
  by_cases hz : f y = 0
  · simp [hz]
  have he : ∑ i ∈ l.net, gate l.θ i y = 1 :=
    gate_sum s.basin.clearance s.basin.toRegion (hw hz)
  ext d
  simp [Finset.sum_apply, Pi.single_apply, ← Finset.mul_sum, he]

lemma SetUp.balance (s : l.SetUp) (hf : SourceV f) (hw : Function.support f ⊆ l.W) :
    divDen l.g (l.shuttle l.warp false f) = f - l.shuttle l.hem true f := by
  funext y
  rw [Pi.sub_apply]
  by_cases hy : y ∈ sourceAnn
  swap
  · have hn : f y = 0 := by_contra fun h => hy (hf.support h)
    have hw' := (s.warp.support false s hw).trans (region_ann s.basin.toRegion)
    have hd := (s.hem.support true s hw).trans (region_ann s.basin.terminal.toRegion)
    have hz : l.shuttle l.hem true f y = 0 := by_contra fun h => hy (hd h)
    rw [hn, hz, sub_zero]
    exact (off_ann hw' l.g hy).self_of_nhds
  have cd i d := cd_fly (l.line i) (s.warp i d).cd false d hf.cd
  rw [div_act (s.warp.cd _ hf.cd) hy, shuttle, shuttle, act_sum
    _ _ (fun i _ => smooth_sum fun d _ => cd i d), ← sum_seed s hw y]
  simp only [Finset.sum_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [act_sum _ _ (fun d _ => cd i d)]
  exact Finset.sum_congr rfl fun d _ => fly_solve s.body _ _ _ _ hf.cd y

lemma equiv {f : FieldV} (hf : SymV f) (b z x) :
    f (R b z *ᵥ x) = R b z *ᵥ f x := by
  cases b
  · rw [R_false, rotM_mulVec, hf.axial]
  · rw [R_true, ← Matrix.mulVec_mulVec, revM_mulVec, rotM_mulVec,
      hf.axial, hf.rev, Matrix.mulVec_mulVec]

lemma fixed (hf : SourceV f) : avgV f = f :=
  funext fun x => vecAction.fixes fun b z => equiv hf.toSymV b z x

lemma avg_sub (a : Action E) {u v : V 4 → E}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    a.avg (u - v) = a.avg u - a.avg v := by
  ext x
  rw [Pi.sub_apply]
  unfold Action.avg
  rw [mean_sub (a.continuous_sample hu x) (a.continuous_sample hv x)]
  congr 1
  ext
  simp [Action.sample]

lemma avg_linear [CompleteSpace E] (a : Action E) {u v : V 4 → E}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (c : ℝ) :
    a.avg (c • u + v) = c • a.avg u + a.avg v := by
  ext x
  rw [Pi.add_apply, Pi.smul_apply]
  unfold Action.avg
  let m := c • ContinuousLinearMap.id ℝ E
  change _ = m (mean (a.sample u x)) + _
  rw [mean_map (a.continuous_sample hu x) m, mean_add (u := fun b z => m (a.sample u x b z))
    (fun b => m.continuous.comp (a.continuous_sample hu x b)) (a.continuous_sample hv x)]
  congr 1
  ext
  simp [Action.sample, m]

namespace SetUp
variable (s : l.SetUp)
include s

lemma cloth_linear {g : FieldV} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (c : ℝ) :
    l.cloth (c • f + g) = c • l.cloth f + l.cloth g := by
  rw [cloth, s.warp.linear _ hf hg]
  exact avg_linear _ (s.warp.cd _ hf) (s.warp.cd _ hg) _

lemma error_linear {g : FieldV} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (c : ℝ) :
    l.error (c • f + g) = c • l.error f + l.error g := by
  rw [error, s.hem.linear _ hf hg]
  exact avg_linear _ (s.hem.cd _ hf) (s.hem.cd _ hg) _

lemma div_cloth [EE.Theory] (hf : SourceV f) (hw : Function.support f ⊆ l.W) :
    divDen l.g (l.cloth f) = f - l.error f := by
  funext x
  by_cases hx : x ∈ sourceAnn
  · rw [cloth, s.body.div_avg (s.warp.cd _ hf.cd) hx, s.balance hf hw,
      show avgV (_ - _) = _ from avg_sub vecAction hf.cd (s.hem.cd true hf.cd)]
    rw [show vecAction.avg f = f from fixed hf]
    rfl
  · rw [(off_ann (s.cloth_good hf hw).1.support l.g hx).self_of_nhds,
      Pi.sub_apply, show f x = 0 from by_contra fun h => hx (hf.support h),
      show l.error f x = 0 from by_contra fun h => hx ((s.error_good hf hw).1.support h), sub_zero]

end SetUp
end Loom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport
