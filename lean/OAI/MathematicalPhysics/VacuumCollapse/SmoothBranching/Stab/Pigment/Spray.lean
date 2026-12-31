module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky.Flight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Function.Jacobian
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment

open Stabilization

/-!
# Smooth sky push and compact support

The solid plume controls support at all durations. Smoothness at points
in the plume comes from local reversibility of sky flow; away from it,
the push is locally zero by tube lemma.

The final part proves the pairing formulas against continuous tests.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Stab
open _root_.Set _root_.Filter MeasureTheory
open Ultra SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control Bichar SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-!
## Local conditions for smooth sky-push

We use `n : ℕ∞` for the desired differentiability of the spray. Path
conditions ask for two more derivatives because we will need the
Jacobian determinant of the flow.
-/

section
variable {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- `ContDiffAt.comp` inferring the inner function only from the second proof. -/
lemma cda {r : WithTop ℕ∞} {f : A → B} {g : B → C} {y}
    (h : ContDiffAt ℝ r g y) (x) (hf : ContDiffAt ℝ r f x) (he : f x = y := by rfl) :
    ContDiffAt ℝ r (g ∘ f) x :=
  ContDiffAt.comp x (he.symm ▸ h) hf
end

local notation "G" => Ten ℝ

section

variable {n : ℕ∞} {g : Met} {q : V 4 → G} {z : Sky} {d e : ℝ}

lemma runs.sky (h : runs g d z) : z.LivesFor g d := h

lemma runs.rev (h : runs g d z) : runs g (-d) (move g d z) := h.sky.rev

lemma runs.back (h : runs g d z) : move g (-d) (move g d z) = z := h.sky.back

lemma runs.back_neg (h : runs g (-d) z) : move g d (move g (-d) z) = z := by
  simpa only [neg_neg] using h.back

lemma runs.on (h : runs g e z) (hd : d ∈ Icc 0 e) : runs g d z :=
  h.sky.sub (Icc_subset_uIcc hd)

lemma runs.eventually (h : runs g d z) : ∀ᶠ y in 𝓝 (d, z), runs g y.1 y.2 :=
  (continuous_swap.continuousAt (x := (d, z))).eventually h.sky.eventually

lemma runs.cont (h : runs g d z) :
    ContinuousAt (Function.uncurry (move g)) (d, z) :=
  h.sky.cd1.continuousAt.comp (f := Prod.swap) (x := (d, z)) continuous_swap.continuousAt

lemma runs.det_ne (h : runs g d z) : (fderiv ℝ (move g d) z).det ≠ 0 := by
  apply IsUnit.ne_zero
  refine LinearMap.isUnit_det (fderiv ℝ (move g d) z).toLinearMap ?_
  exact LinearMap.isUnit_iff_range_eq_top _ |>.mpr (LinearMap.range_eq_top.mpr h.sky.surjective)

lemma compact_track (h : runs g d z) : IsCompact (track g z d) :=
  isCompact_Icc.image_of_continuousOn fun _ he =>
    ((h.on he).cont.fst.comp (f := fun e => (e, z))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt

structure Damp (n : ℕ∞) (g : Met) (q : V 4 → G) (x : V 4) : Prop where
  small : rad (sp x) < 0.12
  good : Reduced.Good (q x)
  decode : g x = Reduced.decode (q x)
  cd : ContDiffAt ℝ (n + 1 + 1 : WithTop ℕ∞) q x

def region (n : ℕ∞) (g : Met) (q : V 4 → G) := interior {x | Damp n g q x}

def Wet (n : ℕ∞) (g : Met) (q : V 4 → G) (d : ℝ) (z : Sky) :=
  z.ThroughTo g (region n g q) (z.t + d)

lemma region_iff {x} : x ∈ region n g q ↔ ∀ᶠ y in 𝓝 x, Damp n g q y :=
  mem_interior_iff_mem_nhds

lemma cd_region {x} (h : x ∈ region n g q) :
    ContDiffAt ℝ (n + 1 + 1 : WithTop ℕ∞) g x :=
  (Reduced.decode_cd (region_iff.mp h).self_of_nhds.cd).congr_of_eventuallyEq
    ((region_iff.mp h).mono fun _ H => H.decode)

lemma wet_iff : Wet n g q d z ↔ runs g d z ∧
    ∀ e ∈ uIcc 0 d, (move g e z).1 ∈ region n g q := by
  rw [Wet, Sky.throughTo_iff]
  refine and_congr Iff.rfl ⟨fun h _ he => h _ (Sky.LivesFor.elapsed_mem.mpr he), ?_⟩
  intro h u hu
  obtain ⟨t, rfl⟩ : ∃ t, z.t + t = u := ⟨u - z.t, by ring⟩
  exact h t (Sky.LivesFor.elapsed_mem.mp hu)

lemma Stroke.wet (h : Stroke g q z d) : Wet ⊤ g q d z := by
  rw [wet_iff, uIcc_of_le h.pos.le]
  refine ⟨h.lives, fun e he => region_iff.mpr ?_⟩
  exact (h.path ⟨e, he, rfl⟩).mono fun _ hx =>
    ⟨hx.1, hx.2.1, hx.2.2.1, by simpa using hx.2.2.2⟩

private lemma pack {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (fun p : ℝ × Sky => (p.2, p.2.t + p.1)) (d, z) := by fun_prop

namespace Wet

variable (h : Wet n g q d z)
include h

lemma sky : z.ThroughTo g (region n g q) (z.t + d) := h

lemma runs : runs g d z := h.sky.livesTo

lemma rev : Wet n g q (-d) (move g d z) := by
  simpa only [Wet, move, Sky.t_atTime, add_neg_cancel_right] using h.sky.rev

lemma on (he : e ∈ Icc 0 d) : Wet n g q e z :=
  h.sky.sub (Sky.LivesFor.elapsed_mem.mpr (Icc_subset_uIcc he))

lemma eventually : ∀ᶠ y in 𝓝 (d, z), Wet n g q y.1 y.2 :=
  (pack (d := d) (z := z) (k := 1)).continuousAt.eventually
    (h.sky.eventually isOpen_interior)

lemma start : Damp n g q z.1 :=
  (region_iff.mp h.sky.start).self_of_nhds

lemma finish : Damp n g q (move g d z).1 := h.rev.start

lemma ne : z.2 ≠ 0 := h.sky.livesTo.start.2

lemma cd : ContDiffAt ℝ (n + 1 : WithTop ℕ∞)
    (Function.uncurry (move g)) (d, z) :=
  cda (h.sky.livesTo.cd (by simp) (by simp) (fun _ hu => cd_region (h.sky.sub hu).finish)) _ pack

end Wet

lemma Stroke.of_wet (hd : 0 < d) (h : Wet ⊤ g q d z) : Stroke g q z d :=
  ⟨hd, h.runs, by
    rintro _ ⟨e, he, rfl⟩
    exact (region_iff.mp (h.on he).sky.finish).mono fun _ hx =>
      ⟨hx.small, hx.good, hx.decode, by simpa using hx.cd⟩⟩

lemma Stroke.eventually (h : Stroke g q z d) :
    ∀ᶠ w in 𝓝 z, Stroke g q w d :=
  (continuousAt_const.prodMk continuousAt_id).eventually h.wet.eventually |>.mono
    fun _ H => Stroke.of_wet h.pos H

/-! ### Joint smoothness of stress -/

def stressModel (p : ℝ × G × V 3) : G :=
  stress (fun _ => Reduced.decode p.2.1) (fun _ => p.2.1) p.1 (0, p.2.2)

lemma stress_eq (he : g z.1 = Reduced.decode (q z.1)) :
    stress g q d z = stressModel (d, q z.1, z.2) := by
  unfold stressModel stress Sky.src Sky.nullVec Sky.cov
  rw [he]

-- as in the beat gate

private lemma src_joint {m : Mat 4 4} (hg : Sliced m) {x : V 3} (hn : x ≠ 0) :
    ContDiffAt ℝ ω (fun p => Sky.src (fun _ => p.1) (0, p.2)) (m, x) := by
  have hp := Sky.nullVec_pos (g := fun _ => m) (z := (0, x)) hg hn
  have v := contDiffAt_pi.mp
    (((contDiffAt_fst.matrix_inv hg.det_ne).matrix_mulVec
      (cd_wav (n := ⊤) hg hn)).neg)
  exact ((contDiffAt_const.mul (v 0)).inv
    (mul_ne_zero two_ne_zero hp.ne')).smul
      (dualTen.contDiff.comp_contDiffAt _
        (contDiffAt_matrix.mpr fun i j => (v i).mul (v j)))

lemma cd_model {a} (h : Reduced.Good a) {x : V 3} (hn : x ≠ 0) :
    ContDiffAt ℝ ω stressModel (d, a, x) := by
  let p := (d, a, x)
  have hx : ContDiffAt ℝ ω (fun p : ℝ × G × V 3 => p.2.1) p := contDiffAt_snd.fst
  have he : ContDiffAt ℝ ω (fun p : ℝ × G × V 3 => 2 * Real.exp (2 * p.1)) p :=
    contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_fst).exp
  have hs := cda (src_joint ((Reduced.sliced_decode a).mpr h) hn) p
    ((Reduced.decode_cd hx).prodMk contDiffAt_snd.snd)
  exact he.smul (((Reduced.normE_cd hx h).matrix_inv h.normE_det).matrix_mulVec hs)

lemma Wet.cd_stress (h : Wet n g q e z) (d : ℝ) :
    ContDiffAt ℝ n (Function.uncurry (stress g q)) (d, z) := by
  have hm : ContDiffAt ℝ n (fun p : ℝ × Sky => (p.1, q p.2.1, p.2.2)) (d, z) :=
    contDiffAt_fst.prodMk ((cda (h.start.cd.of_le (by simp [add_assoc])) _
      contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
  refine (cda ((cd_model (d := d) h.start.good h.ne).of_le le_top) _ hm).congr_of_eventuallyEq ?_
  have : Tendsto (fun p : ℝ × Sky => p.2.1) (𝓝 (d, z)) (𝓝 z.1) := continuousAt_snd.fst
  exact (this.eventually (region_iff.mp h.sky.start)).mono fun _ hx => stress_eq hx.decode

lemma sky_haar : Measure.IsAddHaarMeasure (volume : Measure Sky) :=
  Measure.prod.instIsAddHaarMeasure (volume (α := V 4)) (volume (α := V 3))

end

/-! ## Smooth push -/

section

/-- Conditions for a smooth push. -/
structure Spray (n : ℕ∞) (g : Met) (q : V 4 → G) (T : ℝ) (ρ : Sky → ℝ) : Prop where
  pos : 0 < T
  cd : ContDiff ℝ n ρ
  compact : HasCompactSupport ρ
  wet {z} : z ∈ tsupport ρ → Wet n g q T z

/-- Cross-section at a duration. -/
def belt (g : Met) (ρ : Sky → ℝ) (d : ℝ) := move g d '' tsupport ρ

def plume (g : Met) (T : ℝ) (ρ : Sky → ℝ) :=
  Function.uncurry (move g) '' (Icc 0 T ×ˢ tsupport ρ)

def drop (g : Met) (q : V 4 → G) (ρ : Sky → ℝ) (u : ℝ × Sky) : G :=
  slide g ρ u.1 u.2 • stress g q u.1 u.2

variable {n : ℕ∞} {g : Met} {q : V 4 → G} {T : ℝ} {ρ : Sky → ℝ}
  {d : ℝ} {z : Sky}

lemma belt_sub (hd : d ∈ Icc 0 T) : belt g ρ d ⊆ plume g T ρ := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨(d, w), ⟨hd, hw⟩, rfl⟩

lemma slide_zero (hz : z ∉ belt g ρ d) : slide g ρ d z = 0 := by
  unfold slide
  split
  · rename_i hr
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
      (fun hm => hz ⟨_, hm, hr.back_neg⟩))
  · rfl

lemma drop_zero (q : V 4 → G) (hz : z ∉ belt g ρ d) : drop g q ρ (d, z) = 0 := by
  simp [drop, slide_zero hz]

-- as for fixed dimension

lemma cd_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun L : E →L[ℝ] E => L.det) := by
  let b := Module.finBasis ℝ E
  let m := (LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
  rw [show _ = Matrix.det ∘ m.toContinuousLinearMap from
    funext fun L => (LinearMap.det_toMatrix b L.toLinearMap).symm]
  exact contDiff_det.comp m.toContinuousLinearMap.contDiff

namespace Spray

variable (h : Spray n g q T ρ)
include h

lemma plume_compact : IsCompact (plume g T ρ) :=
  (isCompact_Icc.prod h.compact).image_of_continuousOn fun _ hm =>
    (((h.wet hm.2).on hm.1).runs.cont).continuousWithinAt

lemma rev (hd : d ∈ Icc 0 T) (hz : z ∈ belt g ρ d) :
    Wet n g q (-d) z := by
  obtain ⟨w, hw, rfl⟩ := hz
  exact ((h.wet hw).on hd).rev

lemma outside (hd : d ∈ Icc 0 T) (hz : z ∉ belt g ρ d) :
    drop g q ρ =ᶠ[𝓝 (d, z)] 0 := by
  have : ∀ᶠ y in 𝓝 (d, z), ∀ w ∈ tsupport ρ, move g y.1 w ≠ y.2 := by
    refine IsCompact.eventually_forall_of_forall_eventually h.compact fun w hw => ?_
    let p (y : (ℝ × Sky) × Sky) := (y.1.1, y.2)
    have hp : ContinuousAt p ((d, z), w) := continuousAt_fst.fst.prodMk continuousAt_snd
    have hm := ((h.wet hw).on hd).runs.cont.comp (x := ((d, z), w)) (f := p) hp
    exact (hm.ne_iff_eventually_ne continuousAt_fst.snd).mp (fun he => hz ⟨w, hw, he⟩)
  exact this.mono fun y hy => drop_zero q (by rintro ⟨w, hw, he⟩; exact hy w hw he)

private lemma cd_slide (hw : Wet n g q (-d) z) :
    ContDiffAt ℝ n (fun y : ℝ × Sky => slide g ρ y.1 y.2) (d, z) := by
  have hj : ContDiffAt ℝ n (fun y : ℝ × Sky => fderiv ℝ (move g (-y.1)) y.2) (d, z) :=
    ContDiffAt.fderiv (f := fun y => move g (-y.1))
      (cda hw.cd _ (contDiffAt_fst.fst.neg.prodMk contDiffAt_snd)) contDiffAt_snd le_rfl
  have hm := cda (hw.cd.of_le (show (n : WithTop ℕ∞) ≤ n + 1 by simp)) (d, z)
    (contDiffAt_fst.neg.prodMk contDiffAt_snd)
  have he : Tendsto (fun y : ℝ × Sky => (-y.1, y.2)) (𝓝 (d, z)) (𝓝 (-d, z)) :=
    continuousAt_fst.neg.prodMk continuousAt_snd
  refine (((cd_det.comp_contDiffAt _ hj).abs hw.runs.det_ne).mul
    (h.cd.comp_contDiffAt _ hm)).congr_of_eventuallyEq ?_
  filter_upwards [he.eventually hw.runs.eventually] with y hy
  rw [slide, ite_eq_left hy]
  rfl

lemma cd_drop (hd : d ∈ Icc 0 T) (z : Sky) :
    ContDiffAt ℝ n (drop g q ρ) (d, z) := by
  by_cases hz : z ∈ belt g ρ d
  · have hw := h.rev hd hz
    exact (h.cd_slide hw).smul (hw.cd_stress d)
  · exact contDiffAt_const.congr_of_eventuallyEq (h.outside hd hz)

end Spray

lemma drop_compact (hd : d ∈ Icc 0 T) {S : Set (V 3)}
    (hS : Prod.snd '' plume g T ρ ⊆ S) (x : V 4) {p : V 3} (hp : p ∉ S) :
    drop g q ρ (d, x, p) = 0 :=
  drop_zero _ (fun hz => hp (hS ⟨_, belt_sub hd hz, rfl⟩))

lemma smear_eq {S : Set (V 3)} (hS : Prod.snd '' plume g T ρ ⊆ S) :
    smear g q T ρ = fun x => ∫ d in Icc 0 T, ∫ p in S, drop g q ρ (d, x, p) := by
  funext x
  exact setIntegral_congr_fun measurableSet_Icc fun _ hd =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => drop_compact hd hS x)).symm

lemma Spray.cd_smear (h : Spray n g q T ρ) :
    ContDiff ℝ n (smear g q T ρ) := by
  rw [smear_eq (Subset.refl _), contDiff_iff_contDiffAt]
  intro x
  refine contDiffAt_setIntegral_compact isCompact_Icc (fun d hd => ?_) (by simp)
  refine contDiffAt_setIntegral_compact (h.plume_compact.image continuous_snd)
    (fun p _ => ?_) (by simp)
  exact cda (h.cd_drop hd (x, p)) _
    (contDiffAt_fst.snd.prodMk (contDiffAt_fst.fst.prodMk contDiffAt_snd))

lemma Spray.support (h : Spray n g q T ρ) :
    tsupport (smear g q T ρ) ⊆ Prod.fst '' plume g T ρ := by
  refine closure_minimal ?_ (h.plume_compact.image continuous_fst).isClosed
  intro x hx
  by_contra hno
  have hd (d) (hd : d ∈ Icc 0 T) (p : V 3) : drop g q ρ (d, x, p) = 0 :=
    drop_zero _ (fun hz => hno ⟨_, belt_sub hd hz, rfl⟩)
  apply hx
  change ∫ d in Icc 0 T, ∫ p, drop g q ρ (d, x, p) = 0
  calc
    _ = ∫ _d in Icc 0 T, (0 : G) := setIntegral_congr_fun measurableSet_Icc fun d he => by
      simp [hd d he]
    _ = 0 := by simp

lemma send_eq :
    (send g q T ρ).uncurry = PDE.periodize4 (smear g q T ρ) := by
  ext x : 1
  simp [Ground.uncurry, send]

lemma send_add (x : V 4) (k : PDE.Freq) :
    (send g q T ρ).uncurry (x + PDE.latt4 k) = (send g q T ρ).uncurry x := by
  simp [send_eq, PDE.periodize4]

namespace Spray

variable (h : Spray n g q T ρ) {x : V 4}
include h

lemma compact_smear : HasCompactSupport (smear g q T ρ) :=
  (h.plume_compact.image continuous_fst).of_isClosed_subset (isClosed_tsupport _) h.support

lemma small (hx : x ∈ Prod.fst '' plume g T ρ) : rad (sp x) < 0.12 := by
  rcases hx with ⟨_, ⟨⟨d, z⟩, hm, rfl⟩, rfl⟩
  exact ((h.wet hm.2).on hm.1).finish.small

lemma zero (hx : 0.12 ≤ ‖sp x‖) : smear g q T ρ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm =>
    (h.small (h.support hm)).not_ge (hx.trans (norm_le_rad _))

lemma profile : Ha.Profile n (send g q T ρ) where
  cd := by
    rw [send_eq]
    exact PDE.contDiff_periodize4 h.cd_smear (r := 0.12) (by norm_num)
      fun _ hx => h.zero hx.le
  per := by
    intro t x k
    have e := send_add (g := g) (q := q) (T := T) (ρ := ρ) (tx t x) k
    simpa [Ground.uncurry, sp_add] using! e

lemma central (hx : ‖sp x‖ < 0.6) :
    (send g q T ρ).uncurry x = smear g q T ρ x := by
  rw [send_eq]
  by_cases hp : ‖sp x‖ < 1 / 2
  · exact PDE.periodize4_eq _ hp
  obtain ⟨k, he⟩ := PDE.exists_reduce4 x
  rw [PDE.periodize4, he]
  by_cases hb : ‖sp (x + PDE.latt4 k)‖ < 0.12
  · have hn := norm_sub_le (sp (x + PDE.latt4 k)) (sp x)
    rw [← sp_sub, add_sub_cancel_left, PDE.sp_latt4] at hn
    have hl : ‖PDE.latt k‖ < 1 := hn.trans_lt (by linarith)
    have : k = 0 := by
      ext i
      have hi : |(k i : ℝ)| < 1 := (norm_le_pi_norm (PDE.latt k) i).trans_lt hl
      have : |k i| < 1 := by exact_mod_cast hi
      change k i = 0
      rw [abs_lt] at this
      omega
    rw [this, PDE.latt4_zero, add_zero]
  · rw [h.zero (not_lt.mp hb), h.zero (show 0.12 ≤ ‖sp x‖ by linarith)]

lemma central_ev (hx : sp x ∈ Ha.cube) :
    (send g q T ρ).uncurry =ᶠ[𝓝 x] smear g q T ρ := by
  have hn : ‖sp x‖ ≤ 1 / 2 := by simpa [Ha.cube] using hx
  have : ‖sp x‖ < 0.6 := hn.trans_lt (by norm_num)
  exact (continuous_sp.norm.continuousAt.eventually (gt_mem_nhds this)).mono
    fun _ hy => h.central hy

lemma footprint : Ha.footprint (send g q T ρ) ⊆ Prod.fst '' plume g T ρ := by
  refine subset_trans ?_ h.support
  rintro x ⟨hx, hc⟩
  by_contra hp
  exact notMem_tsupport_iff_eventuallyEq.mpr
    ((h.central_ev hc).trans (notMem_tsupport_iff_eventuallyEq.mp hp)) hx

lemma silent {t : ℝ} (ht : ∀ x ∈ Prod.fst '' plume g T ρ, x 0 ≠ t) : send g q T ρ t = 0 := by
  ext x : 1
  change smear g q T ρ (PDE.reduce4 (tx t x)) = 0
  exact image_eq_zero_of_notMem_tsupport fun hm => ht _ (h.support hm) (by simp)

end Spray

end

/-!
## Testing a sky push

Compact Fubini followed by change of variables along sky flow. Continuity
of the test is only required on the projection of the plume.
-/

/-- Pairing per unit duration. -/
def flashAt (g : Met) (q w : V 4 → G) (d : ℝ) (z : Sky) : ℝ :=
  w (move g d z).1 ⬝ᵥ stress g q d (move g d z)

def flash (g : Met) (q w : V 4 → G) (T : ℝ) (z : Sky) :=
  ∫ d in Icc 0 T, flashAt g q w d z

section
variable {n : ℕ∞} {k : WithTop ℕ∞} {g : Met} {q w : V 4 → G} {z : Sky} {d : ℝ}
  (h : Wet n g q d z)
include h

lemma Wet.cd_flashAt (hk : k ≤ n) (hw : ContDiffAt ℝ k w (move g d z).1) :
    ContDiffAt ℝ k (Function.uncurry (flashAt g q w)) (d, z) := by
  have hm := h.cd.of_le (hk.trans (by simp))
  have left := cda hw (d, z) hm.fst
  have right := cda ((h.rev.cd_stress d).of_le hk) (d, z) (contDiffAt_fst.prodMk hm)
  have both := left.dotProduct right
  exact both

lemma Wet.cd_flash (hk : k ≤ n) (hw : ∀ x ∈ track g z d, ContDiffAt ℝ k w x) :
    ContDiffAt ℝ k (flash g q w d) z := by
  unfold flash
  refine contDiffAt_setIntegral_compact isCompact_Icc (fun e he => ?_)
    (ne_top_of_le_ne_top (by simp) hk)
  have he' := cda ((h.on he).cd_flashAt hk (hw _ ⟨e, he, rfl⟩)) (z, e)
    (contDiffAt_snd.prodMk contDiffAt_fst)
  exact he'
end

attribute [local instance] sky_haar

namespace Spray

variable {n : ℕ∞} {g : Met} {q w : V 4 → G} {T : ℝ} {ρ : Sky → ℝ}
  (h : Spray n g q T ρ) {d : ℝ}

local notation "D" => Icc 0 T
local notation "X" => (Prod.fst '' plume g T ρ)
local notation "P" => (Prod.snd '' plume g T ρ)
local notation "K" => tsupport ρ

private lemma dot_integral {A : Type} [TopologicalSpace A] [MeasureSpace A] [BorelSpace A]
    [T2Space A] [IsFiniteMeasureOnCompacts (volume (α := A))]
    (v : G) {S : Set A} (hS : IsCompact S) {f : A → G} (hf : ∀ x ∈ S, ContinuousAt f x) :
    v ⬝ᵥ (∫ x in S, f x) = ∫ x in S, v ⬝ᵥ f x := by
  let L : G →ₗ[ℝ] ℝ :=
    ⟨⟨fun a => v ⬝ᵥ a, dotProduct_add v⟩, fun c a => dotProduct_smul c v a⟩
  exact (L.toContinuousLinearMap.integral_comp_comm
    (ContinuousOn.integrableOn_compact hS fun x hx => (hf x hx).continuousWithinAt)).symm

include h

private lemma projX : IsCompact X := h.plume_compact.image continuous_fst
private lemma projP : IsCompact P := h.plume_compact.image continuous_snd

private lemma cd_inner (x : V 4) (hd : d ∈ D) :
    ContDiffAt ℝ n (fun y => ∫ p in P, drop g q ρ (y.2, y.1, p)) (x, d) :=
  contDiffAt_setIntegral_compact h.projP (fun p _ => cda (h.cd_drop hd (x, p)) _
    (contDiffAt_fst.snd.prodMk (contDiffAt_fst.fst.prodMk contDiffAt_snd))) (by simp)

variable (hw : ∀ x ∈ Prod.fst '' plume g T ρ, ContinuousAt w x)

include hw in
private lemma first :
    (∫ x, w x ⬝ᵥ smear g q T ρ x) =
      ∫ d in D, ∫ x in X, w x ⬝ᵥ (∫ p in P, drop g q ρ (d, x, p)) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := X)]
  swap
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (mt (fun hm => h.support hm) hx), dotProduct_zero]
  refine Eq.trans ?_ (integral_integral_swap ?_)
  · rw [smear_eq (Subset.refl _)]
    exact setIntegral_congr_fun h.projX.measurableSet fun x _ =>
      dot_integral _ isCompact_Icc fun _ hd =>
        (cda (h.cd_inner x hd) _ (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
  · rw [Measure.prod_restrict]
    exact ContinuousOn.integrableOn_compact (h.projX.prod isCompact_Icc) fun y hy =>
      (((hw y.1 hy.1).comp continuousAt_fst).dotProduct
        (h.cd_inner y.1 hy.2).continuousAt).continuousWithinAt

lemma belt_compact (hd : d ∈ D) : IsCompact (belt g ρ d) :=
  IsCompact.image_of_continuousOn h.compact fun _ hz =>
    (((h.wet hz).on hd).runs.sky.diff.continuousAt).continuousWithinAt

include hw in
private lemma second (hd : d ∈ D) :
    (∫ x in X, w x ⬝ᵥ (∫ p in P, drop g q ρ (d, x, p))) =
      ∫ z in belt g ρ d, w z.1 ⬝ᵥ drop g q ρ (d, z) := by
  have cm (z : Sky) : ContinuousAt (fun z => drop g q ρ (d, z)) z :=
    (cda (h.cd_drop hd z) _ (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
  calc
    _ = ∫ x in X, ∫ p in P, w x ⬝ᵥ drop g q ρ (d, x, p) :=
      setIntegral_congr_fun h.projX.measurableSet fun x _ =>
        dot_integral _ h.projP fun p _ => (cm (x, p)).comp
          (f := Prod.mk x) (continuousAt_const.prodMk continuousAt_id)
    _ = ∫ z in X ×ˢ P, w z.1 ⬝ᵥ drop g q ρ (d, z) :=
      (setIntegral_prod _ (ContinuousOn.integrableOn_compact
        (h.projX.prod h.projP) fun z hz =>
          (((hw z.1 hz.1).comp continuousAt_fst).dotProduct (cm z)).continuousWithinAt)).symm
    _ = _ := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (h.projX.prod h.projP).measurableSet ?_ ?_
      · exact fun z hz => ⟨⟨z, belt_sub hd hz, rfl⟩, ⟨z, belt_sub hd hz, rfl⟩⟩
      · intro z hz
        rw [drop_zero q hz.2, dotProduct_zero]

private lemma third (hd : d ∈ D) :
    (∫ z in belt g ρ d, w z.1 ⬝ᵥ drop g q ρ (d, z)) =
      ∫ z in K, ρ z * flashAt g q w d z := by
  have im : move g (-d) '' belt g ρ d = K := by
    unfold belt
    rw [image_image]
    exact (image_congr (g := id) (fun z hz => ((h.wet hz).on hd).runs.back)).trans (image_id _)
  have lin : LeftInvOn (move g d) (move g (-d)) (belt g ρ d) :=
    fun _ hz => (h.rev hd hz).runs.back_neg
  have hm := (h.belt_compact hd).measurableSet
  have hf (z) (hz : z ∈ belt g ρ d) :
      HasFDerivWithinAt (move g (-d)) (fderiv ℝ (move g (-d)) z) (belt g ρ d) z :=
    (h.rev hd hz).runs.sky.diff.hasFDerivAt.hasFDerivWithinAt
  rw [← im, integral_image_eq_integral_abs_det_fderiv_smul _ hm hf lin.injOn]
  refine setIntegral_congr_fun hm fun z hz => ?_
  simp only [drop, slide, ite_eq_left (h.rev hd hz).runs, dotProduct_smul,
    smul_eq_mul, flashAt, lin hz, mul_assoc]

include hw

lemma pair :
    (∫ x, w x ⬝ᵥ smear g q T ρ x) = ∫ z, ρ z * flash g q w T z := by
  have hc : IsCompact K := h.compact
  rw [h.first hw]
  refine (setIntegral_congr_fun measurableSet_Icc (fun _ hd =>
    (h.second hw hd).trans (h.third hd))).trans ?_
  rw [integral_integral_swap]
  · refine (setIntegral_congr_fun hc.measurableSet (fun _ _ => integral_const_mul _ _)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero ?_)
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  · rw [Measure.prod_restrict]
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod hc) ?_
    rintro ⟨d, z⟩ ⟨hd, hz⟩
    have hm := (h.wet hz).on hd
    have hc₁ : ContinuousAt (fun y => w (move g y.1 y.2).1) (d, z) :=
      ContinuousAt.comp (x := (d, z)) (f := fun y : ℝ × Sky => (move g y.1 y.2).1)
        (hw _ ⟨_, ⟨(d, z), ⟨hd, hz⟩, rfl⟩, rfl⟩) hm.runs.cont.fst
    have hc₂ := cda (hm.rev.cd_stress d) (d, z)
      (contDiffAt_fst.prodMk (hm.cd.of_le (by simp)))
    exact ((h.cd.continuous.continuousAt.comp continuousAt_snd).mul
      (hc₁.dotProduct hc₂.continuousAt)).continuousWithinAt

lemma pair_send :
    (∫ x in sp ⁻¹' Ha.cube, w x ⬝ᵥ (send g q T ρ).uncurry x) =
      ∫ z, ρ z * flash g q w T z := by
  rw [← h.pair hw]
  have hs : IsClosed (sp ⁻¹' Ha.cube) := Metric.isClosed_closedBall.preimage continuous_sp
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := sp ⁻¹' Ha.cube) ?_)
  · exact setIntegral_congr_fun hs.measurableSet fun _ hx =>
      congrArg _ (h.central_ev hx).self_of_nhds
  · intro x hx
    have : ¬ ‖sp x‖ ≤ 1 / 2 := by simpa [Ha.cube] using hx
    rw [h.zero (show 0.12 ≤ ‖sp x‖ by linarith), dotProduct_zero]

end Spray

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment
