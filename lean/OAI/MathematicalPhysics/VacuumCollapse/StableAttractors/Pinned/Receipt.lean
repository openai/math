module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Gear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Score
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Notes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

-- internal

/-!
# Delivery of WKB coefficients ([V] M3)

This is the bridge from physical-space input (`Score`) to the data
for the two-phase tests (`Gear`): lifted forward/transpose
operators, propagation ingredients and all their estimates.
Final theorem `Ride.Scored.receipt`.

`Notes` sets up raw coefficients and estimates. In particular it
accounts for regular coefficients and a singular rank-one potential
vector β (covector factor).

Here:

* Work first on a single stage (`Stage`: regularity on open core, etc.).
  Differentiate with circle-profile operators D, and commute ∂θ through D.
  Thus for `hum` (k times ∂θ of background metric) we get the translation
  mode identity (`spinTotal`): applying the direct linearized operator
  (using D) gives k times ∂θ of background residual. This includes the
  singular potential
  `(k ∂θ hum) ⊗ β` from varying the principal coefficients against
  the twice-fast Hessian (see `Spike`).
* Relate to physical residual and computational defect from Score,
  using dark regions to kill any phase ambiguity (`defect_eq`).
  Get smallness of the output on the translation mode (`voice_edge`).
* Now `read` all this into the algebra of germs (e.g.,
  `read_voice` for this output), giving `gear` and its `stock` estimates
  as bills.
* On fast evaluation we also have exact coefficient identities
  (`eval_full`); thus also the `floor` requirements.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false

open Set Filter
open scoped Topology

open ER Pinned.Germ Filter.Germ

-- begin internal

open scoped Accelerate FastAdditive

namespace Score
open Ink Wave
open ER.Spike

lemma deriv_local {j δ : Inp ℝ} (t : Temporal (unpack j.g)) (hd : δ.data = 0) (n : IdS) :
    fderiv ℝ Inp.localF j δ n =
      (∑ i, ∑ k, sympat j.g i k * δ.q i k n) +
        (∑ i, ∑ m, -(j.eCoeff.low (some i) n m) * δ.p i m) +
        ∑ m, -(j.eCoeff.low none n m) * δ.g m := by
  rw [Inp.fderiv_localF (Inp.good_of_temporal t), Spike.linF_eq t δ hd]
  simp only [Pi.sub_apply, Coeff.lower, Fintype.sum_option, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul,
    neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg, neg_add]
  rw [add_assoc, add_comm (-(∑ _, _))]
  rfl

section
variable (B : Score) [Cur]

/-- Differential operator on circle profiles. -/
def D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Fin 4) (f : Point → E)
    (y : Point) := xp i f y + (B.K.val * B.φ y i) • spin f y

def fullJet (y : Point) : Inp ℝ :=
  Inp.mk (B.g y) (fun i => B.p i y)
    (fun i j => B.D i (B.p j) y) (B.ice.data (pos y))

/-- Including the rank-one term. -/
def mass (n m : IdS) (y : Point) :=
  B.reg none n m y + B.K.val * spin B.hum y n * B.β m y

def voice (n : IdS) (y : Point) :=
  (∑ i, ∑ j, B.A y i j * B.D i (B.D j B.hum) y n) +
    (∑ i, ∑ m, B.reg (some i) n m y * B.D i B.hum y m) +
    ∑ m, B.mass n m y * B.hum y m

def scan (s δ : ℝ) (x : X 4) : Point :=
  ((s, x), B.K.val * B.Φ x + δ)

structure Stage : Prop where
  core : IsOpen B.core
  dark : ∀ y ∈ B.core, y ∈ B.still → y.2 ∈ B.f.dark
  bright : ∀ y ∈ B.core, y ∉ B.still → B.Φ y.2 = B.f.Φ y.2
  Φ : ∀ y ∈ B.core, DifferentiableAt ℝ B.Φ y.2
  temp : ∀ y ∈ B.page.area, Temporal (unpack (B.g y))
  φ (i : Fin 4) : COn 2 (fun y => B.φ y i) B.page.area
  slow : COn 2 (B.f.slow ∘ pos) B.page.area
  V : COn 2 B.V B.page.area
  g : COn 2 B.g B.page.area
  p (i : Fin 4) : COn 2 (B.p i) B.page.area
  ice : COn 2 (B.ice.data ∘ pos) B.page.area
  hum : COn 2 B.hum B.page.area
end

section Stage
variable {B : Score} [Cur] (h : B.Stage) {y : Point}

namespace Stage

include h

lemma area_open : IsOpen B.page.area := h.core.preimage continuous_fst

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point → E}

lemma D_diff (hy : y ∈ B.page.area) (hf : CAt 2 f y) (i : Fin 4) :
    DifferentiableAt ℝ (B.D i f) y :=
  ((hf.pd _ (l := 1) le_rfl).diff le_rfl).add
    ((((h.φ i y hy).diff (by decide)).const_mul _).smul
      ((hf.pd _ (l := 1) le_rfl).diff le_rfl))

lemma spin_D (hy : y ∈ B.page.area) (hf : CAt 2 f y) (i : Fin 4) :
    spin (B.D i f) y = B.D i (spin f) y := by
  have d (j : Ix) := (hf.pd j (l := 1) le_rfl).diff le_rfl
  have a := ((h.φ i y hy).diff (by decide)).const_mul B.K.val
  have s : Stone (fun y => B.K.val * B.φ y i) := fun _ _ _ => rfl
  unfold D xp spin
  have u : DifferentiableAt ℝ (fun y => (B.K.val * B.φ y i) • pd θ f y) y :=
    a.smul (d _)
  rw [pd_add _ (d _) u, pd_smul _ a (d _), pd_comm _ _ hf]
  have z := congrFun s.spin y
  unfold spin at z
  rw [z, Pi.zero_apply, zero_smul, zero_add]

omit h [Cur] in
lemma pd_scaled {g : Point → E} {c : ℝ} (df : DifferentiableAt ℝ f y)
    (e : (fun z => c • f z) =ᶠ[𝓝 y] g) (i : Ix) :
    c • pd i f y = pd i g y := by
  conv_rhs => unfold StableAttractors.pd; rw [← e.fderiv_eq]
  change _ = pd i (fun z => c • f z) y
  rw [pd_smul _ (differentiableAt_const c) df]
  simp [StableAttractors.pd]

lemma spin_D_scaled {g : Point → E} (hy : y ∈ B.page.area) (hf : CAt 2 f y)
    (e : (fun z => B.K.val • spin f z) =ᶠ[𝓝 y] g) (i : Fin 4) :
    B.K.val • spin (B.D i f) y = B.D i g y := by
  rw [h.spin_D hy hf]
  have d : DifferentiableAt ℝ (spin f) y := (hf.pd _ (l := 1) le_rfl).diff le_rfl
  unfold D xp
  rw [smul_add, pd_scaled d e, smul_comm]
  change _ + _ • (B.K.val • pd θ (spin f) y) = _
  rw [pd_scaled d e]

lemma spin_g (hy : y ∈ B.page.area) : B.K.val • spin B.g y = B.hum y := by
  have s : Stone (B.f.slow ∘ pos) := fun _ _ _ => rfl
  have d := (h.V y hy).diff (by decide)
  let c := B.K.val⁻¹
  have u : DifferentiableAt ℝ (fun y => c • B.V y) y := d.const_smul c
  change _ • pd θ (fun y => (B.f.slow ∘ pos) y + c • B.V y) y = pd θ B.V y
  rw [pd_add _ ((h.slow y hy).diff (by decide)) u, show pd θ _ = _ from s.spin,
    Pi.zero_apply, zero_add, ← pd_scaled d (c := c) EventuallyEq.rfl]
  exact smul_inv_smul₀ B.K.pos.ne' _

lemma Dg (hy : y ∈ B.page.area) (i : Fin 4) : B.D i B.g y = B.p i y := by
  rw [D, mul_comm, mul_smul, h.spin_g hy]
  rfl

lemma spin_p (hy : y ∈ B.page.area) (i : Fin 4) :
    B.K.val • spin (B.p i) y = B.D i B.hum y := by
  have e : B.p i =ᶠ[𝓝 y] B.D i B.g :=
    Eventually.mono (h.area_open.mem_nhds hy) fun _ hz => (h.Dg hz i).symm
  have r : spin (B.p i) y = spin (B.D i B.g) y := by simp [spin, StableAttractors.pd, e.fderiv_eq]
  rw [r]
  exact h.spin_D_scaled hy (h.g y hy)
    (Eventually.mono (h.area_open.mem_nhds hy) fun _ hz => h.spin_g hz) _

lemma spin_Dp (hy : y ∈ B.page.area) (i j : Fin 4) :
    B.K.val • spin (B.D i (B.p j)) y = B.D i (B.D j B.hum) y :=
  h.spin_D_scaled hy (h.p j y hy)
    (Eventually.mono (h.area_open.mem_nhds hy) fun _ hz => h.spin_p hz j) i

lemma Dp (hy : y ∈ B.page.area) (i j : Fin 4) :
    B.D i (B.p j) y = B.q i j y + spike (B.φ y) (B.K.val • spin B.hum y) i j := by
  rw [D, mul_comm, mul_smul, h.spin_p hy, D, smul_add, q, spike]
  rw [← add_assoc, mul_comm B.K.val, mul_smul, mul_smul]

lemma asKick (hy : y ∈ B.page.area) :
    B.fullJet y = kick (B.jet y) (B.φ y) (B.K.val • spin B.hum y) := by
  funext k
  cases k with
  | q i j a => exact congrFun (h.Dp hy i j) a
  | _ => exact (add_zero _).symm

lemma asMass (hy : y ∈ B.page.area) (n m : IdS) :
    -((B.fullJet y).eCoeff.low none n m) = B.mass n m y := by
  rw [h.asKick hy, kick_mass (j := B.jet y) (t := h.temp y hy), mass,
    Pi.smul_apply, smul_eq_mul, mul_comm _ (B.K.val * _)]
  rfl

lemma asDrift (hy : y ∈ B.page.area) (i : Fin 4) (n m : IdS) :
    -((B.fullJet y).eCoeff.low (some i) n m) = B.reg (some i) n m y := by
  rw [h.asKick hy, kick, add_drift]
  rfl

lemma full_diff (hy : y ∈ B.page.area) : DifferentiableAt ℝ B.fullJet y := by
  rw [differentiableAt_pi]
  rintro (n|⟨i, n⟩|⟨i, j, n⟩|n)
  · exact differentiableAt_pi.mp ((h.g y hy).diff (by decide)) n
  · exact differentiableAt_pi.mp ((h.p i y hy).diff (by decide)) n
  · exact differentiableAt_pi.mp (h.D_diff hy (h.p j y hy) i) n
  · exact differentiableAt_pi.mp ((h.ice y hy).diff (by decide)) n

lemma spinFull (hy : y ∈ B.page.area) :
    B.K.val • spin B.fullJet y = Inp.mk (B.hum y) (fun i => B.D i B.hum y)
      (fun i j => B.D i (B.D j B.hum) y) 0 := by
  funext k
  rw [Pi.smul_apply, spin, ← pd_apply _ (h.full_diff hy)]
  have aux (f : Point → Ten ℝ) (df : DifferentiableAt ℝ f y) (v : Ten ℝ)
      (e : B.K.val • spin f y = v) (n) : B.K.val • pd θ (fun z => f z n) y = v n :=
    (congrArg _ (pd_apply _ df n)).trans (congrFun e n)
  cases k with
  | g n => exact aux _ ((h.g y hy).diff (by decide)) _ (h.spin_g hy) n
  | p i n => exact aux _ ((h.p i y hy).diff (by decide)) _ (h.spin_p hy i) n
  | q i j n => exact aux _ (h.D_diff hy (h.p j y hy) i) _ (h.spin_Dp hy i j) n
  | data n =>
    have s : Stone (fun z => B.fullJet z (.data n)) := fun _ _ _ => rfl
    rw [show pd θ _ = _ from s.spin, Pi.zero_apply, smul_zero]
    rfl

lemma local_diff (hy : y ∈ B.page.area) : DifferentiableAt ℝ Inp.localF (B.fullJet y) :=
  (Inp.localF_cAt (Inp.good_of_temporal (j := B.fullJet y) (h.temp y hy))).diff le_top

lemma total_diff (hy : y ∈ B.page.area) :
    DifferentiableAt ℝ (Inp.localF ∘ B.fullJet) y :=
  (h.local_diff hy).comp _ (h.full_diff hy)

lemma spinTotal (hy : y ∈ B.page.area) (n : IdS) :
    (B.K.val • spin (Inp.localF ∘ B.fullJet) y) n = B.voice n y := by
  rw [spin, StableAttractors.pd, fderiv_comp _ (h.local_diff hy) (h.full_diff hy),
    ContinuousLinearMap.comp_apply, ← map_smul]
  change fderiv ℝ Inp.localF _ (B.K.val • spin B.fullJet y) n = _
  rw [h.spinFull hy, deriv_local (j := B.fullJet y) (h.temp y hy) (by rfl)]
  simp only [h.asMass hy, h.asDrift hy]
  rfl

variable {s δ : ℝ} {x : X 4}

lemma scan_diff (e : (s, x) ∈ B.core) :
    DifferentiableAt ℝ (B.scan s δ) x :=
  ((differentiableAt_const _).prodMk differentiableAt_id).prodMk
    (((h.Φ _ e).const_mul _).add_const _)

lemma scan_g (e : (s, x) ∈ B.core) :
    B.g (B.scan s δ x) = B.f.wave B.K.val δ x := by
  by_cases t : (s, x) ∈ B.still
  · have z : ∀ u, B.f.V (x, u) = 0 := interior_subset (h.dark _ e t)
    simp [Score.g, scan, Score.V, pos, both, Focus.Image.wave, z]
  · have z : B.Φ x = B.f.Φ x := h.bright _ e t
    simp [Score.g, scan, Score.V, pos, both, Focus.Image.wave, z]

lemma scan_D (e : (s, x) ∈ B.core) {f : Point → E} {w : X 4 → E}
    (d : DifferentiableAt ℝ f (B.scan s δ x)) (hfw : ∀ z, (s, z) ∈ B.core → f (B.scan s δ z) = w z)
    (i : Fin 4) : B.D i f (B.scan s δ x) = pd i w x := by
  have a : f ∘ B.scan s δ =ᶠ[𝓝 x] w := by
    filter_upwards [(continuous_const.prodMk continuous_id').continuousAt (h.core.mem_nhds e)] using hfw
  have p :=
    ((hasFDerivAt_const (𝕜 := ℝ) s x).prodMk (hasFDerivAt_id x)).prodMk
      (((h.Φ (s, x) e).hasFDerivAt.const_mul B.K.val).add_const δ)
  have b : fderiv ℝ (B.scan s δ) x (axis _ i) =
      axis Point (xi i) + (B.K.val * B.φ (B.scan s δ x) i) • axis Point θ := by
    change HasFDerivAt (B.scan s δ) _ x at p
    rw [p.fderiv]
    simp [Score.φ, pos, scan, grad4, StableAttractors.pd, xi, θ]
  rw [StableAttractors.pd, ← a.fderiv_eq, fderiv_comp _ d (h.scan_diff e),
    ContinuousLinearMap.comp_apply, b, map_add, map_smul]
  rfl

omit h in
lemma scan_area (e : (s, x) ∈ B.core) : B.scan s δ x ∈ B.page.area := e

lemma scan_p (e : (s, x) ∈ B.core) (i : Fin 4) :
    B.p i (B.scan s δ x) = pd i (B.f.wave B.K.val δ) x := by
  rw [← h.Dg (scan_area (δ := δ) e) i]
  exact h.scan_D e ((h.g _ (scan_area e)).diff (by decide))
    (fun _ e => h.scan_g e) i

lemma scan_input (e : (s, x) ∈ B.core) :
    B.fullJet (B.scan s δ x) = B.ice.input (B.f.wave B.K.val δ) x := by
  funext k
  cases k with
  | g n => exact congrFun (h.scan_g e) n
  | p i n => exact congrFun (h.scan_p e i) n
  | q i j n =>
    exact congrFun (h.scan_D e ((h.p j _ (scan_area e)).diff (by decide))
      (fun _ e => h.scan_p e j) i) n
  | data _ => rfl

lemma scan_F (e : (s, x) ∈ B.core) :
    (B.fullJet (B.scan s δ x)).localF = B.ice.F (B.f.wave B.K.val δ) x := by
  rw [h.scan_input e]
  rfl

omit h in
lemma dark_F (d : x ∈ B.f.dark) (s t : ℝ) :
    B.ice.F (B.f.wave B.K.val s) x = B.ice.F (B.f.wave B.K.val t) x := by
  have g : B.f.wave B.K.val s =ᶠ[𝓝 x] B.f.wave B.K.val t := by
    filter_upwards [mem_interior_iff_mem_nhds.mp d] with z hz
    change ∀ t, B.f.V (z, t) = 0 at hz
    simp [Focus.Image.wave, hz]
  exact Frozen.F_congr_at g rfl

lemma defect_eq (hy : y ∈ B.page.area) :
    B.f.defect B.K.val B.ice (both y) =
      (B.fullJet y).localF - (B.fullJet (B.scan y.1.1 0 (pos y))).localF := by
  rcases y with ⟨⟨s, x⟩, t⟩
  change (s, x) ∈ B.core at hy
  have r := h.scan_F (δ := t - B.K.val * B.Φ x) hy
  rw [scan, add_sub_cancel] at r
  simp only [both, pos, Focus.Image.defect]
  rw [r, h.scan_F hy]
  by_cases d : (s, x) ∈ B.still
  · rw [dark_F (h.dark _ hy d) _ (t - B.K.val * B.Φ x)]
  · rw [show B.Φ x = B.f.Φ x from h.bright _ hy d]

lemma voice_eq (hy : y ∈ B.page.area) (n : IdS) :
    B.voice n y = (B.K.val • spin (B.f.defect B.K.val B.ice ∘ both) y) n := by
  let g := Inp.localF ∘ B.fullJet
  let reset (y : Point) := B.scan y.1.1 0 (pos y)
  let z := g ∘ reset
  have dz : DifferentiableAt ℝ z y := by
    have a : DifferentiableAt ℝ g (reset y) :=
      h.total_diff (scan_area (δ := 0) (s := y.1.1) (x := pos y) hy)
    refine a.comp y (show DifferentiableAt ℝ reset y from ?_)
    exact differentiableAt_fst.prodMk ((((h.Φ _ hy).comp y
      (differentiableAt_snd.comp y differentiableAt_fst)).const_mul _).add_const _)
  have e : spin (B.f.defect B.K.val B.ice ∘ both) y = spin g y := by
    have s : Stone z := fun _ _ _ => rfl
    have t : B.f.defect B.K.val B.ice ∘ both =ᶠ[𝓝 y] (fun y => g y - z y) :=
      Eventually.mono (h.area_open.mem_nhds hy) fun _ hy => h.defect_eq hy
    unfold spin
    calc
      _ = pd θ (fun y => g y - z y) y := by simp [StableAttractors.pd, t.fderiv_eq]
      _ = _ := by
        have dg : DifferentiableAt ℝ g y := h.total_diff hy
        rw [pd_sub _ dg dz, show pd θ _ = _ from s.spin, Pi.zero_apply, sub_zero]
  rw [e]
  exact (h.spinTotal hy n).symm

omit h in
lemma defect_dark (hy : pos y ∈ B.f.dark) :
    B.f.defect B.K.val B.ice ∘ both =ᶠ[𝓝 y] 0 := by
  have o : IsOpen B.f.dark := isOpen_interior
  filter_upwards [pos_continuous.continuousAt (o.mem_nhds hy)] with z hz
  simp only [Function.comp_apply, both, Focus.Image.defect]
  rw [dark_F hz _ 0, sub_self]
  rfl

end Stage
end Stage

variable {B : Score} {area : Set (X 4)} {L : ℋ (Wave.LinearEq IdS)}
  {r : Burst} {tr : Bool} {k : ℕ∞} (h : B.Good area L r tr k)
local notation "ℬ" => (B.toBook)
local notation "m₀" => (B.level)

namespace Good

include h

omit h in
lemma stage_two {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (Point → E)} {p m : ℝ} (d : Line ℬ f p m) :
    Ev (COn 2 f B.page.area) := Ev.forall_imp.mpr fun _ hy => d.uc hy 2 le_top

lemma stage : Ev B.Stage := by
  have a : Ev (∀ y ∈ B.core, y ∉ B.still → B.Φ y.2 = B.f.Φ y.2) :=
    Ev.forall_imp.mpr fun _ hy => Ev.imp_iff.mpr fun n => (h.beam _ (h.active hy n)).1.mono
      fun e => e.self_of_nhds
  have d : Ev (∀ y ∈ B.core, DifferentiableAt ℝ B.Φ y.2) :=
    Ev.forall_imp.mpr fun _ hy => (h.uc_phase _ hy).diff le_top
  have f : Ev (∀ i, COn 2 (fun y => B.φ y i) B.page.area) :=
    eventually_all.mpr fun i => stage_two (h.φ_wisp i).line
  have p : Ev (∀ i, COn 2 (B.p i) B.page.area) :=
    eventually_all.mpr fun i => stage_two (h.p_line i)
  evt [B.valid.core, h.still, a, d, h.g_temp, f,
    stage_two h.slow_line, stage_two h.V_wisp.line, stage_two h.g_line, p,
    stage_two h.ice_line, stage_two h.hum_wisp.line] with o s a d z f g v u p i w
  exact ⟨o, fun _ e => (s _ e).mp, a, d, z, f, g, v, u, p, i, w⟩

lemma defect_edge : Edge ℬ (B.f.defect B.K.val B.ice ∘ both) 2 m₀ := by
  intro y hy
  by_cases s : Ev (y.1 ∈ B.still)
  · exact Gauge.Sym.zero.congr (by
      evt [h.still, hy, s] with a hy s
      exact Stage.defect_dark ((a _ hy.1).mp s))
  · exact both_lift ((h.beam _ (h.active (Book.on hy) (Ev.not_iff.mpr s))).2.2.2 y.2)

lemma voice_low (n : IdS) :
    Ev (∀ y ∈ B.page.area, y.1 ∈ B.low → B.voice n y = 0) := by
  evt [h.stage, h.low] with s l
  intro y hy z
  have e := Stage.defect_dark (y := y) (s.dark _ hy (l _ ⟨hy, z⟩).1)
  rw [s.voice_eq hy n, spin, StableAttractors.pd, e.fderiv_eq]
  simp

lemma voice_edge (n : IdS) : Edge ℬ (B.voice n) (1/8) m₀ := by
  have w := h.defect_edge.pd θ
  have b : Back ℬ (fun _ => B.K.val) (-1) := by
    apply Back.const
    simp only [Book.ε, neg_neg, Real.rpow_one]
    exact .refl
  refine (((b.edge.op (ContinuousLinearMap.lsmul ℝ ℝ) w).clm (.proj n)).weaken
    (by norm_num) (by simp [Book.charge])).congr ?_
  evt [h.stage] with s
  exact fun _ hy => s.voice_eq hy n

end Good

/-! ### Encoded coefficients -/

def gear (B : Score) (r : Burst) (tr : Bool) : Gear where
  toBook := B.toBook
  dark := B.dark
  ψ := B.ψ
  r := r
  Φ := B.Φ
  transpose := tr
  old := Ink.read _ (B.ψ ∘ Prod.fst)
  φ i := Ink.read _ (fun y => B.φ y i)
  a i j := Ink.read _ (fun y => B.A y i j)
  a₀ i j := Ink.read _ (fun y => B.principal (pos y) i j)
  drift i n m := Ink.read _ (B.reg i n m)
  mass n m := Ink.read _ (B.reg none n m) +
    B.k * wheel (Ink.read _ (fun y => B.hum y n)) * Ink.read _ (B.β m)
  defect := Ink.read _ B.blemish
  key := Ink.read _ B.key
  hum n := Ink.read _ (fun y => B.hum y n)
  β m := Ink.read _ (B.β m)

local notation "𝔅" => (B.gear r tr)

namespace Good
include h

lemma read_old : Reads (𝔅).old (B.ψ ∘ Prod.fst) :=
  h.ψ_line.reads

lemma read_φ (i) : Reads ((𝔅).φ i) (fun y => B.φ y i) :=
  (h.φ_wisp i).line.reads

lemma read_a (i j) : Reads ((𝔅).a i j) (fun y => B.A y i j) :=
  ((h.A_line.apply i).apply j).reads

lemma read_a₀ (i j) : Reads ((𝔅).a₀ i j) (fun y => B.principal (pos y) i j) :=
  ((h.principal_line.apply i).apply j).reads

lemma read_drift (i n m) : Reads ((𝔅).drift i n m) (B.reg (some i) n m) :=
  (h.reg_line ..).reads

lemma read_hum (n) : Reads ((𝔅).hum n) (fun y => B.hum y n) :=
  (h.hum_wisp.line.apply n).reads

lemma read_β (m) : Reads ((𝔅).β m) (B.β m) :=
  (h.β_wisp m).line.reads

lemma read_defect : Reads (𝔅).defect B.blemish :=
  h.blemish_wisp.line.reads

lemma read_key : Reads (𝔅).key B.key :=
  h.key_wisp.line.reads

omit h in
lemma charge0_eq (n m) : (𝔅).charge0 n m = Ink.read ℬ (B.reg none n m) :=
  add_sub_cancel_right _ _

lemma read_mass (n m) : Reads ((𝔅).mass n m) (B.mass n m) := by
  have wh : Reads (wheel ((𝔅).hum n)) (fun y => spin B.hum y n) := by
    refine ((h.read_hum n).pd θ).congr ?_
    evt [h.stage] with s
    exact fun _ hy => pd_apply _ ((s.hum _ hy).diff (by decide)) n
  exact (h.reg_line none n m).reads.add (((Reads.k _).mul wh).mul (h.read_β m))

lemma read_D {f : ℋ (Point → Ten ℝ)} (i n) {z : B.R}
    (d : Reads z (fun y => f y n))
    (df : Ev (∀ y ∈ B.page.area, DifferentiableAt ℝ f y)) :
    Reads ((𝔅).D i z) (fun y => B.D i f y n) := by
  refine ((d.pd (xi i)).add (((Reads.k _).mul (h.read_φ i)).mul (d.pd θ))).congr ?_
  evt [df]
  intro y hy
  rw [pd_apply _ (df y hy), pd_apply _ (df y hy)]
  rfl

lemma read_Dhum (i n) :
    Reads ((𝔅).D i ((𝔅).hum n)) (fun y => B.D i B.hum y n) :=
  h.read_D _ _ (h.read_hum n) (h.stage.mono fun s _ hy => (s.hum _ hy).diff (by decide))

lemma read_DDhum (i j n) :
    Reads ((𝔅).D i ((𝔅).D j ((𝔅).hum n))) (fun y => B.D i (B.D j B.hum) y n) :=
  h.read_D _ _ (h.read_Dhum j n) (h.stage.mono fun s _ hy => s.D_diff hy (s.hum _ hy) j)

lemma read_voice (n) : Reads ((𝔅).op (𝔅).hum n) (B.voice n) := by
  unfold voice Gear.op
  refine Reads.add (.add (.sum fun i => .sum fun j => ?_) (.sum fun i => .sum fun m => ?_))
    (.sum fun m => ?_)
  · exact (h.read_a i j).mul (h.read_DDhum ..)
  · exact (h.read_drift ..).mul (h.read_Dhum ..)
  · exact (h.read_mass ..).mul (h.read_hum _)

lemma voice_bill (n) :
    Bill ordinary ((𝔅).op (𝔅).hum n) (1/8) m₀ m₀ :=
  Wisp.over ⟨((h.voice_edge n).clm Complex.ofRealCLM).congr (h.read_voice n),
    (h.read_voice n).off (h.voice_low n), Germ.fine _ |>.rigid⟩

lemma primitive (n) : ∃ v, wheel v = (𝔅).hum n := by
  refine ⟨Ink.read _ (fun y => B.V y n), Reads.eq ?_ (h.read_hum n)⟩
  refine (((h.V_wisp.apply n).line.reads).pd θ).congr ?_
  evt [h.stage] with s
  exact fun _ hy => pd_apply _ ((s.V _ hy).diff (by decide)) n

lemma defect_off : Off B.stillᶜ
    ((∑ i, ∑ j, (𝔅).a i j * (𝔅).φ i * (𝔅).φ j) - (𝔅).defect) := by
  have u : Reads (∑ i, ∑ j, (𝔅).a i j * (𝔅).φ i * (𝔅).φ j) (B.contract B.A) := by
    unfold contract Mat.bil
    refine .sum fun i => .sum fun j => ?_
    exact ((h.read_a i j).mul (h.read_φ i)).mul (h.read_φ j)
  refine (u.sub h.read_defect).off ?_
  evt [h.one] with o
  intro y hy n
  rw [blemish, show B.χ (pos y) = 1 from o _ hy n, one_mul, sub_self]

lemma key_slow : Slow (𝔅).key :=
  Reads.eq (h.read_key.pd θ) (Reads.zero.congr (Ev.all fun _ _ =>
    (congrFun B.key_stone.spin _).symm))

lemma turns : Off B.stillᶜ ((𝔅).key * (𝔅).gap - 1) := by
  have w : Reads (𝔅).gap (fun y =>
      ∑ i, (2 * ∑ j, B.principal (pos y) i j * xp j (B.ψ ∘ Prod.fst) y) * B.φ y i) := by
    unfold Gear.gap Gear.velocity
    refine .sum fun i => .mul (.mul .two (.sum fun j => ?_)) (h.read_φ i)
    exact (h.read_a₀ i j).mul (h.read_old.pd (xi j))
  have z : Reads (𝔅).gap B.chasm := by
    refine w.congr (Ev.all fun y _ => ?_)
    unfold chasm Mat.bil
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ((h.read_key.mul z).sub .one).off ?_
  evt [h.key_mul] with d
  exact fun y hy n => sub_eq_zero.mpr (d y hy n)

lemma a_symm (i j) : (𝔅).a i j = (𝔅).a j i := by
  refine Reads.eq (h.read_a i j) ((h.read_a j i).congr ?_)
  evt [h.g_temp] with t
  exact fun _ hy => (wp_good (t _ hy)).ell_symm _ _

lemma base_symm (i j) : (𝔅).a₀ i j = (𝔅).a₀ j i := by
  refine Reads.eq (h.read_a₀ i j) ((h.read_a₀ j i).congr ?_)
  evt [h.base_temp] with t
  exact fun _ hy => (wp_good (t _ hy)).ell_symm _ _

lemma stock : (𝔅).Stock where
  diag := h.diag
  flat := h.flat
  real_a i j := (h.read_a i j).real
  symm := h.base_symm
  a i j := (((h.A_line.apply i).apply j).bill
    (h.A_edge i j) (h.read_a i j)).weaken (by dsimp only [gear]; ledger)
  near i j := (((h.A_near.apply i).apply j).bill₀ (by ledger)
    ((h.read_a i j).sub (h.read_a₀ i j))).weaken (by dsimp only [gear]; ledger)
  tick i j := ((h.A_tick i j).bill ((h.read_a i j).pd θ)).weaken (by dsimp only [gear]; ledger)
  drift i n m := (h.reg_line ..).bill₀ (by ledger) (h.read_drift i n m)
  tickDrift i n m := ((h.reg_tick ..).bill
    ((h.read_drift i n m).pd θ)).weaken (by dsimp only [gear]; ledger)
  mass n m := by
    rw [charge0_eq]
    have z := h.reg_line none n m
    exact (z.bill₀ (by ledger) z.reads).weaken (by dsimp only [gear]; ledger)
  hum n := ((h.hum_wisp.apply n).bill (h.read_hum _)).weaken (by dsimp only [gear]; ledger)
  primitive := h.primitive
  β m := (h.β_wisp m).bill (h.read_β m)
  tickβ m := ((h.β_tick m).bill ((h.read_β m).pd θ)).weaken (by ledger)
  shift := h.voice_bill
  defect := h.blemish_wisp.bill h.read_defect
  eik := h.defect_off
  key := h.key_wisp.bill h.read_key
  slow := h.key_slow
  real := h.read_key.real
  turns := h.turns

omit h in
lemma eval_read (E : Gear) {z : E.R} {f : ℋ (Point → ℝ)} (hz : Reads z f) :
    Ev (∀ y ∈ E.core, E.eval z y = Complex.ofReal (f (E.fast y))) :=
  hz.holds.mono fun d _ hy => d _ hy

lemma eval_full :
    Ev (∀ y ∈ B.core, (B.fullJet ((𝔅).fast y)).eCoeff = L y.2) := by
  evt [h.stage, h.eqn] with s e
  intro y hy
  have a : (𝔅).fast y = B.scan y.1 0 y.2 := by rw [scan, add_zero]; rfl
  rw [a, s.scan_input hy, e]
  rfl

lemma floor (hr : r.Fast B.K) : (𝔅).Floor L k area where
  level := h.level
  geom := ⟨_, h.geom⟩
  burst := hr
  phi := h.uc_phase
  dphi i := h.read_φ i
  cost i := ((h.φ_wisp i).bill (h.read_φ i)).ordinary
  old := h.read_old
  a i j := by
    evt [h.eval_full, eval_read 𝔅 (h.read_a i j)] with e d
    intro y hy
    rw [d y hy, ← e y hy]
    rfl
  drift i n m := by
    evt [h.eval_full, h.stage, eval_read 𝔅 (h.read_drift i n m)] with e s d
    intro y hy
    rw [d y hy, ← e y hy, ← Complex.ofReal_neg, s.asDrift hy]
  mass n m := by
    evt [h.eval_full, h.stage, eval_read 𝔅 (h.read_mass n m)] with e s d
    intro y hy
    rw [d y hy, ← e y hy, ← Complex.ofReal_neg, s.asMass hy]
  symm := h.a_symm
  one := Reads.eq (h.read_a 0 0) Reads.one

lemma reference : (𝔅).Reference :=
  ⟨B.principal, area, h.geom, h.read_a₀⟩

end Good
end Score

-- end internal

public theorem Ride.Scored.receipt {R : Ride} {K : Scale} {area : Set (X 4)} {calm : ℋ (Set Base)}
    {L : ℋ (Wave.LinearEq IdS)} {r : Burst} {tr : Bool} {k : ℕ∞}
    (h : R.Scored K area calm L r tr k) (hr : r.Fast K) :
    R.Receipt K area calm L r tr k := /-impl-/ by
  obtain ⟨B, rfl, rfl, e, h⟩ := h
  exact ⟨B.gear r tr, rfl, rfl, e, rfl, rfl, h.floor hr, h.stock, h.reference⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
