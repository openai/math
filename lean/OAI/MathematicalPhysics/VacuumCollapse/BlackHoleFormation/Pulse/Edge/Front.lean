module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Elementary properties of fronts
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Filter Set
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

lemma smooth_hat {k : ℕ∞ω} {y : V 3} (hy : y ≠ 0) :
    ContDiffAt ℝ k hat y := by
  refine (contDiffAt_dir hy).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hy] with z hz
  exact ite_eq_right hz

namespace Front
open SmoothBranching.Extensions

variable {f : Front}

@[simp] lemma rad_angle (f : Front) (y : V 3) : rad (f.angle y) = rad y := by
  simp [angle, rad_smul, abs_of_nonneg (rad_nonneg y)]

lemma OnSphere.angle_eq (h : f.OnSphere) {y} (hy : rad y = 1) :
    f.angle y = (f y).1 := by rw [angle, hy, hat_eq (h y), one_smul]

lemma Regular.rad_label (h : f.Regular) (n : V 3) : rad (f.label n) = 1 := by
  rw [← rad_angle f (f.label n), label, Function.rightInverse_invFun h.bij.2, rad_hat]

lemma Regular.label_eq (h : f.Regular) {y} (hy : rad y = 1) :
    f.label (f y).1 = y := by
  rw [label, hat_eq (h.sphere y), ← h.sphere.angle_eq hy]
  exact Function.leftInverse_invFun h.bij.1 y

lemma Regular.fst_label (h : f.Regular) {n} (hn : rad n = 1) :
    (f (f.label n)).1 = n := by
  rw [← h.sphere.angle_eq (h.rad_label n), label, Function.rightInverse_invFun h.bij.2, hat_eq hn]

lemma Regular.height_eq (h : f.Regular) {y} (hy : rad y = 1) :
    f.height (f y).1 = (f y).2.1 := by rw [height, h.label_eq hy]

@[simp] lemma label_hat (f : Front) (n : V 3) : f.label (hat n) = f.label n := by simp [label]
@[simp] lemma height_hat (f : Front) (n : V 3) : f.height (hat n) = f.height n := by simp [height]
@[simp] lemma depth_hat (f : Front) (n : V 3) : f.depth (hat n) = f.depth n := by simp [depth]

lemma regular_of_identity (hid : ∀ y, (f y).1 = hat y)
    (hs : ∀ y, rad y = 1 → ContDiffAt ℝ 2 f.run y) : f.Regular := by
  have hid' : f.angle = id := funext fun _ => by simp [angle, hid, rad_smul_hat]
  refine ⟨fun y => by simp [hid], hs, hid' ▸ Function.bijective_id, fun y _ => ?_⟩
  rw [hid', fderiv_id]
  exact ⟨.refl ℝ _, rfl⟩

lemma regular_round (r : ℝ) : (round r).Regular :=
  regular_of_identity (fun _ => rfl)
    (fun _ hy => (smooth_hat (nz hy)).prodMk contDiffAt_const)

@[simp] lemma label_round (r : ℝ) (n : V 3) : (round r).label n = hat n := by
  simpa using (regular_round r).label_eq (rad_hat n)

@[simp] lemma height_round (r : ℝ) (n : V 3) : (round r).height n = r := rfl
@[simp] lemma depth_round (r : ℝ) (n : V 3) : (round r).depth n = r⁻¹ := rfl

variable {P Q ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable {k j : ℕ∞ω} {l : Filter ι} {F : ι → P → Front} {F₀ : P → Front} {p : P}

lemma Tends.smooth (h : Tends k l F F₀ p) : Smooth k F₀ p :=
  fun y hy => (h y hy).contDiffAt

lemma Smooth.tends (h : Smooth k F₀ p) : Tends k l (fun _ => F₀) F₀ p :=
  fun y hy => (h y hy).tendsCAt

lemma Tends.of_le (h : Tends k l F F₀ p) (hj : j ≤ k) : Tends j l F F₀ p :=
  fun y hy => (h y hy).of_le hj

lemma Smooth.of_le (h : Smooth k F₀ p) (hj : j ≤ k) : Smooth j F₀ p :=
  fun y hy => (h y hy).of_le hj

lemma Tends.reindex (h : Tends k l F F₀ p) {ι' : Type*} {l' : Filter ι'} {a : ι' → ι}
    (ha : Tendsto a l' l) : Tends k l' (F ∘ a) F₀ p :=
  fun y hy => (h y hy).reindex ha

lemma Tends.comp {g : ι → Q → P} {g₀ : Q → P} {q : Q} (h : Tends k l F F₀ (g₀ q))
    (hg : TendsCAt k l g g₀ q) :
    Tends k l (fun i => F i ∘ g i) (F₀ ∘ g₀) q :=
  fun y hy => (hg.fst'.prodMk tendsCAt_snd).andThen (h y hy)

lemma Smooth.comp {g : Q → P} {q : Q} (h : Smooth k F₀ (g q))
    (hg : ContDiffAt ℝ k g q) : Smooth k (F₀ ∘ g) q :=
  ((h.tends (l := pure ())).comp hg.tendsCAt).smooth

lemma Tends.congr (h : Tends k l F F₀ p) {G : ι → P → Front} {G₀ : P → Front}
    (he : ∀ᶠ z in l ×ˢ 𝓝 p, F z.1 z.2 = G z.1 z.2)
    (he₀ : F₀ =ᶠ[𝓝 p] G₀) : Tends k l G G₀ p := by
  intro y hy
  have hp : Tendsto Prod.fst (𝓝 (p,y)) (𝓝 p) := continuousAt_fst
  exact (h y hy).congr
    (((tendsto_id.prodMap hp).eventually he).mono fun _ hz => congrArg (fun f : Front => f _) hz)
    ((hp.eventually he₀).mono fun _ hz => congrArg (fun f : Front => f _) hz)

lemma Smooth.congr (h : Smooth k F₀ p) {G₀ : P → Front} (he : F₀ =ᶠ[𝓝 p] G₀) :
    Smooth k G₀ p :=
  ((h.tends (l := pure ())).congr (G := fun _ => F₀) (Eventually.of_forall fun _ => rfl) he).smooth

lemma tends_round {r : ι → P → ℝ} {r₀ : P → ℝ} (hr : TendsCAt k l r r₀ p) :
    Tends k l (fun i z => round (r i z)) (fun z => round (r₀ z)) p :=
  fun _ hy =>
    (tendsCAt_snd.post (smooth_hat (nz hy))).prodMk (hr.fst'.prodMk tendsCAt_fixed)

lemma smooth_round {r : P → ℝ} (hr : ContDiffAt ℝ k r p) :
    Smooth k (fun z => round (r z)) p :=
  (tends_round (l := pure ()) hr.tendsCAt).smooth

end Front

namespace Ham

variable {H : Ham} {s t : ℝ} {f : Front} {W : ℝ → ℝ}

lemma Cross.final (h : H.Cross s f t) : (H.advance s f t).Regular :=
  h.regular _ right_mem_uIcc

lemma Cross.initial (h : H.Cross s f t) : f.Regular := by
  simpa using h.regular _ left_mem_uIcc

lemma Ride.mono (h : H.Ride s f t W) {V : ℝ → ℝ} (hle : ∀ u ∈ uIcc s t, W u ≤ V u) :
    H.Ride s f t V :=
  ⟨h.toCross, fun u hu y =>
    ⟨(h.clear u hu y).1, lt_of_lt_of_le (h.clear u hu y).2 (hle u hu)⟩⟩

end Ham

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge
