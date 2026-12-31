module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CylLocPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds

/-!
# Weights and energy inequalities on the cylinder

For the causal density argument (PRS I.G):

* cylinder coefficient and field calculus (including weights);
* balance inequalities, current estimates in uniform local energy;
* uniqueness/support estimates for positive first-order systems;
* the outgoing weight and conjugation.

## Coefficients

We work with coefficients `Tame k` (bounded cylinder derivatives up to k
and no convention at zero required) and fields `Good L k` (bounded
after dividing by a weight, with the cylinder convention).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions

open _root_.Filter Cyl
open scoped _root_.ContDiff Topology FastInstances

variable {n : ℕ} {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def Tame (k : ℕ) (f : V n → E) : Prop := (cdGauge k).mem (puncture f)

variable {k l : ℕ} {x : V n} {ι : Type} [Fintype ι]

omit [NormedSpace ℝ E] in
lemma puncture_ext {f g : V n → E} (h0 : g 0 = 0)
    (h : ∀ y, y ≠ 0 → f y = g y) : puncture f = g := by
  funext y
  by_cases hy : y = 0
  · rw [hy, puncture_at_zero, h0]
  · rw [puncture_eq _ hy, h y hy]

namespace Tame

variable {f g : V n → E} {h : V n → F}

lemma ball (hf : Tame k f) : ∃ R, CdBall k (puncture f) R := hf

lemma congr (hf : Tame k f) (h : ∀ y, y ≠ 0 → f y = g y) : Tame k g := by
  unfold Tame
  rw [puncture_ext (puncture_at_zero f) (fun y hy => by rw [puncture_eq _ hy, h y hy])]
  exact hf

lemma mem (hf : Tame k f) (h0 : f 0 = 0) : (cdGauge k).mem f :=
  (puncture_ext h0 fun _ _ => rfl) ▸ (hf : (cdGauge k).mem (puncture f))

lemma of_mem (hf : (cdGauge k).mem f) : Tame k f := by
  unfold Tame
  rw [puncture_ext hf.choose_spec.isCd.at_zero (fun _ _ => rfl)]
  exact hf

lemma low (hf : Tame k f) (hl : l ≤ k := by omega) : Tame l f := by
  obtain ⟨_, h⟩ := hf.ball
  exact ⟨_, h.lower hl⟩

lemma cd (hf : Tame k f) (hx : x ≠ 0) : ContDiffAt ℝ k f x :=
  (hf.ball.choose_spec.isCd.contDiffAt hx).congr_of_eventuallyEq (puncture_ev _ hx).symm

lemma ct (hf : Tame k f) (hx : x ≠ 0) : ContinuousAt f x :=
  (hf.cd hx).continuousAt

lemma df (hf : Tame k f) (hx : x ≠ 0) (hk : 1 ≤ k := by omega) :
    DifferentiableAt ℝ f x :=
  (hf.cd hx).differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt hk)

lemma puncture_cn (hx : x ≠ 0) : cnorm k (puncture f) x = cnorm k f x := by
  have h : Tendsto (fun y => rad x • y) (𝓝 (dir x)) (𝓝 x) := by
    simpa only [ContinuousAt, Pi.smul_apply, rad_smul_dir] using!
      (continuousAt_id' (dir x)).const_smul (rad x)
  exact jnorm_congr ((puncture_ev _ hx).comp_tendsto h)

lemma jets (hf : Tame k f) : ∃ C, ∀ y, y ≠ 0 → cnorm k f y ≤ C := by
  obtain ⟨_, h⟩ := hf.ball
  exact ⟨_, fun _ hy => (puncture_cn hy).symm.le.trans (h.bound hy)⟩

lemma mk (hf : ∀ y, y ≠ 0 → ContDiffAt ℝ k f y) (C : ℝ)
    (h : ∀ y, y ≠ 0 → cnorm k f y ≤ C) : Tame k f :=
  ⟨_, isCd_puncture hf, le_max_left 0 C,
    fun hy => (puncture_cn hy).le.trans ((h _ hy).trans (le_max_right _ _))⟩

lemma unit (hf : Tame k f) (hx : x ≠ 0) :
    ContDiffAt ℝ k (fun y => f (rad x • y)) (dir x) :=
  ContDiffAt.comp _ (g := f) (f := fun y => rad x • y)
    (hf.cd (by simpa only [rad_smul_dir])) (contDiffAt_id.const_smul _)

lemma bdd (hf : Tame k f) : ∃ C, ∀ y, ‖f y‖ ≤ C := by
  obtain ⟨C, h⟩ := hf.jets
  refine ⟨max ‖f 0‖ C, fun y => ?_⟩
  by_cases hy : y = 0
  · exact hy ▸ le_max_left _ _
  exact (norm_le_cnorm k f y).trans ((h y hy).trans (le_max_right _ _))

lemma postOn (hf : Tame k f) (φ : E → F) {K : Set E} (hK : IsCompact K)
    (hin : ∀ y, y ≠ 0 → f y ∈ K) (h : ∀ z ∈ K, ContDiffAt ℝ k φ z) :
    Tame k (fun y => φ (f y)) := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image
    (fun z hz => (h z hz).continuousAt_jnorm.continuousWithinAt)
  obtain ⟨R, hR⟩ := hf.jets
  refine mk (fun y hy => (h _ (hin y hy)).comp _ (hf.cd hy))
    (k.factorial * max C 0 * max 1 R ^ k) (fun y hy => ?_)
  refine (jnorm_comp (g := φ) ?_ (hf.unit hy)).trans ?_
  · simpa only [rad_smul_dir] using h _ (hin y hy)
  simp only [rad_smul_dir]
  have h1 : jnorm k φ (f y) ≤ max C 0 :=
    (hC (Set.mem_image_of_mem _ (hin y hy))).trans (le_max_left _ _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
    (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl (hR y hy)) _) (by positivity)
    (by positivity)

lemma compact [FiniteDimensional ℝ E] (hf : Tame k f) :
    ∃ K, IsCompact K ∧ ∀ y, f y ∈ K := by
  obtain ⟨C, h⟩ := hf.bdd
  exact ⟨_, isCompact_closedBall 0 C, fun y => mem_closedBall_zero_iff.mpr (h y)⟩

lemma post [FiniteDimensional ℝ E] (hf : Tame k f) (φ : E → F)
    (h : ContDiff ℝ k φ) : Tame k (fun y => φ (f y)) := by
  obtain ⟨_, hK, hfK⟩ := hf.compact
  exact hf.postOn φ hK (fun y _ => hfK y) (fun _ _ => h.contDiffAt)

lemma D (hf : Tame k f) (i : Fin n) (hl : l + 1 ≤ k := by omega) :
    Tame l (rpd i f) := by
  obtain ⟨_, h⟩ := (hf.low hl).ball
  obtain ⟨_, _, hr⟩ := exists_cd_rpd_bound (n := n) (E := E) l
  rw [← rpd_puncture]
  exact of_mem ⟨_, hr i _ _ h⟩

lemma echo (he : Echo 1 f) (hf : ∀ y, y ≠ 0 → ContDiffAt ℝ k f y) : Tame k f :=
  Cyl.Echo.cd_mem (he.congr fun _ hy => (puncture_eq _ hy).symm)
    Nat.one_pos (isCd_puncture hf)

lemma const (u : E) : Tame k (fun _ : V n => u) :=
  echo (fun _ => rfl) (fun _ _ => contDiffAt_const)

lemma dir : Tame k (SmoothBranching.dir (n := n)) :=
  echo (dir_dy _) (fun _ => contDiffAt_dir)

lemma map (hf : Tame k f) (L : E →L[ℝ] F) : Tame k (fun y => L (f y)) := by
  obtain ⟨_, h⟩ := hf.ball
  apply (of_mem ⟨_, h.clm_comp L⟩).congr
  intro y hy
  rw [Function.comp_apply, puncture_eq _ hy]

lemma pair (hf : Tame k f) (hh : Tame k h) : Tame k (fun y => (f y, h y)) := by
  obtain ⟨a, ha⟩ := hf.ball
  obtain ⟨b, hb⟩ := hh.ball
  apply (of_mem ⟨_, (ha.mono (le_max_left a b)).prodMk (hb.mono (le_max_right a b))⟩).congr
  intro y hy
  rw [puncture_eq _ hy, puncture_eq _ hy]

lemma zero : Tame k (fun _ : V n => (0 : E)) := const _

lemma add (hf : Tame k f) (hg : Tame k g) : Tame k (fun y => f y + g y) :=
  (hf.pair hg).map (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)

lemma neg (hf : Tame k f) : Tame k (fun y => - f y) :=
  hf.map (-.id ℝ E)

lemma sub (hf : Tame k f) (hg : Tame k g) : Tame k (fun y => f y - g y) :=
  (hf.pair hg).map (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)

lemma sum {α : Type} {s : Finset α} {t : α → V n → E} (h : ∀ i ∈ s, Tame k (t i)) :
    Tame k (fun y => ∑ i ∈ s, t i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero : Tame k (fun _ : V n => (0 : E)))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma sum_all {p : ι → V n → E} (h : ∀ i, Tame k (p i)) :
    Tame k (fun y => ∑ i, p i y) := sum fun i _ => h i

lemma fst {p : V n → E × F} (hp : Tame k p) : Tame k (fun y => (p y).1) :=
  hp.map (.fst ℝ E F)

lemma snd {p : V n → E × F} (hp : Tame k p) : Tame k (fun y => (p y).2) :=
  hp.map (.snd ℝ E F)

lemma val {p : V n → ι → E} (hp : Tame k p) (i : ι) : Tame k (fun y => p y i) :=
  hp.map (.proj i)

lemma pi {p : V n → ι → E} (hp : ∀ i, Tame k (fun y => p y i)) : Tame k p := by
  classical
  have h := sum_all (fun i => (hp i).map (.single ℝ (fun _ => E) i))
  simpa only [ContinuousLinearMap.single_apply, Finset.univ_sum_single] using h

lemma clm [FiniteDimensional ℝ E] {L : V n → E →L[ℝ] F}
    (hL : ∀ v, Tame k (fun y => L y v)) : Tame k L := by
  let b := Module.finBasis ℝ E
  refine (sum_all (fun i => (hL (b i)).map
    (ContinuousLinearMap.smulRightL ℝ E F (b.coord i).toContinuousLinearMap))).congr ?_
  intro y _
  ext v
  rw [sum_apply]
  change ∑ i, b.repr v i • L y (b i) = _
  simp only [← map_smul, ← map_sum, b.sum_repr]

lemma app {L : V n → E →L[ℝ] F} (hL : Tame k L) (hf : Tame k f) :
    Tame k (fun y => L y (f y)) := by
  obtain ⟨_, h⟩ := hf.ball
  obtain ⟨_, h'⟩ := hL.ball
  apply (of_mem ⟨_, h'.bilinear (.id ℝ (E →L[ℝ] F)) h⟩).congr
  intro y hy
  rw [puncture_eq _ hy, puncture_eq _ hy]
  rfl

lemma smul {p : V n → ℝ} (hp : Tame k p) (hf : Tame k f) :
    Tame k (fun y => p y • f y) :=
  (hp.map (.lsmul ℝ ℝ)).app hf

lemma mul {p q : V n → ℝ} (hp : Tame k p) (hq : Tame k q) :
    Tame k (fun y => p y * q y) :=
  hp.smul hq

end Tame

/-! ## Cylinder derivatives -/

variable {f g : V n → E} {h : V n → F} {p : V n → ℝ}

def DF (f : V n → E) (x : V n) : Prop := x ≠ 0 → DifferentiableAt ℝ f x

lemma Tame.d (hf : Tame k f) (hk : 1 ≤ k := by omega) : DF f x := fun hx => hf.df hx hk

section

variable {i : Fin n}

lemma D_add (hf : DF f x) (hg : DF g x) :
    rpd i (fun y => f y + g y) x = rpd i f x + rpd i g x := by
  by_cases hx : x = 0
  · simp [hx]
  simp only [rpd, pd_fun_add (hf hx) (hg hx), smul_add]

lemma D_sub (hf : DF f x) (hg : DF g x) :
    rpd i (fun y => f y - g y) x = rpd i f x - rpd i g x := by
  by_cases hx : x = 0
  · simp [hx]
  simp only [rpd, pd_fun_sub (hf hx) (hg hx), smul_sub]

lemma D_neg : rpd i (fun y => - f y) x = - rpd i f x := congrFun (rpd_neg i f) x

lemma D_sum {t : ι → V n → E} (ht : ∀ j, DF (t j) x) :
    rpd i (fun y => ∑ j, t j y) x = ∑ j, rpd i (t j) x := by
  by_cases hx : x = 0
  · simp [hx]
  simp only [rpd, pd_fun_sum (fun j _ => ht j hx), Finset.smul_sum]

lemma D_map (hf : DF f x) (L : E →L[ℝ] F) :
    rpd i (fun y => L (f y)) x = L (rpd i f x) := by
  by_cases hx : x = 0
  · simp [hx]
  simp only [rpd, pd_clm_comp L (hf hx), map_smul]

lemma D_val {p : V n → ι → E} (hp : DF p x) (j : ι) :
    rpd i (fun y => p y j) x = rpd i p x j :=
  D_map hp (.proj j)

lemma D_fst {p : V n → E × F} (hp : DF p x) :
    rpd i (fun y => (p y).1) x = (rpd i p x).1 :=
  D_map hp (.fst ℝ E F)

lemma D_snd {p : V n → E × F} (hp : DF p x) :
    rpd i (fun y => (p y).2) x = (rpd i p x).2 :=
  D_map hp (.snd ℝ E F)

lemma D_app {L : V n → E →L[ℝ] F} (hL : DF L x) (hf : DF f x) :
    rpd i (fun y => L y (f y)) x = rpd i L x (f x) + L x (rpd i f x) := by
  by_cases hx : x = 0
  · simp [hx]
  simp only [rpd, pd_clm_apply (hL hx) (hf hx), smul_add, map_smul]
  rfl

lemma D_smul (hp : DF p x) (hf : DF f x) :
    rpd i (fun y => p y • f y) x = rpd i p x • f x + p x • rpd i f x := by
  by_cases hx : x = 0
  · simp [hx]
  simp only [rpd, pd_fun_smul (hp hx) (hf hx), smul_add, smul_eq_mul, mul_smul,
    smul_comm (p x) (rad x)]

lemma D_mul {q : V n → ℝ} (hp : DF p x) (hq : DF q x) :
    rpd i (fun y => p y * q y) x = rpd i p x * q x + p x * rpd i q x :=
  D_smul hp hq

lemma D_bil (hf : DF f x) (hh : DF h x) (B : E →L[ℝ] F →L[ℝ] G) :
    rpd i (fun y => B (f y) (h y)) x = B (rpd i f x) (h x) + B (f x) (rpd i h x) := by
  have hB : DF (fun y => B (f y)) x := fun hx =>
    B.differentiableAt.comp _ (hf hx)
  rw [D_app hB hh, D_map hf]

lemma D_const (u : E) : rpd i (fun _ => u) x = 0 := by rw [rpd, pd_const, smul_zero]

lemma D_comp {φ : ℝ → ℝ} {d : ℝ} (hp : DF p x) (hd : HasDerivAt φ d (p x)) :
    rpd i (fun y => φ (p y)) x = rpd i p x * d := by
  by_cases hx : x = 0
  · simp [hx]
  change rad x * pd i (φ ∘ p) x = (rad x * pd i p x) * d
  rw [pd_comp hd.differentiableAt (hp hx), hd.hasFDerivAt.fderiv, mul_assoc]
  rfl

lemma D_exp (hp : DF p x) :
    rpd i (fun y => Real.exp (p y)) x = rpd i p x * Real.exp (p x) :=
  D_comp hp (Real.hasDerivAt_exp _)

lemma DF_rad : DF rad x :=
  fun hx => (contDiffAt_rad hx).differentiableAt one_ne_zero

lemma pd_rad (hx : x ≠ 0) : pd i rad x = dir x i := by
  rw [pd, fderiv_rad hx, dotProduct_single_one]

lemma D_rad : rpd i rad x = dir x i * rad x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [rpd, pd_rad hx, smul_eq_mul, mul_comm]

lemma D_dir (hx : x ≠ 0) :
    rpd i dir x = Pi.single i 1 - dir x i • dir x := by
  rw [rpd, pd, fderiv_dir hx, dotProduct_single_one,
    smul_inv_smul₀ (rad_pos_iff.mpr hx).ne']

lemma D_ell : rpd i ell x = dir x i := by
  by_cases hx : x = 0
  · simp [hx]
  have hr := (rad_pos_iff.mpr hx).ne'
  unfold ell
  rw [D_comp DF_rad (Real.hasDerivAt_log hr), D_rad, mul_inv_cancel_right₀ hr]

lemma D_comm (hf : x ≠ 0 → ContDiffAt ℝ 2 f x) (i j : Fin n) :
    rpd i (rpd j f) x - dir x i • rpd j f x =
    rpd j (rpd i f) x - dir x j • rpd i f x := by
  by_cases hx : x = 0
  · simp [hx]
  have h (k : Fin n) : DF (pd k f) x :=
    fun hy => ((hf hy).pd k le_rfl).differentiableAt one_ne_zero
  rw [show rpd j f = fun y => rad y • pd j f y from rfl,
      show rpd i f = fun y => rad y • pd i f y from rfl,
      D_smul DF_rad (h _), D_smul DF_rad (h _)]
  simp only [D_rad, mul_smul, add_sub_cancel_left]
  unfold rpd
  rw [pd_comm (hf hx)]

end

/-! ## The weight -/

/-- A cylinder exponential weight with tame derivatives of log. -/
structure Cloak (n : ℕ) where
  p : V n → ℝ
  cd {k : ℕ} {x : V n} : x ≠ 0 → ContDiffAt ℝ k p x
  tame {k : ℕ} (i : Fin n) : Tame k (rpd i p)

namespace Cloak

variable (L M : Cloak n)

lemma dp : DF L.p x := fun hx =>
  (L.cd (k := 1) hx).differentiableAt (by simp)

/-- Multiply by inverse weight. -/
def peel : (V n → E) ≃ₗ[ℝ] (V n → E) where
  toFun f y := Real.exp (- L.p y) • f y
  invFun f y := Real.exp (L.p y) • f y
  left_inv _ := funext fun _ => by
    simp only [Real.exp_neg, smul_inv_smul₀ (Real.exp_pos _).ne']
  right_inv _ := funext fun _ => by
    simp only [Real.exp_neg, inv_smul_smul₀ (Real.exp_pos _).ne']
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

lemma peel_apply : L.peel f x = Real.exp (- L.p x) • f x := rfl
lemma lift_apply : L.peel.symm f x = Real.exp (L.p x) • f x := rfl

lemma peel_ker : L.peel f x = 0 ↔ f x = 0 :=
  smul_eq_zero_iff_right (Real.exp_pos _).ne'

lemma lift_ker : L.peel.symm f x = 0 ↔ f x = 0 :=
  smul_eq_zero_iff_right (Real.exp_pos _).ne'

lemma peel_app (A : V n → E →L[ℝ] F) (u : V n → E) :
    L.peel (fun y => A y (u y)) = fun y => A y (L.peel u y) := by
  funext y
  rw [peel_apply, peel_apply, map_smul]

lemma peel_pi (u : V n → ι → E) (i : ι) :
    L.peel (fun y => u y i) = fun y => L.peel u y i := rfl

lemma twist_D (i : Fin n) (hf : DF (L.peel f) x) :
    L.peel (rpd i f) x = rpd i (L.peel f) x + rpd i L.p x • L.peel f x := by
  set u := L.peel f
  have e : f = fun y => Real.exp (L.p y) • u y := (L.peel.symm_apply_apply f).symm
  rw [peel_apply, e, D_smul (fun hx => (L.dp hx).exp) hf, D_exp L.dp,
    Real.exp_neg, smul_add, mul_comm (rpd i _ x), mul_smul,
    inv_smul_smul₀ (Real.exp_pos _).ne', inv_smul_smul₀ (Real.exp_pos _).ne', add_comm]

lemma peel_M :
    L.peel f = fun y => Real.exp (M.p y - L.p y) • M.peel f y := by
  funext y
  rw [peel_apply, peel_apply, ← mul_smul, ← Real.exp_add,
    show M.p y - L.p y + -M.p y = - L.p y by abel]

/-- Equivalence of weights. -/
def Same : Prop := ∀ m : ℕ, Tame m (fun y => L.p y - M.p y)

variable {L M}

lemma Same.symm (h : L.Same M) : M.Same L := by
  intro m
  simpa only [neg_sub] using (h m).neg

lemma Same.ratio (h : L.Same M) :
    Tame k (fun y => Real.exp (L.p y - M.p y)) :=
  (h k).post Real.exp Real.contDiff_exp

/-- Power of radius. -/
def power (a : ℝ) : Cloak n where
  p y := a * ell y
  cd hx := contDiffAt_const.mul (contDiffAt_ell hx)
  tame i := by
    apply ((Tame.const a).mul (Tame.dir.val i)).congr
    intro y _
    change a * dir y i = rpd i (a • ell) y
    rw [rpd_const_smul, Pi.smul_apply, D_ell, smul_eq_mul]

lemma power_p {a : ℝ} : (power a).p x = a * ell x := rfl

lemma power_D {a : ℝ} (i : Fin n) : rpd i (power a).p x = a * dir x i := by
  change rpd i (a • ell) x = _
  rw [rpd_const_smul, Pi.smul_apply, D_ell, smul_eq_mul]

instance : Zero (Cloak n) := ⟨power 0⟩

lemma zero_peel : (0 : Cloak n).peel f = f := by
  funext y
  change (power 0).peel f y = _
  rw [peel_apply, power_p, zero_mul, neg_zero, Real.exp_zero, one_smul]

end Cloak

/-- Exponentially weighted cylinder `C^k`. -/
def Good (L : Cloak n) (k : ℕ) (f : V n → E) : Prop :=
  (cdGauge k).mem (L.peel f)

variable {L M : Cloak n}

namespace Good

lemma peel (hf : Good L k f) : Tame k (L.peel f) := Tame.of_mem hf

lemma mk (h0 : f 0 = 0) (h : Tame k (L.peel f)) : Good L k f :=
  h.mem (L.peel_ker.mpr h0)

lemma az (hf : Good L k f) : f 0 = 0 := by
  obtain ⟨_, h⟩ := hf
  exact L.peel_ker.mp h.isCd.at_zero

lemma low (hf : Good L k f) (hl : l ≤ k := by omega) : Good L l f :=
  mk hf.az (hf.peel.low hl)

lemma lift (hf : (cdGauge k).mem f) : Good L k (L.peel.symm f) := by
  rwa [Good, LinearEquiv.apply_symm_apply]

lemma plain : Good 0 k f ↔ (cdGauge k).mem f := by rw [Good, Cloak.zero_peel]

lemma tame (hf : Good 0 k f) : Tame k f := Tame.of_mem (plain.mp hf)

lemma same (hf : Good L k f) (h : L.Same M) : Good M k f := by
  refine mk hf.az ?_
  rw [M.peel_M L]
  exact h.ratio.smul hf.peel

lemma cd (hf : Good L k f) (hx : x ≠ 0) : ContDiffAt ℝ k f x := by
  rw [← L.peel.symm_apply_apply f]
  exact (L.cd hx).exp.fun_smul (hf.peel.cd hx)

lemma isCd (hf : Good L k f) : IsCd k f := ⟨hf.az, hf.cd⟩

lemma ct (hf : Good L k f) (hx : x ≠ 0) : ContinuousAt f x :=
  (hf.cd hx).continuousAt

lemma d (hf : Good L k f) (hk : 1 ≤ k := by omega) : DF f x :=
  fun hx => (hf.cd hx).differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt hk)

lemma D (hf : Good L k f) (i : Fin n) (hl : l + 1 ≤ k := by omega) :
    Good L l (rpd i f) := by
  apply mk (rpd_at_zero ..)
  exact ((hf.peel.D i hl).add ((L.tame i).smul (hf.peel.low (by omega : l ≤ k)))).congr
    (fun _ _ => (L.twist_D i hf.peel.d).symm)

lemma act (hf : Good L k f) {A : V n → E →L[ℝ] F} (hA : Tame k A) :
    Good L k (fun y => A y (f y)) := by
  apply mk (by rw [hf.az, map_zero])
  rw [L.peel_app]
  exact hA.app hf.peel

lemma map (hf : Good L k f) (A : E →L[ℝ] F) :
    Good L k (fun y => A (f y)) :=
  hf.act (Tame.const A)

lemma smul (hf : Good L k f) (hp : Tame k p) :
    Good L k (fun y => p y • f y) :=
  hf.act (hp.map (.lsmul ℝ ℝ))

lemma pair (hf : Good L k f) (hh : Good L k h) :
    Good L k (fun y => (f y, h y)) :=
  mk (by rw [hf.az, hh.az]; rfl) (hf.peel.pair hh.peel)

lemma zero : Good L k (fun _ : V n => (0 : E)) :=
  mk rfl (by change Tame _ (L.peel 0); rw [map_zero]; exact Tame.zero)

lemma add (hf : Good L k f) (hg : Good L k g) : Good L k (fun y => f y + g y) :=
  (hf.pair hg).map (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)

lemma neg (hf : Good L k f) : Good L k (fun y => - f y) :=
  hf.map (-.id ℝ E)

lemma sub (hf : Good L k f) (hg : Good L k g) : Good L k (fun y => f y - g y) :=
  (hf.pair hg).map (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)

lemma sum {α : Type} {s : Finset α} {t : α → V n → E} (h : ∀ i ∈ s, Good L k (t i)) :
    Good L k (fun y => ∑ i ∈ s, t i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero : Good L k (fun _ : V n => (0 : E)))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma sum_all {p : ι → V n → E} (h : ∀ i, Good L k (p i)) :
    Good L k (fun y => ∑ i, p i y) := sum fun i _ => h i

lemma fst {p : V n → E × F} (hp : Good L k p) : Good L k (fun y => (p y).1) :=
  hp.map (.fst ℝ E F)

lemma snd {p : V n → E × F} (hp : Good L k p) : Good L k (fun y => (p y).2) :=
  hp.map (.snd ℝ E F)

lemma val {p : V n → ι → E} (hp : Good L k p) (i : ι) : Good L k (fun y => p y i) :=
  hp.map (.proj i)

lemma pi {p : V n → ι → E} (hp : ∀ i, Good L k (fun y => p y i)) : Good L k p := by
  classical
  have h := sum_all (fun i => (hp i).map (.single ℝ (fun _ => E) i))
  simpa only [ContinuousLinearMap.single_apply, Finset.univ_sum_single] using h

end Good

/-! ## A first order system

We include here the common pointwise energy algebra (both for the cylinder
and for a torus). The principal coefficients are symmetric and a potential
will have positive quadratic form, both notions with respect to a fixed
pairing.
-/

abbrev Endo (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E
abbrev Pairing (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

structure Sys (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : Fin n → V n → Endo E
  C : V n → Endo E

def UPos (b : Pairing E) (A : V n → Endo E) : Prop :=
  ∃ c > 0, ∀ y, y ≠ 0 → ∀ v, c * ‖v‖ ^ 2 ≤ b v (A y v)

lemma quad_bound (b : Pairing E) (A : Endo E) (v : E) :
    |b v (A v)| ≤ ‖b‖ * ‖A‖ * ‖v‖ ^ 2 :=
  calc |b v (A v)| ≤ ‖b‖ * ‖v‖ * ‖A v‖ := b.le_opNorm₂ _ _
    _ ≤ ‖b‖ * ‖v‖ * (‖A‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (A.le_opNorm _) (by positivity)
    _ = _ := by ring

namespace Sys

variable (P : Sys n E)

def op (u : V n → E) (y : V n) : E :=
  ∑ i, P.B i y (rpd i u y) + P.C y (u y)

def shift (A : V n → Endo E) (a : ℝ) : Sys n E :=
  ⟨P.B, fun y => P.C y + a • A y⟩

def symbol (y ζ : V n) : Endo E := ∑ i, ζ i • P.B i y

def Sym (b : Pairing E) (y : V n) : Prop :=
  ∀ i v w, b v (P.B i y w) = b w (P.B i y v)

structure Sound (b : Pairing E) (k : ℕ) : Prop where
  sym : ∀ y, y ≠ 0 → P.Sym b y
  B (i : Fin n) : Tame k (P.B i)
  C : Tame k P.C

def flux (b : Pairing E) (u : V n → E) (i : Fin n) (y : V n) : ℝ :=
  b (u y) (P.B i y (u y))

lemma op_shift (A : V n → Endo E) (a : ℝ) (u : V n → E) (y : V n) :
    (P.shift A a).op u y = P.op u y + a • A y (u y) := by
  rw [op, op, add_assoc]
  rfl

lemma op_add (hf : DF f x) (hg : DF g x) :
    P.op (f + g) x = P.op f x + P.op g x := by
  change P.op (fun y => f y + g y) x = _
  simp only [op, D_add hf hg, map_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

lemma op_sub (hf : DF f x) (hg : DF g x) :
    P.op (f - g) x = P.op f x - P.op g x := by
  change P.op (fun y => f y - g y) x = _
  simp only [op, D_sub hf hg, map_sub, Finset.sum_sub_distrib]
  abel

lemma symbol_apply (y ζ : V n) (v : E) :
    P.symbol y ζ v = ∑ i, ζ i • P.B i y v := by rw [symbol, sum_apply]; rfl

lemma symbol_flux (b : Pairing E) (ζ : V n) :
    b (f x) (P.symbol x ζ (f x)) = ∑ i, ζ i * P.flux b f i x := by
  simp only [symbol_apply, map_sum, map_smul, flux, smul_eq_mul]

lemma conjugate (hf : DF (L.peel f) x) :
    L.peel (P.op f) x = P.op (L.peel f) x +
      P.symbol x (fun i => rpd i L.p x) (L.peel f x) := by
  rw [Cloak.peel_apply, op, smul_add, Finset.smul_sum]
  simp only [← map_smul]
  simp only [← Cloak.peel_apply, L.twist_D _ hf, map_add, map_smul, Finset.sum_add_distrib]
  rw [op, symbol_apply, add_right_comm]

variable {P} {b : Pairing E}

lemma Sound.low (h : P.Sound b k) (hl : l ≤ k := by omega) : P.Sound b l :=
  ⟨h.sym, fun i => (h.B i).low hl, h.C.low hl⟩

lemma Sound.symbol (h : P.Sound b k) {ζ : V n → V n} (hζ : Tame k ζ) :
    Tame k (fun y => P.symbol y (ζ y)) :=
  Tame.sum_all fun i => (hζ.val i).smul (h.B i)

lemma Sound.flux (h : P.Sound b k) (hf : Tame k f) (i : Fin n) :
    Tame k (P.flux b f i) :=
  (hf.map b).app ((h.B i).app hf)

/-- Algebraic criterion for the current estimate. `d`, `R`, `F` are the
corresponding derivatives of state, coefficients and flux. -/
lemma energy (hs : P.Sym b x) (v : E) (d : Fin n → E) (R : Fin n → Endo E)
    (F : Fin n → ℝ) (hF : ∀ i, F i =
      b (d i) (P.B i x v) + b v (R i v + P.B i x (d i)))
    {A : V n → Endo E} {a c : ℝ} (ha : 0 ≤ a) (hp : c * ‖v‖ ^ 2 ≤ b v (A x v))
    {K : ℝ} (hb : ‖b‖ * ‖∑ i, R i - (P.C x + P.C x)‖ ≤ K) :
    ∑ i, F i + (2 * a * c - K) * ‖v‖ ^ 2 ≤
      2 * b v (∑ i, P.B i x (d i) + (P.shift A a).C x v) := by
  have e : ∑ i, F i = 2 * b v (∑ i, P.B i x (d i)) + b v ((∑ i, R i) v) := by
    rw [sum_apply, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hF, hs, map_add]; ring
  have h := (le_abs_self _).trans ((quad_bound b _ v).trans
    (mul_le_mul_of_nonneg_right hb (sq_nonneg ‖v‖)))
  simp only [sub_apply, add_apply,
    map_sub, map_add] at h
  rw [e, map_add, show (P.shift A a).C x v = P.C x v + a • A x v by rfl,
    map_add, map_smul, smul_eq_mul]
  linarith only [h, mul_le_mul_of_nonneg_left hp ha]

lemma Sound.flux_bound (h : P.Sound b k) :
    ∃ K ≥ 0, ∀ (u : V n → E) i y, |P.flux b u i y| ≤ K * ‖u y‖ ^ 2 := by
  obtain ⟨M, hM⟩ := (Tame.pi h.B).bdd
  refine ⟨‖b‖ * max M 0, by positivity, fun u i y => (quad_bound _ _ _).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm (fun i => P.B i y) i).trans ((hM y).trans (le_max_left ..)))
    (norm_nonneg b)

/-- Arbitrary coercivity in the shifted problem. -/
lemma Sound.coerce (h : P.Sound b 1) {A : V n → Endo E}
    (hA : UPos b A) (κ : ℝ) :
    ∀ᶠ a in atTop, ∀ (u : V n → E) y, y ≠ 0 → DF u y →
      ∑ i, rpd i (P.flux b u i) y + κ * ‖u y‖ ^ 2 ≤ ‖(P.shift A a).op u y‖ ^ 2 := by
  obtain ⟨c, hc, hp⟩ := hA
  obtain ⟨K, hK⟩ := ((Tame.sum_all fun i => (h.B i).D (l := 0) i).sub
    ((h.C.add h.C).low (by decide : 0 ≤ 1))).bdd
  filter_upwards [eventually_ge_atTop ((κ + ‖b‖ ^ 2 + ‖b‖ * K) / (2*c)),
    eventually_ge_atTop 0] with a ha ha' u y hy hu
  set w := (P.shift A a).op u y
  have en : ∑ i, rpd i (P.flux b u i) y + (2 * a * c - ‖b‖ * K) * ‖u y‖ ^ 2 ≤
      2 * b (u y) w := by
    refine energy (h.sym y hy) (u y) (fun i => rpd i u y)
      (fun i => rpd i (P.B i) y) (fun i => rpd i (P.flux b u i) y) ?_
      ha' (hp y hy _) (mul_le_mul_of_nonneg_left (hK y) (norm_nonneg b))
    intro i
    unfold Sys.flux
    have hd : DF (fun z => P.B i z (u z)) y :=
      fun hz => ((h.B i).df hz).clm_apply (hu hz)
    rw [D_bil hu hd, D_app (h.B i).d hu]
  rw [div_le_iff₀ (by positivity)] at ha
  have hp' : b (u y) w ≤ ‖b‖ * ‖u y‖ * ‖w‖ := (le_abs_self _).trans (b.le_opNorm₂ _ _)
  linarith only [en, hp', mul_le_mul_of_nonneg_right ha (sq_nonneg ‖u y‖),
    sq_nonneg (‖b‖ * ‖u y‖ - ‖w‖)]

end Sys
end

/-!
## Balance inequalities

Our common estimate for causal energy arguments (gas, first-order systems
and waves). The density is bounded on the **whole** punctured cylinder. A
balance inequality uses

* a flux controlled by the density;
* as large a damping coefficient as needed (from our choice of weight).

It then yields uniformly local control of integrals of the density in terms
of those of the source.

The proof integrates against squared spot masks: flux-divergence errors are
controlled by the density on neighboring spots, so after taking a supremum
they are absorbed.
-/

open Filter Cyl
open scoped ContDiff Topology FastInstances

variable {n : ℕ}

def slot (j : ℤ) (f : V n → ℝ) : ℝ := cInt (spotSq (n := n) j • f)

structure Hot (m : V n → ℝ) : Prop where
  cd : IsCd 0 m
  nn (x : V n) : 0 ≤ m x
  bd : ∃ M, ∀ x, m x ≤ M

/-- The balance estimate with a fixed threshold and target damping. -/
def Balance (n : ℕ) (K θ d : ℝ) : Prop :=
  ∀ {m : V n → ℝ}, Hot m →
    ∀ {e : V n → ℝ}, IsCd 0 e →
      ∀ (J : Fin n → V n → ℝ), (∀ i, IsCd 1 (J i)) →
        (∀ i x, |J i x| ≤ K * m x) →
        (∀ x, x ≠ 0 → ∑ i, rpd i (J i) x + θ * m x ≤ e x) →
        ∀ {R}, (∀ j, slot j e ≤ R) → ∀ j, d * slot j m ≤ R

variable {f g : V n → ℝ} (j : ℤ)

lemma sq_nn (x : V n) : 0 ≤ spotSq j x := sq_nonneg _

lemma slot_mono (hf : IsCd 0 f) (hg : IsCd 0 g) (h : ∀ x, x ≠ 0 → f x ≤ g x) :
    slot j f ≤ slot j g := by
  apply cInt_mono ((ccpt_spotSq j).smul hf) ((ccpt_spotSq j).smul hg)
  intro x
  change spotSq j x * f x ≤ spotSq j x * g x
  by_cases hx : x = 0
  · rw [hx, hf.at_zero, hg.at_zero]
  exact mul_le_mul_of_nonneg_left (h _ hx) (sq_nn j x)

lemma slot_nonneg (h : ∀ x, 0 ≤ f x) : 0 ≤ slot j f :=
  cInt_nonneg fun x => mul_nonneg (sq_nn j x) (h x)

lemma slot_add (hf : IsCd 0 f) (hg : IsCd 0 g) :
    slot j (f + g) = slot j f + slot j g := by
  rw [slot, smul_add]
  exact cInt_add ((ccpt_spotSq j).smul hf) ((ccpt_spotSq j).smul hg)

lemma slot_sum {ι : Type} {t : Finset ι} {u : ι → V n → ℝ}
    (hu : ∀ i, IsCd 0 (u i)) :
    slot j (∑ i ∈ t, u i) = ∑ i ∈ t, slot j (u i) := by
  rw [slot, Finset.smul_sum]
  exact cInt_sum fun i _ => (ccpt_spotSq j).smul (hu i)

lemma slot_smul (a : ℝ) : slot j (a • f) = a * slot j f := by
  rw [slot, smul_comm, cInt_smul]
  rfl

lemma slot_recenter (i : ℤ) : slot j (recenter i f) = slot (j+i) f :=
  cInt_spotSq_recenter ..

lemma Hot.bddAbove (hf : Hot f) : BddAbove (Set.range (slot · f)) := by
  obtain ⟨M, hM⟩ := hf.bd
  refine ⟨cInt (M • spotSq (n := n) 0), ?_⟩
  rintro _ ⟨i, rfl⟩
  change slot i f ≤ _
  rw [← zero_add i, ← slot_recenter]
  have h : CCpt (M • spotSq (n := n) 0) :=
    (ccpt_spotSq _).off_smul (a := fun _ => M) (fun _ _ => contDiffAt_const)
  apply cInt_mono ((ccpt_spotSq _).smul (hf.cd.recenter i)) h
  intro y
  change spotSq _ y * f (dy i y) ≤ M * spotSq _ y
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM _) (sq_nn ..)

lemma Hot.eq_zero (hf : Hot f) (h : ∀ i, slot i f ≤ 0) (x : V n) : f x = 0 := by
  by_contra hn
  have hx : x ≠ 0 := by rintro rfl; exact hn hf.cd.at_zero
  have sp (i : ℤ) : spotSq i x = 0 := by
    by_contra hne
    exact (h i).not_gt <| cInt_pos ((ccpt_spotSq _).smul hf.cd)
      (fun y => mul_nonneg (sq_nn _ y) (hf.nn y)) (x := x) (mul_ne_zero hne hn)
  have : ∑ᶠ i, spotSq i x = 1 := spot_partition hx
  simp [sp] at this

private lemma test {w : V n → ℝ} (hw : CCpt w) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C ≥ 0, ∀ m : V n → ℝ, IsCd 0 m → ∀ F, IsCd 0 F → (∀ x, |F x| ≤ K * m x) →
      ∀ R, (∀ i, slot i m ≤ R) → cInt (w • F) ≤ C * R := by
  obtain ⟨M, hM⟩ := hw.annular.compact.exists_bound_of_continuous hw.continuous
  have hM0 := (norm_nonneg _).trans (hM 0)
  have hs := (annular_iff_spot.mp hw.annular).2
  let s := hs.toFinset
  have e : ∑ i ∈ s, spotSq (n := n) i • w = w :=
    sum_spotSq_smul hw.isCd.at_zero (by unfold s; rw [Set.Finite.coe_toFinset])
  refine ⟨s.card * (M*K), by positivity, fun m hm F hF h R hR => ?_⟩
  have ew : ∑ i ∈ s, spotSq (n := n) i • (w • F) = w • F := by
    conv_rhs => rw [← e]
    simp only [Finset.sum_smul, smul_assoc]
  have hwF := hw.isCd.smul hF
  rw [← ew, cInt_sum fun i _ => (ccpt_spotSq i).smul hwF, mul_assoc,
    ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hR i) (by positivity : 0 ≤ M*K))
  rw [← slot_smul]
  apply slot_mono _ hwF (hm.const_smul _)
  intro y _
  change w y * F y ≤ M*K * m y
  rw [mul_assoc]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul (hM y) (h y) (abs_nonneg _) hM0

private lemma parts (i : Fin n) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C ≥ 0, ∀ m : V n → ℝ, IsCd 0 m → ∀ F, IsCd 1 F → (∀ x, |F x| ≤ K * m x) →
      ∀ R, (∀ j, slot j m ≤ R) → ∀ j, - slot j (rpd i F) ≤ C * R := by
  have h : IsCd 1 (spotSq (n := n) 0) := (isCd_spotSq _).of_le (by simp)
  have w : CCpt (rDiv i (spotSq 0)) := ⟨(annular_spotSq _).rDiv i, h.rDiv i (by simp)⟩
  obtain ⟨C, hC, t⟩ := test w K hK
  refine ⟨C, hC, fun m hm F hF hFm R hR j => ?_⟩
  rw [← zero_add j, ← slot_recenter, ← rpd_recenter]
  have e : slot 0 (rpd i (recenter j F)) = - cInt (rDiv i (spotSq 0) • recenter j F) :=
    cInt_ibp i (ContinuousLinearMap.mul ℝ ℝ).flip (hF.recenter j) h
      (.inr (annular_spotSq _))
  rw [e, neg_neg]
  apply t _ (hm.recenter j) _ (hF.recenter j).down (fun _ => hFm _)
  intro k
  rw [slot_recenter]
  exact hR _

theorem balance (n : ℕ) (K d : ℝ) (hK : 0 ≤ K) (hd : 0 < d) :
    ∃ θ, Balance n K θ d := by
  choose C hC h using (fun i : Fin n => parts i K hK)
  let S := ∑ i, C i
  have hp : 0 < d+S := add_pos_of_pos_of_nonneg hd (Finset.sum_nonneg fun i _ => hC i)
  refine ⟨d+S, ?_⟩
  intro m hm e he J hJ hb hdiv R hR j
  let M := ⨆ i, slot i m
  have hM (i) : slot i m ≤ M := le_ciSup hm.bddAbove i
  apply le_trans (mul_le_mul_of_nonneg_left (hM j) hd.le)
  rw [← add_le_add_iff_right (S*M), ← add_mul, ← le_div_iff₀' hp]
  refine ciSup_le fun k => (le_div_iff₀' hp).mpr ?_
  have hr (i) : IsCd 0 (rpd i (J i)) := (hJ i).rpd i (by simp)
  have hrs := IsCd.sum (t := Finset.univ) (fun i _ => hr i)
  have hpde : slot k (∑ i, rpd i (J i) + (d+S) • m) ≤ R := by
    refine (slot_mono k (hrs.add (hm.cd.const_smul _)) he ?_).trans (hR k)
    intro x hx
    rw [Pi.add_apply, Finset.sum_apply]
    exact hdiv x hx
  rw [slot_add _ hrs (hm.cd.const_smul _), slot_sum _ hr, slot_smul] at hpde
  have hbnd : - ∑ i, slot k (rpd i (J i)) ≤ S * M := by
    unfold S
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => h i _ hm.cd _ (hJ i) (hb i) M hM k
  linarith only [hpde, hbnd]

lemma Balance.zero {K θ : ℝ} (h : Balance n K θ 1) {m : V n → ℝ} (hm : Hot m)
    (J : Fin n → V n → ℝ) (hJ : ∀ i, IsCd 1 (J i)) (hb : ∀ i x, |J i x| ≤ K * m x)
    (hd : ∀ x, x ≠ 0 → ∑ i, rpd i (J i) x + θ * m x ≤ 0) :
    ∀ x, m x = 0 := by
  apply hm.eq_zero
  intro k
  rw [← one_mul (slot k _)]
  exact h hm IsCd.zero J hJ hb hd (fun i => by rw [slot, smul_zero, cInt_zero]) k

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : V n → E}

lemma Good.hot {k : ℕ} (hu : Good 0 k u) : Hot (fun x => ‖u x‖ ^ 2) := by
  obtain ⟨M, h⟩ := hu.tame.bdd
  exact ⟨hu.isCd.down.norm_sq, fun _ => sq_nonneg _,
    _, fun x => pow_le_pow_left₀ (norm_nonneg _) (h x) 2⟩

namespace Sys

variable {P : Sys n E} {b : Pairing E} {A : V n → Endo E}

lemma Sound.flux_cd (h : P.Sound b 1) (hu : Good 0 1 u) (i : Fin n) :
    IsCd 1 (P.flux b u i) :=
  ⟨by simp [Sys.flux, hu.az], fun hx => by simpa using (h.flux hu.tame i).cd hx⟩

open Micro

theorem low [FiniteDimensional ℝ E] (h : P.Sound b 1) (hA : UPos b A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in atTop, ∀ u : V n → E, Good 0 1 u →
      ∀ R, LocBall 1 ((P.shift A a).op u) R → LocBall 1 u (ε * R) := by
  obtain ⟨K, hK, hf⟩ := h.flux_bound
  let d := ((frameCost E ^ 2 + 1) / ε ^ 2)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨θ, hb⟩ := balance n K d hK hd
  filter_upwards [h.coerce hA θ] with a ha u hu R hr
  have hm := hb hu.hot hr.isCd.norm_sq (P.flux b u) (h.flux_cd hu) (hf u)
    (fun x hx => ha u x hx hu.d) hr.cInt_l2
  apply loc_of_cInt_l2 hu.isCd.down (mul_nonneg hε.le hr.nonneg)
  intro k
  refine le_of_mul_le_mul_left ((hm k).trans ?_) hd
  unfold d
  rw [mul_pow, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity : ε ^ 2 ≠ 0)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

end Sys

/-! ## Cutting currents to an outgoing region -/

/-- We solve outbound on the region of nonnegative `lat`. -/
structure Reach (n : ℕ) where
  lat : V n → ℝ
  tame {k : ℕ} : Tame k lat

namespace Reach

variable (r : Reach n)

/-- Covector normal to the levels of physical time `rad * lat`. -/
def e (y : V n) : V n := fun i => rpd i r.lat y + r.lat y * dir y i

lemma tame_e {k : ℕ} : Tame k r.e :=
  Tame.pi fun i => ((r.tame (k := k + 1)).D i).add (r.tame.mul (Tame.dir.val i))

def Keeps {α : Type} [Zero α] (v : V n → α) : Prop :=
  ∀ x, r.lat x < 0 → v x = 0

def part {α : Type} [Zero α] (v : V n → α) (x : V n) :=
  if 0 < r.lat x then v x else 0

variable {x : V n}

lemma ct (hx : x ≠ 0) : ContinuousAt r.lat x := (r.tame (k := 0)).ct hx

section
variable {α : Type} [Zero α] {v : V n → α}

lemma part_pos (hx : x ≠ 0) (hp : 0 < r.lat x) : r.part v =ᶠ[𝓝 x] v :=
  ((r.ct hx).eventually (lt_mem_nhds hp)).mono fun _ h => ite_eq_left h

lemma part_neg (hx : x ≠ 0) (hp : r.lat x < 0) :
    r.part v =ᶠ[𝓝 x] fun _ => 0 :=
  ((r.ct hx).eventually (gt_mem_nhds hp)).mono fun _ h => ite_eq_right h.not_gt

lemma part_ct [TopologicalSpace α] (hx : x ≠ 0) (hc : ContinuousAt v x)
    (h : r.lat x = 0 → v x = 0) : ContinuousAt (r.part v) x := by
  rcases lt_trichotomy (r.lat x) 0 with hl | hl | hl
  · exact continuousAt_const.congr (r.part_neg hx hl).symm
  · have e0 : r.part v x = v x := by simp [part, hl, h hl]
    rw [ContinuousAt, e0]
    intro s hs
    have z := mem_of_mem_nhds hs
    exact (hc.eventually hs).mono fun y hy => by
      unfold part
      split
      · exact hy
      · rwa [← h hl]
  · exact hc.congr (r.part_pos hx hl).symm

end

lemma part_fderiv (hx : x ≠ 0) (hu : DifferentiableAt ℝ u x)
    (h : r.lat x = 0 → u x = 0 ∧ fderiv ℝ u x = 0) :
    HasFDerivAt (r.part u) (r.part (fderiv ℝ u) x) x := by
  rcases lt_trichotomy (r.lat x) 0 with hl | hl | hl
  · rw [part, ite_eq_right hl.not_gt]
    exact (hasFDerivAt_const _ _).congr_of_eventuallyEq (r.part_neg hx hl)
  · have e : r.part u x = 0 := by simp [part, hl]
    have d : HasFDerivAt u (0 : V n →L[ℝ] E) x := by
      rw [← (h hl).2]
      exact hu.hasFDerivAt
    rw [part, ite_eq_right hl.not_gt, ← hasFDerivWithinAt_univ,
      ← Set.union_compl_self {y | 0 < r.lat y}]
    apply HasFDerivWithinAt.union
    · exact d.hasFDerivWithinAt.congr (fun _ hy => ite_eq_left hy) (e.trans (h hl).1.symm)
    · exact (hasFDerivAt_const _ _).hasFDerivWithinAt.congr (fun _ hy => ite_eq_right hy) e
  · rw [part, ite_eq_left hl]
    exact hu.hasFDerivAt.congr_of_eventuallyEq (r.part_pos hx hl)

lemma fderiv_zero (hx : x ≠ 0) (h : ∀ i, rpd i u x = 0) : fderiv ℝ u x = 0 := by
  have h' (i) : pd i u x = 0 :=
    (smul_eq_zero_iff_right (rad_pos_iff.mpr hx).ne').mp (h i)
  ext v
  rw [fderiv_apply_eq_sum_pd]
  simp [h']

lemma cut (hu : IsCd 1 u)
    (hz : ∀ y, y ≠ 0 → r.lat y = 0 → u y = 0 ∧ ∀ i, rpd i u y = 0) :
    IsCd 1 (r.part u) ∧ ∀ i, rpd i (r.part u) = r.part (rpd i u) := by
  have hd {y} (hy : y ≠ 0) :=
    r.part_fderiv hy (hu.differentiableAt hy one_ne_zero) fun h =>
      ⟨(hz _ hy h).1, fderiv_zero hy (hz _ hy h).2⟩
  constructor
  · have hs : IsOpen ({0}ᶜ : Set (V n)) := isOpen_compl_singleton
    have hc : ContDiffOn ℝ (0+1) (r.part u) ({0}ᶜ) := by
      rw [contDiffOn_succ_iff_fderiv_of_isOpen hs, contDiffOn_zero]
      refine ⟨fun _ hy => (hd hy).differentiableAt.differentiableWithinAt,
        by simp, fun y hy => ?_⟩
      have ct := r.part_ct hy ((hu.contDiffAt hy).continuousAt_fderiv one_ne_zero)
        (fun h => fderiv_zero hy (hz y hy h).2)
      exact (ct.congr ((hs.eventually_mem hy).mono fun _ hy =>
        (hd hy).fderiv.symm)).continuousWithinAt
    rw [zero_add] at hc
    exact ⟨by simp [part, hu.at_zero], fun hy => hc.contDiffAt (hs.mem_nhds hy)⟩
  · intro i
    funext y
    by_cases hy : y = 0
    · simp [hy, part]
    rw [rpd, pd, (hd hy).fderiv]
    unfold part
    split
    · rfl
    · simp

lemma hot (hf : Hot f) (hz : ∀ y, y ≠ 0 → r.lat y = 0 → f y = 0) : Hot (r.part f) := by
  constructor
  · exact isCd_zero_iff.mpr ⟨by simp [part, hf.cd.at_zero],
      fun y hy => r.part_ct hy (hf.cd.continuousAt hy) (hz _ hy)⟩
  · intro y; unfold part; split
    · exact hf.nn y
    · exact le_rfl
  · obtain ⟨M, h⟩ := hf.bd
    refine ⟨M, fun y => ?_⟩
    unfold part
    split
    · exact h _
    · exact (hf.nn y).trans (h y)

end Reach

lemma Balance.half {K θ d : ℝ} (h : Balance n K θ d) (r : Reach n)
    {m : V n → ℝ} (hm : Hot m) (h0 : ∀ x, x ≠ 0 → r.lat x = 0 → m x = 0)
    {e : V n → ℝ} (he : IsCd 0 e) (hn : ∀ x, 0 ≤ e x)
    (J : Fin n → V n → ℝ) (hJ : ∀ i, IsCd 1 (J i)) (hb : ∀ i x, |J i x| ≤ K * m x)
    (hz : ∀ i x, x ≠ 0 → r.lat x = 0 → ∀ k, rpd k (J i) x = 0)
    (hd : ∀ x, x ≠ 0 → 0 < r.lat x → ∑ i, rpd i (J i) x + θ * m x ≤ e x)
    {R : ℝ} (hR : ∀ i, slot i e ≤ R) :
    ∀ i, d * slot i (r.part m) ≤ R := by
  have cut (i) := r.cut (hJ i) fun x hx hl =>
    ⟨by simpa [h0 x hx hl] using hb i x, hz i x hx hl⟩
  refine h (r.hot hm h0) he _ (fun i => (cut i).1) ?_ ?_ hR
  · intro i x; unfold Reach.part
    split
    · exact hb i x
    · simp
  · intro x hx
    simp only [(cut _).2]
    by_cases hl : 0 < r.lat x
    · simpa only [Reach.part, ite_eq_left hl] using hd x hx hl
    · simpa only [Reach.part, ite_eq_right hl, mul_zero, Finset.sum_const_zero, add_zero] using hn x

lemma Balance.half_zero {K θ : ℝ} (h : Balance n K θ 1) (r : Reach n)
    {m : V n → ℝ} (hm : Hot m) (h0 : ∀ x, x ≠ 0 → r.lat x = 0 → m x = 0)
    (J : Fin n → V n → ℝ) (hJ : ∀ i, IsCd 1 (J i)) (hb : ∀ i x, |J i x| ≤ K * m x)
    (hz : ∀ i x, x ≠ 0 → r.lat x = 0 → ∀ k, rpd k (J i) x = 0)
    (hd : ∀ x, x ≠ 0 → 0 < r.lat x → ∑ i, rpd i (J i) x + θ * m x ≤ 0)
    (x : V n) (hl : 0 < r.lat x) :
    m x = 0 := by
  have hm' : ∀ i, slot i (r.part m) ≤ 0 := by
    simpa only [one_mul] using h.half r hm h0 IsCd.zero (fun _ => le_rfl)
      J hJ hb hz hd (R := 0) (fun i => by rw [slot, smul_zero, cInt_zero])
  simpa only [Reach.part, ite_eq_left hl] using (r.hot hm h0).eq_zero hm' x

namespace Sys

variable {P : Sys n E} {b : Pairing E} {A : V n → Endo E} {r : Reach n}

private lemma absorb (h : P.Sound b 1) :
    ∃ θ : ℝ, ∀ (r : Reach n) (v : V n → E), Good 0 1 v →
      (∀ x, r.lat x = 0 → v x = 0) →
      (∀ x, x ≠ 0 → 0 < r.lat x →
        ∑ i, rpd i (P.flux b v i) x + θ * ‖v x‖ ^ 2 ≤ 0) →
      ∀ x, 0 < r.lat x → v x = 0 := by
  obtain ⟨K, hK, hf⟩ := h.flux_bound
  obtain ⟨θ, hb⟩ := balance n K 1 hK one_pos
  refine ⟨θ, fun r v hv hz hd x hl => ?_⟩
  have h0 : ∀ i y, y ≠ 0 → r.lat y = 0 → ∀ k, rpd k (P.flux b v i) y = 0 := by
    intro i y hy hl k
    unfold flux
    rw [D_bil hv.d ((h.B i).app hv.tame).d, hz y hl]
    simp
  have := hb.half_zero r hv.hot (fun y _ hl => by simp [hz y hl])
    _ (h.flux_cd hv) (hf v) h0 hd x hl
  simpa using this

theorem no_emission (h : P.Sound b 1) (hA : UPos b A) :
    ∀ᶠ a in atTop, ∀ (r : Reach n) (u : V n → E), Good 0 1 u →
      (∀ x, r.lat x = 0 → u x = 0) →
      (∀ x, x ≠ 0 → 0 < r.lat x → (P.shift A a).op u x = 0) →
      ∀ x, 0 < r.lat x → u x = 0 := by
  obtain ⟨θ, hθ⟩ := absorb h
  filter_upwards [h.coerce hA θ] with a ha r u hu hz he
  exact hθ r u hu hz fun x hx hl => by simpa [he x hx hl] using ha u x hx hu.d

/-- Positive problems respect half-support if the clock symbol is positive.
Use the current of `lat * u` on the region `lat < 0`. The extra term
has favorable sign modulo bounded quadratic errors. -/
theorem support (h : P.Sound b 1) (hA : UPos b A)
    (he : UPos b (fun x => P.symbol x (r.e x))) :
    ∀ᶠ a in atTop, ∀ u, Good 0 1 u →
      r.Keeps ((P.shift A a).op u) → r.Keeps u := by
  obtain ⟨θ, hθ⟩ := absorb h
  obtain ⟨M, hM⟩ := (h.symbol Tame.dir).bdd
  let K := ‖b‖ * M
  filter_upwards [h.coerce hA (θ + 2*K)] with a ha u hu heq
  let v x := r.lat x • u x
  let s : Reach n := ⟨fun x => -r.lat x, r.tame.neg⟩
  suffices hv : ∀ x, 0 < s.lat x → v x = 0 by
    exact fun x hl => (smul_eq_zero_iff_right hl.ne).mp (hv _ (neg_pos.mpr hl))
  refine hθ s v (hu.smul r.tame) (fun x hl => ?_) ?_
  · simp [v, neg_eq_zero.mp (hl : -r.lat x = 0)]
  intro x hx hl
  have hx' : r.lat x < 0 := neg_pos.mp hl
  have dt := r.tame (k := 1)
  have jd (i) : rpd i (P.flux b v i) x =
      r.lat x ^ 2 * rpd i (P.flux b u i) x +
      2 * r.lat x * (r.e x i * P.flux b u i x) -
      2 * r.lat x ^ 2 * (dir x i * P.flux b u i x) := by
    have eq : P.flux b v i = fun y => r.lat y * r.lat y * P.flux b u i y := by
      funext y
      simp [flux, v, mul_assoc]
    rw [eq, D_mul (dt.mul dt).d (h.flux hu.tame i).d, D_mul dt.d dt.d]
    rw [Reach.e]
    ring
  have q : 0 ≤ b (u x) (P.symbol x (r.e x) (u x)) := by
    obtain ⟨c, hc, hp⟩ := he
    exact le_trans (by positivity) (hp x hx _)
  have q' : -b (u x) (P.symbol x (dir x) (u x)) ≤ K * ‖u x‖ ^ 2 :=
    (neg_le_abs _).trans ((quad_bound ..).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM x) (norm_nonneg b)) (sq_nonneg _)))
  have est := ha u x hx hu.d
  rw [heq x hx', norm_zero, zero_pow (by decide)] at est
  simp only [jd, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← symbol_flux]
  dsimp only [v]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith only [mul_nonpos_of_nonpos_of_nonneg hx'.le q,
    mul_le_mul_of_nonneg_left q' (sq_nonneg (r.lat x)),
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (r.lat x)) est]

end Sys

/-! ## Outgoing tilt

Change weight equivalently to get the sign of the large parameter term
on the indicated side. Extend that term to a positive one globally.
-/

def slack (d : ℝ) : ℝ := Real.exp (-d)

lemma slack_pos (d : ℝ) : 0 < slack d := Real.exp_pos _

lemma slack_tends : Tendsto slack atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero

def safe (d z : ℝ) : ℝ := slack d + z * Real.smoothTransition (4*z / slack d + 2)

lemma safe_cd (d : ℝ) {k : ℕ} : ContDiff ℝ k (safe d) := by
  have h : ContDiff ℝ k Real.smoothTransition := by
    simpa using (Real.smoothTransition.contDiff (n := k))
  exact contDiff_const.add (contDiff_id.mul (h.comp
    (((contDiff_const.mul contDiff_id).div_const _).add contDiff_const)))

lemma safe_pos (d z : ℝ) : 0 < safe d z := by
  unfold safe
  have h := slack_pos d
  by_cases hz : 4*z / slack d ≤ -2
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]
    exact h
  have hl : -(slack d)/2 ≤ z := by
    rw [div_le_iff₀ h] at hz
    linarith
  have := mul_le_mul_of_nonneg_right hl (Real.smoothTransition.nonneg (4*z / slack d + 2))
  linarith [mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (4*z / slack d + 2)) h.le]

lemma safe_eq (d z : ℝ) (hz : -(slack d)/4 ≤ z) : safe d z = slack d + z := by
  have : -1 ≤ 4*z / slack d := (le_div_iff₀ (slack_pos d)).mpr (by linarith)
  rw [safe, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

namespace Reach

variable (r : Reach n) (d a : ℝ) {k : ℕ}

def tilt (x : V n) : ℝ := Real.log (safe d (r.lat x))

lemma tilt_tame : Tame k (r.tilt d) :=
  r.tame.post _ ((safe_cd d).log (fun z => (safe_pos d z).ne'))

lemma safe_tame : Tame k (fun x => safe d (r.lat x)) :=
  r.tame.post _ (safe_cd d)

def hood : Cloak n where
  p x := (Cloak.power a).p x + a * r.tilt d x
  cd hx := ((Cloak.power a).cd hx).add
    (contDiffAt_const.mul ((r.tilt_tame d).cd hx))
  tame {k} i := by
    have h := (Tame.const a).mul (r.tilt_tame d (k := k+1))
    refine (((Cloak.power a).tame i).add (h.D i)).congr ?_
    exact fun _ _ => (D_add (Cloak.power a).dp h.d).symm

lemma same : (r.hood d a).Same (Cloak.power a) :=
  fun _ => ((Tame.const a).mul (r.tilt_tame d)).congr fun _ _ =>
    (add_sub_cancel_left _ _).symm

def aim (x : V n) : V n :=
  (safe d (r.lat x))⁻¹ • (r.e x + slack d • dir x)

lemma aim_tame : Tame k (r.aim d) :=
  (r.tame.post _ ((safe_cd d).inv (fun z => (safe_pos d z).ne'))).smul
    (r.tame_e.add ((Tame.const _).smul Tame.dir))

lemma hood_D (i : Fin n) (x : V n) (hp : 0 ≤ r.lat x) :
    rpd i (r.hood d a).p x = a * r.aim d x i := by
  have hs := slack_pos d
  have eq := safe_eq d (r.lat x) (by linarith)
  have ds : rpd i (fun y => safe d (r.lat y)) x = rpd i r.lat x := by
    by_cases hx : x = 0
    · simp [hx]
    have he : (fun y => safe d (r.lat y)) =ᶠ[𝓝 x] fun y => slack d + r.lat y :=
      ((r.ct hx).eventually (lt_mem_nhds (by linarith : -(slack d)/4 < r.lat x))).mono
        fun y hy => safe_eq d _ (le_of_lt hy)
    rw [rpd_congr i he, D_add (fun _ => differentiableAt_const _)
      (r.tame (k := 1)).d, D_const, zero_add]
  have dt := r.tilt_tame d (k := 1)
  have dc := Tame.const (k := 1) (n := n) a
  change rpd i (fun y => (Cloak.power a).p y + a * r.tilt d y) x = _
  rw [D_add (Cloak.power a).dp (dc.mul dt).d, D_mul dc.d dt.d, D_const,
    zero_mul, zero_add, Cloak.power_D]
  unfold tilt
  rw [D_comp (r.safe_tame d (k := 1)).d (Real.hasDerivAt_log (safe_pos d (r.lat x)).ne'), ds]
  simp only [aim, Pi.smul_apply, Pi.add_apply, smul_eq_mul, e, eq]
  have : 0 < slack d + r.lat x := add_pos_of_pos_of_nonneg hs hp
  field_simp
  ring

variable {r}

lemma Keeps.D (h : r.Keeps u) (i : Fin n) : r.Keeps (rpd i u) := by
  intro x hl
  by_cases hx : x = 0
  · simp [hx]
  have e : u =ᶠ[𝓝 x] fun _ => 0 :=
    ((r.ct hx).eventually (gt_mem_nhds hl)).mono (fun y hy => h y hy)
  rw [rpd_congr i e, D_const]

lemma Keeps.peel (h : r.Keeps u) (L : Cloak n) : r.Keeps (L.peel u) :=
  fun x hl => L.peel_ker.mpr (h x hl)

lemma Keeps.lift (h : r.Keeps u) (L : Cloak n) : r.Keeps (L.peel.symm u) :=
  fun x hl => L.lift_ker.mpr (h x hl)

end Reach

namespace Sys

variable (P : Sys n E) (r : Reach n)

lemma symbol_smul (x : V n) (c : ℝ) (ζ : V n) :
    P.symbol x (c • ζ) = c • P.symbol x ζ := by
  simp only [symbol, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

lemma symbol_add (x ζ ξ : V n) :
    P.symbol x (ζ + ξ) = P.symbol x ζ + P.symbol x ξ := by
  simp only [symbol, Pi.add_apply, add_smul, Finset.sum_add_distrib]

def Time (b : Pairing E) : Prop := UPos b (fun x => P.symbol x (r.e x))

def target (d : ℝ) (x : V n) := P.symbol x (r.aim d x)

variable {P r} {b : Pairing E}

lemma Sound.target_pos {k : ℕ} (h : P.Sound b k) (hp : P.Time r b) :
    ∀ᶠ d in atTop, UPos b (P.target r d) := by
  obtain ⟨c, hc, he⟩ := hp
  obtain ⟨K, hK⟩ := (h.symbol Tame.dir).bdd
  have ht := slack_tends.mul_const (‖b‖*K)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hc))] with d hd
  obtain ⟨M, hM⟩ := (r.safe_tame d (k := 0)).bdd
  have hM' x := (le_abs_self _).trans (hM x)
  have hM0 := (safe_pos _ _).trans_le (hM' 0)
  refine ⟨M⁻¹ * (c/2), by positivity, fun x hx v => ?_⟩
  unfold target Reach.aim
  rw [P.symbol_smul, P.symbol_add, P.symbol_smul]
  simp only [smul_apply, add_apply, map_smul, map_add, smul_eq_mul]
  rw [mul_assoc]
  refine mul_le_mul (inv_anti₀ (safe_pos d _) (hM' x)) ?_ (by positivity)
    (inv_nonneg.mpr (safe_pos d _).le)
  have q : - b v (P.symbol x (dir x) v) ≤ ‖b‖*K * ‖v‖ ^ 2 :=
    (neg_le_abs _).trans ((quad_bound ..).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg b)) (sq_nonneg _)))
  change slack d * (‖b‖*K) < c/2 at hd
  linarith only [he x hx v, mul_le_mul_of_nonneg_left q (slack_pos d).le,
    mul_le_mul_of_nonneg_right hd.le (sq_nonneg ‖v‖)]

lemma peel_op (P : Sys n E) {d a : ℝ} (hu : Good (r.hood d a) 1 u) (x : V n)
    (h : 0 ≤ r.lat x ∨ u x = 0) :
    (r.hood d a).peel (P.op u) x =
      (P.shift (P.target r d) a).op ((r.hood d a).peel u) x := by
  rw [P.conjugate hu.peel.d, op_shift]
  rcases h with h | h
  · rw [show (fun i => rpd i (r.hood d a).p x) = a • r.aim d x from
      funext (fun i => r.hood_D d a i x h), P.symbol_smul]
    rfl
  · rw [(r.hood d a).peel_ker.mpr h, map_zero, map_zero, smul_zero]

lemma peel_eq (P : Sys n E) {d a : ℝ} (hu : Good (r.hood d a) 1 u) (hs : r.Keeps u) :
    (r.hood d a).peel (P.op u) =
      (P.shift (P.target r d) a).op ((r.hood d a).peel u) :=
  funext fun x => P.peel_op hu x ((le_or_gt 0 (r.lat x)).imp id (hs x))

/-- Homogeneous uniqueness from zero launch data on that side. -/
theorem Sound.no_out (h : P.Sound b 1) (hp : P.Time r b) :
    ∀ᶠ a in atTop, ∀ u, Good (Cloak.power a) 1 u →
      (∀ x, r.lat x = 0 → u x = 0) →
      (∀ x, x ≠ 0 → 0 < r.lat x → P.op u x = 0) →
      ∀ x, 0 < r.lat x → u x = 0 := by
  obtain ⟨d, hd⟩ := (h.target_pos hp).exists
  filter_upwards [no_emission h hd] with a ha u hu hz he x hl
  have hg := hu.same (r.same d a).symm
  apply (r.hood d a).peel_ker.mp
  refine ha r _ (Good.plain.mpr hg) (fun y hy => (r.hood d a).peel_ker.mpr (hz y hy)) ?_ x hl
  intro y hy hl
  rw [← P.peel_op hg y (.inl hl.le)]
  exact (r.hood d a).peel_ker.mpr (he y hy hl)

/-- No homogeneous solution supported outbound. -/
theorem Sound.no_kept (h : P.Sound b 1) (hp : P.Time r b) :
    ∀ᶠ a in atTop, ∀ u, Good (Cloak.power a) 1 u → r.Keeps u → P.op u = 0 → u = 0 := by
  obtain ⟨d, hd⟩ := (h.target_pos hp).exists
  filter_upwards [no_emission h hd] with a ha u hu hs he
  have hg := hu.same (r.same d a).symm
  have e := P.peel_eq hg hs
  rw [he, map_zero] at e
  exact funext fun x => (r.hood d a).peel_ker.mp
    (ha ⟨_, Tame.const 1⟩ _ (Good.plain.mpr hg)
      (fun _ hy => (one_ne_zero hy).elim)
      (fun y _ _ => congrFun e.symm y) x one_pos)

end Sys

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.Causal
