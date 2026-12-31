module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Average
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.Ric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Base
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Collocation grids for spherical linear response

V.C6 radial argument, using a single temporal frequency (real pairs)
and an angular polynomial degree bound. At fixed time and radius, a
tensor with finite angular dependence is recorded by sampling finitely
many components in angular frames.

We use two metric grids, regular and singular. Their function spaces
have different algebraic conditions from the radial gauge splitting.
Besides representing metrics, they also test the chosen evolution rows
of Einstein. A third, scalar, grid is for gas variables.

* `spin`, `Wave` real pair formalism.
* `Grid` general row collocation on an angular polynomial space.
  In a real pair `scan` samples both sheets and `dval` reads in any frame.
* `RG` and `SG` the two metric grids, with `Framed` condition including
  the tensor law under changes of frame at one angular point.
  `FG` the scalar grid.
* `draw` decoder on the metric grid data `Mv`. `pick` tester for equations.
* `Model` product metric in a frame chart. `decode` dresses radial `Mv`
  data into chart metric perturbations. `low` is the lower-order radial
  operator in Ricci. Smooth-family lemma, indicial calculation, splitting
  including radial principal symbol.
* Appendix: polar retraction and compact control on angular frames.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Two-sheet algebra -/

abbrev Duo (E : Type*) := Fin 2 → E

variable {E F P : Type} {k : ℕ∞ω}

section
open Cyl

variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

def J : Duo E →ₗ[ℝ] Duo E := cscale Complex.I

def spin (t : ℝ) : Duo E →ₗ[ℝ] Duo E := cscale (Circle.exp t)

lemma J_sq (u : Duo E) : J (J u) = -u := by
  rw [J, ← cscale_mul, Complex.I_mul_I]
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using cscale_real (-1) u

lemma J_zero (u : Duo E) : J u 0 = -u 1 := by simp [J, cscale_fst]

lemma J_one (u : Duo E) : J u 1 = u 0 := by simp [J, cscale_snd]

lemma map_J (L : E →ₗ[ℝ] F) (u : Duo E) (i) :
    L (J u i) = J (fun j => L (u j)) i := map_cscale ..

lemma map_spin (L : E →ₗ[ℝ] F) (t : ℝ) (u : Duo E) (i) :
    L (spin t u i) = spin t (fun j => L (u j)) i := map_cscale ..

lemma spin_eval (t : ℝ) (u : Duo (P → E)) (i : Fin 2) (x : P) :
    spin t u i x = spin t (fun j => u j x) i := cscale_eval ..

lemma spin_sum (t : ℝ) (u : Duo E) (i) :
    spin t u i = ∑ j, cscaleMat (Circle.exp t) i j • u j := cscale_apply ..

lemma spin_zero (u : Duo E) : spin 0 u = u := by simp [spin]

lemma spin_add (t s : ℝ) (u : Duo E) : spin (t+s) u = spin t (spin s u) := by
  rw [spin, Circle.exp_add, Circle.coe_mul, cscale_mul]; rfl

lemma spin_period (t : ℝ) :
    spin (E := E) (t + 2 * Real.pi) = spin t := by
  simp [spin, Circle.exp_add]

lemma spin_eq (t : ℝ) (u : Duo E) :
    spin t u = Real.cos t • u + Real.sin t • J u := by
  rw [spin, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cscale_add, cscale_mul, cscale_real, cscale_real]; rfl

lemma spin_cos (t : ℝ) (u : Duo E) :
    (2 * Real.cos t) • u = spin (-t) u + spin t u := by
  rw [spin_eq, spin_eq, Real.cos_neg, Real.sin_neg, neg_smul, mul_smul, two_smul,
    add_add_add_comm, neg_add_cancel, add_zero]

end

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma norm_J_le (u : Duo E) : ‖J u‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simpa only [J_zero, norm_neg] using norm_le_pi_norm u 1
  · simpa only [J_one] using norm_le_pi_norm u 0

lemma norm_spin_le (t : ℝ) (u : Duo E) : ‖spin t u‖ ≤ 2 * ‖u‖ := by
  rw [spin_eq, two_mul]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
    ((mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans (norm_J_le u))

def JL : Duo E →L[ℝ] Duo E :=
  J.mkContinuous 1 fun u => by rw [one_mul]; exact norm_J_le u

def spinL (t : ℝ) : Duo E →L[ℝ] Duo E :=
  (spin (E := E) t).mkContinuous 2 fun u => norm_spin_le t u

lemma JL_apply (u : Duo E) : JL u = J u := rfl
lemma spinL_apply (t) (u : Duo E) : spinL t u = spin t u := rfl

lemma cd_spinL : ContDiff ℝ k (spinL (E := E)) := by
  rw [show spinL (E := E) = fun t => Real.cos t • ContinuousLinearMap.id ℝ (Duo E) +
      Real.sin t • JL from funext fun t => ContinuousLinearMap.ext fun u => spin_eq t u]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

lemma cd_spin [NormedAddCommGroup P] [NormedSpace ℝ P] {t : P → ℝ} {f : P → Duo E} {x : P}
    (ht : ContDiffAt ℝ k t x) (hf : ContDiffAt ℝ k f x) :
    ContDiffAt ℝ k (fun y => spin (t y) (f y)) x :=
  ((cd_spinL (E := E)).contDiffAt.comp x ht).clm_apply hf

lemma deriv_spin (t : ℝ) (u : Duo E) :
    HasDerivAt (fun s => spin s u) (J (spin t u)) t := by
  simp_rw [spin_eq, map_add, map_smul, J_sq, smul_neg, ← neg_smul]
  rw [add_comm]
  exact ((Real.hasDerivAt_cos t).smul_const u).add ((Real.hasDerivAt_sin t).smul_const _)

lemma deriv_spin_zero (w : ℝ) (u : Duo E) :
    HasDerivAt (fun s => spin (w*s) u) (w • J u) 0 := by
  have h := (deriv_spin (w*0) u).scomp 0 ((hasDerivAt_id' (0:ℝ)).const_mul w)
  rwa [mul_zero, spin_zero, mul_one] at h

end

def spinPhase (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Phase (Duo E) where
  R := spinL
  cont := (cd_spinL (k := 1)).continuous
  zero := spin_zero
  add := spin_add
  period t := ContinuousLinearMap.ext fun _ => by rw [spinL_apply, spin_period]; rfl
  cos := spin_cos

section
open Render

variable [AddCommGroup E] [Module ℝ E] [Dilate E]
variable [AddCommGroup F] [Module ℝ F] [Dilate F]

/-- Homogeneous wave on a pair of normalized fields. -/
def Wave (w : ℝ) (u : Duo E) : Prop :=
  ∀ (t : ℝ) (i : Fin 2), dilate (Real.exp t) (u i) = spin (w*t) u i

variable {w : ℝ} {u v : Duo E}

lemma Wave.twist (hu : Wave w u) (p : ℕ) :
    LoopTwist p (Circle.exp (w * (p * Real.log 2))) u := by
  intro i
  have h := hu (p * Real.log 2) i
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)] at h
  rw [scroll, zpow_natCast]; exact h

lemma wave_zero_iff : Wave 0 u ↔ ∀ i, IsCSS (u i) := by
  simp only [Wave, zero_mul, spin_zero]
  exact ⟨fun h i a ha => by rw [← Real.exp_log ha, h], fun h t i => h i _ (Real.exp_pos _)⟩

lemma Wave.zero : Wave w (0 : Duo E) := by intro t i; rw [map_zero]; exact map_zero _

lemma Wave.add (hu : Wave w u) (hv : Wave w v) : Wave w (u+v) := by
  intro t i; rw [Pi.add_apply, map_add, hu, hv, map_add]; rfl

lemma Wave.sub (hu : Wave w u) (hv : Wave w v) : Wave w (u-v) := by
  intro t i; rw [Pi.sub_apply, map_sub, hu, hv, map_sub]; rfl

lemma Wave.smul (hu : Wave w u) (c : ℝ) : Wave w (c • u) := by
  intro t i; rw [Pi.smul_apply, map_smul, hu, map_smul]; rfl

lemma Wave.map (hu : Wave w u) (L : E →ₗ[ℝ] F)
    (h : ∀ a : ℝ, 0 < a → ∀ i, dilate a (L (u i)) = L (dilate a (u i))) :
    Wave w (fun i => L (u i)) := by
  intro t i; rw [h _ (Real.exp_pos _), hu, map_spin]

lemma wave_prod {z : Duo (E × F)} :
    Wave w z ↔ Wave w (fun i => (z i).1) ∧ Wave w (fun i => (z i).2) := by
  constructor
  · exact fun h => ⟨h.map (LinearMap.fst ..) (by intros; rfl),
      h.map (LinearMap.snd ..) (by intros; rfl)⟩
  · rintro ⟨h,g⟩ t i
    exact Prod.ext ((h t i).trans (map_spin (LinearMap.fst ..) _ z i).symm)
      ((g t i).trans (map_spin (LinearMap.snd ..) _ z i).symm)

omit [Dilate E] in
lemma wave_field {n : ℕ} {f : Duo (V n → E)} :
    Wave w f ↔ ∀ t i x, f i (Real.exp t • x) = spin (w*t) (fun j => f j x) i := by
  simp only [Wave, funext_iff, dilate_apply, spin_eval]

omit [Dilate E] in
lemma Wave.eval {n : ℕ} {f : Duo (V n → E)} (h : Wave w f) (t : ℝ) (i x) :
    f i (Real.exp t • x) = spin (w*t) (fun j => f j x) i :=
  wave_field.mp h t i x

end

/-! ## Frames and allowed slots -/

lemma angBlock_col (a : Mat 2 2) {i : Ix} (hi : ¬Ang i) (j) :
    angBlock a j i = kd j i := by
  have : i = 0 ∨ i = 1 := (ang_cases i).imp_right fun h => h.resolve_right hi
  rcases this with rfl | rfl <;> fin_cases j <;> rfl

lemma rel_isRoll {g h : SO} (e : SO.ang g = SO.ang h) :
    IsRoll (angBlock (SO.rel g h)) where
  ortho := by rw [transpose_angBlock, ← angBlock_mul, SO.ortho_rel e, angBlock_one]
  col hi := angBlock_col _ hi
  row {i} hi j := by
    change (angBlock (SO.rel g h))ᵀ j i = _
    rw [transpose_angBlock]
    exact angBlock_col _ hi j

lemma Orb.pull_angBlock {u : M} (hu : Orb u) (a : Mat 2 2) : Orb (pull u (angBlock a)) := by
  have row {i : Ix} (hi : ¬Ang i) (h : ∀ k, u i k = 0) (j) : pull u (angBlock a) i j = 0 := by
    simp [pull, Matrix.mul_apply, angBlock_col a hi, kd, ite_mul, h]
  exact ⟨⟨hu.symm.pull _, row not_ang1 hu.row⟩, row not_ang0 hu.row0⟩

/-- Allowed components of a symmetric tensor in angular frames. -/
structure Framed (m : ℕ) (u : SO → M) : Prop where
  poly : APoly m u
  rel {g h} : SO.ang g = SO.ang h → pull (u g) (angBlock (SO.rel g h)) = u h
  symm g : (u g).IsSymm

variable {m : ℕ}

namespace Framed
variable {u v : SO → M}

lemma zero : Framed m 0 :=
  ⟨IsPoly.const 0, fun _ => zero_pull _, fun _ => Matrix.isSymm_zero⟩

lemma add (hu : Framed m u) (hv : Framed m v) : Framed m (fun g => u g + v g) :=
  ⟨hu.poly.add hv.poly, fun e => by rw [add_pull, hu.rel e, hv.rel e],
    fun g => (hu.symm g).add (hv.symm g)⟩

lemma smul (hu : Framed m u) (c : ℝ) : Framed m (fun g => c • u g) :=
  ⟨hu.poly.const_smul _, fun e => by rw [smul_pull, hu.rel e],
    fun g => (hu.symm g).smul c⟩

protected lemma regrow (hu : Framed m u) : Framed m (fun g => regrow (u g)) :=
  ⟨hu.poly.map regrow.toLinearMap, fun e => by rw [← (rel_isRoll e).regrow_pull, hu.rel e],
    fun _ => (regrow_reg _).symm⟩

protected lemma tf (hu : Framed m u) : Framed m (fun g => tf (u g)) :=
  ⟨hu.poly.map tf.toLinearMap, fun e => by rw [← (rel_isRoll e).tf_pull (hu.symm _), hu.rel e],
    fun _ => (tf_sing (hu.symm _)).symm⟩

lemma trace (hu : Framed m u) : Framed m (fun g => circle (tr (u g))) :=
  ⟨(hu.poly.map tr.toLinearMap).map circle.toLinearMap, fun e => by
    rw [(rel_isRoll e).circle_pull, ← hu.rel e, (rel_isRoll e).tr_pull],
    fun _ => (circle_reg _).symm⟩

end Framed

/-! ## Grid calculus -/

structure Grid (m : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  size : ℕ
  atRow : Fin size → SO
  test : Fin size → E →L[ℝ] ℝ
  val : SO → V size →L[ℝ] E
  allowed : (SO → E) → Prop
  test_le i u : ‖test i u‖ ≤ ‖u‖
  poly {u} : allowed u → APoly m u
  law v : allowed (fun g => val g v)
  val_at i v : test i (val (atRow i) v) = v i
  recovers {u} : allowed u → ∀ g, val g (fun i => test i (u (atRow i))) = u g

namespace Grid
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : Grid m E)
variable [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P}

abbrev Rows := V G.size

lemma cd_val {g : P → SO} (hg : ContDiffAt ℝ k (fun y => (g y).1) x) :
    ContDiffAt ℝ k (fun y => G.val (g y)) x :=
  cd_clm fun v => (G.poly (G.law v)).contDiffAt fun _ => hg.matrix_elem _ _

def sample : (SO → E) →ₗ[ℝ] G.Rows where
  toFun u i := G.test i (u (G.atRow i))
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' _ _ := funext fun _ => map_smul ..

lemma sample_apply (u : SO → E) (i) : G.sample u i = G.test i (u (G.atRow i)) := rfl

lemma sample_val (v : G.Rows) : G.sample (fun g => G.val g v) = v :=
  funext fun i => G.val_at i v

lemma val_sample {u : SO → E} (hu : G.allowed u) (g) : G.val g (G.sample u) = u g :=
  G.recovers hu g

lemma norm_sample {u : SO → E} {c : ℝ} (h : ∀ g, ‖u g‖ ≤ c) : ‖G.sample u‖ ≤ c :=
  (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (h 1))).mpr fun i => (G.test_le i _).trans (h _)

lemma norm_le {v : G.Rows} {c : ℝ} (h : ∀ g, ‖G.val g v‖ ≤ c) : ‖v‖ ≤ c := by
  rw [← G.sample_val v]
  exact G.norm_sample h

lemma cd_sample {f : P → SO → E} (h : ∀ g, ContDiffAt ℝ k (fun y => f y g) x) :
    ContDiffAt ℝ k (fun y => G.sample (f y)) x :=
  contDiffAt_pi.mpr fun i => contDiffAt_const.clm_apply (h (G.atRow i))

lemma poly_val (v : G.Rows) : APoly m (fun g => G.val g v) := G.poly (G.law v)

lemma poly_decoder : APoly m G.val := by
  apply IsPoly.of_map (fun v : G.Rows => (ContinuousLinearMap.apply ℝ E v).toLinearMap)
  · exact G.poly_val
  · exact fun _ _ h => ContinuousLinearMap.ext h

lemma continuous_val : Continuous G.val := G.poly_decoder.continuous rotCoord_continuous

def dval (g : SO) : Duo G.Rows →L[ℝ] Duo E :=
  ContinuousLinearMap.pi fun i => (G.val g).comp (ContinuousLinearMap.proj i)

lemma dval_apply (g) (v : Duo G.Rows) (i) : G.dval g v i = G.val g (v i) := rfl

lemma dval_J (g) (v : Duo G.Rows) : G.dval g (J v) = J (G.dval g v) :=
  funext (map_J (G.val g).toLinearMap v)

lemma dval_spin (t) (g) (v : Duo G.Rows) : G.dval g (spin t v) = spin t (G.dval g v) :=
  funext (map_spin (G.val g).toLinearMap t v)

lemma cd_dval {g : P → SO} (hg : ContDiffAt ℝ k (fun y => (g y).1) x) :
    ContDiffAt ℝ k (fun y => G.dval (g y)) x :=
  cd_clm fun _ => contDiffAt_pi.mpr fun _ => (G.cd_val hg).clm_apply contDiffAt_const

lemma continuous_dval : Continuous G.dval := by
  apply IsPoly.continuous (n := m) _ rotCoord_continuous
  apply IsPoly.of_map (fun v : Duo G.Rows => (ContinuousLinearMap.apply ℝ (Duo E) v).toLinearMap)
  · exact fun v => IsPoly.pi fun i => G.poly_val (v i)
  · exact fun _ _ h => ContinuousLinearMap.ext h

def scan : (SO → Duo E) →ₗ[ℝ] Duo G.Rows where
  toFun u i := G.sample (fun g => u g i)
  map_add' u v := funext fun i => map_add G.sample (fun g => u g i) (fun g => v g i)
  map_smul' c u := funext fun i => map_smul G.sample c (fun g => u g i)

lemma scan_apply (u : SO → Duo E) (i) : G.scan u i = G.sample (fun g => u g i) := rfl

lemma scan_dval (v : Duo G.Rows) : G.scan (fun g => G.dval g v) = v :=
  funext fun i => G.sample_val (v i)

lemma dval_scan {u : SO → Duo E} (hu : ∀ i, G.allowed (fun g => u g i)) (g) :
    G.dval g (G.scan u) = u g := funext fun i => G.recovers (hu i) g

lemma norm_scan {u : SO → Duo E} {c : ℝ} (h : ∀ g, ‖u g‖ ≤ c) : ‖G.scan u‖ ≤ c :=
  (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (h 1))).mpr fun i =>
    G.norm_sample (u := fun g => u g i) fun g => (norm_le_pi_norm (u g) i).trans (h g)

lemma cd_scan {f : P → SO → Duo E} (h : ∀ g, ContDiffAt ℝ k (fun y => f y g) x) :
    ContDiffAt ℝ k (fun y => G.scan (f y)) x :=
  contDiffAt_pi.mpr fun i => G.cd_sample fun g => contDiffAt_pi.mp (h g) i

lemma deriv_scan {f : ℝ → SO → Duo E} {f' : SO → Duo E} {x : ℝ}
    (h : ∀ g, HasDerivAt (fun y => f y g) (f' g) x) :
    HasDerivAt (fun y => G.scan (f y)) (G.scan f') x :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    (G.test j).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_pi.mp (h _) i)

/-! ## Existence and choice -/

lemma exists_grid {ι : Type} [FiniteDimensional ℝ E] (S : Submodule ℝ (SO → E))
    (test : ι → E →L[ℝ] ℝ)
    (h : S ≤ polySpace rotCoord m E)
    (hi : ∀ u, (∀ i, test i u = 0) → u = 0)
    (hb : ∀ i u, ‖test i u‖ ≤ ‖u‖) :
    ∃ G : Grid m E, (∀ u, G.allowed u ↔ u ∈ S) ∧ (∀ j, ∃ i, G.test j = test i) := by
  have := Submodule.finiteDimensional_of_le h
  obtain ⟨C⟩ : Nonempty (Collocation S (fun i => (test i).toLinearMap)) :=
    Collocation.nonempty hi
  let val (g : SO) := clm (fun v => C.interp v g) (by
    constructor
    · intro a b; simp only [Collocation.interp, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    · intro a b; simp only [Collocation.interp, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum])
  exact ⟨{
    size := C.size
    atRow := C.point
    test := fun i => test (C.label i)
    val := val
    allowed := fun u => u ∈ S
    test_le := fun _ => hb _
    poly := fun hu => h hu
    law := C.interp_mem
    val_at := fun i v => congrFun (C.sample_interp v) i
    recovers := fun h g => congrFun (C.interp_sample h) g
  }, fun _ => Iff.rfl, fun _ => ⟨_, rfl⟩⟩

end Grid

lemma exists_fgrid (m : ℕ) :
    ∃ G : Grid m ℝ, (∀ u, G.allowed u ↔ APoly m u) ∧ (∀ j u, G.test j u = u) := by
  obtain ⟨G, h, t⟩ := Grid.exists_grid (polySpace rotCoord m ℝ)
    (fun _ : Unit => ContinuousLinearMap.id ..) le_rfl (fun _ h => h ()) (fun _ _ => le_rfl)
  refine ⟨G, h, fun j u => ?_⟩
  obtain ⟨_,e⟩ := t j
  rw [e]; rfl

private lemma exists_slot (m : ℕ) (P : M → Prop) (z : P 0)
    (a : ∀ {u v}, P u → P v → P (u+v)) (s : ∀ {u}, P u → ∀ c : ℝ, P (c • u)) :
    ∃ G : Grid m M, ∀ u, G.allowed u ↔ Framed m u ∧ ∀ g, P (u g) := by
  let S : Submodule ℝ (SO → M) :=
    { carrier := {u | Framed m u ∧ ∀ g, P (u g)}
      zero_mem' := ⟨.zero, fun _ => z⟩
      add_mem' := fun h k => ⟨h.1.add k.1, fun _ => a (h.2 _) (k.2 _)⟩
      smul_mem' := fun c _ h => ⟨h.1.smul _, fun _ => s (h.2 _) c⟩ }
  obtain ⟨G,h,_⟩ := Grid.exists_grid (m := m) S (fun i : Ix × Ix =>
    (Matrix.entryLinearMap ℝ ℝ i.1 i.2).toContinuousLinearMap)
    (fun _ h => h.1.poly)
    (fun _ h => Matrix.ext fun i j => h (i,j))
    (fun _ _ => entry_le ..)
  exact ⟨G,h⟩

lemma exists_rgrid (m : ℕ) :
    ∃ G : Grid m M, ∀ u, G.allowed u ↔ Framed m u ∧ ∀ g, Reg (u g) :=
  exists_slot m Reg Reg.zero Reg.add Reg.smul

lemma exists_sgrid (m : ℕ) :
    ∃ G : Grid m M, ∀ u, G.allowed u ↔ Framed m u ∧ ∀ g, Sing (u g) :=
  exists_slot m Sing Sing.zero Sing.add Sing.smul

/-- Regular grid. -/
@[no_expose] def RG (m : ℕ) : Grid m M := (exists_rgrid m).choose

/-- Singular grid. -/
@[no_expose] def SG (m : ℕ) : Grid m M := (exists_sgrid m).choose

/-- Scalar grid. -/
@[no_expose] def FG (m : ℕ) : Grid m ℝ := (exists_fgrid m).choose

lemma RG_iff {u} : (RG m).allowed u ↔ Framed m u ∧ ∀ g, Reg (u g) := by
  rw [RG]; exact (exists_rgrid m).choose_spec u

lemma SG_iff {u} : (SG m).allowed u ↔ Framed m u ∧ ∀ g, Sing (u g) := by
  rw [SG]; exact (exists_sgrid m).choose_spec u

lemma FG_iff {u} : (FG m).allowed u ↔ APoly m u := by
  rw [FG]; exact (exists_fgrid m).choose_spec.1 u

lemma FG_test : ∀ j u, (FG m).test j u = u := by
  rw [FG]; exact (exists_fgrid m).choose_spec.2

abbrev Rv (m : ℕ) := Duo (RG m).Rows
abbrev Sv (m : ℕ) := Duo (SG m).Rows
abbrev Fv (m : ℕ) := Duo (FG m).Rows

lemma FG_scan (u : SO → Duo ℝ) (i j) : (FG m).scan u i j = u ((FG m).atRow j) i := FG_test ..

lemma FG_row (v : Fv m) (i j) : (FG m).dval ((FG m).atRow j) v i = v i j := by
  rw [← FG_scan (m := m) (fun g => (FG m).dval g v), Grid.scan_dval]

lemma FG_recovers {u : SO → Duo ℝ} (h : APoly m u) (g) :
    (FG m).dval g ((FG m).scan u) = u g :=
  (FG m).dval_scan (fun i => FG_iff.mpr (h.apply i)) g

/-! ## Metric grid -/

abbrev Mv (m : ℕ) := Rv m × Sv m

lemma RG_reg (v : Rv m) (g i) : Reg ((RG m).dval g v i) :=
  (RG_iff.mp ((RG m).law (v i))).2 g

lemma SG_sing (v : Sv m) (g i) : Sing ((SG m).dval g v i) :=
  (SG_iff.mp ((SG m).law (v i))).2 g

lemma RG_framed (v : Rv m) (i) : Framed m (fun g => (RG m).dval g v i) :=
  (RG_iff.mp ((RG m).law (v i))).1

lemma SG_framed (v : Sv m) (i) : Framed m (fun g => (SG m).dval g v i) :=
  (SG_iff.mp ((SG m).law (v i))).1

/-- Read from both grids the components of a metric. -/
def draw (g : SO) : Mv m →L[ℝ] Duo M :=
  ((RG m).dval g).comp (ContinuousLinearMap.fst ..) +
    ((SG m).dval g).comp (ContinuousLinearMap.snd ..)

variable [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P}

lemma cd_draw {g : P → SO} (hg : ContDiffAt ℝ k (fun y => (g y).1) x) :
    ContDiffAt ℝ k (fun y => draw (m := m) (g y)) x :=
  (((RG m).cd_dval hg).clm_comp contDiffAt_const).add
    (((SG m).cd_dval hg).clm_comp contDiffAt_const)

lemma continuous_draw : Continuous (draw (m := m)) :=
  ((RG m).continuous_dval.clm_comp continuous_const).add
    ((SG m).continuous_dval.clm_comp continuous_const)

section
variable (v : Mv m) (g : SO) (i : Fin 2)

lemma draw_apply : draw g v i = (RG m).dval g v.1 i + (SG m).dval g v.2 i := rfl

lemma draw_framed : Framed m (fun g => draw g v i) :=
  (RG_framed ..).add (SG_framed ..)

lemma draw_poly : APoly m (fun g => draw g v) := IsPoly.pi fun i => (draw_framed v i).poly

lemma draw_gauge : Gauge (draw g v i) :=
  (RG_reg ..).toGauge.add (SG_sing ..).toGauge

lemma draw_tf : tf (draw g v i) = (SG m).dval g v.2 i := by
  rw [draw_apply, map_add, (RG_reg ..).tf_zero, (SG_sing ..).tf_eq, zero_add]

lemma draw_tr : tr (draw g v i) = tr ((RG m).dval g v.1 i) := by
  rw [draw_apply, map_add, (SG_sing ..).tr_zero, add_zero]

lemma draw_row (j) : draw g v i 0 j = (RG m).dval g v.1 i 0 j := by
  rw [draw_apply, Matrix.add_apply, (SG_sing ..).row0, add_zero]

end

lemma draw_sing (g : SO) (v : Sv m) :
    draw g ((0,v) : Mv m) = (SG m).dval g v := by
  funext i
  rw [draw_apply, map_zero, Pi.zero_apply, zero_add]

lemma norm_le_draw {v : Mv m} {r : ℝ} (h : ∀ g i, ‖draw g v i‖ ≤ r) : ‖v‖ ≤ r := by
  have hr := (norm_nonneg _).trans (h 1 0)
  have s := fun g i => split_le (RG_reg v.1 g i) (SG_sing v.2 g i)
  exact max_le
    ((pi_norm_le_iff_of_nonneg hr).mpr fun i =>
      (RG m).norm_le fun g => (s g i).1.trans (h g i))
    ((pi_norm_le_iff_of_nonneg hr).mpr fun i =>
      (SG m).norm_le fun g => (s g i).2.trans (h g i))

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Repeat one sheet. -/
def twin (i : Fin 2) : Duo E →L[ℝ] Duo E :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj i

lemma twin_apply (i) (u : Duo E) (j) : twin i u j = u i := rfl

lemma norm_twin (i) (u : Duo E) : ‖twin i u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => norm_le_pi_norm u i

end

def twins (i : Fin 2) : Mv m →L[ℝ] Mv m := (twin i).prodMap (twin i)

lemma twins_apply (i) (v : Mv m) : twins i v = (twin i v.1, twin i v.2) := rfl

lemma norm_twins (i) (v : Mv m) : ‖twins i v‖ ≤ ‖v‖ :=
  max_le_max (norm_twin ..) (norm_twin ..)

lemma draw_twins (i g) (v : Mv m) (j) : draw g (twins i v) j = draw g v i := rfl

/-- Project to the angular block; importantly this stays inside our grids. -/
def angular (v : Mv m) : Mv m :=
  ((RG m).scan (fun g i => circle (tr (draw g v i))), v.2)

section
variable (v : Mv m) (g : SO) (i : Fin 2)

lemma angular_fst :
    (RG m).dval g (angular v).1 i = circle (tr (draw g v i)) :=
  (RG m).recovers (RG_iff.mpr ⟨(draw_framed v i).trace, fun _ => circle_reg _⟩) g

lemma angular_orb : Orb (draw g (angular v) i) := by
  rw [draw_apply, angular_fst]
  exact (circle_orb _).add (SG_sing ..).toOrb

lemma angular_tf : tf (draw g (angular v) i) = tf (draw g v i) := by
  rw [draw_tf, draw_tf]; rfl

lemma angular_tr : tr (draw g (angular v) i) = tr (draw g v i) := by
  rw [draw_tr, angular_fst, circle_tr]

lemma norm_sub_angular {r : ℝ} (h : ∀ g i j, |draw g v i 0 j| ≤ r) :
    ‖v - angular v‖ ≤ r := by
  refine norm_le_draw fun g i => ?_
  rw [map_sub, Pi.sub_apply, draw_apply, draw_apply, angular_fst, draw_tr,
    show (angular v).2 = v.2 from rfl, add_sub_add_right_eq_sub]
  exact (RG_reg ..).norm_sub_circle fun j => by rw [← draw_row]; exact h g i j

lemma norm_draw_split {r d : ℝ} (h : ∀ j, |draw g v i 0 j| ≤ r)
    (ht : |tr (draw g v i)| ≤ 2*r) (hd : ‖tf (draw g v i)‖ ≤ d) :
    ‖draw g v i‖ ≤ r + d := by
  simp only [draw_row] at h
  rw [draw_tr] at ht
  rw [draw_tf] at hd
  rw [draw_apply]
  exact (norm_add_le ..).trans (add_le_add ((RG_reg ..).norm_le h ht) hd)

end

/-! ## Collocating evolution equations

Apply `pick` to the actual Einstein residual. If zero, the y-row and
the angular trace-free part vanish in *all* frames, not just the sample
points. This leaves a `Reg` residual, amenable to propagation by the
Bianchi identity.
-/

@[no_expose] def pick (m : ℕ) : (SO → Duo M) →ₗ[ℝ] Mv m where
  toFun f := ((RG m).scan (fun g i => regrow (f g i)), (SG m).scan (fun g i => tf (f g i)))
  map_add' f h := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.snd_add, ← map_add] <;>
      exact congrArg _ (funext fun _ => funext fun _ => map_add ..)
  map_smul' c f := by
    refine Prod.ext ?_ ?_ <;>
      simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, ← map_smul] <;>
      exact congrArg _ (funext fun g => funext fun i => map_smul _ c (f g i))

lemma pick_fst (f : SO → Duo M) :
    (pick m f).1 = (RG m).scan (fun g i => regrow (f g i)) := by rfl
lemma pick_snd (f : SO → Duo M) :
    (pick m f).2 = (SG m).scan (fun g i => tf (f g i)) := by rfl

lemma pick_regrow {f : SO → Duo M} (i) (hf : Framed m (fun g => f g i)) (g) :
    (RG m).dval g (pick m f).1 i = regrow (f g i) :=
  (RG m).recovers (RG_iff.mpr ⟨hf.regrow, fun _ => regrow_reg _⟩) g

lemma pick_tf {f : SO → Duo M} (i) (hf : Framed m (fun g => f g i)) (g) :
    (SG m).dval g (pick m f).2 i = tf (f g i) :=
  (SG m).recovers (SG_iff.mpr ⟨hf.tf, fun _ => tf_sing (hf.symm _)⟩) g

lemma picked {f : SO → Duo M} (hp : pick m f = 0) (i)
    (hf : Framed m (fun g => f g i)) : (RG m).allowed (fun g => f g i) := by
  refine RG_iff.mpr ⟨hf, fun g => reg_kernel (hf.symm _) ?_ ?_⟩
  · rw [← pick_regrow i hf, hp, Prod.fst_zero, map_zero]; rfl
  · rw [← pick_tf i hf, hp, Prod.snd_zero, map_zero]; rfl

lemma pick_eq {f : SO → Duo M} {v : Mv m}
    (hr : ∀ g i, regrow (f g i) = (RG m).dval g v.1 i)
    (hs : ∀ g i, tf (f g i) = (SG m).dval g v.2 i) : pick m f = v := by
  apply Prod.ext
  · rw [pick_fst]
    simp_rw [hr]
    exact (RG m).scan_dval _
  · rw [pick_snd]
    simp_rw [hs]
    exact (SG m).scan_dval _

lemma pick_norm {f : SO → Duo M} {r : ℝ} (h : ∀ g i, ‖f g i‖ ≤ r) :
    ‖pick m f‖ ≤ max ‖regrow‖ ‖tf‖ * r := by
  have hr := (norm_nonneg _).trans (h 1 0)
  refine max_le ((RG m).norm_scan fun g => ?_) ((SG m).norm_scan fun g => ?_)
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (regrow.le_of_opNorm_le (le_max_left ..) _).trans
        (mul_le_mul_of_nonneg_left (h g i) (by positivity))
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (tf.le_of_opNorm_le (le_max_right ..) _).trans
        (mul_le_mul_of_nonneg_left (h g i) (by positivity))

lemma cd_pick {f : P → SO → Duo M} (h : ∀ g, ContDiffAt ℝ k (fun y => f y g) x) :
    ContDiffAt ℝ k (fun y => pick m (f y)) x :=
  ((RG m).cd_scan fun g => contDiffAt_pi.mpr fun i =>
    contDiffAt_const.clm_apply (contDiffAt_pi.mp (h g) i)).prodMk
  ((SG m).cd_scan fun g => contDiffAt_pi.mpr fun i =>
    contDiffAt_const.clm_apply (contDiffAt_pi.mp (h g) i))

lemma pick_twins (i) (f : SO → Duo M) :
    pick m (fun g => twin i (f g)) = twins i (pick m f) := by rfl

/-- Extensionality via functionals which read just one sheet and frame.
Useful for passing under integrals. -/
lemma pick_ext {u v : Mv m}
    (h : ∀ (L : Mv m →L[ℝ] ℝ) (l : M →L[ℝ] ℝ) (g : SO) (i : Fin 2),
      (∀ f, L (pick m f) = l (f g i)) → L u = L v) : u = v :=
  Prod.ext
    (funext fun i => funext fun j =>
      h (clm (fun x : Mv m => x.fst i j) ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
        (((RG m).test j).comp regrow)
        ((RG m).atRow j) i (fun _ => rfl))
    (funext fun i => funext fun j =>
      h (clm (fun x : Mv m => x.snd i j) ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
        (((SG m).test j).comp tf)
        ((SG m).atRow j) i (fun _ => rfl))

/-! ## The product chart

We write the linear operators in a frame's stereo chart. Radial data
dress a spacetime perturbation in the chart; the lower part of linear
Ricci is a smooth family of matrices between finite-dimensional spaces.
The only singular coefficient needed is its readout on angular slopes at
a zero of the speed `q`. No indicial error terms from angular derivatives.
-/

/-- Calculus helper, avoiding propagation of expected type into composition. -/
@[elab_without_expected_type]
lemma cda [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {g : P → E} {y : E} (h : ContDiffAt ℝ k f y) (hg : ContDiffAt ℝ k g x)
    (e : g x = y) : ContDiffAt ℝ k (fun z => f (g z)) x := by
  subst y
  exact h.comp x hg

open Coord

structure Model where
  q : ℝ → ℝ
  /-- Physical scale squared, at shrinking time 0. -/
  sq : ℝ → ℝ

namespace Model
open Sphere.Extensions
variable (B : Model)

def a (t : ℝ × ℝ) := Real.exp (-2*t.1) * B.sq t.2

lemma a_zero (y) : B.a (0,y) = B.sq y := by simp [a]

def back (z : V 4) :=
  B.a (head2 z) • pull (baseMat (B.q (z 1))) (SO.zoom (tail2 z))

lemma base_eq (q : ℝ) : baseMat q = base q := by
  apply ext_mulVec_pack4
  intro s y w
  rw [baseMat_mulVec]
  funext i
  fin_cases i <;> simp [base, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg]

def o (y : ℝ) : V 4 := center4 (0,y)

lemma cd_o : ContDiff ℝ k o := contDiff_center4.comp (contDiff_const.prodMk contDiff_id)

lemma o_one (y) : o y 1 = y := rfl

lemma back_center (t) : B.back (center4 t) = B.a t • base (B.q t.2) := by
  rw [back, head2_center4, tail2_center4, SO.zoom_zero, pull_one, base_eq]; rfl

lemma back_o (y) : B.back (o y) = B.sq y • base (B.q y) := by
  rw [o, back_center, a_zero]

lemma symm_back (z) : (B.back z).IsSymm :=
  ((symm_baseMat _).pull _).smul _

def view (w : ℝ) (t : ℝ × ℝ) (g : SO) : Mv m →L[ℝ] Duo M :=
  B.a t • ((spinL (-w*t.1)).comp (draw g))

lemma view_apply (w t g) (v : Mv m) (i) :
    B.view w t g v i = B.a t • spin (-w*t.1) (draw g v) i := rfl

lemma framed_view (w t) (v : Mv m) (i) :
    Framed m (fun g => B.view w t g v i) := by
  simp only [view_apply, spin_sum, Fin.sum_univ_two]
  exact (((draw_framed ..).smul _).add ((draw_framed ..).smul _)).smul _

lemma view_zero (w y g) (v : Mv m) (i) :
    B.view w (0,y) g v i = B.sq y • draw g v i := by
  simp only [view_apply, a_zero, mul_zero, spin_zero]

@[no_expose] def decode (w : ℝ) (g : SO) (i : Fin 2) (z : V 4) : Mv m →L[ℝ] M :=
  Linear.clm (fun v =>
    pull (B.view w (head2 z) (g * SO.r (tail2 z)) v i) (SO.zoom (tail2 z))) (by
      constructor
      · intro v u; rw [map_add, Pi.add_apply, add_pull]
      · intro c v; rw [map_smul, Pi.smul_apply, smul_pull])

lemma decode_apply (w g i z) (v : Mv m) :
    B.decode w g i z v =
      pull (B.view w (head2 z) (g * SO.r (tail2 z)) v i) (SO.zoom (tail2 z)) := by rfl

lemma decode_center (w g i t) (v : Mv m) :
    B.decode w g i (center4 t) v = B.view w t g v i := by
  rw [decode_apply, head2_center4, tail2_center4, SO.r_zero, SO.zoom_zero, pull_one, mul_one]

lemma decode_o (w g i y) (v : Mv m) :
    B.decode w g i (o y) v = B.sq y • draw g v i := by rw [o, decode_center, view_zero]

lemma decode_symm (w g i z) (v : Mv m) : (B.decode w g i z v).IsSymm :=
  ((B.framed_view ..).symm _).pull _

lemma decode_orb {v : Mv m} (hv : ∀ g i, Orb (draw g v i)) (w g i z) :
    Orb (B.decode w g i z v) := by
  rw [decode_apply, view_apply, spin_sum, Fin.sum_univ_two]
  exact ((((hv _ _).smul _).add ((hv _ _).smul _)).smul _).pull_angBlock _

/-- All sheets of lower Ricci in an angular frame at shrinking time 0. -/
@[no_expose] def low (w y : ℝ) (g : SO) : Mv m × Mv m →L[ℝ] Duo M :=
  ContinuousLinearMap.pi fun i => lowerRic B.back (B.decode w g i) (o y)

structure Good (k : ℕ∞ω) (B : Model) (y : ℝ) : Prop where
  ne : B.sq y ≠ 0
  q : ContDiffAt ℝ k B.q y
  sq : ContDiffAt ℝ k B.sq y

structure Family (k : ℕ∞ω) (b : P → Model) (p : P) (y : ℝ) : Prop where
  ne : (b p).sq y ≠ 0
  q : ContDiffAt ℝ k (Function.uncurry fun p => (b p).q) (p,y)
  sq : ContDiffAt ℝ k (Function.uncurry fun p => (b p).sq) (p,y)

variable {B} {b : P → Model} {y : ℝ}

lemma Good.of_le (h : B.Good k y) {l} (hl : l ≤ k) : B.Good l y :=
  ⟨h.ne, h.q.of_le hl, h.sq.of_le hl⟩

lemma Good.const (h : B.Good k y) (x : P) : Family k (fun _ => B) x y :=
  ⟨h.ne, h.q.comp (f := Prod.snd) (x,y) contDiffAt_snd, h.sq.comp (x,y) contDiffAt_snd⟩

lemma Good.det (h : B.Good k y) : (B.back (o y)).det ≠ 0 := by
  rw [back_o, ← base_eq, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ h.ne) (det_baseMat_ne _)

namespace Family

lemma of_le (h : Family k b x y) {l} (hl : l ≤ k) : Family l b x y :=
  ⟨h.ne, h.q.of_le hl, h.sq.of_le hl⟩

lemma good (h : Family k b x y) : (b x).Good k y :=
  ⟨h.ne, h.q.comp (f := fun t => (x,t)) y (contDiffAt_const.prodMk contDiffAt_id),
    h.sq.comp (f := fun t => (x,t)) y (contDiffAt_const.prodMk contDiffAt_id)⟩

lemma comp [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → P} {x : E}
    (h : Family k b (f x) y) (hf : ContDiffAt ℝ k f x) :
    Family k (fun t => b (f t)) x y :=
  let h₁ : ContDiffAt ℝ k (fun z => (f z.1,z.2)) (x,y) :=
    (hf.comp (f := Prod.fst) (x,y) contDiffAt_fst).prodMk contDiffAt_snd
  ⟨h.ne, cda h.q h₁ rfl, cda h.sq h₁ rfl⟩

variable {t : P → ℝ × ℝ} {z : P → V 4} {g : P → SO}

lemma cd_a (h : Family k b x (t x).2) (ht : ContDiffAt ℝ k t x) :
    ContDiffAt ℝ k (fun p => (b p).a (t p)) x :=
  (contDiffAt_const.mul ht.fst).exp.mul
    (h.sq.comp (f := fun p => (p,(t p).2)) x (contDiffAt_id.prodMk ht.snd))

lemma cd_back (h : Family k b x (z x 1)) (hz : ContDiffAt ℝ k z x) :
    ContDiffAt ℝ k (fun p => (b p).back (z p)) x := by
  have hc := SO.contDiff_zoom.contDiffAt.comp _ hz.tail2
  have hq := h.q.comp (f := fun p => (p,z p 1)) x (contDiffAt_id.prodMk hz.head2.snd)
  exact (h.cd_a hz.head2).smul
    ((hc.matrix_transpose.matrix_mul (contDiff_baseMat.contDiffAt.comp _ hq)).matrix_mul hc)

lemma cd_view (w) (h : Family k b x (t x).2) (ht : ContDiffAt ℝ k t x)
    (hg : ContDiffAt ℝ k (fun p => (g p).1) x) :
    ContDiffAt ℝ k (fun p => (b p).view (m := m) w (t p) (g p)) x :=
  (h.cd_a ht).smul (((cd_spinL (E := M)).contDiffAt.comp x
    (contDiffAt_const.mul ht.fst)).clm_comp (cd_draw hg))

lemma cd_decode (w i) (h : Family k b x (z x 1)) (hz : ContDiffAt ℝ k z x)
    (hg : ContDiffAt ℝ k (fun p => (g p).1) x) :
    ContDiffAt ℝ k (fun p => (b p).decode (m := m) w (g p) i (z p)) x := by
  have hc := SO.contDiff_zoom.contDiffAt.comp _ hz.tail2
  have hv := h.cd_view (m := m) (g := fun p => g p * SO.r (tail2 (z p))) w hz.head2
    (hg.matrix_mul (SO.contDiff_r.contDiffAt.comp _ hz.tail2))
  exact cd_clm fun _ => (hc.matrix_transpose.matrix_mul
    (contDiffAt_pi.mp (hv.clm_apply contDiffAt_const) i)).matrix_mul hc

lemma cd_low {y : P → ℝ} (w) (h : Family (k+1+1) b x (y x))
    (hy : ContDiffAt ℝ k y x)
    (hg : ContDiffAt ℝ (k+1+1) (fun p => (g p).1) x) :
    ContDiffAt ℝ k (fun p => (b p).low (m := m) w (y p) (g p)) x := by
  have h' : Family (k+1+1) (fun z : P × V 4 => b z.1) (x,o (y x)) (o (y x) 1) :=
    h.comp (f := Prod.fst) contDiffAt_fst
  apply cd_clm
  intro v
  refine contDiffAt_pi.mpr fun i => ?_
  exact (cd_lowerRic (v := fun p => o (y p)) (g := fun p => (b p).back)
    (f := fun p => (b p).decode (m := m) w (g p) i)
    (h'.cd_back (z := Prod.snd) contDiffAt_snd) h.good.det
    (h'.cd_decode (z := Prod.snd) (g := fun z => g z.1) w i contDiffAt_snd
      (hg.comp (f := Prod.fst) (x, o (y x)) contDiffAt_fst))
    (cd_o.contDiffAt.comp x hy)).clm_apply (contDiffAt_const (c := v))

end Family

lemma Good.metric (h : B.Good k y) : IsMetricAt k B.back (o y) :=
  ⟨(h.const (o y)).cd_back (z := id) contDiffAt_id,
    .of_forall B.symm_back, h.det⟩

lemma Good.cd_decode (h : B.Good k y) (w g i) :
    ContDiffAt ℝ k (B.decode (m := m) w g i) (o y) :=
  (h.const (o y)).cd_decode (z := id) (g := fun _ => g) w i contDiffAt_id contDiffAt_const

/-! ## Indicial coefficient -/

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E} {v : E}

lemma pd_time (hf : DifferentiableAt ℝ f (o y))
    (h : HasDerivAt (fun t => f (center4 (t,y))) v 0) :
    pd 0 f (o y) = v := by
  have d : HasDerivAt (fun t => center4 (t,y)) (Pi.single 0 1) 0 := by
    rw [single_pack4_zero]; exact (hasDerivAt_id' _).pack4 (hasDerivAt_const ..) (hasDerivAt_const ..)
  exact (hf.hasFDerivAt.comp_hasDerivAt 0 d).unique h

lemma pd_ray (hf : DifferentiableAt ℝ f (o y))
    (h : HasDerivAt (fun t => f (o t)) v y) : pd 1 f (o y) = v := by
  have d : HasDerivAt o (Pi.single 1 1) y := by
    rw [single_pack4_one]; exact (hasDerivAt_const ..).pack4 (hasDerivAt_id' _) (hasDerivAt_const ..)
  exact (hf.hasFDerivAt.comp_hasDerivAt y d).unique h
end

lemma deriv_a : HasDerivAt (fun t => B.a (t,y)) (-2 * B.sq y) 0 := by
  simpa only [a, mul_zero, Real.exp_zero, mul_one, one_mul] using
    (((hasDerivAt_id' (0:ℝ)).const_mul (-2)).exp.mul_const (B.sq y))

lemma back_zero_ang (z) {i : Ix} (hi : Ang i) : B.back z 0 i = 0 := by
  rw [back, SO.pull_baseMat_zoom, Matrix.smul_apply, smul_eq_mul]
  rcases hi.cases with rfl | rfl <;> exact mul_zero _

lemma Good.jet (h : B.Good 1 y) (hq : B.q y = 0) :
    HorizonJet ((B.sq y)⁻¹ • (fun i => pd i B.back (o y))) (deriv B.q y) := by
  have d := h.metric.contDiffAt.differentiableAt_one
  have dt : pd 0 B.back (o y) = (-2 * B.sq y) • base (B.q y) := by
    apply pd_time d
    simp_rw [back_center]
    exact deriv_a.smul_const _
  have dr : pd 1 B.back (o y) 0 0 = B.sq y * (2 * deriv B.q y) := by
    rw [← pd_matrix_elem d]
    apply pd_ray (d.matrix_elem ..)
    simp_rw [back_o]
    have g := h.sq.differentiableAt_one.hasDerivAt.mul
      (h.q.differentiableAt_one.hasDerivAt.const_mul 2)
    rw [hq, mul_zero, mul_zero, zero_add] at g
    exact g
  apply HorizonJet.of_coord
  · exact fun i => (pd_symm h.metric.eventually_isSymm i).smul (B.sq y)⁻¹
  · intro i j hi hj
    have e : base (B.q y) i j = kd i j := by
      rcases hi.cases with rfl | rfl <;> rcases hj.cases with rfl | rfl <;> rfl
    rw [Pi.smul_apply, dt, mul_comm (-2), mul_smul, inv_smul_smul₀ h.ne,
        Matrix.smul_apply, smul_eq_mul, e]
  · intro i j _ hj
    rw [Pi.smul_apply, Matrix.smul_apply, ← pd_matrix_elem d]
    simp_rw [fun z => back_zero_ang z hj (B := B)]
    rw [pd_const, smul_zero]
  · rw [Pi.smul_apply, Matrix.smul_apply, dr, smul_eq_mul, inv_mul_cancel_left₀ h.ne]

lemma Good.pd_time_decode (h : B.Good 1 y) (w g i) (v : Mv m) :
    pd 0 (fun z => B.decode w g i z v) (o y) =
    B.sq y • ((-2 : ℝ) • draw g v i + (-w) • J (draw g v) i) := by
  apply pd_time (((h.cd_decode w g i).clm_apply contDiffAt_const).differentiableAt_one)
  simp_rw [decode_center, view_apply]
  have d := deriv_a (B := B) (y := y) |>.smul (hasDerivAt_pi.mp (deriv_spin_zero (-w) (draw g v)) i)
  rw [mul_zero, spin_zero, a_zero, add_comm, mul_comm (-2), mul_smul, ← smul_add] at d
  exact d

lemma Good.indicial (h : B.Good 1 y) (hq : B.q y = 0) {v : Mv m}
    (hv : ∀ g i, Orb (draw g v i)) (w g i) :
    let R := B.low w y g (0,v) i
    let u := draw g v
    tf R = (deriv B.q y - 1) • tf (u i) + tf ((-w) • J u i) ∧
    R 1 0 = (1-deriv B.q y)/2 * tr (u i) - tr ((-w) • J u i)/2 :=
  lowerRic_indicial (h.cd_decode w g i).differentiableAt_one h.ne (by rw [back_o,hq])
    h.det (h.jet hq) (decode_o ..) (.of_forall (decode_orb B hv w g i))
    (h.pd_time_decode w g i v)

lemma Good.sing (h : B.Good 1 y) (hq : B.q y = 0) (w) (v : Sv m) (g i) :
    tf (B.low (m := m) w y g (0,0,v) i) =
      (SG m).dval g ((deriv B.q y - 1) • v + (-w) • J v) i := by
  let s : Mv m := (0,v)
  have a (g i) : Orb (draw g s i) := by
    rw [show s = (0,v) from rfl, draw_sing]; exact (SG_sing ..).toOrb
  rw [(h.indicial hq a w g i).1, draw_sing, (SG_sing ..).tf_eq, ← Grid.dval_J, map_smul,
    (SG_sing ..).tf_eq, map_add, map_smul, map_smul]
  rfl

lemma Good.stat (h : B.Good 1 y) (hq : B.q y = 0) (v : Mv m) (g i) :
    let R := B.low 0 y g (0, angular v) i
    let u := draw g v i
    tf R = (deriv B.q y - 1) • tf u ∧
    R 1 0 = (1-deriv B.q y)/2 * tr u := by
  simpa only [neg_zero, zero_smul, map_zero, add_zero, zero_div, sub_zero,
    angular_tf, angular_tr] using h.indicial hq (angular_orb v) 0 g i

/-! ## Chart splitting -/

lemma Good.split (h : B.Good 2 y) {u v : ℝ → Mv m} {c : Mv m}
    (hu : ContDiffAt ℝ 2 u y) (d : ∀ᶠ t in 𝓝 y, HasDerivAt u (v t) t) (dd : HasDerivAt v c y)
    (w g i) :
    let L := linRic B.back (dress (B.decode w g i) u) (o y)
    let R := B.low w y g (u y,v y) i
    regrow L = regrow R + (RG m).dval g c.1 i ∧
    tf L = tf R + B.q y • (SG m).dval g c.2 i :=
  linRic_split (h.cd_decode w g i) d dd h.metric h.ne (back_o ..)
    (cd_dress (h.cd_decode w g i) hu)
    (.of_forall fun _ => decode_symm ..)
    .rfl (decode_o ..) (RG_reg ..) (SG_sing ..)

end Model

/-! ## Compact control on angular frames

Convenient smooth ambient retraction onto the rotation group (polar
normalization). Allows continuity statements to follow directly from
joint smoothness lemmas using arbitrary smoothly parameterized frames.
-/

structure FrameProjection where
  project : Mat 3 3 → SO
  fixes (g : SO) : project g.1 = g
  cd (g : SO) : ContDiffAt ℝ ω (fun A => (project A).1) g.1

namespace Polar

local notation "R" => Mat 3 3

def adjust (X : R) := X + (2⁻¹ : ℝ) • (Xᵀ * X)

lemma add_transpose (X : R) :
    (1+X)ᵀ * (1+X) = 1 + (adjust X + (adjust X)ᵀ) := by
  rw [adjust, Matrix.transpose_add, Matrix.transpose_one,
    add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [add_add_add_comm X, ← two_smul ℝ ((2⁻¹ : ℝ) • _), smul_inv_smul₀ (by norm_num)]
  simp only [add_assoc]

lemma diffeo : DiffeoAt ω adjust 0 := by
  refine ⟨by decide, contDiffAt_id.add ((contDiffAt_const (c := (2⁻¹:ℝ))).smul
    (contDiffAt_id.matrix_transpose.matrix_mul contDiffAt_id)), ?_⟩
  have h : DifferentiableAt ℝ (fun X => X) (0:R) := differentiableAt_id
  have b : IsBoundedBilinearMap ℝ (Function.uncurry fun A B : R => A * B) :=
    isBoundedBilinearMap_matrix_mul
  have e : fderiv ℝ (fun A : R => Aᵀ * A) 0 = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [b.fderiv_comp_apply h.matrix_transpose h, Matrix.transpose_zero, mul_zero, zero_mul, add_zero]; rfl
  have d := h.matrix_transpose.matrix_mul h
  unfold adjust
  rw [fderiv_fun_add (g := fun y => (2⁻¹:ℝ) • (yᵀ * y)) h
    (d.const_smul (2⁻¹:ℝ)), fderiv_fun_const_smul d, e, smul_zero, add_zero, fderiv_fun_id]
  exact ⟨ContinuousLinearEquiv.refl .., rfl⟩

lemma exists_back :
    ∃ L : R → R, L 0 = 0 ∧ ContDiffAt ℝ ω L 0 ∧ ∀ᶠ Y in 𝓝 0, adjust (L Y) = Y := by
  obtain ⟨L,d,a,b⟩ := diffeo.inverse
  have e : adjust 0 = 0 := by simp [adjust]
  rw [e] at d b
  exact ⟨L, by simpa only [e] using a.self_of_nhds, d, b⟩

def gram (A : R) := (2⁻¹ : ℝ) • (Aᵀ * A - 1)

lemma gram_SO (g : SO) : gram g.1 = 0 := by
  rw [gram, SO.transpose_mul, sub_self, smul_zero]

lemma cd_gram : ContDiff ℝ ω gram :=
  (contDiff_const (c := (2⁻¹:ℝ))).smul
    ((contDiff_id.matrix_transpose.matrix_mul contDiff_id).sub contDiff_const)

lemma square {X A : R} (h : adjust X = gram A) :
    (1+X)ᵀ * (1+X) = Aᵀ * A := by
  rw [add_transpose, h, gram, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_one, Matrix.transpose_transpose, ← two_smul ℝ, smul_inv_smul₀ (by norm_num),
    add_sub_cancel]

lemma special {A S : R} (he : Sᵀ * S = Aᵀ * A) (hs : S.det ≠ 0) (hd : 0 < (A*S⁻¹).det) :
    A*S⁻¹ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have e : (A*S⁻¹)ᵀ * (A*S⁻¹) = 1 := by
    rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc Aᵀ, ← he, mul_assoc Sᵀ,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs), mul_one, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs), Matrix.transpose_one]
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨e, ?_⟩
  have he := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at he
  nlinarith only [hd, he]

lemma exists_projection : Nonempty FrameProjection := by
  classical
  obtain ⟨L,z,d,b⟩ := exists_back
  let s A := 1 + L (gram A)
  let f A := A * (s A)⁻¹
  let p A : SO := if h : f A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ then ⟨f A,h⟩ else 1
  have s_one (g : SO) : s g.1 = 1 := by simp [s, gram_SO, z]
  have fix (g : SO) : f g.1 = g.1 := by simp [f, s_one]
  refine ⟨⟨p, fun g => Subtype.ext ?_, fun g => ?_⟩⟩
  · rw [show p g.1 = ⟨f g.1, by rw [fix]; exact g.2⟩ from dite_eq_left _]; exact fix g
  · have ds : ContDiffAt ℝ ω s g.1 :=
      contDiffAt_const.add (cda d cd_gram.contDiffAt (gram_SO g))
    have ne : (s g.1).det ≠ 0 := by simp [s_one]
    have df : ContDiffAt ℝ ω f g.1 := contDiffAt_id.matrix_mul (ds.matrix_inv ne)
    have pos : 0 < (f g.1).det := by rw [fix, SO.det]; exact zero_lt_one
    apply df.congr_of_eventuallyEq
    rw [← gram_SO g] at b
    filter_upwards [ds.matrix_det.continuousAt.eventually_ne ne, df.matrix_det.continuousAt (lt_mem_nhds pos),
      cd_gram.continuous.continuousAt.eventually b] with A ne pos b
    have h : f A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := special (square b) ne pos
    simp [p,h]

end Polar

def frameProjection : FrameProjection := Classical.choice Polar.exists_projection

@[no_expose] def snap : Mat 3 3 → SO := frameProjection.project

@[simp] lemma snap_val (g : SO) : snap g.1 = g := frameProjection.fixes g

lemma cd_snap (g : SO) : ContDiffAt ℝ k (fun A => (snap A).1) g.1 :=
  (frameProjection.cd g).of_le le_top

lemma cd_snap_snd (p : P) (g : SO) :
    ContDiffAt ℝ k (fun z => (snap z.2).1) (p,g.1) :=
  (cd_snap g).comp (f := Prod.snd) (p,g.1) contDiffAt_snd

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def FrameAt (k : ℕ∞ω) (f : P → SO → E) (p : P) (g : SO) : Prop :=
  ContDiffAt ℝ k (fun z => f z.1 (snap z.2)) (p,g.1)

namespace FrameAt

variable {f : P → SO → E} {g : SO}

lemma of_le (h : FrameAt k f x g) {l : ℕ∞ω} (hl : l ≤ k) : FrameAt l f x g :=
  ContDiffAt.of_le h hl

lemma continuousAt (h : FrameAt k f x g) :
    ContinuousAt (Function.uncurry f) (x,g) := by
  have c : Continuous (fun z : P × SO => (z.1,z.2.1)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have c' : ContinuousAt (fun z => f z.1 (snap z.2.1)) (x,g) :=
    (ContDiffAt.continuousAt h).comp (x := (x,g)) (f := fun z : P × SO => (z.1,z.2.1)) c.continuousAt
  simp_rw [snap_val] at c'
  exact c'

lemma comp [NormedAddCommGroup F] [NormedSpace ℝ F] {p : F → P} {g : F → SO} {z : F}
    (h : FrameAt k f (p z) (g z))
    (hp : ContDiffAt ℝ k p z) (hg : ContDiffAt ℝ k (fun t => (g t).1) z) :
    ContDiffAt ℝ k (fun t => f (p t) (g t)) z := by
  have c := cda (show ContDiffAt .. from h) (hp.prodMk hg) rfl
  simpa only [snap_val] using c

lemma left (h : FrameAt k f x g) : ContDiffAt ℝ k (fun p => f p g) x :=
  h.comp (p := id) (g := fun _ => g) contDiffAt_id contDiffAt_const

lemma dleft (h : FrameAt (k+1) f x g) :
    FrameAt k (fun y b => fderiv ℝ (fun p => f p b) y) x g := by
  let F (z : P × Mat 3 3) (p : P) := f p (snap z.2)
  have c : ContDiffAt ℝ (k+1) (Function.uncurry F) ((x,g.1),x) :=
    ContDiffAt.comp (f := fun z : (P × Mat 3 3) × P => (z.2,z.1.2)) ((x,g.1),x) h
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  exact c.fderiv (f := F) (g := Prod.fst) contDiffAt_fst le_rfl

lemma bound {s : Set P} (hs : IsCompact s)
    (h : ∀ x ∈ s, ∀ g, FrameAt k f x g) :
    ∃ C, ∀ x ∈ s, ∀ g, ‖f x g‖ ≤ C :=
  let ⟨C,b⟩ := (hs.prod isCompact_univ).exists_bound_of_continuousOn
    (fun _ hz => (h _ hz.1 _).continuousAt.continuousWithinAt)
  ⟨C, fun x hx g => b (x,g) ⟨hx, trivial⟩⟩

lemma lipschitz {s : Set P} (hs : IsCompact s) (hc : Convex ℝ s)
    (h : ∀ x ∈ s, ∀ g, FrameAt 1 f x g) :
    ∃ C, ∀ x ∈ s, ∀ y ∈ s, ∀ g, ‖f x g - f y g‖ ≤ C * ‖x-y‖ := by
  obtain ⟨C,b⟩ := bound (k := 0) hs (fun x hx g => (h x hx g).dleft)
  exact ⟨C, fun x hx y hy g => hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => (h z hz g).left.differentiableAt_one) (fun z hz => b z hz g) hy hx⟩

end FrameAt

lemma Model.Good.frame_low {B : Model} {y : ℝ}
    (h : B.Good (k+1+1) y) (w : ℝ) (g : SO) : FrameAt k (B.low (m := m) w) y g :=
  let d := (h.const (y,g.1)).cd_low (m := m) (k := k) (x := (y,g.1))
    (b := fun _ => B) (y := Prod.fst) (g := fun z => snap z.2)
    w contDiffAt_fst (cd_snap_snd y g)
  d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear
