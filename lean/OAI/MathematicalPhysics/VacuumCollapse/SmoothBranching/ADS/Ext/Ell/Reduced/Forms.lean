module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced.Grade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Properties of the reduced operators

First, linearity and scaling; then regularity over the real and complex
numbers. The proofs use graded tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced

set_option autoImplicit false

@[expose] public section

noncomputable section

variable {ι E : Type}

/-! ### Linearity -/

section Linear

variable [CommRing E] [Algebra ℚ E]

/-- Test predicate: constant terms and linear terms. -/
private def linTest (A : Type) [AddCommMonoid A] [Module E A] :
    Grade (fun _ : A => E) where
  ok d f := (d = 0 → ∀ x y, f x = f y) ∧ (d = 1 → IsLinearMap E f)
  zero _ := ⟨fun _ _ _ => rfl, fun _ => ⟨by simp, by simp⟩⟩
  one := ⟨fun _ _ _ => rfl, by simp⟩
  half := ⟨fun _ _ _ => rfl, by simp⟩
  add hf hg := ⟨fun h x y => congrArg₂ _ (hf.1 h x y) (hg.1 h x y),
    fun h => ((hf.2 h).mk' _ + (hg.2 h).mk' _).isLinear⟩
  neg hf := ⟨fun h x y => congrArg _ (hf.1 h x y), fun h => (-(hf.2 h).mk' _).isLinear⟩
  mul {p q f g} hf hg := by
    constructor
    · intro h x y
      exact congrArg₂ _ (hf.1 (by omega) x y) (hg.1 (by omega) x y)
    · intro h
      rcases (show p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [show (fun x => f x * g x) = (fun x => f 0 • g x) from
          funext fun x => congrArg (· * g x) (hf.1 rfl x 0)]
        exact (f 0 • (hg.2 rfl).mk' _).isLinear
      · rw [show (fun x => f x * g x) = (fun x => g 0 • f x) from
          funext fun x => (mul_comm ..).trans <| congrArg (· * f x) (hg.1 rfl x 0)]
        exact (g 0 • (hf.2 rfl).mk' _).isLinear

variable {A : Type} [AddCommMonoid A] [Module E A]

private theorem linTest_const (c : E) : (linTest A).ok 0 (fun _ => c) :=
  ⟨fun _ _ _ => rfl, by simp⟩

private theorem linTest_mx {f : A → Mx ι E} (h : (linTest A).mx 1 f) :
    IsLinearMap E f := by
  constructor
  · intro x y
    ext i j
    exact ((h i j).2 rfl).map_add x y
  · intro c x
    ext i j
    exact ((h i j).2 rfl).map_smul c x

private theorem linTest_vec {f : A → Vec ι E} (h : (linTest A).vec 1 f) :
    IsLinearMap E f :=
  ⟨fun x y => funext fun i => ((h i).2 rfl).map_add x y,
   fun c x => funext fun i => ((h i).2 rfl).map_smul c x⟩

private theorem linTest_onMS : (linTest (MS ι E)).OnMS 0 1 (fun x => x) := by
  constructor
  all_goals
    repeat' intro _
    exact ⟨fun h => (nomatch h), fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

private theorem linTest_onVS : (linTest (VS ι E)).OnVS 0 1 (fun x => x) := by
  constructor
  all_goals
    repeat' intro _
    exact ⟨fun h => (nomatch h), fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

variable [Fintype ι] [DecidableEq ι] (g : MS ι E)

private theorem linTest_onMetric : (linTest A).OnMetric 0 (fun _ => g) :=
  ⟨⟨fun _ _ => linTest_const _, fun _ _ _ => linTest_const _,
    fun _ _ _ _ => linTest_const _⟩, fun _ _ => linTest_const _⟩

lemma linear_waveForm : IsLinearMap E (waveForm g) :=
  linTest_mx ((linTest _).waveForm (linTest_onMetric g) linTest_onMS)

lemma linear_vecForm : IsLinearMap E (vecForm g) :=
  linTest_vec ((linTest _).vecForm (linTest_onMetric g) linTest_onVS)

lemma linear_bForm : IsLinearMap E (bForm g) :=
  linTest_vec ((linTest _).bForm (linTest_onMetric g) linTest_onMS)

lemma linear_symForm : IsLinearMap E (symForm g) :=
  linTest_mx ((linTest _).symForm (linTest_onMetric g) linTest_onVS)

end Linear

/-! ### Scaling derivatives -/

section Scale

variable {R : Type} [CommSemiring R]

/-- Multiply first derivatives by s and second by s². -/
def scale {V : Type} [SMul R V] (s : R) (h : State ι V) : State ι V :=
  (h.1, s • h.2.1, s^2 • h.2.2)

lemma scale_one {V : Type} [MulAction R V] (h : State ι V) : scale (1:R) h = h := by
  simp only [scale, one_pow, one_smul, Prod.mk.eta]

variable [CommRing E] [Algebra ℚ E] [Algebra R E]

private def scaleTest (s : R) : Grade (fun _ : R => E) where
  ok d f := f s = s^d • f 1
  zero _ := (smul_zero _).symm
  one := by rw [pow_zero, one_smul]
  half := by rw [pow_zero, one_smul]
  add hf hg := by rw [smul_add, ← hf, ← hg]
  neg hf := by rw [smul_neg, ← hf]
  mul hf hg := by rw [pow_add, ← smul_mul_smul_comm, ← hf, ← hg]

variable (s : R)

private lemma scaleTest_onMS (g : MS ι E) : (scaleTest s).OnMS 1 0 (fun t => scale t g) := by
  constructor
  all_goals
    repeat' intro _
    change _ = s ^ _ • _
    simp only [scale_one]
  · rw [pow_zero, one_smul]; rfl
  · rw [add_zero, pow_one]; rfl
  · rfl

private lemma scaleTest_onVS (v : VS ι E) : (scaleTest s).OnVS 1 0 (fun t => scale t v) := by
  constructor
  all_goals
    repeat' intro _
    change _ = s ^ _ • _
    simp only [scale_one]
  · rw [pow_zero, one_smul]; rfl
  · rw [add_zero, pow_one]; rfl
  · rfl

private theorem scaleTest_mx {n : ℕ} {f : R → Mx ι E} (h : (scaleTest s).mx n f) :
    f s = s^n • f 1 := by
  ext i j
  exact h i j

private theorem scaleTest_vec {n : ℕ} {f : R → Vec ι E} (h : (scaleTest s).vec n f) :
    f s = s^n • f 1 :=
  funext fun i => h i

variable [Fintype ι] [DecidableEq ι] (g b h : MS ι E) (v : VS ι E)

private lemma scaleTest_metric : (scaleTest s).OnMetric 1 (fun t => scale t g) := by
  refine ⟨scaleTest_onMS .., fun i j => ?_⟩
  change _ = s ^ 0 • _
  rw [pow_zero, one_smul]
  rfl

lemma redForm_scale : redForm (scale s g) (scale s b) = s^2 • redForm g b := by
  have e := scaleTest_mx s <|
    (scaleTest s).redForm (scaleTest_metric s g) (scaleTest_metric s b)
  simpa only [scale_one] using e

lemma waveForm_scale : waveForm (scale s g) (scale s h) = s^2 • waveForm g h := by
  have e := scaleTest_mx s <|
    (scaleTest s).waveForm (scaleTest_metric s g) (scaleTest_onMS s h)
  simpa only [scale_one] using e

lemma vecForm_scale : vecForm (scale s g) (scale s v) = s^2 • vecForm g v := by
  have e := scaleTest_vec s <|
    (scaleTest s).vecForm (scaleTest_metric s g) (scaleTest_onVS s v)
  simpa only [scale_one] using e

lemma wForm_scale : wForm (scale s g) (scale s b) = s • wForm g b := by
  have e := scaleTest_vec s <|
    (scaleTest s).wForm (scaleTest_metric s g) (scaleTest_metric s b)
  simpa only [scale_one, pow_one] using e

lemma bForm_scale : bForm (scale s g) (scale s h) = s • bForm g h := by
  have e := scaleTest_vec s <|
    (scaleTest s).bForm (scaleTest_metric s g) (scaleTest_onMS s h)
  simpa only [scale_one, add_zero, pow_one] using e

lemma symForm_scale : symForm (scale s g) (scale s v) = s • symForm g v := by
  have e := scaleTest_mx s <|
    (scaleTest s).symForm (scaleTest_metric s g) (scaleTest_onVS s v)
  simpa only [scale_one, add_zero, pow_one] using e

end Scale

/-! ### Smooth or analytic dependence -/

section Regularity
open scoped Extensions.Matrix

open scoped ContDiff Matrix Matrix.Norms.Elementwise

sb_fix_matrix

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [NontriviallyNormedField E] [NormedAlgebra 𝕜 E]
variable {A : Type} [NormedAddCommGroup A] [NormedSpace 𝕜 A] {x : A} {n : ℕ∞ω}

variable [Fintype ι]

lemma contDiffAt_mx {f : A → Mx ι E} :
    ContDiffAt 𝕜 n f x ↔ ∀ i j, ContDiffAt 𝕜 n (fun a => f a i j) x := by
  let f' : A → ι → ι → E := f
  change ContDiffAt 𝕜 n f' x ↔ _
  simp only [contDiffAt_pi]
  rfl

section

variable [DecidableEq ι] {f : A → Mx ι E}

lemma contDiffAt_det (hf : ContDiffAt 𝕜 n f x) :
    ContDiffAt 𝕜 n (fun a => (f a).det) x := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ =>
    contDiffAt_const.mul (contDiffAt_prod fun i _ => contDiffAt_mx.mp hf _ _)

lemma contDiffAt_inv_mx (hf : ContDiffAt 𝕜 n f x) (hd : (f x).det ≠ 0) :
    ContDiffAt 𝕜 n (fun a => (f a)⁻¹) x := by
  apply contDiffAt_mx.mpr
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, Matrix.adjugate_apply]
  refine ((contDiffAt_det hf).inv hd).mul (contDiffAt_det (contDiffAt_mx.mpr ?_))
  intro k l
  by_cases h : k = j
  · simp only [h, Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne h]
    exact contDiffAt_mx.mp hf k l

end

variable [Algebra ℚ E]

private def regTest (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 A]
    [NormedAlgebra 𝕜 E] (n : ℕ∞ω) (x : A) : Grade (fun _ : A => E) where
  ok _ f := ContDiffAt 𝕜 n f x
  zero _ := contDiffAt_const
  one := contDiffAt_const
  half := contDiffAt_const
  add := fun h k => h.add k
  neg := fun h => h.neg
  mul := fun h k => h.mul k

variable {g b h : A → MS ι E} {v : A → VS ι E}

private lemma regTest_onMS (hg : ContDiffAt 𝕜 n g x) :
    (regTest 𝕜 n x).OnMS 0 0 g where
  val := contDiffAt_mx.mp hg.fst
  grad i := contDiffAt_mx.mp (contDiffAt_pi.mp hg.snd.fst i)
  hess i j := contDiffAt_mx.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hg.snd.snd i) j)

private lemma regTest_onVS (hv : ContDiffAt 𝕜 n v x) :
    (regTest 𝕜 n x).OnVS 0 0 v where
  val := contDiffAt_pi.mp hv.fst
  grad i := contDiffAt_pi.mp (contDiffAt_pi.mp hv.snd.fst i)
  hess i j := contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hv.snd.snd i) j)

variable [DecidableEq ι]

private lemma regTest_metric (hg : ContDiffAt 𝕜 n g x) (dg : (g x).1.det ≠ 0) :
    (regTest 𝕜 n x).OnMetric 0 g :=
  ⟨regTest_onMS hg, contDiffAt_mx.mp (contDiffAt_inv_mx hg.fst dg)⟩

variable (hg : ContDiffAt 𝕜 n g x) (dg : (g x).1.det ≠ 0)
include hg dg

lemma contDiffAt_redForm (hb : ContDiffAt 𝕜 n b x) (db : (b x).1.det ≠ 0) :
    ContDiffAt 𝕜 n (fun a => redForm (g a) (b a)) x :=
  contDiffAt_mx.mpr <|
    (regTest 𝕜 n x).redForm (regTest_metric hg dg) (regTest_metric hb db)

lemma contDiffAt_waveForm (hh : ContDiffAt 𝕜 n h x) :
    ContDiffAt 𝕜 n (fun a => waveForm (g a) (h a)) x :=
  contDiffAt_mx.mpr <|
    (regTest 𝕜 n x).waveForm (regTest_metric hg dg) (regTest_onMS hh)

lemma contDiffAt_vecForm (hv : ContDiffAt 𝕜 n v x) :
    ContDiffAt 𝕜 n (fun a => vecForm (g a) (v a)) x :=
  contDiffAt_pi.mpr <|
    (regTest 𝕜 n x).vecForm (regTest_metric hg dg) (regTest_onVS hv)

lemma contDiffAt_wForm (hb : ContDiffAt 𝕜 n b x) (db : (b x).1.det ≠ 0) :
    ContDiffAt 𝕜 n (fun a => wForm (g a) (b a)) x :=
  contDiffAt_pi.mpr <|
    (regTest 𝕜 n x).wForm (regTest_metric hg dg) (regTest_metric hb db)

lemma contDiffAt_bForm (hh : ContDiffAt 𝕜 n h x) :
    ContDiffAt 𝕜 n (fun a => bForm (g a) (h a)) x :=
  contDiffAt_pi.mpr <|
    (regTest 𝕜 n x).bForm (regTest_metric hg dg) (regTest_onMS hh)

lemma contDiffAt_symForm (hv : ContDiffAt 𝕜 n v x) :
    ContDiffAt 𝕜 n (fun a => symForm (g a) (v a)) x :=
  contDiffAt_mx.mpr <|
    (regTest 𝕜 n x).symForm (regTest_metric hg dg) (regTest_onVS hv)

end Regularity

/-! ### Ring maps -/

/-- A map on all components. -/
def mapState {F : Type} (f : E → F) (g : State ι E) : State ι F :=
  (f g.1, fun i => f (g.2.1 i), fun i j => f (g.2.2 i j))

section Map

variable {F : Type} [Field E] [Field F] (f : E →+* F)

abbrev mapMS : MS ι E → MS ι F :=
  mapState (fun a => a.map f)

abbrev mapVS : VS ι E → VS ι F :=
  mapState (fun v i => f (v i))

lemma map_matrix_inv [Fintype ι] [DecidableEq ι] (g : Mx ι E) :
    g⁻¹.map f = (g.map f)⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  change _ = (f.mapMatrix g).det⁻¹ • (f.mapMatrix g).adjugate
  rw [← f.map_det, ← f.map_adjugate, ← map_inv₀]
  ext i j
  exact f.map_mul _ _

private def Side (E F : Type) : Bool → Type :=
  Bool.rec E F

private local instance sideField (b : Bool) : Field (Side E F b) :=
  Bool.rec (inferInstanceAs (Field E)) (inferInstanceAs (Field F)) b

variable [Algebra ℚ E] [Algebra ℚ F]

private local instance sideAlg (b : Bool) : Algebra ℚ (Side E F b) :=
  Bool.rec (inferInstanceAs (Algebra ℚ E)) (inferInstanceAs (Algebra ℚ F)) b

private def sideTest : Grade (Side E F) where
  ok _ g := f (g false) = g true
  zero _ := f.map_zero
  one := f.map_one
  half := f.map_rat_algebraMap _
  add {_ g h} hg hh := (f.map_add (g false) (h false)).trans (congrArg₂ (· + ·) hg hh)
  neg {_ g} hg := (map_neg f (g false)).trans (congrArg (-·) hg)
  mul {_ _ g h} hg hh := (f.map_mul (g false) (h false)).trans (congrArg₂ (· * ·) hg hh)

private def sideMS (g : MS ι E) : ∀ b, MS ι (Side E F b) :=
  Bool.rec g (mapMS f g)

private def sideVS (g : VS ι E) : ∀ b, VS ι (Side E F b) :=
  Bool.rec g (mapVS f g)

private lemma sideTest_onMS (g : MS ι E) :
    (sideTest f).OnMS 0 0 (sideMS f g) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

private lemma sideTest_onVS (v : VS ι E) :
    (sideTest f).OnVS 0 0 (sideVS f v) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

variable [Fintype ι] [DecidableEq ι] (g b h : MS ι E) (v : VS ι E)

private lemma sideTest_metric :
    (sideTest f).OnMetric 0 (sideMS f g) :=
  ⟨sideTest_onMS f g, fun i j => congrArg (fun m : Mx ι F => m i j) (map_matrix_inv f g.1)⟩

lemma map_redForm :
    (redForm g b).map f = redForm (mapMS f g) (mapMS f b) := by
  ext i j
  exact (sideTest f).redForm (sideTest_metric f g) (sideTest_metric f b) i j

lemma map_waveForm :
    (waveForm g h).map f = waveForm (mapMS f g) (mapMS f h) := by
  ext i j
  exact (sideTest f).waveForm (sideTest_metric f g) (sideTest_onMS f h) i j

lemma map_vecForm :
    (fun i => f (vecForm g v i)) = vecForm (mapMS f g) (mapVS f v) := by
  ext i
  exact (sideTest f).vecForm (sideTest_metric f g) (sideTest_onVS f v) i

lemma map_wForm :
    (fun i => f (wForm g b i)) = wForm (mapMS f g) (mapMS f b) := by
  ext i
  exact (sideTest f).wForm (sideTest_metric f g) (sideTest_metric f b) i

lemma map_bForm :
    (fun i => f (bForm g h i)) = bForm (mapMS f g) (mapMS f h) := by
  ext i
  exact (sideTest f).bForm (sideTest_metric f g) (sideTest_onMS f h) i

lemma map_symForm :
    (symForm g v).map f = symForm (mapMS f g) (mapVS f v) := by
  ext i j
  exact (sideTest f).symForm (sideTest_metric f g) (sideTest_onVS f v) i j

end Map

/-! ### Principal and frozen parts -/

section

variable [Fintype ι] [CommRing E]

section
variable {F : Type} [AddCommMonoid F] [Module E F]
variable (u : Mx ι E) (H K : ι → ι → F)

lemma tr_zero : tr u (0 : ι → ι → F) = 0 := by simp [tr]

lemma tr_add : tr u (H + K) = tr u H + tr u K := by
  simp only [tr, Pi.add_apply, smul_add, Finset.sum_add_distrib]

lemma tr_smul {R : Type} [Monoid R] [DistribMulAction R F] [SMulCommClass E R F] (c : R) :
    tr u (c • H) = c • tr u H := by
  simp only [tr, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

end

variable [Algebra ℚ E] [DecidableEq ι]
variable (g b h : MS ι E) (v : VS ι E)
variable (G : ι → ι → Mx ι E) (H : ι → ι → Mx ι E) (V : ι → ι → Vec ι E)

lemma redForm_pp :
    redForm (g + (0, 0, G)) b = redForm g b - (EE.half : E) • tr g.1⁻¹ G := by
  simp only [redForm, Prod.fst_add, Prod.snd_add, add_zero, tr_add, smul_add, sub_add_eq_sub_sub]

lemma waveForm_pp :
    waveForm g (h + (0, 0, H)) = waveForm g h + tr g.1⁻¹ H := by
  simp only [waveForm, Prod.fst_add, Prod.snd_add, add_zero, tr_add]
  exact add_right_comm ..

lemma vecForm_pp :
    vecForm g (v + (0, 0, V)) = vecForm g v + tr g.1⁻¹ V := by
  simp only [vecForm, Prod.fst_add, Prod.snd_add, add_zero, tr_add]
  exact add_right_comm ..

lemma waveForm_top :
    waveForm g (0, 0, H) = tr g.1⁻¹ H := by
  simpa only [zero_add, (linear_waveForm g).map_zero] using waveForm_pp g 0 H

lemma vecForm_top :
    vecForm g (0, 0, V) = tr g.1⁻¹ V := by
  simpa only [zero_add, (linear_vecForm g).map_zero] using vecForm_pp g 0 V

omit [Fintype ι] [DecidableEq ι] in
private lemma flat_of_scale {F : Type} [AddCommGroup F] [Module E F]
    (L : State ι F → F) (hl : IsLinearMap E L)
    (hs : ∀ (s : E) h, L (scale s h) = s^2 • L h) (h : State ι F) :
    L h = L (0, 0, h.2.2) := by
  have hv : L (h.1, 0, 0) = 0 := by simpa [scale] using hs 0 h
  have hd : L (0, h.2.1, 0) = 0 := by
    let d : State ι F := (0, h.2.1, 0)
    have e : scale (-1 : E) d = -d := by simp [scale, d]
    have k := hs (-1) d
    rw [e, hl.map_neg, neg_one_sq, one_smul] at k
    have k₂ : (2 : E) • L d = 0 := by
      rw [two_smul]
      exact (congrArg (L d + ·) k.symm).trans (add_neg_cancel (L d))
    have hi : (algebraMap ℚ E (1/2)) * 2 = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using
        congrArg (algebraMap ℚ E) (show (1/2 : ℚ)*2 = 1 by norm_num)
    change L d = 0
    rw [← one_smul E (L d), ← hi, mul_smul, k₂, smul_zero]
  have e : (h.1, 0, 0) + (0, h.2.1, 0) + (0, 0, h.2.2) = h := by simp
  calc
    _ = L ((h.1, 0, 0) + (0, h.2.1, 0) + (0, 0, h.2.2)) := congrArg L e.symm
    _ = _ := by rw [hl.map_add, hl.map_add, hv, hd, zero_add, zero_add]

lemma waveForm_flat (m : Mx ι E) (h : MS ι E) :
    waveForm (m, 0, 0) h = tr m⁻¹ h.2.2 := by
  refine (flat_of_scale _ (linear_waveForm _) ?_ h).trans (waveForm_top ..)
  intro s g
  simpa only [scale, smul_zero] using waveForm_scale s (m, 0, 0) g

lemma vecForm_flat (m : Mx ι E) (v : VS ι E) :
    vecForm (m, 0, 0) v = tr m⁻¹ v.2.2 := by
  refine (flat_of_scale _ (linear_vecForm _) ?_ v).trans (vecForm_top ..)
  intro s g
  simpa only [scale, smul_zero] using vecForm_scale s (m, 0, 0) g

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced
