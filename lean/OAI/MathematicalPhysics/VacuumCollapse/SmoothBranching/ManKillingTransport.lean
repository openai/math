module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FiniteType
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic

/-!
# Transport for Killing fields

Apply the shared finite type argument (`Man.FiniteType`) to the infinitesimal
homothety equation (constant scalar).

* `Coord.Killing`: coordinate Killing witnesses and transport through maps.
  Proves KillingAPI fields except for infinitesimalRicci, which uses additional
  curvature techniques.
* `Mfd.patchAPI`: application to manifolds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions

/-! ## Infinitesimal homothety transport -/

section
namespace Coord.Killing
open scoped VacuumCollapse.Extensions.Matrix

open FiniteType _root_.Filter _root_.Set Metric
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

variable {g : V 4 → Mat 4 4} {X : V 4 → V 4} {x : V 4} {c : ℝ}
    {U : Set (V 4)} {hom : Bool} {m : ℕ∞ω}

def coef (g : V 4 → Mat 4 4) : Coeff 4 := fun i j q =>
  match q with
  | .a | .b _ => 0
  | .c => fun z => (g z i j, fun k => 2 * christ g z k i j)

def data (c : ℝ) (X : V 4 → V 4) : Fields 4 := fun z => (c, X z)

-- The vector equation is the covector infinitesimal homothety equation,
-- with scale factor the scalar field.

lemma vec_iff {y : Fields 4} (h : DifferentiableAt ℝ (fun z => (y z).2) x) :
    (∀ i j, -pd j (field y (some i)) x + -pd i (field y (some j)) x +
      pair y (coef g i j .c) x = 0) ↔
      symgrad g (fun z => (y z).2) x = (y x).1 • g x := by
  have eq (i j : Fin 4) : pd j (field y (some i)) x = pd j (fun z => (y z).2) x i :=
    pd_apply h i
  rw [← Matrix.ext_iff]
  simp only [symgrad, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, eq]
  refine forall₂_congr fun i j => ?_
  simp only [pair, field, coef, mul_comm ((y x).2 _), mul_assoc, ← Finset.mul_sum]
  constructor <;> intro he <;> linear_combination -he

lemma solution (hX : ContDiffAt ℝ 2 X x)
    (he : symgrad g X x = c • g x) : Solution (coef g) (data c X) x := by
  refine ⟨contDiffAt_const.prodMk hX, fun i j => ?_,
    (vec_iff (y := data c X) (hX.differentiableAt (by decide))).mpr he⟩
  have hp : pair (data c X) 0 = 0 := by
    funext z
    simp [pair, field]
  have hd k : pd k (field (data c X) none) = 0 :=
    funext fun _ => pd_const c
  simp [hd, lower, coef, hp, pd_zero]

variable {I : Type*} {G : I → V 4 → Mat 4 4}

lemma t_coef {l : Filter I} (ht : TendsCAt (m + 1) l G g x) (hg : (g x).det ≠ 0)
    (i j : Fin 4) (q : Mode 4) :
    TendsCAt m l (fun t => coef (G t) i j q) (coef g i j q) x := by
  cases q with
  | a | b _ => exact contDiffAt_const.tendsCAt
  | c =>
    have hm : TendsCAt m l (fun t z k l => G t z k l) (fun z k l => g z k l) x :=
      ht.of_le le_self_add
    have hc := ht.christ le_rfl hg
    have h2 : TendsCAt m l (fun _ _ => (2 : ℝ)) (fun _ => 2) x := contDiffAt_const.tendsCAt
    unfold coef
    refine ((hm.apply i).apply j).prodMk ?_
    exact .pi fun k => h2.mul (((hc.apply k).apply i).apply j)

lemma cd_coef (hg : IsMetricAt (m + 1) g x) (i j : Fin 4) (q : Mode 4) :
    ContDiffAt ℝ m (coef g i j q) x :=
  (t_coef (l := pure ()) hg.contDiffAt.tendsCAt hg.det_ne i j q).contDiffAt

public theorem boot {n : ℕ} (hg : IsMetricAt n g x) (hX : ContDiffAt ℝ 2 X x)
    (he : symgrad g X =ᶠ[𝓝 x] c • g) : ContDiffAt ℝ n X x := by
  cases n with
  | zero => exact hX.of_le (by decide)
  | succ n =>
    rw [Nat.cast_succ] at hg ⊢
    have h : ∀ᶠ z in 𝓝 x, Solution (coef g) (data c X) z := by
      filter_upwards [hX.eventually (by decide), he] with z hz hz'
      exact solution hz hz'
    exact (FiniteType.boot h (cd_coef hg)).snd

lemma c_zero (hg : (g x).det ≠ 0) (he : symgrad g X x = c • g x)
    (hx0 : X x = 0) (hx1 : fderiv ℝ X x = 0) : c = 0 := by
  have h : c • g x = 0 := by
    rw [← he]
    ext
    simp [symgrad, hx0, pd, hx1]
  have hn : g x ≠ 0 := fun hh => hg (by simp [hh])
  exact (smul_eq_zero.mp h).resolve_right hn

lemma vanish_of_state
    (ho : IsOpen U) (hc : IsPreconnected U) (hg : ∀ x ∈ U, IsMetricAt 2 g x)
    (hs : ∀ z ∈ U, Solution (coef g) (data c X) z)
    (hx : x ∈ U) (hz : state (data c X) x = 0) : EqOn X 0 U :=
  fun _ hy => congrArg Prod.snd (vanish
    (fun _ hz' => (ho.eventually_mem hz').mono (fun p hp => hs p hp))
    (fun z hz' => cd_coef (m := 1) (hg z hz')) hc hx hz hy)

public theorem propagate
    (ho : IsOpen U) (hc : IsPreconnected U) (hg : ∀ x ∈ U, IsMetricAt 2 g x)
    (hX : ∀ x ∈ U, ContDiffAt ℝ 2 X x) (he : EqOn (symgrad g X) (c • g) U)
    (hx : x ∈ U) (hx0 : X x = 0) (hx1 : fderiv ℝ X x = 0) : EqOn X 0 U := by
  refine vanish_of_state ho hc hg (fun z hz => solution (hX z hz) (he hz)) hx ?_
  funext p
  rcases p with ⟨_ | i, _ | j⟩
  · exact c_zero (hg x hx).det_ne (he hx) hx0 hx1
  · exact pd_const c
  · exact congrFun hx0 i
  · change pd j (fun z => X z i) x = 0
    rw [pd_apply ((hX x hx).differentiableAt (by decide)), pd, hx1]; rfl

lemma normalized
    (ho : IsOpen U) (hc : IsPreconnected U) (hg : ∀ x ∈ U, IsMetricAt 2 g x)
    (hx : x ∈ U) (h : ¬ NoSymmetry hom g U) :
    ∃ y, ‖state y x‖ = 1 ∧ (hom = false → (y x).1 = 0) ∧
      ∀ z ∈ U, (y z).1 = (y x).1 ∧ Solution (coef g) y z := by
  unfold NoSymmetry at h
  push Not at h
  obtain ⟨X, c, h0, hX, he, hne⟩ := h
  have hs z hz := solution (c := c) (hX z hz) (he hz)
  have hn : state (data c X) x ≠ 0 := fun hz => hne (vanish_of_state ho hc hg hs hx hz)
  refine ⟨_, normalization hn, fun hh => ?_, fun z hz => ⟨rfl, (hs z hz).smul _⟩⟩
  change _ * c = 0
  exact mul_eq_zero_of_right _ (h0 hh)

lemma to_vec {y : Fields 4} {p : V 4} (h : Solution (coef g) y p)
    (hc : (y p).1 = c) :
    symgrad g (fun z => (y z).2) p = c • g p := by
  rw [← hc]
  exact (vec_iff (h.cd.snd.differentiableAt (by decide))).mp h.vec

variable {u : Ultrafilter I}

/-- If the witness condition fails along an ultrafilter we get failure at
the limit, with particular approximating solutions. -/
public theorem compact {D : I → Set (V 4)}
    (ho : IsOpen U) (hs : IsPreconnected U) (hx : x ∈ U) (hg : ∀ p ∈ U, (g p).det ≠ 0)
    (ht : TendsCOn 2 u G g U)
    (hd : ∀ p ∈ U, ∀ᶠ z in (u : Filter I) ×ˢ 𝓝 p, z.2 ∈ D z.1)
    (h : ∀ᶠ t in (u : Filter I), IsOpen (D t) ∧ IsPreconnected (D t) ∧
      (∀ z ∈ D t, IsMetricAt 2 (G t) z) ∧ ¬ NoSymmetry hom (G t) (D t)) :
    ∃ X c, (hom = false → c = (0 : ℝ)) ∧ ¬ EqOn X 0 U ∧
      EqOn (symgrad g X) (c • g) U ∧
      ∃ Y b, TendsCOn 2 u Y X U ∧ Tendsto b u (𝓝 c) ∧
        ∀ᶠ t in (u : Filter I), (∀ z ∈ D t, ContDiffAt ℝ 2 (Y t) z) ∧
          EqOn (symgrad (G t) (Y t)) (b t • G t) (D t) := by
  have hp p (hh : p ∈ U) : ∀ᶠ t in (u : Filter I), p ∈ D t :=
    (tendsto_id.prodMk tendsto_const_nhds).eventually (hd p hh)
  obtain ⟨Y, hY⟩ := ((h.and (hp x hx)).mono fun _ e =>
    normalized e.1.1 e.1.2.1 e.1.2.2.1 e.2 e.1.2.2.2).choice
  have he p (hh : p ∈ U) : ∀ᶠ z in (u : Filter I) ×ˢ 𝓝 p,
      Solution (coef (G z.1)) (Y z.1) z.2 := by
    filter_upwards [tendsto_fst.eventually hY, hd p hh] with z hz hz'
    exact (hz.2.2 z.2 hz').2
  obtain ⟨y, hy, h1, sol⟩ := FiniteType.compact (B := fun i => coef (G i)) (A := coef g)
    ho hs hx he (fun p hh => t_coef (m := 1) (ht p hh) (hg p hh))
    (hY.mono fun _ e => e.1)
  let c := (y x).1
  let X p := (y p).2
  have tb p hh := (hy p hh).fst.tendsto_apply tendsto_const_nhds
  have hc p (hh : p ∈ U) : (y p).1 = c :=
    tendsto_nhds_unique_of_eventuallyEq (tb p hh) (tb x hx)
      ((hY.and (hp p hh)).mono fun _ e => (e.1.2.2 p e.2).1)
  have hd' : EqOn (symgrad g X) (c • g) U :=
    fun p hh => to_vec (sol p hh) (hc p hh)
  refine ⟨X, c, fun e => tendsto_nhds_unique_of_eventuallyEq (tb x hx)
    tendsto_const_nhds (hY.mono fun _ h' => h'.2.1 e), ?_, hd', fun t p => (Y t p).2,
    fun t => (Y t x).1, fun p hh => (hy p hh).snd, tb x hx, ?_⟩
  · intro hz
    have h0 : c = 0 := by
      refine c_zero (hg x hx) (hd' hx) (hz hx) ?_
      rw [(hz.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq]
      simp
    have he' : y =ᶠ[𝓝 x] 0 :=
      (ho.eventually_mem hx).mono fun p hh => Prod.ext ((hc p hh).trans h0) (hz hh)
    rw [state_zero he', norm_zero] at h1
    exact zero_ne_one h1
  · filter_upwards [hY] with t ht'
    have d := ht'.2.2
    exact ⟨fun p hh => (d p hh).2.cd.snd, fun p hh => to_vec (d p hh).2 (d p hh).1⟩

public theorem inset_ball {r : ℝ}
    (w : NoSymmetry hom g (ball x r)) (h : 0 < r)
    (hg : ∀ z ∈ ball x r, IsMetricAt 2 g z) :
    ∃ s ∈ Ioo 0 r, NoSymmetry hom g (ball x s) := by
  by_contra! hn
  let v := Ultrafilter.of (𝓝[<] r)
  have hr : Tendsto id (v : Filter ℝ) (𝓝 r) :=
    tendsto_id.mono_right ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds)
  have he : ∀ᶠ s in (v : Filter ℝ), s ∈ Ioo 0 r :=
    Ultrafilter.of_le _ (Ioo_mem_nhdsLT h)
  have hd p (hp : p ∈ ball x r) : ∀ᶠ z in (v : Filter ℝ) ×ˢ 𝓝 p, z.2 ∈ ball x z.1 :=
    (tendsto_snd.dist tendsto_const_nhds).eventually_lt (hr.comp tendsto_fst) hp
  obtain ⟨X, c, hc, hne, heq, _, _, ht, _⟩ := compact (u := v) (D := ball x)
    (G := fun _ => g) (g := g) (hom := hom)
    isOpen_ball (convex_ball _ _).isPreconnected (mem_ball_self h)
    (fun p hp => (hg p hp).det_ne)
    (fun p hp => (hg p hp).contDiffAt.tendsCAt)
    hd (he.mono fun s hs => ⟨isOpen_ball, (convex_ball _ _).isPreconnected,
      fun z hz => hg z (ball_subset_ball hs.2.le hz), hn s hs⟩)
  exact hne (w X c hc (fun p hp => (ht p hp).contDiffAt) heq)

sb_fix_matrix

/-! ## Lie derivative and symmetrized derivative -/

variable {Y f : V 4 → V 4} {h : V 4 → Mat 4 4}

public lemma symgrad_congr (hg : g =ᶠ[𝓝 x] h) (he : X =ᶠ[𝓝 x] Y) :
    symgrad g X x = symgrad h Y x := by
  simp only [symgrad, he.pd_eq, christ_congr hg, he.self_of_nhds]

public lemma lieDeriv_congr (he : X =ᶠ[𝓝 x] Y) (hg : g =ᶠ[𝓝 x] h) :
    lieDeriv X g x = lieDeriv Y h x := by
  rw [lieDeriv, lieDeriv, hg.fderiv_eq, he.jacmat_eq, he.self_of_nhds, hg.self_of_nhds]

public lemma lieDeriv_smul (c : ℝ) : lieDeriv X (c • g) x = c • lieDeriv X g x := by
  simp only [lieDeriv, fderiv_const_smul_field, Pi.smul_apply,
    smul_apply, smul_add, Matrix.smul_mul, Matrix.mul_smul]

lemma lower_raise {M : Mat 4 4} (hm : M.det ≠ 0) (v : V 4) :
    M *ᵥ (M⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm),
    Matrix.one_mulVec]

lemma raise_lower {M : Mat 4 4} (hm : M.det ≠ 0) (v : V 4) :
    M⁻¹ *ᵥ (M *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm),
    Matrix.one_mulVec]

lemma contract (hg : IsMetricAt 1 g x) (v : V 4) (i j : Fin 4) :
    2 * ∑ k, christ g x k i j * (g x *ᵥ v) k =
    (pd i g x *ᵥ v) j + (pd j g x *ᵥ v) i - fderiv ℝ g x v i j := by
  let R l := pd i g x j l + pd j g x i l - pd l g x i j
  calc
    _ = ∑ l, ∑ k, R l * ((g x)⁻¹ l k * (g x *ᵥ v) k) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [christ, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
        one_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hg.isSymm.inv.apply]
      rw [mul_assoc]
      exact mul_left_comm _ _ _
    _ = ∑ l, R l * v l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum]
      exact congrArg _ (congrFun (raise_lower hg.det_ne v) l)
    _ = _ := by
      rw [fderiv_apply_eq_sum_pd]
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by unfold R; ring

public theorem lieDeriv_eq_symgrad
    (hg : IsMetricAt 1 g x) (hX : DifferentiableAt ℝ X x) :
    lieDeriv X g x = symgrad g (fun y => g y *ᵥ X y) x := by
  have hd := hg.contDiffAt.differentiableAt (by decide)
  ext i j
  have e : ((jacmat X x)ᵀ * g x) i j = (g x *ᵥ pd i X x) j := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hg.isSymm.apply, mul_comm]
    rfl
  have e' : (g x * jacmat X x) i j = (g x *ᵥ pd j X x) i := rfl
  simp only [symgrad, lieDeriv, Matrix.of_apply, Matrix.add_apply, e, e',
    pd_matrix_mulVec hd hX, Pi.add_apply, contract hg]
  ring

public theorem symgrad_eq_lieDeriv
    (hg : IsMetricAt 1 g x) (hX : DifferentiableAt ℝ X x) :
    symgrad g X x = lieDeriv (fun y => (g y)⁻¹ *ᵥ X y) g x := by
  have hi := (hg.contDiffAt.matrix_inv hg.det_ne).differentiableAt (by decide)
  rw [lieDeriv_eq_symgrad hg (hi.matrix_mulVec hX)]
  exact symgrad_congr .rfl <|
    hg.eventually_det_ne.mono fun _ hy => (lower_raise hy _).symm

public theorem vector_iff (hg : ∀ x ∈ U, IsMetricAt 2 g x) :
    NoSymmetry hom g U ↔ ∀ X c, (hom = false → c = (0 : ℝ)) →
      (∀ x ∈ U, ContDiffAt ℝ 2 X x) →
      EqOn (lieDeriv X g) (c • g) U → EqOn X 0 U := by
  have hg1 x hx := (hg x hx).of_le (s := 1) (by decide)
  constructor
  · intro h X c hc hX he x hx
    have hz : g x *ᵥ X x = 0 := h _ c hc
      (fun y hy => (hg y hy).contDiffAt.matrix_mulVec (hX y hy))
      (fun y hy => (lieDeriv_eq_symgrad (hg1 y hy)
        ((hX y hy).differentiableAt (by decide))).symm.trans (he hy))
      hx
    rw [← raise_lower (hg x hx).det_ne (X x), hz, Matrix.mulVec_zero]
    rfl
  · intro h X c hc hX he x hx
    have hz : (g x)⁻¹ *ᵥ X x = 0 := h _ c hc
      (fun y hy =>
        ((hg y hy).contDiffAt.matrix_inv (hg y hy).det_ne).matrix_mulVec (hX y hy))
      (fun y hy => (symgrad_eq_lieDeriv (hg1 y hy)
        ((hX y hy).differentiableAt (by decide))).symm.trans (he hy))
      hx
    rw [← lower_raise (hg x hx).det_ne (X x), hz, Matrix.mulVec_zero]
    rfl

public theorem propagate_vec
    (ho : IsOpen U) (hs : IsPreconnected U) (hg : ∀ x ∈ U, IsMetricAt 2 g x)
    (hX : ∀ x ∈ U, ContDiffAt ℝ 2 X x) (he : EqOn (lieDeriv X g) (c • g) U)
    (hx : x ∈ U) (hz : X =ᶠ[𝓝 x] 0) : EqOn X 0 U := by
  let Y y := g y *ᵥ X y
  have hz' : Y =ᶠ[𝓝 x] 0 := by
    filter_upwards [hz] with y hy
    simp only [Y, hy, Pi.zero_apply, Matrix.mulVec_zero]
  have hY : EqOn Y 0 U :=
    propagate ho hs hg (fun y hy => (hg y hy).contDiffAt.matrix_mulVec (hX y hy))
      (fun y hy => (lieDeriv_eq_symgrad ((hg y hy).of_le (by decide))
        ((hX y hy).differentiableAt (by decide))).symm.trans (he hy))
      hx hz'.self_of_nhds (by rw [hz'.fderiv_eq]; simp)
  intro y hy
  rw [← raise_lower (hg y hy).det_ne (X y),
    show g y *ᵥ X y = 0 from hY hy, Matrix.mulVec_zero]
  rfl

/-! ## Naturality -/

lemma jac_diff (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (jacmat f) x :=
  (hf.jacmat (r := 1) (by decide)).differentiableAt (by decide)

lemma jac_sym (hf : ContDiffAt ℝ 2 f x) (v w : V 4) :
    fderiv ℝ (jacmat f) x v *ᵥ w = fderiv ℝ (jacmat f) x w *ᵥ v := by
  have eq := ((matCL 4 4).hasFDerivAt.comp x (jac_diff hf).hasFDerivAt).fderiv
  rw [show _ ∘ jacmat f = fderiv ℝ f from funext (matCL_jacmat f)] at eq
  have h := (hf.isSymmSndFDerivAt (by simp)).eq v w
  rw [eq] at h
  exact h

lemma jac_rel (hf : ContDiffAt ℝ 2 f x) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y (f x))
    (hr : (fun z => jacmat f z *ᵥ X z) =ᶠ[𝓝 x] Y ∘ f) :
    fderiv ℝ (jacmat f) x (X x) + jacmat f x * jacmat X x = jacmat Y (f x) * jacmat f x := by
  refine Matrix.mulVec_injective (funext fun v => ?_)
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, jacmat_mulVec X, jac_sym hf,
    ← isBoundedBilinearMap_matrix_mulVec.fderiv_comp_apply (jac_diff hf) hX]
  rw [hr.fderiv_eq, ← jacmat_mulVec, jacmat_comp hY (hf.differentiableAt (by decide))]

public lemma fderiv_pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F L : E → Mat 4 4} {z : E} (hF : DifferentiableAt ℝ F z)
    (hL : DifferentiableAt ℝ L z) (v : E) :
    fderiv ℝ (fun y => pull (F y) (L y)) z v =
      ((fderiv ℝ L z v)ᵀ * F z + (L z)ᵀ * fderiv ℝ F z v) * L z +
      (L z)ᵀ * F z * fderiv ℝ L z v := by
  have ht : fderiv ℝ (fun y => (L y)ᵀ) z v = (fderiv ℝ L z v)ᵀ :=
    DFunLike.congr_fun
      ((transposeL : Mat 4 4 →L[ℝ] Mat 4 4).hasFDerivAt.comp z hL.hasFDerivAt).fderiv v
  unfold pull
  rw [isBoundedBilinearMap_matrix_mul.fderiv_comp_apply
    (hL.matrix_transpose.matrix_mul hF) hL,
    isBoundedBilinearMap_matrix_mul.fderiv_comp_apply hL.matrix_transpose hF, ht]

lemma lie_alg (G P J H B : Mat 4 4) :
    let D := B * J - J * H
    ((Dᵀ * G + Jᵀ * P) * J + Jᵀ * G * D) +
        (Hᵀ * pull G J + pull G J * H) =
      pull (P + (Bᵀ * G + G * B)) J := by
  simp only [pull, Matrix.transpose_sub, Matrix.transpose_mul, mul_add, mul_sub,
    add_mul, sub_mul, mul_assoc]
  abel

/-- Naturality when the vector fields are f-related (f need not be invertible). -/
public theorem lie_pullback (hf : ContDiffAt ℝ 2 f x)
    (hg : DifferentiableAt ℝ g (f x))
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y (f x))
    (hr : (fun z => jacmat f z *ᵥ X z) =ᶠ[𝓝 x] Y ∘ f) :
    lieDeriv X (pullback f g) x = pullback f (lieDeriv Y g) x := by
  have hd := hf.differentiableAt (by decide)
  have e : fderiv ℝ f x (X x) = Y (f x) := by
    rw [← jacmat_mulVec]
    exact hr.self_of_nhds
  unfold pullback lieDeriv
  rw [fderiv_pull (F := fun z => g (f z)) (hg.comp x hd) (jac_diff hf),
    fderiv_fun_comp x hg hd, ContinuousLinearMap.comp_apply, e,
    eq_sub_of_add_eq (jac_rel hf hX hY hr)]
  exact lie_alg ..

/-- Regularity and Lie equation pull back along a local diffeomorphism,
assuming the fields are already related. -/
public theorem pull_solution {b : ℝ}
    (hf : ContDiffAt ℝ 3 f x)
    (hj : ∀ᶠ z in 𝓝 x, (jacmat f z).det ≠ 0)
    (hh : IsMetricAt 2 h (f x))
    (hg : g =ᶠ[𝓝 x] b • pullback f h)
    (hY : ContDiffAt ℝ 2 Y (f x)) (he : lieDeriv Y h (f x) = c • h (f x))
    (hr : (fun z => jacmat f z *ᵥ X z) =ᶠ[𝓝 x] Y ∘ f) :
    ContDiffAt ℝ 2 X x ∧ lieDeriv X g x = c • g x := by
  have hf2 := hf.of_le (m := 2) (by decide)
  have hX : ContDiffAt ℝ 2 X x := by
    have hd : ContDiffAt ℝ 2 (jacmat f) x := hf.jacmat (by decide)
    refine ((hd.matrix_inv hj.self_of_nhds).matrix_mulVec
      (hY.comp x hf2)).congr_of_eventuallyEq ?_
    filter_upwards [hj, hr] with z hz hz'
    rw [← hz', raise_lower hz]
  refine ⟨hX, ?_⟩
  rw [lieDeriv_congr .rfl hg, lieDeriv_smul, hg.self_of_nhds, Pi.smul_apply, smul_comm c b,
    lie_pullback hf2 (hh.contDiffAt.differentiableAt (by decide))
      (hX.differentiableAt (by decide)) (hY.differentiableAt (by decide)) hr]
  simp only [pullback, he, pull, Matrix.mul_smul, Matrix.smul_mul]

public theorem transfer {U' : Set (V 4)} (w : NoSymmetry hom g U)
    (ho : IsOpen U) (hne : U.Nonempty) (ho' : IsOpen U') (hc : IsPreconnected U')
    (hh : ∀ x ∈ U', IsMetricAt 2 h x)
    (f : V 4 → V 4) (hf : MapsTo f U U')
    (hf3 : ∀ x ∈ U, ContDiffAt ℝ 3 f x) (hfj : ∀ x ∈ U, (jacmat f x).det ≠ 0)
    {b : ℝ} (hb : b ≠ 0) (he : EqOn g (b • pullback f h) U) : NoSymmetry hom h U' := by
  have hge x hx := he.eventuallyEq_of_mem (ho.mem_nhds (x := x) hx)
  have hg x (hx : x ∈ U) : IsMetricAt 2 g x :=
    (((hh _ (hf hx)).pullback (hf3 x hx) (hfj x hx)).smul hb).congr (hge x hx)
  rw [vector_iff hh]
  intro Y c hc0 hY heY
  let X z := (jacmat f z)⁻¹ *ᵥ Y (f z)
  have hr z hz : jacmat f z *ᵥ X z = Y (f z) := lower_raise (hfj z hz) _
  have hX z hz := pull_solution (X := X) (hf3 z hz)
    ((ho.eventually_mem hz).mono hfj) (hh _ (hf hz)) (hge z hz)
    (hY _ (hf hz)) (heY (hf hz)) ((ho.eventually_mem hz).mono hr)
  have hzero := (vector_iff hg).mp w X c hc0 (fun z hz => (hX z hz).1)
    (fun z hz => (hX z hz).2)
  obtain ⟨x, hx⟩ := hne
  refine propagate_vec ho' hc hh hY heY (hf hx) ?_
  have hm : map f (𝓝 x) = 𝓝 (f x) :=
    (cdAt_flat_iff.mpr (hf3 x hx)).map_nhds_eq (by decide)
      (by rw [← jacmat_eq_jac]; exact hfj x hx)
  rw [← hm, EventuallyEq, eventually_map]
  filter_upwards [ho.eventually_mem hx] with z hz
  rw [← hr z hz, hzero hz, Pi.zero_apply, Matrix.mulVec_zero]
  rfl

end Coord.Killing
end

section
namespace Coord

open Killing _root_.Filter
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise

public theorem symgrad_pullback {f X : V 4 → V 4} {g : V 4 → Mat 4 4} {x : V 4}
    (hf : ContDiffAt ℝ 2 f x) (hg : IsMetricAt 1 g (f x))
    (hj : (jacmat f x).det ≠ 0) (hX : DifferentiableAt ℝ X (f x)) :
    symgrad (pullback f g) (fun z => (jacmat f z)ᵀ *ᵥ X (f z)) x =
      pullback f (symgrad g X) x := by
  let Y z := (g z)⁻¹ *ᵥ X z
  let Z z := (jacmat f z)⁻¹ *ᵥ Y (f z)
  have hd := hg.contDiffAt.differentiableAt (by decide)
  have hY : DifferentiableAt ℝ Y (f x) := (hd.matrix_inv hg.det_ne).matrix_mulVec hX
  have hZ : DifferentiableAt ℝ Z x :=
    ((jac_diff hf).matrix_inv hj).matrix_mulVec (hY.comp x (hf.differentiableAt (by decide)))
  have hr : (fun z => jacmat f z *ᵥ Z z) =ᶠ[𝓝 x] Y ∘ f :=
    ((continuous_id.matrix_det.continuousAt.comp
      (jac_diff hf).continuousAt).eventually_ne hj).mono fun _ hz => lower_raise hz _
  have he : (fun z => (jacmat f z)ᵀ *ᵥ X (f z)) =ᶠ[𝓝 x]
      fun z => pullback f g z *ᵥ Z z := by
    filter_upwards [hr, hf.continuousAt.eventually hg.eventually_det_ne] with z hz hg'
    rw [pullback, pull, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz]
    simp only [Function.comp_apply, Y, lower_raise hg']
  rw [symgrad_congr .rfl he,
    ← Killing.lieDeriv_eq_symgrad (hg.pullback hf hj) hZ,
    lie_pullback hf hd hZ hY hr,
    pullback, pullback, Killing.symgrad_eq_lieDeriv hg hX]

end Coord
end

/-! ## Witness patches on a manifold -/

section
namespace Mfd
open _root_.Set _root_.Filter Metric Coord.Killing
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

variable {M : Mfd 4} {g : M → Mat 4 4} {U : Set M} {X : M → V 4}

lemma vecChart_chart {p q : M} (hp : p ∈ (M.chart q).source) :
    M.vecChart X (M.chart q) (M.chart q p) = jac M (flat 4) (M.chart q) p *ᵥ X p := by
  rw [vecChart, (M.chart q).left_inv hp]

lemma vecChart_zero {p q : M} (hp : p ∈ (M.chart q).source) :
    M.vecChart X (M.chart q) =ᶠ[𝓝 (M.chart q p)] 0 ↔ X =ᶠ[𝓝 p] 0 := by
  rw [← (M.chart q).map_nhds_eq hp, EventuallyEq, eventually_map]
  have he := (M.chart q).open_source.eventually_mem hp
  constructor <;> intro h <;> filter_upwards [he, h] with z hz h0
  · rw [vecChart_chart hz] at h0
    rw [← raise_lower ((M.isChart q).det_jac_ne hz) (X z),
      h0, Pi.zero_apply, Matrix.mulVec_zero]
    rfl
  · rw [vecChart_chart hz, h0, Pi.zero_apply, Matrix.mulVec_zero]
    rfl

public lemma IsKilling.propagate (hX : M.IsKilling g U X)
    (ho : IsOpen U) (hc : IsPreconnected U) (hg : ∀ p ∈ U, M.IsMetricAt 2 g p)
    {p : M} (hp : p ∈ U) (hz : X =ᶠ[𝓝 p] 0) : EqOn X 0 U := by
  let W := {q | X =ᶠ[𝓝 q] 0}
  have hw : IsOpen W := isOpen_iff_mem_nhds.mpr fun _ h =>
    (show X =ᶠ[_] 0 from h).eventuallyEq_nhds
  suffices U ⊆ W from fun _ h => (show X =ᶠ[_] 0 from this h).self_of_nhds
  refine hc.subset_of_closure_inter_subset hw ⟨p, hp, hz⟩ ?_
  rintro q ⟨hf, hq⟩
  let e := M.chart q
  have hm := M.mem q
  -- work on a chart ball
  have he : ∀ᶠ y in 𝓝 (e q),
      Coord.IsMetricAt 2 (M.inChart g e) y ∧
      ContDiffAt ℝ 2 (M.vecChart X e) y ∧
      Coord.lieDeriv (M.vecChart X e) (M.inChart g e) y = 0 := by
    rw [← e.map_nhds_eq hm, eventually_map]
    filter_upwards [e.open_source.eventually_mem hm, ho.eventually_mem hq] with t ht ht'
    exact ⟨(hg t ht').chart ht, hX t ht' q ht⟩
  obtain ⟨r, hr, hball⟩ := nhds_basis_ball.eventually_iff.mp he
  obtain ⟨t, ht0, ht, ht'⟩ := ((mem_closure_iff_frequently.mp hf).and_eventually
    ((e.open_source.eventually_mem hm).and ((e.continuousAt hm).eventually
      (isOpen_ball.eventually_mem (mem_ball_self hr))))).exists
  have h0 : EqOn (M.vecChart X e) 0 (ball (e q) r) := by
    refine propagate_vec (c := 0) isOpen_ball (convex_ball _ _).isPreconnected
      (fun _ hy => (hball hy).1) (fun _ hy => (hball hy).2.1) ?_ ht' ((vecChart_zero ht).mpr ht0)
    rw [zero_smul]
    exact fun _ hy => (hball hy).2.2
  exact (vecChart_zero hm).mp (h0.eventuallyEq_of_mem (ball_mem_nhds _ hr))

variable {x : V 4} {f : V 4 → M} {Y : V 4 → V 4}

-- Express the pullback equation through a preferred chart.

lemma pull_eqn (hX : M.IsKilling g U X)
    (hf : CdAt (flat 4) M 3 f x) (hg : M.IsMetricAt 2 g (f x)) (hx : f x ∈ U)
    (hj : ∀ᶠ z in 𝓝 x, CdAt (flat 4) M 3 f z ∧ (jac (flat 4) M f z).det ≠ 0)
    (hr : ∀ᶠ z in 𝓝 x, jac (flat 4) M f z *ᵥ Y z = X (f z)) :
    ContDiffAt ℝ 2 Y x ∧ Coord.lieDeriv Y ((flat 4).pullback M f g) x = 0 := by
  let e := M.chart (f x)
  have he := M.isChart (f x)
  have hm : f x ∈ e.source := M.mem _
  have h0 := (flat 4).mem x
  have hc : ContDiffAt ℝ 3 (e ∘ f) x := hf.contDiffAt h0 hm
  have hem := hf.continuousAt.eventually (e.open_source.eventually_mem hm)
  have hjac z (hz : f z ∈ e.source) (hd : CdAt (flat 4) M 3 f z) :
      jacmat (e ∘ f) z = jac M (flat 4) e (f z) * jac (flat 4) M f z := by
    rw [jacmat_eq_jac]
    exact jac_comp (M := flat 4) (N := M) (P := flat 4) (f := f) (g := e) z
      (he.cdAt hz) (hd.of_le (by decide))
  have hj' : ∀ᶠ z in 𝓝 x, (jacmat (e ∘ f) z).det ≠ 0 := by
    filter_upwards [hem, hj] with z hz hd
    rw [hjac z hz hd.1, Matrix.det_mul]
    exact mul_ne_zero (he.det_jac_ne hz) hd.2
  have hr' : (fun z => jacmat (e ∘ f) z *ᵥ Y z) =ᶠ[𝓝 x] M.vecChart X e ∘ (e ∘ f) := by
    filter_upwards [hem, hj, hr] with z hz hd hrz
    rw [hjac z hz hd.1, ← Matrix.mulVec_mulVec, hrz]
    exact (vecChart_chart hz).symm
  obtain ⟨hcd, heq⟩ := hX (f x) hx _ hm
  have hp := inChart_pullback (hf.of_le (by decide)) h0 hm g
  rw [inChart_flat] at hp
  have h := pull_solution (b := 1) (c := 0) (g := (flat 4).pullback M f g)
    (Y := M.vecChart X e) (h := M.inChart g e) hc hj' hg.coord
    (by rw [one_smul]; exact hp) hcd (by rw [zero_smul]; exact heq) hr'
  rwa [zero_smul] at h

public theorem patchAPI : KillingPatch.API where
  noKilling h ho hc _ hg X hX := by
    obtain ⟨F, a, r, hr, hf, _, hj, hn⟩ := h
    let Z z := (jac (flat 4) _ F z)⁻¹ *ᵥ X (F z)
    have hm z hz := isMetricAt_flat_iff.mp
      ((hg _ (hf hz)).pullback (hj z hz).1 (hj z hz).2)
    have he z hz : jac (flat 4) _ F z *ᵥ Z z = X (F z) := lower_raise (hj z hz).2 _
    have hp z hz := pull_eqn hX (hj z hz).1 (hg _ (hf hz)) (hf hz)
      ((isOpen_ball.eventually_mem hz).mono hj)
      ((isOpen_ball.eventually_mem hz).mono he)
    have h0 := (vector_iff hm).mp hn Z 0 (fun _ => rfl) (fun z hz => (hp z hz).1)
      (by rw [zero_smul]; exact fun z hz => (hp z hz).2)
    have ha : a ∈ ball a r := mem_ball_self hr
    refine hX.propagate ho hc hg (hf ha) ?_
    rw [← (hj a ha).1.map_nhds_eq (by decide) (hj a ha).2, EventuallyEq, eventually_map]
    filter_upwards [isOpen_ball.eventually_mem ha] with z hz
    rw [← he z hz, h0 hz, Pi.zero_apply, Matrix.mulVec_zero]
    rfl

end Mfd
end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Mfd.patchAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
