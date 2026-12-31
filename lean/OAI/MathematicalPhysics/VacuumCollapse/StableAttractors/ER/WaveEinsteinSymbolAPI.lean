module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import Mathlib.Analysis.SpecialFunctions.Sqrt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools

-- internal

/-!
# Symbol API (V A2, E1; Stock)

Continuing SymbolRing:
* temporal screen construction;
* amplification and openness for pointwise damping.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped PolyRel.Tactic Tensor

open Filter Topology Raw

lemma timePartner_pair {u : Ten ℝ} {ξ : X 4}
    (hn : quad u ξ = 0) (ht : mv u ξ 0 ≠ 0) :
    PairNull u ξ (timePartner u ξ) := /-impl-/ by
  apply partner_pair hn
  rw [bil_comm, ← dot_mv, smul_dotProduct, dtCov_dot]
  exact inv_mul_cancel₀ ht

/-! ## Spatial axes on screen -/

/-- Gram–Schmidt on the axes with pivot `i`, for spatial frequency k. -/
def gramScreen (i : Fin 3) (g : Ten ℝ) (k : X 3) : Basis2 ℝ :=
  let base (j : Fin 3) := X.cons 0 (Pi.single j (1 : ℝ) - Pi.single i (k j / k i))
  let unit (v : X 4) := (Real.sqrt (quad g v))⁻¹ • v
  let e := unit (base (i+1))
  let f := base (i+2)
  ![e, unit (f - bil g e f • e)]

section
variable {i : Fin 3} {g : Ten ℝ} {ξ : X 4}

lemma gramScreen_time (i : Fin 3) (g : Ten ℝ) (k : X 3) (j : Fin 2) :
    gramScreen i g k j 0 = 0 := /-impl-/ by
  fin_cases j <;> simp [gramScreen]

lemma gramScreen_properties (hg : Temporal (unpack g)) {k : X 3} (hi : k i ≠ 0) :
    CAt ⊤ (Function.uncurry (gramScreen i)) (g, k) ∧
    ∀ ξ : X 4, X.tail ξ = k → Screen g ξ (gramScreen i g k) := /-impl-/ by
  let y := (g, k)
  let B (j : Fin 3) (x : Ten ℝ × X 3) :=
    X.cons 0 (Pi.single j (1 : ℝ) - Pi.single i (x.2 j / x.2 i))
  let U (x : Ten ℝ × X 3) (v : X 4) := (Real.sqrt (quad x.1 v))⁻¹ • v
  let E x := U x (B (i+1) x)
  let M x := B (i+2) x - bil x.1 (E x) (B (i+2) x) • E x
  let F x := U x (M x)
  have h1 : i+1 ≠ i := by omega
  have h2 : i+2 ≠ i := by omega
  have h3 : i+2 ≠ i+1 := by omega
  -- Pivots preserve unit coordinate, so slice lengths positive.
  have pos (v : X 4) (hv : v 0 = 0) (j : Fin 4) (hj : v j = 1) : 0 < quad g v :=
    hg.pos (fun h => by simp [h] at hj) (by rw [dtCov_dot, hv])
  have p : 0 < quad g (B (i+1) y) :=
    pos _ rfl (i+1).succ (by simp [B, h1])
  have q : 0 < quad g (M y) := by
    apply pos _ _ (i+2).succ <;> simp [M, E, U, B, h2, h3]
  constructor
  -- Smooth dependence
  · have hb (j : Fin 3) : CAt ⊤ (B j) y := by
      unfold CAt B
      rw [← ContinuousLinearMap.single_apply ℝ (fun _ => ℝ) i]
      fun_prop (disch := exact hi)
    have hu (v : Ten ℝ × X 3 → X 4) (hv : CAt ⊤ v y) (hp : 0 < quad g (v y)) :
        CAt ⊤ (fun x => U x (v x)) y := by
      have hx : CAt ⊤ (fun x => quad x.1 (v x)) y := by polysmooth
      exact ((hx.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').smul hv
    have he : CAt ⊤ E y := hu _ (hb _) p
    have hm : CAt ⊤ M y := by unfold M; polysmooth <;> apply hb
    have hf : CAt ⊤ F y := hu _ hm q
    rw [CAt, contDiffAt_pi, Fin.forall_fin_two]
    exact ⟨he, hf⟩
  -- Screen condition
  intro ξ hξ
  change Screen g ξ ![E y, F y]
  have hb (j : Fin 3) : ξ ⬝ᵥ B j y = 0 := by
    simp only [B, X.dot_tail ξ, X.cons_zero, X.tail_cons, y, mul_zero, zero_add, hξ]
    rw [dotProduct_sub, dotProduct_single, dotProduct_single, mul_one, mul_div_cancel₀ _ hi,
      sub_self]
  constructor
  · have he : ξ ⬝ᵥ E y = 0 := by simp [E, U, dotProduct_smul, hb]
    have hf : ξ ⬝ᵥ F y = 0 := by simp [F, U, M, dotProduct_smul, dotProduct_sub, hb, he]
    exact Fin.forall_fin_two.mpr ⟨he, hf⟩
  have unit (v : X 4) (hp : 0 < quad g v) : bil g (U y v) (U y v) = 1 := by
    calc
      _ = (Real.sqrt (quad g v))⁻¹ ^ 2 * quad g v := by
        ein_tensor [U, y, quad, bil]
      _ = 1 := by rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have ue : bil g (E y) (E y) = 1 := unit _ p
  have ef : bil g (E y) (F y) = 0 := by ein_tensor [F, U, M, y, bil] with [ue]
  rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  exact ⟨⟨ue, ef⟩, ⟨(bil_comm ..).trans ef, unit _ q⟩⟩

lemma gramScreen_smooth (hg : Temporal (unpack g)) {k : X 3} (hi : k i ≠ 0) :
    CAt ⊤ (Function.uncurry (gramScreen i)) (g, k) := /-impl-/
  (gramScreen_properties hg hi).1

lemma gramScreen_screen (hg : Temporal (unpack g)) (hi : ξ i.succ ≠ 0) :
    Screen g ξ (gramScreen i g (X.tail ξ)) := /-impl-/
  (gramScreen_properties hg (k := X.tail ξ) hi).2 ξ rfl

lemma gramScreen_smul (i : Fin 3) (g : Ten ℝ) (k : X 3) {s : ℝ} (hs : s ≠ 0) :
    gramScreen i g (s • k) = gramScreen i g k := /-impl-/ by
  simp only [gramScreen, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hs]

lemma screen_timePartner {e : Basis2 ℝ}
    (he : Screen g ξ e) (ht : ∀ j, e j 0 = 0) (u : Ten ℝ) :
    Screen g (timePartner u ξ) e := /-impl-/ by
  refine ⟨fun j => ?_, he.ortho⟩
  simp only [timePartner, partner, sub_dotProduct, smul_dotProduct, he.ker, dtCov_dot,
    ht, smul_zero, sub_self]

lemma null_spatial (hg : Temporal (unpack g)) (hn : quad (invTen g) ξ = 0) (hz : ξ ≠ 0) :
    mv (invTen g) ξ 0 ≠ 0 ∧ ∃ j : Fin 3, ξ j.succ ≠ 0 := /-impl-/ by
  have hu := invTen_isInv_temporal hg
  have h0 : mv (invTen g) ξ 0 ≠ 0 := by
    intro he
    have hne : mv (invTen g) ξ ≠ 0 := fun h => hz (by
      rw [← hu.mv_mv ξ, h]; ein_tensor [mv])
    have hp : 0 < quad g (mv (invTen g) ξ) := hg.pos hne (by rw [dtCov_dot, he])
    rw [quad, ← dot_mv, hu.mv_mv, dotProduct_comm, dot_mv] at hp
    exact hp.ne' hn
  refine ⟨h0, ?_⟩
  by_contra! h
  rw [quad, ← dot_mv, dotProduct, Fin.sum_univ_succ] at hn
  simp only [h, zero_mul, Finset.sum_const_zero, add_zero] at hn
  apply hz
  funext i
  exact Fin.cases ((mul_eq_zero.mp hn).resolve_right h0) h i

end

/-! ## Strict damping -/

/-- Same fact as `invTen_cAt` (without further imports). -/
lemma invTen_reg {g : Ten ℝ} (hd : Mat.det (unpack g) ≠ 0) :
    CAt ⊤ invTen g := /-impl-/ by
  have h : CAt ⊤ (fun g : Ten ℝ => Mat.inv (unpack g)) g :=
    (Mat.smoothAt_inv hd).comp g (show CAt ⊤ unpack g by polysmooth)
  unfold invTen
  polysmooth

lemma rest_smooth {g : Ten ℝ} {T : X 4} (hg : Temporal (unpack g))
    (ht : Timelike (unpack g) dtCov T) :
    CAt ⊤ (Function.uncurry rest) (g, T) := /-impl-/ by
  have hi : CAt ⊤ (fun x => invTen x.1) (g, T) :=
    (invTen_reg hg.lorentz.det).comp (f := Prod.fst) (g := invTen) (g, T) contDiffAt_id.fst
  have hh : CAt ⊤ (fun x => 2 / quad x.1 x.2) (g, T) := by
    apply contDiffAt_const.div
    · change CAt _ _ _
      polysmooth
    · exact ht.1.ne
  unfold Function.uncurry rest
  apply ContDiffAt.prodMk <;> change CAt _ _ _ <;> polysmooth

namespace Damping

def defect (u N : Ten ℝ) (dN : Four (Ten ℝ)) (drift : X 4 → X 4 → X 4)
    (ξ v : X 4) : ℝ :=
  quad (gDrift u dN ξ) v + 2 * bil N v (drift ξ v) -
    (-200 * mv u ξ 0 * quad N v)

lemma of_sphere {u N : Ten ℝ} {dN : Four (Ten ℝ)} {drift : X 4 → X 4 → X 4}
    (hh : ∀ (ξ v : X 4) (r s : ℝ), drift (r • ξ) (s • v) = (r*s) • drift ξ v)
    (hs : ∀ ξ v : X 4, ‖ξ‖ = 1 → ‖v‖ = 1 →
      quad u ξ = 0 → 0 < mv u ξ 0 → defect u N dN drift ξ v < 0) :
    StrictOne u N dN drift := /-impl-/ by
  intro ξ hn ht v hv
  have hx : ξ ≠ 0 := by
    intro hx
    exact ht.ne' (by rw [hx]; ein_tensor [mv])
  let r := ‖ξ‖⁻¹
  let s := ‖v‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hx)
  have ht' : 0 < mv u (r • ξ) 0 := by
    rw [show mv u _ 0 = r * mv u ξ 0 by ein_tensor [mv]]
    exact mul_pos hr ht
  have unit (x : X 4) (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have h : (r*s^2) * defect u N dN drift ξ v < 0 := calc
    _ = defect u N dN drift (r • ξ) (s • v) := by
      ein_tensor [defect, hh, quad, bil, mv, gDrift]
    _ < 0 := hs _ _ (unit _ hx) (unit _ hv)
      (by ein_tensor [quad, bil] with [hn]) ht'
  exact sub_neg.mp (neg_of_mul_neg_right h (mul_nonneg hr.le (sq_nonneg _)))

lemma open_one {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {x : A}
    {u N : A → Ten ℝ} {dN : A → Four (Ten ℝ)} {D : A → X 4 → X 4 → X 4}
    (hu : CAt ⊤ u x) (hN : CAt ⊤ N x) (hdN : CAt ⊤ dN x)
    (hD : ∀ ξ v : X 4, CAt ⊤ (fun z => D z.1 z.2.1 z.2.2) (x, ξ, v))
    (hh : ∀ (y : A) (ξ v : X 4) (r s : ℝ), D y (r • ξ) (s • v) = (r*s) • D y ξ v)
    (ht : ∀ ξ : X 4, ξ ≠ 0 → quad (u x) ξ = 0 → mv (u x) ξ 0 ≠ 0)
    (hs : StrictOne (u x) (N x) (dN x) (D x)) :
    ∀ᶠ y in 𝓝 x, StrictOne (u y) (N y) (dN y) (D y) := /-impl-/ by
  let S := Metric.sphere (0 : X 4) 1
  have hS : IsCompact S := isCompact_sphere ..
  let Q (z : A × X 4 × X 4) := quad (u z.1) z.2.1
  let L (z : A × X 4 × X 4) := mv (u z.1) z.2.1 0
  let F (z : A × X 4 × X 4) := defect (u z.1) (N z.1) (dN z.1) (D z.1) z.2.1 z.2.2
  have ev : ∀ᶠ y in 𝓝 x, ∀ z ∈ S ×ˢ S, Q (y, z) = 0 → 0 < L (y, z) → F (y, z) < 0 := by
    apply (hS.prod hS).eventually_forall_of_forall_eventually
    rintro ⟨ξ, v⟩ ⟨hξ, hv⟩
    have nz {a} (ha : a ∈ S) : a ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp ha]; exact one_ne_zero)
    let z := (x, ξ, v)
    have hu' := hu.comp z contDiffAt_id.fst
    have hN' := hN.comp z contDiffAt_id.fst
    have hdN' := hdN.comp z contDiffAt_id.fst
    have hD' := hD ξ v
    change ∀ᶠ t in 𝓝 z, Q t = 0 → 0 < L t → F t < 0
    by_cases hq : Q z = 0
    · have hl : L z ≠ 0 := ht ξ (nz hξ) hq
      rcases hl.lt_or_gt with hl | hl
      · have hs : CAt ⊤ L z := by unfold L; polysmooth
        exact (hs.continuousAt.eventually (gt_mem_nhds hl)).mono
          (fun _ h _ h' => (not_lt_of_ge h'.le h).elim)
      · have hf : F z < 0 := sub_neg.mpr (hs ξ hq hl v (nz hv))
        have hs : CAt ⊤ F z := by unfold F defect; polysmooth
        exact (hs.continuousAt.eventually (gt_mem_nhds hf)).mono (fun _ h _ _ => h)
    · have hs : CAt ⊤ Q z := by unfold Q; polysmooth
      exact (hs.continuousAt.eventually_ne hq).mono (fun _ h h' => (h h').elim)
  filter_upwards [ev] with y hy
  exact of_sphere (hh y) (fun ξ v hξ hv =>
    hy (ξ, v) ⟨mem_sphere_zero_iff_norm.mpr hξ, mem_sphere_zero_iff_norm.mpr hv⟩)

end Damping

/-- Openness of pointwise strict damping test. -/
lemma Strict.eventually {g : Ten ℝ} {a : Aux ℝ} {w : X 4} {n : Norms} {dn : Four Norms}
    (hs : Strict g a w n dn) (hg : Temporal (unpack g)) :
    ∀ᶠ y in 𝓝 (g, a, w, n, dn), Strict y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 := /-impl-/ by
  let x := (g, a, w, n, dn)
  have hu : CAt ⊤ (fun y => invTen y.1) x :=
    (invTen_reg hg.lorentz.det).comp x (g := invTen) (f := Prod.fst) contDiffAt_id.fst
  have hu' (ξ v : X 4) := hu.comp (x, ξ, v) contDiffAt_id.fst
  have ht := fun ξ h hn => (null_spatial hg (ξ := ξ) hn h).1
  -- Positivity
  have pX : CAt ⊤ (fun y => unpack y.2.2.2.1.1) x := by polysmooth
  have pC : CAt ⊤ (fun y => unpack y.2.2.2.1.2) x := by polysmooth
  have px := pX.continuousAt.eventually hs.posX.eventually
  have pc := pC.continuousAt.eventually hs.posC.eventually
  -- It remains to verify the X and C inequalities eventually.
  refine Eventually.mp ?_ (Eventually.mp ?_ ((px.and pc).mono fun _ hp hc hx =>
    ⟨hp.1 (unpack_swap _), hp.2 (unpack_swap _), hx, hc⟩))
  · refine Damping.open_one hu (by polysmooth) (by polysmooth) ?_ ?_ ht hs.dampX
    · intro ξ v; polysmooth; exact hu' ξ v
    · intro y ξ v r s
      ein_tensor [xDrift_eq, mv, bil, dotProduct, Parallel.along, Parallel.act]
  · refine Damping.open_one hu (by polysmooth) (by polysmooth) ?_ ?_ ht hs.dampC
    · intro ξ v; polysmooth; exact hu' ξ v
    · intro y ξ v r s
      ein_tensor [cDrift_eq, mv, bil, dotProduct, Parallel.along, Parallel.dual]

namespace Damping

variable {g : Ten ℝ} {V : X 4}
variable (hg : Temporal (unpack g)) (ht : Timelike (unpack g) dtCov V)
include hg ht

lemma rest_inv : IsInv (rest g V).1 (rest g V).2 := /-impl-/ by
  have hr : 2 / quad g V * quad g V = 2 := div_mul_cancel₀ _ ht.1.ne
  ein_tensor [rest, mv, symMul, quad, bil] with [invTen_isInv_temporal hg, hr]

lemma posX : Mat.PosDef (unpack (rest g V).1) := /-impl-/ by
  refine ⟨unpack_swap _, fun v hv => ?_⟩
  have hq : 0 < -quad g V := neg_pos.mpr ht.1
  have hr : 2 / quad g V * quad g V = 2 := div_mul_cancel₀ _ ht.1.ne
  change 0 < quad _ v
  by_cases he : bil g V v = 0
  · rw [show quad (rest g V).1 v = quad g v by
      ein_tensor [rest, mv, symMul, quad, bil] with [he]]
    exact hg.lorentz.pos ht.1 hv he
  apply pos_of_mul_pos_right _ hq.le
  calc
    0 < bil g V v ^ 2 := sq_pos_of_ne_zero he
    _ ≤ 2 * bil g V v ^ 2 - quad g V * quad g v := by
      have h : quad g V * quad g v ≤ bil g V v ^ 2 :=
        hg.lorentz.reverse_cauchy ht.1.le
      linarith only [h]
    _ = _ := by ein_tensor [rest, mv, symMul, quad, bil] with [hr]

lemma mv_ne {v : X 4} (hv : v ≠ 0) : mv (rest g V).2 v ≠ 0 := /-impl-/ by
  intro he
  apply hv
  rw [← (rest_inv hg ht).mv_mv v, he]
  ein_tensor [mv]

lemma posC : Mat.PosDef (unpack (rest g V).2) := /-impl-/ by
  refine ⟨unpack_swap _, fun v hv => ?_⟩
  change 0 < quad _ v
  rw [show quad _ v = quad (rest g V).1 (mv (rest g V).2 v) by
    ein_tensor [quad, bil, mv] with [rest_inv hg ht]]
  exact (posX hg ht).pos _ (mv_ne hg ht hv)

/-- Leading rest-frame contraction (twice generator in X slot). -/
lemma leading {l v : X 4} (hl : Lightlike (unpack g) dtCov l) (hv : v ≠ 0) :
    bil (rest g V).1 v (bil g V l • v + bil g V v • l) < 0 := /-impl-/ by
  let d := -bil g V l
  let a := -quad g V
  let x := bil g V v
  have hd : 0 < d := neg_pos.mpr (hg.bil_neg ht hl.future hl.ne)
  have ha : 0 < a := neg_pos.mpr ht.1
  by_cases hx : x = 0
  · rw [show bil g V v = 0 from hx]
    rw [show bil _ _ _ = -(d * quad (rest g V).1 v) by ein_tensor [d, quad, bil]]
    exact neg_neg_of_pos (mul_pos hd ((posX hg ht).pos v hv))
  have hr : 2 / quad g V * quad g V = 2 := div_mul_cancel₀ _ ht.1.ne
  -- Complete square. Writing x=g(V,v), d=-g(V,l), a=-g(V,V),
  -- multiply by 4da. Use reversed Cauchy on w=2dv−xl.
  rw [← neg_pos]
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*d*a by positivity)
  let w := (2*d) • v - x • l
  calc
    0 < 7*d^2*x^2 := by positivity
    _ ≤ 7*d^2*x^2 + (bil g V w ^ 2 - quad g V * quad g w) :=
      le_add_of_nonneg_right (sub_nonneg.mpr (hg.lorentz.reverse_cauchy ht.1.le))
    _ = _ := by
      ein_tensor [rest, mv, symMul, quad, bil, w, a, d, x]
        with [hr, show quad g l = 0 from hl.1]

omit hg ht

/-- When multiplying the test by r, transform the norm jet to account
for the reference decay term as well. -/
def adj (r : ℝ) (n : Norms) (dn : Four Norms) : Four Norms :=
  fun i => r • dn i + (200 * (r-1) * (dtCov : X 4) i) • n

lemma axis (ξ : X 4) (u : Ten ℝ) : (∑ i, dtCov i * mv u ξ i) = mv u ξ 0 := /-impl-/
  dtCov_dot _

include hg in
lemma light {ξ : X 4} (hn : quad (invTen g) ξ = 0) (h0 : 0 < mv (invTen g) ξ 0) :
    Lightlike (unpack g) dtCov (mv (invTen g) ξ) := /-impl-/ by
  refine ⟨?_, by rwa [dtCov_dot]⟩
  change quad _ _ = _
  ein_tensor [quad, bil, mv] with [hn, invTen_isInv_temporal hg]

include hg ht in
lemma limit_strict (dn : Four Norms) :
    Strict g (aux 0 0 V 0) (-mv g V) (rest g V) (adj 0 (rest g V) dn) := /-impl-/ by
  refine ⟨posX hg ht, posC hg ht, ?_, ?_⟩
  · intro ξ hn h0 v hv
    rw [← sub_neg, xDrift_eq]
    refine lt_of_eq_of_lt ?_ (leading hg ht (light hg hn h0) hv)
    ein_tensor [adj, Prod.fst_add, Prod.smul_fst, gDrift, quad, bil, mv, dotProduct,
      Parallel.act, Parallel.along, conn, b, aux]
      with [invTen_isInv_temporal hg, axis ξ (invTen g)]
  · intro ξ hn h0 v hv
    rw [← sub_neg, cDrift_eq]
    refine lt_of_eq_of_lt ?_ (leading hg ht (light hg hn h0) (mv_ne hg ht hv))
    ein_tensor [adj, Prod.snd_add, Prod.smul_snd, gDrift, quad, bil, mv, dotProduct,
      Parallel.dual, Parallel.along, T, conn, b, aux]
      with [invTen_isInv_temporal hg, axis ξ (invTen g), rest_inv hg ht]

lemma rescale_strict {a a' : Aux ℝ} {w w' : X 4} {n : Norms} {dn : Four Norms}
    {r : ℝ} (hr : 0 < r) (hc : conn a' = r • conn a)
    (hT : T a' = r • T a) (hw : w' - b a' = r • (w - b a))
    (hs : Strict g a' w' n (adj r n dn)) :
    Strict g a w n dn := /-impl-/ by
  refine ⟨hs.posX, hs.posC, ?_, ?_⟩
  · intro ξ hn h0 v hv
    rw [← sub_neg]
    apply neg_of_mul_neg_right _ hr.le
    refine lt_of_eq_of_lt ?_ (sub_neg.mpr (hs.dampX ξ hn h0 v hv))
    rw [xDrift_eq, xDrift_eq, hc, hw]
    ein_tensor [adj, Prod.fst_add, Prod.smul_fst, gDrift, quad, bil, mv, dotProduct,
      Parallel.act, Parallel.along] with [axis ξ (invTen g)]
  · intro ξ hn h0 v hv
    rw [← sub_neg]
    apply neg_of_mul_neg_right _ hr.le
    refine lt_of_eq_of_lt ?_ (sub_neg.mpr (hs.dampC ξ hn h0 v hv))
    rw [cDrift_eq, cDrift_eq, hc, hT, hw]
    ein_tensor [adj, Prod.snd_add, Prod.smul_snd, gDrift, quad, bil, mv, dotProduct,
      Parallel.dual, Parallel.along] with [axis ξ (invTen g)]

include hg ht in
lemma amplify_filter {A : Type} {l : Filter A}
    {p : Four (Ten ℝ)} {q : X 4} {c : Four (Ten ℝ)} {dn : Four Norms}
    {G : A → Ten ℝ} {P K : A → Four (Ten ℝ)} {Z T : A → X 4}
    {N : A → Norms} {D : A → Four Norms} {S : A → ℝ}
    (hS : Tendsto S l atTop) (hG : Tendsto G l (𝓝 g)) (hP : Tendsto P l (𝓝 p))
    (hZ : Tendsto Z l (𝓝 q)) (hK : Tendsto K l (𝓝 c)) (hT : Tendsto T l (𝓝 V))
    (hN : Tendsto N l (𝓝 (rest g V))) (hD : Tendsto D l (𝓝 dn)) :
    ∀ᶠ x in l, ∀ b,
      let a := aux (Z x) (K x) (S x • T x) b
      Strict (G x) a (C (G x) (invTen (G x)) (P x) a) (N x) (D x) := /-impl-/ by
  -- Compactify multiplier: rescale test by 1/s and use openness.
  let r x := (S x)⁻¹
  have hr : Tendsto r l (𝓝 0) := tendsto_inv_atTop_zero.comp hS
  have hu : Tendsto (fun x => invTen (G x)) l (𝓝 (invTen g)) :=
    (invTen_reg hg.lorentz.det).continuousAt.tendsto.comp hG
  let a x := aux 0 (r x • K x) (T x) 0
  let w x := -mv (G x) (T x) +
    r x • C (G x) (invTen (G x)) (P x) (aux (Z x) (K x) 0 0)
  -- Convergence of rescaled test inputs (w stands in for rescaled C - b)
  let L : PolyRel A ℝ ℝ :=
    ⟨fun _ f x => Tendsto f l (𝓝 x), fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds,
      fun h k => h.add k, fun h k => h.mul k⟩
  have finish {I : Type} {f : A → I → ℝ} {v : I → ℝ}
      (h : ∀ i, L.rel 0 (fun x => f x i) (v i)) : Tendsto f l (𝓝 v) :=
    tendsto_pi_nhds.mpr h
  have both :
      Tendsto a l (𝓝 (aux 0 ((0 : ℝ) • c) V 0)) ∧
      Tendsto w l (𝓝 (-mv g V + (0 : ℝ) • C g (invTen g) p (aux q c 0 0))) := by
    unfold a w
    constructor <;> apply finish <;> polyrel0
    all_goals
      change Tendsto _ _ _
      first
      | assumption
      | apply tendsto_pi_nhds.mp; first | assumption | apply tendsto_pi_nhds.mp; assumption
  simp only [zero_smul, add_zero] at both
  have hA : Tendsto (fun x => adj (r x) (N x) (D x)) l (𝓝 (adj 0 (rest g V) dn)) :=
    tendsto_pi_nhds.mpr fun i => (hr.smul (tendsto_pi_nhds.mp hD i)).add
      (((tendsto_const_nhds.mul (hr.sub tendsto_const_nhds)).mul tendsto_const_nhds).smul hN)
  have all := hG.prodMk_nhds (both.1.prodMk_nhds (both.2.prodMk_nhds (hN.prodMk_nhds hA)))
  filter_upwards [all.eventually ((limit_strict hg ht dn).eventually hg),
    hS.eventually (eventually_gt_atTop 0)] with x hx hs b
  have hsr : r x * S x = 1 := inv_mul_cancel₀ hs.ne'
  apply rescale_strict (r := r x) (a' := a x) (w' := w x) (inv_pos.mpr hs) _ _ _ hx
  · rfl
  · change T x = r x • S x • T x
    rw [smul_smul, hsr, one_smul]
  · -- conn/z of the two aux differ syntactically; defeq compares these inputs
    ein_tensor +defeq [a, w, C, gSource, gSourceUpper, mv, Raw.T, Raw.b, aux] with [hsr]

end Damping

/-- Strict pointwise damping is achieved by amplification in T, locally
uniformly. Here b needn't be controlled at all: it doesn't enter the
transport. We test with arbitrary first jet of the norm. -/
lemma amplify {g : Ten ℝ} {T : X 4} (hg : Temporal (unpack g))
    (ht : Timelike (unpack g) dtCov T) (p : Four (Ten ℝ)) (z : X 4)
    (c : Four (Ten ℝ)) (dn : Four Norms) :
    ∀ᶠ y in (atTop (α := ℝ)) ×ˢ (𝓝 (g, p, z, c, T, rest g T, dn)),
      let (r, g', p', z', c', T', n', dn') := y
      ∀ b, let a' := aux z' c' (r • T') b
           Strict g' a' (C g' (invTen g') p' a') n' dn' := /-impl-/ by
  let y := (g, p, z, c, T, rest g T, dn)
  have hs := tendsto_snd (f := (atTop : Filter ℝ)) (g := 𝓝 y)
  have h₁ := hs.snd_nhds
  have h₂ := h₁.snd_nhds
  have h₃ := h₂.snd_nhds
  have h₄ := h₃.snd_nhds
  have h₅ := h₄.snd_nhds
  exact Damping.amplify_filter hg ht tendsto_fst hs.fst_nhds h₁.fst_nhds
    h₂.fst_nhds h₃.fst_nhds h₄.fst_nhds h₅.fst_nhds h₅.snd_nhds

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
