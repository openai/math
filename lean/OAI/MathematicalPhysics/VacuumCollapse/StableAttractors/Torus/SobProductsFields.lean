module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fld.SobPeriodicFld
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcExtend -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsStair -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCauchyField -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsMul -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsFiberBd

/-!
# Fields

Tame superposition in fractional Sobolev spaces of periodic fields
with finite-dimensional target, using `Stair`. Also continuous
bilinear operations in Sobolev spaces.

* `bd_bilin`: bilinear product law. `Fld.bilin` above embedding.
* `bd_postX_tame`: tame value estimate via the telescoping analysis;
  use a retract to real coordinates and test against functionals.
* `Fld.contDiff_postX`, `Fld.norm_iteratedFDeriv_postX`: smooth
  with bounds above embedding; pure finite differences estimated
  by the tame value estimate on the doubled fiber.
* `Fld.cAt_post`, etc.: localization for autonomous
  nonlinearities. Pointwise formulas for derivatives.
* `bd_bilin_tame`: corollary of the value estimate by renormalizing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped ContDiff
variable {d : ℕ} {s : ℝ} {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Superposition with base dependence. `Fld.post` is the autonomous case. -/
@[expose] def Fld.postX (f : X d × E → F) (u : Fld d s E) : Fld d s F :=
  bundle s (fun x => f (x, u x))

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

-- begin internal

open Auer

omit [FiniteDimensional ℝ E] in
private theorem times (d : ℕ) (a b s : ℝ) (ha : s ≤ a) (hb : s ≤ b)
    (hab : 0 ≤ a+b) (hs : d / 2 < a+b-s) :
    ∃ C > (0:ℝ), ∀ ⦃u : X d → ℝ⦄ ⦃v : X d → E⦄ ⦃A D⦄,
      Bd a u A → Bd b v D → Bd s (fun x => u x • v x) (C * A * D) := by
  obtain ⟨C, c, H⟩ := bd_mulD d a b s ha hb hab hs
  refine ⟨C, c, fun u v A D hu hv => bd_of_proj
    (fun x k => congrArg₂ (· • ·) (hu.has.per x k) (hv.has.per x k))
    (hu.has.cont.smul hv.has.cont) (fun M hM => ?_)⟩
  unfold fcr
  simp only [map_smul, smul_eq_mul, Complex.ofReal_mul]
  rw [fc_mul]
  · exact H hu.fcr (hv.proj_unit hM)
  · exact memLp_μ (Complex.continuous_ofReal.comp hu.has.cont) _
  · exact memLp_μ (Complex.continuous_ofReal.comp (M.continuous.comp hv.has.cont)) _

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
private theorem pieces (B : E →L[ℝ] F →L[ℝ] G) {u : X d → E} {v : X d → F} {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ i, Bd s (fun x => proj E i (u x) • v x) R) :
    Bd s (fun x => B (u x) (v x)) ((Module.finrank ℝ E + 1) * ‖B‖ * R) := by
  let w i x := B (basis E i) (proj E i (u x) • v x)
  have e : (fun x => B (u x) (v x)) = ∑ i, w i := by
    funext x
    rw [Finset.sum_apply]
    change B.flip (v x) (u x) = _
    rw [← Auer.sum (u x), map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold w
    rw [incl_apply, map_smul, map_smul]
    rfl
  rw [e]
  refine (bd_sum (b := fun _ => ‖B‖ * R) (fun i _ => (h i).clm_le _ ((B.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (basis_le E i))))).mono ?_
  rw [mul_assoc]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg (norm_nonneg B) hR)

omit [FiniteDimensional ℝ E] in
private theorem cb0 {u : X d → E} {R : ℝ} (cu : Continuous u) (bu : ∀ x, ‖u x‖ ≤ R) :
    CBd 0 u R :=
  ⟨by simpa, fun w hw => (by obtain rfl : w = [] := (by simpa using hw); exact bu)⟩

-- end internal

set_option linter.unusedSectionVars false in -- retain the uniform interface
theorem bd_bilin (d : ℕ) (a b s : ℝ) (ha : s ≤ a) (hb : s ≤ b)
    (hab : 0 ≤ a+b) (hs : d / 2 < a+b-s) :
    ∃ C > (0 : ℝ), ∀ (B : E →L[ℝ] F →L[ℝ] G) ⦃u : X d → E⦄ ⦃v A D⦄,
      Bd a u A → Bd b v D →
      Bd s (fun x => B (u x) (v x)) (C * ‖B‖ * A * D) := /-impl-/ by
  obtain ⟨C, c, H⟩ := times (E := F) d a b s ha hb hab hs
  refine ⟨(Module.finrank ℝ E + 1) * C, by positivity, fun B u v A D hu hv => ?_⟩
  rw [show _ * C * ‖B‖ * A * D = (Module.finrank ℝ E + 1) * ‖B‖ * (C*A*D) by ac_rfl]
  have := hu.nonneg
  have := hv.nonneg
  exact pieces B (by positivity) (fun i => H (hu.clm_unit _ (proj_le E i)) hv)

end

def Fld.bilin [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hs : d / 2 < s) (B : E →L[ℝ] F →L[ℝ] G) :
    Fld d s E →L[ℝ] Fld d s F →L[ℝ] Fld d s G := /-impl-/ by
  have H := (bd_bilin (E := E) (F := F) (G := G) d s s s le_rfl le_rfl
    (by linarith [show (0:ℝ) ≤ d by positivity]) (by linarith)).choose_spec.2
  let w (u : Fld d s E) (v : Fld d s F) : Fld d s G :=
    ⟨_, (H B u.bd v.bd).1⟩
  let p := LinearMap.mk₂ ℝ w
    (fun _ _ v => Fld.ext fun x => map_add (B.flip (v x)) _ _)
    (fun _ _ v => Fld.ext fun x => map_smul (B.flip (v x)) _ _)
    (fun u _ _ => Fld.ext fun x => map_add (B (u x)) _ _)
    (fun _ u _ => Fld.ext fun x => map_smul (B (u x)) _ _)
  exact p.mkContinuous₂ _ (fun u v => (H B u.bd v.bd).2)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

@[simp] theorem Fld.val_bilin (hs : d / 2 < s) (B : E →L[ℝ] F →L[ℝ] G)
    (u : Fld d s E) (v : Fld d s F) :
    (bilin hs B u v).val = fun x => B (u x) (v x) := /-impl-/
  by exact rfl

-- begin internal

open Stair Auer Set Filter Topology

private abbrev Box (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Fin (Module.finrank ℝ E) → ℝ

private theorem retract :
    ∃ (T : E →L[ℝ] Box E) (P : Box E →L[ℝ] E), (∀ x, ‖P x‖ ≤ ‖x‖) ∧ ∀ x, P (T x) = x := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let D := ‖e.symm.toContinuousLinearMap‖ + 1
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D • e.toContinuousLinearMap, D⁻¹ • e.symm.toContinuousLinearMap,
    fun x => ?_, fun x => by simp [smul_smul, hD.ne']⟩
  rw [smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hD), inv_mul_le_iff₀ hD]
  exact (e.symm.toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem diff_frame {ι : Type} [Fintype ι] (d k : ℕ) (s : ℝ) (hs : 0 < s) (hk : s < k) :
    ∃ C : Bill, ∀ (p : Frame d 0 ι) ⦃f L⦄, FiberBd (k+1) f p.radius L → ∀ (P : (ι → ℝ) →L[ℝ] E),
      (∀ y, ‖P y‖ ≤ ‖y‖) → ∀ ⦃A⦄, Bd s p.u A →
      Bd s (fun x => f (x, P (p.u x)) - f (x, 0) : X d → F) (C p.t * L * A) := by
  obtain ⟨C, H⟩ := Frame.post_est (ι := ι) d k s hs hk
  refine ⟨C, fun p f L hf P hP A hu => ?_⟩
  have c := hf.reg.continuous.comp
    (continuous_id.prodMk (P.continuous.comp p.hu.continuous))
  have c' := hf.reg.continuous.comp (continuous_id.prodMk (continuous_const (y := 0)))
  refine bd_of_proj (fun x l => ?_) (c.sub c') (fun M hM => ?_)
  · rw [p.pu]
    exact congrArg₂ (· - ·) (hf.per _ x l) (hf.per 0 x l)
  have hL := hf.nn ((norm_nonneg _).trans (p.in_ball 0))
  have h := ((hf.pre P hP).map M).mono (mul_le_of_le_one_left hL hM)
  have hs' i : (tor d).Bd s (p.sig i) A :=
    hu.proj_unit (L := ContinuousLinearMap.proj i)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun x => by rw [one_mul]; exact norm_le_pi_norm x i))
  have b := H p h hu.nonneg hs'
  unfold fcr
  simp only [map_sub, Complex.ofReal_sub]
  rw [fc_sub]
  · simpa [Frame.diff, fcr] using! b
  · exact integrable_μ (Complex.continuous_ofReal.comp (M.continuous.comp c))
  · exact integrable_μ (Complex.continuous_ofReal.comp (M.continuous.comp c'))

-- end internal

set_option linter.unusedSectionVars false in -- retain the uniform interface
/-- Tame superposition estimate; subtracted to emphasize linearity in the high norm. -/
theorem bd_postX_tame (d : ℕ) (s : ℝ) (hs : 0 < s) (m : ℕ) (hm : s+1 < m) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ⦃f : X d × E → F⦄ ⦃u A U L⦄,
      FiberBd m f (C * U) L →
      Bd s u A → (∀ x, ‖u x‖ ≤ U) →
      Bd s (fun x => f (x, u x) - f (x, 0)) (C * L * (1+U)^N * A) ∧
      Bd s (fun x => f (x, u x)) (C * L * (1+(1+U)^N*A)) := /-impl-/ by
  obtain _|k := m
  · push_cast at hm; linarith
  obtain ⟨T, P, hP, he⟩ := retract (E := E)
  let D := ‖T‖ + 1
  have hD : 1 ≤ D := le_add_of_nonneg_left (norm_nonneg _)
  have hT : ‖T‖ ≤ D := le_add_of_nonneg_right zero_le_one
  have hk : s < k := by push_cast at hm; linarith
  obtain ⟨Q, HQ⟩ := diff_frame (ι := Fin (Module.finrank ℝ E)) (E := E) (F := F) d k s hs hk
  obtain ⟨N, C, c, c', H⟩ := budget Q d (k+1) hD
  refine ⟨N, C, c, fun f u A U L hf hu bu => ?_⟩
  have hU := (norm_nonneg _).trans (bu 0)
  have hR : 0 ≤ C*U := by positivity
  have hL := hf.nn hR
  have diff : Bd s (fun x => f (x, u x) - f (x, 0)) (C * L * (1+U)^N * A) := by
    let z : Tab := ⟨fun _ => 1, fun _ => le_rfl, monotone_const⟩
    obtain ⟨hr, t, _, ht, cost⟩ := H z hU hL
    have h := hu.clm_le T hT
    let p : Frame d 0 (Fin (Module.finrank ℝ E)) :=
      ⟨_, unitStub d, 0, D*U, t, h.has.per, cb0 h.has.cont (fun x => (T.le_opNorm _).trans
        (mul_le_mul hT (bu x) (norm_nonneg _) (by positivity))),
        by simpa [unitStub] using t.one_le 0, by simpa using t.one_le 0, ht⟩
    have b := (HQ p (hf.small hr) P hP h).mono (cost hu.nonneg)
    rw [show z N = 1 from rfl, one_mul] at b
    simpa only [p, he] using b
  refine ⟨diff, ?_⟩
  rw [mul_add, mul_one, ← mul_assoc _ ((1+U)^N)]
  have base : Bd s (fun x => f (x, 0)) (C*L) := bd_of_proj (hf.per 0)
    (hf.reg.continuous.comp (continuous_id.prodMk continuous_const)) (fun M hM =>
      ((hf.map M).mono (mul_le_of_le_one_left hL hM)).base hR c' (by linarith))
  convert base.add diff using 1
  funext x
  simp

theorem Has.postX {u : X d → E} (hu : Has s u) (hs : 0 < s) {m : ℕ} (hm : s+1 < m)
    {f : X d × E → F} (hper : ∀ y, Per (fun x => f (x, y))) (hf : ContDiff ℝ m f) :
    Has s (fun x => f (x, u x)) := /-impl-/ by
  obtain ⟨N, C, _, H⟩ := bd_postX_tame (E := E) (F := F) d s hs m hm
  obtain ⟨U, _, b⟩ := hu.per.bounded hu.cont
  obtain ⟨L, _, h⟩ := exists_fiberBd hper hf (C*U)
  exact (H h hu.bd b).2.has

omit [FiniteDimensional ℝ F] in
open Set in
theorem field_cutoff {m : ℕ} {f : E → F} {K : Set E} (hK : IsCompact K)
    (hf : ∀ x ∈ K, CAt m f x) :
    ∃ g, ContDiff ℝ m g ∧ ∃ r > 0, EqOn f g (Metric.thickening r K) := /-impl-/ by
  obtain ⟨g, cg, he⟩ := COn.extend_closed_nat hK.isClosed hf
  exact ⟨g, cg, (Metric.hasBasis_nhdsSet_thickening hK).mem_iff.mp
    (eventually_nhdsSet_iff_forall.mpr he)⟩

-- begin internal

omit [FiniteDimensional ℝ F] in
private theorem globalize {m : ℕ} {f : E → F} {u : X d → E} (hu : Has s u)
    (hf : ∀ x, CAt m f (u x)) :
    ∃ g, ContDiff ℝ m g ∧ ∃ r > 0, ∀ x y, dist y (u x) < r → f y = g y := by
  obtain ⟨g, cg, r, hr, H⟩ := field_cutoff ((isCompact_closedBall 0 Real.pi).image hu.cont)
    (fun _ ⟨x, _, e⟩ => e ▸ hf x)
  refine ⟨g, cg, r, hr, fun x y => Per.of_cube (hu.per.comp (fun z => dist y z < r → f y = g y))
    (fun x hx hy => H (Metric.mem_thickening_iff.mpr
      ⟨_, ⟨x, cube_subset_ball d hx, rfl⟩, hy⟩)) x⟩

-- end internal

theorem Has.post {u : X d → E} (hu : Has s u) (hs : 0 < s)
    {m : ℕ} (hm : s+1 < m) {f : E → F} (hf : ∀ x, CAt m f (u x)) :
    Has s (f ∘ u) := /-impl-/ by
  obtain ⟨g, cg, r, hr, H⟩ := globalize hu hf
  rw [show f ∘ u = g ∘ u from funext fun x => H x _ (by simpa)]
  exact hu.postX hs hm (f := fun z => g z.2) (fun _ _ _ => rfl) (cg.comp contDiff_snd)

theorem Has.post_top {u : X d → E} (hu : Has s u) (hs : 0 < s)
    {f : E → F} (hf : ∀ x, CAt ⊤ f (u x)) :
    Has s (f ∘ u) := /-impl-/ by
  obtain ⟨m, hm⟩ := exists_nat_gt (s+1)
  exact hu.post hs hm (fun x => (hf x).of_le (WithTop.coe_le_coe.mpr le_top))

namespace Fld

-- begin internal

open Stair.Variations

private theorem pos (hs : d / 2 < s) : 0 < s := (show (0:ℝ) ≤ d / 2 by positivity).trans_lt hs

section
variable {m : ℕ} {f : X d × E → F}

private theorem eval_comp (hs : d/2 < s) (hm : s+1 < m)
    (hp : ∀ y, Per fun x => f (x, y)) (hf : ContDiff ℝ m f) (x : X d) :
    eval hs x ∘ postX f = (fun y => f (x, y)) ∘ eval hs x :=
  funext fun u => congrFun (val_bundle (u.has.postX (pos hs) hm hp hf)) x

private theorem lift (hs : d/2 < s) (hm : s+1 < m) :
    Lift m f (postX f : Fld d s E → _) (fun g y v => postX g (pair (y, v))) where
  along a y v := rfl
  sub := by
    intro g g' hg hg' y v
    let w := pair (y, v)
    have h := hg.sub hg'
    refine Fld.ext fun x => ?_
    rw [sub_apply]
    unfold postX
    rw [val_bundle (w.has.postX (pos hs) hm h.1 h.2),
      val_bundle (w.has.postX (pos hs) hm hg.1 hg.2),
      val_bundle (w.has.postX (pos hs) hm hg'.1 hg'.2)]
    rfl

private theorem bound (d : ℕ) (s : ℝ) (hs : d / 2 < s)
    (m k : ℕ) (hm : s+k+2 < m) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ⦃f : X d × E → F⦄ ⦃U L⦄ (u : Fld d s E),
      FiberBd m f (C * (1+U)) L → (∀ x, ‖u x‖ ≤ U) →
      CAt k (postX f) u ∧
      ‖iteratedFDeriv ℝ k (postX f) u‖ ≤ C * L * (1+U)^N * (1+‖u‖) := by
  let n := m-(k+1)
  have hkm : k+1 ≤ m := by exact_mod_cast (show (k:ℝ)+1 ≤ m by linarith [pos hs])
  have hn : s+1 < n := by rw [Nat.cast_sub hkm]; push_cast; linarith
  obtain ⟨N, C, c, H⟩ := bd_postX_tame (E := E × E) (F := F) d s (pos hs) n hn
  let D := max 1 (embedCost d 0 s)
  have hD : 1 ≤ D := le_max_left ..
  refine ⟨N+(k+1), _, price_one m k N C D, fun f U L u hf hu => ?_⟩
  have : Fact (d/2 < s) := ⟨hs⟩
  have hU := (norm_nonneg _).trans (hu 0)
  have hn' : n+(k+1) ≤ m := by omega
  rw [← one_mul (1+U)]
  refine Variations.smooth u hn' c hD le_rfl hU hf (lift hs hn) ?_
  intro V g A hg y hy v hv
  have hV : U + D ≤ V := by
    unfold V; rw [mul_add, mul_one, add_comm U]; gcongr; exact le_mul_of_one_le_left hU hD
  have hv' (w : Fld d s E) (hw : ‖w‖ ≤ 1) (x : X d) : ‖w x‖ ≤ D :=
    (w.norm_apply_le hs x).trans ((mul_le_of_le_one_right (embedCost_nonneg ..) hw).trans
      (le_max_right ..))
  rw [dist_eq_norm] at hy
  have b : Bd s (pair (y, v)).val (‖y‖ + 1) := y.bd.prod (v.bd.mono hv)
  have h := (H hg b (fun x => max_le
    ((norm_le_insert' (y x) (u x)).trans ((add_le_add (hu x) (hv' _ hy.le x)).trans hV))
    ((hv' v hv x).trans ((le_add_of_nonneg_left hU).trans hV)))).2
  rw [norm_def, postX, val_bundle h.has, one_mul, mul_assoc (C*A), mul_add, mul_one]
  have h0 : 0 ≤ V := by unfold V; positivity
  have := hg.nn (by positivity)
  exact h.le.trans (by gcongr; exact one_le_pow₀ (by simpa))

end

-- end internal

section
variable (hs : d / 2 < s) {m k : ℕ} (hm : s+k+2 < m)
  {f : X d × E → F} (hper : ∀ y, Per (fun x => f (x, y))) (hf : ContDiff ℝ m f)
include hs hm hper hf

theorem contDiff_postX : ContDiff ℝ k (postX f : Fld d s E → _) := /-impl-/ by
  obtain ⟨_, C, _, H⟩ := bound (E := E) (F := F) d s hs m k hm
  refine contDiff_iff_contDiffAt.mpr (fun u => ?_)
  obtain ⟨_, _, h⟩ := exists_fiberBd hper hf (C * (1 + embedCost d 0 s * ‖u‖))
  exact (H u h (u.norm_apply_le hs)).1

theorem iteratedFDeriv_postX (u : Fld d s E) (v : Fin k → Fld d s E) (x : X d) :
    (iteratedFDeriv ℝ k (postX f) u v) x =
    iteratedFDeriv ℝ k (fun y => f (x, y)) (u x) (fun i => v i x) := /-impl-/ by
  have cf : ContDiff ℝ m (fun y => f (x, y)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have e := (eval hs x).iteratedFDeriv_comp_left
    ((contDiff_postX hs hm hper hf).contDiffAt (x := u)) le_rfl
  have hkm : k ≤ m := by exact_mod_cast (show (k:ℝ) ≤ m by linarith [pos hs])
  rw [eval_comp hs (by linarith) hper hf,
    (eval hs x).iteratedFDeriv_comp_right cf u (by exact_mod_cast hkm : (k:ℕ∞ω) ≤ m)] at e
  exact DFunLike.congr_fun e.symm v

end

/-- Tame quantitative bound on derivatives of superposition. -/
theorem norm_iteratedFDeriv_postX (d : ℕ) (s : ℝ) (hs : d / 2 < s)
    (m k : ℕ) (hm : s+k+2 < m) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ⦃f : X d × E → F⦄ ⦃U L⦄ (u : Fld d s E),
      FiberBd m f (C * (1+U)) L → (∀ x, ‖u x‖ ≤ U) →
      ‖iteratedFDeriv ℝ k (postX f) u‖ ≤ C * L * (1+U)^N * (1+‖u‖) := /-impl-/ by
  obtain ⟨N, C, c, H⟩ := bound (E := E) (F := F) d s hs m k hm
  exact ⟨N, C, c, fun _ _ _ u hf bu => (H u hf bu).2⟩

-- begin internal

omit [FiniteDimensional ℝ F] in
private theorem post_global (hs : d/2 < s) {m : ℕ} {f : E → F} {u : Fld d s E}
    (hf : ∀ x, CAt m f (u x)) :
    ∃ g, ContDiff ℝ m g ∧ (∀ x, f =ᶠ[𝓝 (u x)] g) ∧ post f =ᶠ[𝓝 u] postX (fun z => g z.2) := by
  obtain ⟨g, cg, r, hr, H⟩ := globalize u.has hf
  refine ⟨g, cg, fun x => (eventually_mem_set.mpr (Metric.ball_mem_nhds (u x) hr)).mono (H x), ?_⟩
  have c : Continuous (fun v => embedCost d 0 s * ‖v-u‖) := by fun_prop
  filter_upwards [c.continuousAt.eventually
    (gt_mem_nhds (show embedCost d 0 s * ‖u-u‖ < r by simpa))] with v hv
  refine congrArg (bundle s) (funext fun x => H x _ ?_)
  rw [dist_eq_norm]
  exact ((v-u).norm_apply_le hs x).trans_lt hv

-- end internal

section
variable (hs : d / 2 < s) {m k : ℕ} (hm : s+k+2 < m)
  {f : E → F} {u : Fld d s E} (hf : ∀ x, CAt m f (u x))
include hs hm hf

theorem cAt_post : CAt k (post f) u := /-impl-/ by
  obtain ⟨g, cg, _, h⟩ := post_global hs hf
  exact (contDiff_postX hs hm (f := fun z => g z.2) (fun _ _ _ => rfl)
    (cg.comp contDiff_snd)).contDiffAt.congr_of_eventuallyEq h

theorem iteratedFDeriv_post (v : Fin k → Fld d s E) (x : X d) :
    (iteratedFDeriv ℝ k (post f) u v) x =
    iteratedFDeriv ℝ k f (u x) (fun i => v i x) := /-impl-/ by
  obtain ⟨g, cg, e, h⟩ := post_global hs hf
  rw [(h.iteratedFDeriv ℝ k).self_of_nhds, ((e x).iteratedFDeriv ℝ k).self_of_nhds]
  exact iteratedFDeriv_postX hs hm (f := fun z => g z.2)
    (fun _ _ _ => rfl) (cg.comp contDiff_snd) u v x

end

theorem cAt_post_top (hs : d / 2 < s)
    {f : E → F} {u : Fld d s E} (hf : ∀ x, CAt ⊤ f (u x)) :
    CAt ⊤ (post f) u := /-impl-/ by
  refine contDiffAt_infty.mpr (fun k => ?_)
  obtain ⟨m, hm⟩ := exists_nat_gt (s+k+2)
  exact cAt_post hs hm (fun x => contDiffAt_infty.mp (hf x) m)

theorem fderiv_post (hs : d / 2 < s)
    {f : E → F} {u : Fld d s E} (hf : ∀ x, CAt ⊤ f (u x))
    (v : Fld d s E) (x : X d) :
    (fderiv ℝ (post f) u v) x = fderiv ℝ f (u x) (v x) := /-impl-/ by
  obtain ⟨m, hm⟩ := exists_nat_gt (s+(1:ℕ)+2)
  simpa only [iteratedFDeriv_one_apply] using
    iteratedFDeriv_post hs hm (fun x => contDiffAt_infty.mp (hf x) m) (fun _ => v) x

end Fld

-- begin internal

omit [FiniteDimensional ℝ E] in
private theorem normalize {u : X d → E} {A U : ℝ} (hu : Bd s u A) (bu : ∀ x, ‖u x‖ ≤ U) :
    0 ≤ U ∧ ∃ f a, u = U • f ∧ Bd s f a ∧ (∀ x, ‖f x‖ ≤ 1) ∧ U*a ≤ A := by
  have h := (norm_nonneg _).trans (bu 0)
  refine ⟨h, _, _, funext (fun x => ?_), hu.smul U⁻¹, fun x => ?_, ?_⟩
  · rcases h.eq_or_lt with rfl | h
    · simpa using bu x
    exact (smul_inv_smul₀ h.ne' _).symm
  · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right (bu x) (by positivity)).trans mul_inv_le_one
  · rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
    exact mul_le_of_le_one_left hu.nonneg mul_inv_le_one

private theorem times_tame (d : ℕ) (s : ℝ) (hs : 0 < s) :
    ∃ K > (0:ℝ), ∀ ⦃u : X d → ℝ⦄ ⦃v : X d → E⦄ ⦃A D U V⦄,
      Bd s u A → Bd s v D → (∀ x, ‖u x‖ ≤ U) → (∀ x, ‖v x‖ ≤ V) →
      Bd s (fun x => u x • v x) (K*(U*D + V*A)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (s+1)
  obtain ⟨N, C, c, H⟩ := bd_postX_tame (E := ℝ × E) (F := E) d s hs m hm
  obtain ⟨L, hL, h⟩ := exists_fiberBd (f := fun z : X d × ℝ × E => z.2.1 • z.2.2)
    (k := m) (fun _ _ _ => rfl) (contDiff_snd.fst.smul contDiff_snd.snd) (C*1)
  let K := C * L * (1+1)^N
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, fun u v A D U V hu hv bu bv => ?_⟩
  obtain ⟨hU, f, a, rfl, hf, bf, ha⟩ := normalize hu bu
  obtain ⟨hV, g, b, rfl, hg, bg, hb⟩ := normalize hv bv
  have test : Bd s (fun x => f x • g x) (K*(a+b)) := by
    simpa using (H h (hf.prod hg)
      (fun x => max_le (bf x) (bg x))).1
  rw [show (fun x => (U • f) x • (V • g) x) = (U*V) • (fun x => f x • g x) by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, smul_smul, mul_right_comm]]
  refine (test.smul (U*V)).mono ?_
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ = K * (U*(V*b) + V*(U*a)) := by ring
    _ ≤ _ := by gcongr

-- end internal

set_option linter.unusedSectionVars false in -- retain the uniform interface
/-- Tame bilinear estimate with only sup bounds at low order.
Obtained here as a consequence of the superposition estimate:
renormalize by the sup bounds and apply to scalar multiplication;
expand in a basis. -/
theorem bd_bilin_tame (d : ℕ) (s : ℝ) (hs : 0 < s) :
    ∃ C > (0 : ℝ), ∀ (B : E →L[ℝ] F →L[ℝ] G) ⦃u : X d → E⦄ ⦃v A D U V⦄,
      Bd s u A → Bd s v D → (∀ x, ‖u x‖ ≤ U) → (∀ x, ‖v x‖ ≤ V) →
      Bd s (fun x => B (u x) (v x)) (C * ‖B‖ * (U * D + V * A)) := /-impl-/ by
  obtain ⟨C, c, H⟩ := times_tame (E := F) d s hs
  refine ⟨(Module.finrank ℝ E + 1) * C, by positivity, fun B u v A D U V hu hv bu bv => ?_⟩
  rw [mul_right_comm _ C, mul_assoc _ C]
  refine pieces B ?_ (fun i => H (hu.clm_unit _ (proj_le E i)) hv
    (fun x => (norm_proj_le i _).trans (bu x)) bv)
  have := hu.nonneg
  have := hv.nonneg
  have := (norm_nonneg _).trans (bu 0)
  have := (norm_nonneg _).trans (bv 0)
  positivity

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
