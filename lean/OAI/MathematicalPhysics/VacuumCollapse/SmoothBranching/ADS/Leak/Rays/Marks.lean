module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.Fields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.CapsRaysGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsRaysZ

/-!
# Fields and polar geometry

This file proves the basic empty-space facts about the commutation
generators `Z` and the reflected cones. ADS ysetup §§4–5;
for the pointwise algebra see also `Fields`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith

open RM Filter Real
open scoped ContDiff Matrix

/-! ## Frame derivatives -/

section Along
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {p : ESU} {u : V 4} {f g : ESU → E} {df dg : E}

structure Along (p : ESU) (u : V 4) (f : ESU → E) (d : E) : Prop where
  cm : CmAt ESU ∞ f p
  eqn : mderiv ESU f p (ESU.frame p *ᵥ u) = d

namespace Along

variable {a b : ESU → ℝ} {da db : ℝ}

lemma cm1 (hf : Along p u f df) : CmAt ESU 1 f p :=
  hf.cm.of_le (by simp)

lemma cong (hf : Along p u f df) {d : E} (e : df = d) : Along p u f d := e ▸ hf

lemma const (c : E) : Along p u (fun _ => c) 0 :=
  ⟨cmAt_const, by rw [mderiv_const]; rfl⟩

lemma add (hf : Along p u f df) (hg : Along p u g dg) :
    Along p u (fun q => f q + g q) (df + dg) :=
  ⟨hf.cm.add hg.cm, by rw [mderiv_add hf.cm1 hg.cm1, hf.eqn, hg.eqn]⟩

lemma sub (hf : Along p u f df) (hg : Along p u g dg) :
    Along p u (fun q => f q - g q) (df - dg) :=
  ⟨hf.cm.sub hg.cm, by rw [mderiv_sub hf.cm1 hg.cm1, hf.eqn, hg.eqn]⟩

lemma neg (hf : Along p u f df) : Along p u (fun q => -f q) (-df) :=
  ⟨hf.cm.neg, by rw [mderiv_neg hf.cm1, hf.eqn]⟩

lemma smul (ha : Along p u a da) (hf : Along p u f df) :
    Along p u (fun q => a q • f q) (da • f p + a p • df) :=
  ⟨ha.cm.smul hf.cm, by rw [mderiv_smul ha.cm1 hf.cm1, ha.eqn, hf.eqn]⟩

lemma mul (ha : Along p u a da) (hb : Along p u b db) :
    Along p u (fun q => a q * b q) (da * b p + a p * db) := ha.smul hb

lemma cl (hf : Along p u f df) (A : E →L[ℝ] F) :
    Along p u (fun q => A (f q)) (A df) :=
  ⟨hf.cm.postcomp A.contDiff.contDiffAt, by rw [mderiv_clm hf.cm1, hf.eqn]⟩

lemma prod (hf : Along p u f df) {g : ESU → F} {dg : F} (hg : Along p u g dg) :
    Along p u (fun q => (f q, g q)) (df, dg) :=
  ⟨hf.cm.prodMk hg.cm, by rw [mderiv_prodMk hf.cm1 hg.cm1, hf.eqn, hg.eqn]⟩

lemma lin [FiniteDimensional ℝ E] (hf : Along p u f df) (A : E → F)
    (h : ∀ x y, A (x + y) = A x + A y) (k : ∀ (r : ℝ) x, A (r • x) = r • A x) :
    Along p u (fun q => A (f q)) (A df) :=
  hf.cl (LinearMap.toContinuousLinearMap (⟨⟨A, h⟩, k⟩ : E →ₗ[ℝ] F))

lemma vec {f : ESU → V 3} {df} (ha : Along p u a da) (hf : Along p u f df) :
    Along p u (fun q => vecT (a q) (f q)) (vecT da df) :=
  (ha.prod hf).lin (fun x => vecT x.1 x.2)
    (fun _ _ => by apply tExt <;> simp [space_add])
    (fun _ _ => by apply tExt <;> simp [space_smul])

lemma comp (ha : Along p u a da) {φ : ℝ → ℝ} {d : ℝ} (h : ContDiffAt ℝ ∞ φ (a p))
    (k : HasDerivAt φ d (a p)) :
    Along p u (φ ∘ a) (d * da) :=
  ⟨ha.cm.postcomp h, by rw [mderiv_postcomp ha.cm1 k.differentiableAt,
    ha.eqn, k.hasFDerivAt.fderiv, mul_comm]; rfl⟩

lemma col {i : Fin 4} (hf : Along p (Pi.single i 1) f df) :
    Ederiv i f p = df := by
  rw [← hf.eqn, Matrix.mulVec_single_one]; rfl

lemma sum (hf : Along p u f df) : ∑ i, u i • Ederiv i f p = df := by
  have h : ESU.frame p *ᵥ u = ∑ i, u i • (ESU.frame p).col i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (u _)]
    rfl
  rw [← hf.eqn, h, map_sum]
  simp_rw [map_smul]; rfl

end Along
end Along

section
variable (p : ESU) (u : V 4)

lemma dIncl : Along p u ESU.incl (u 0, S3.basisAt p.2 (space u)) :=
  ⟨ESU.cm_incl p, ESU.mderiv_incl_fr p u⟩

lemma dTime : Along p u Prod.fst (u 0) :=
  (dIncl p u).cl (.fst ..)

lemma dSin : Along p u (fun q => sin q.1) (cos p.1 * u 0) :=
  (dTime p u).comp contDiff_sin.contDiffAt (hasDerivAt_sin p.1)

lemma dCos : Along p u (fun q => cos q.1) (-sin p.1 * u 0) :=
  (dTime p u).comp contDiff_cos.contDiffAt (hasDerivAt_cos p.1)

lemma dQ : Along p u (fun q => q.2.1) (S3.basisAt p.2 (space u)) :=
  (dIncl p u).cl (.snd ..)

lemma dCoord (i : Fin 4) :
    Along p u (fun q => q.2.1 i) (zGrad i p ⬝ᵥ space u) := by
  rw [grad_basisAt]
  exact (dQ p u).cl (.proj i)

lemma dX (i : Fin 3) :
    Along p u (fun q => x q i) (zGrad i.castSucc p ⬝ᵥ space u) := dCoord p u i.castSucc

lemma dWall : Along p u z (zGrad 3 p ⬝ᵥ space u) := dCoord p u 3

lemma dGrad (i : Fin 4) :
    Along p u (zGrad i)
      (cross3 (space u) (zGrad i p) - p.2.1 i • space u) := by
  have h := (dQ p u).lin (fun q => imQ (mulQ (Pi.single i 1) (conjQ q)))
    (fun _ _ => by rw [conjQ_add, mulQ_add, imQ_add])
    (fun _ _ => by rw [conjQ_smul, mulQ_smul, imQ_smul])
  nth_rw 1 [funext fun q => grad_im q i]
  refine h.cong ?_
  rw [S3.basisAt, conjQ_mulQ, ← S3.val_inv, ← mulQ_assoc, ← grad_pack p, conjQ,
    imQ_packQ, reQ_packQ, mulQ_im]
  simp only [imQ_packQ, reQ_packQ, zero_smul, add_zero, smul_neg, cross3_neg]
  rw [cross3_swap, neg_neg]
  abel

def twist (u v : V 4) := vecT 0 (cross3 (space u) (space v))

lemma cross3_sub (a b c : V 3) : cross3 a (b - c) = cross3 a b - cross3 a c := by
  rw [sub_eq_add_neg, cross3_add, cross3_neg]; rfl

local macro "twistE" : tactic =>
  `(tactic| (simp only [boost, rot, dil, jBoost, jRot, jDil, twist, vecT_zero, space_add,
      space_smul, space_vecT, cross3_smul, cross3_sub, Pi.add_apply] <;>
    try rfl))

lemma dBoost (i : Fin 3) :
    Along p u (fun q => boost q i) (jBoost p i u + twist u (boost p i)) := by
  refine (((dCos p u).mul (dX p u i)).vec
    ((dSin p u).smul (dGrad p u i.castSucc))).cong ?_
  apply tExt
  · twistE; rw [add_zero]
  · twistE
    rw [smul_sub, smul_smul]
    abel

lemma dRot (i j : Fin 3) :
    Along p u (fun q => rot q i j) (jRot p i j u + twist u (rot p i j)) := by
  refine ((Along.const 0).vec (((dX p u i).smul (dGrad p u j.castSucc)).sub
    ((dX p u j).smul (dGrad p u i.castSucc)))).cong ?_
  apply tExt
  · twistE; rw [add_zero]
  · twistE
    simp only [smul_sub, smul_smul]
    rw [mul_comm (x p i), show p.2.1 i.castSucc = x p i from rfl,
      show p.2.1 j.castSucc = x p j from rfl]
    abel

lemma dDil :
    Along p u dil (jDil p u + twist u (dil p)) := by
  refine (((dSin p u).mul (dWall p u)).vec
    ((dCos p u).neg.smul (dGrad p u 3))).cong ?_
  apply tExt
  · twistE; rw [add_zero]
  · twistE
    rw [neg_mul, neg_neg, smul_sub, smul_smul, neg_mul, neg_smul,
      neg_smul, show p.2.1 3 = z p from rfl]
    abel

lemma twist_smul (c : ℝ) (v : V 4) : twist u (c • v) = c • twist u v := by
  apply tExt
  · change (0 : ℝ) = c * 0; rw [mul_zero]
  · twistE

lemma twist_swap (v : V 4) : twist u v = -twist v u := by
  rw [twist, twist, ← vecT_neg, neg_zero, cross3_swap]

lemma dZ (k : ZIdx) :
    Along p u (Z k) (jZ p k u + twist u (Z k p)) := by
  rcases k with (i|i)|⟨⟩
  · exact dBoost p u i
  · exact dRot p u _ _
  · refine ((dWall p u).smul (dDil p u)).cong ?_
    change _ = z p • jDil p u + _ + twist u (z p • dil p)
    rw [twist_smul, smul_add]
    abel

lemma Z_bracket (k l : ZIdx) : vfBracket (Z k) (Z l) p = jBracket p k l := by
  rw [vfBracket, vfDer, vfDer, (dZ p _ l).sum, (dZ p _ k).sum,
    jBracket, two_smul, twist_swap (Z l p)]
  unfold twist; abel

lemma Z_mirror (k : ZIdx) :
    Z k (ESU.mirror p) = ESU.mirrorRot p *ᵥ Z k p := by
  rcases k with (i|i)|⟨⟩
  · exact boost_mirror p i
  · exact rot_mirror p _ _
  · change z _ • dil _ = _ *ᵥ z p • dil p
    rw [z_mirror, dil_mirror, neg_smul, smul_neg, neg_neg, Matrix.mulVec_smul]

lemma Z_inversion (k : ZIdx) :
    Z k (ESU.inversion p) = invSign k • (ESU.mirrorRot p *ᵥ Z k p) := by
  rcases k with (i|i)|⟨⟩
  · rw [invSign, neg_one_smul]; exact boost_inversion p i
  · change _ = (1 : ℝ) • _
    rw [one_smul]; exact rot_inversion p _ _
  · change _ = (1 : ℝ) • _
    rw [one_smul]
    change z _ • dil _ = _ *ᵥ z p • dil p
    rw [z_inv, dil_inversion, Matrix.mulVec_smul]

lemma Z_tangent (k : ZIdx) : IsTangent (Z k) := by
  intro p hp
  refine (dWall p (Z k p)).sum.trans ?_
  change z p = 0 at hp
  rcases k with (i|i)|⟨⟩
  · exact (dz_boost p i).trans (by rw [hp, zero_mul])
  · exact dz_rot p _ _
  · change _ ⬝ᵥ space (z p • dil p) = _
    rw [hp, space_smul, zero_smul, dotProduct_zero]

end

/-! ## Unit cost

For any smooth field with period two π, use compactness.
-/

open Ultra Years

section
variable {E : Type}

def TwoPi (f : ESU → E) : Prop := ∀ p, f (ESU.shift (2 * π) p) = f p

lemma TwoPi.periodic {f : ESU → E} (h : TwoPi f) (q : S3) :
    Function.Periodic (fun t : ℝ => f (t, q)) (2 * π) :=
  fun t => h (t, q)

lemma TwoPi.per [Request] [Design] [Moment] {f : ESU → E} (h : TwoPi f) : Per f := by
  intro p
  rw [len_eq, Yperiod, Yradius, mul_comm, ← nsmul_eq_mul]
  exact (h.periodic p.2).nsmul _ _

variable [NormedAddCommGroup E]

lemma TwoPi.bound {f : ESU → E} (h : TwoPi f) (cf : Continuous f) :
    ∃ C, ∀ p, ‖f p‖ ≤ C := by
  have s : IsCompact (Set.Icc 0 (0 + 2 * π) ×ˢ (Set.univ : Set S3)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := s.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨C, ?_⟩
  rintro ⟨t, q⟩
  obtain ⟨m, ⟨l, r⟩, _⟩ := existsUnique_add_zsmul_mem_Ico two_pi_pos t 0
  refine le_trans (le_of_eq (congrArg _ ((h.periodic q).zsmul m t).symm)) ?_
  exact hC _ ⟨⟨l, r.le⟩, trivial⟩

variable [NormedSpace ℝ E]

structure SmoothTwo (f : ESU → E) : Prop where
  cm : Cm ESU ∞ f
  per : TwoPi f

lemma TwoPi.Ederivs {f : ESU → E} (h : TwoPi f) (l : List (Fin 4)) :
    TwoPi (Ederivs l f) := by
  intro p; rw [← Ederivs_shift, funext h]

lemma SmoothTwo.coeff [Request] [Design] [Scene] {f : ESU → E} (h : SmoothTwo f)
    {b : Budget} : Coeff b 1 f where
  per := .of_forall h.per.per
  cm _ := .of_forall (h.cm.of_le (by exact_mod_cast le_top))
  bound l p := by
    obtain ⟨C, hC⟩ := (h.per.Ederivs l).bound (h.cm.Ederivs l).continuous
    refine b.of_bound (Bound.trans ?_ (.const C))
    exact .of_le (.of_forall (norm_nonneg _)) (.of_forall (hC p))
end

lemma Z_smooth (k : ZIdx) : SmoothTwo (Z k) where
  cm p := (dZ p 0 k).cm
  per p := by
    rcases k with (i|i)|⟨⟩
    · simp only [Z, ESU.shift, sin_add_two_pi, cos_add_two_pi]; rfl
    · rfl
    · simp only [Z, ESU.shift, sin_add_two_pi, cos_add_two_pi]; rfl

lemma Z_structure (k l : ZIdx) : ∃ c : ZIdx → ESU → ℝ,
    (∀ p, jBracket p k l = ∑ m, c m p • Z m p) ∧ ∀ m, SmoothTwo (c m) := by
  let P (f : ESU → V 4) := ∃ c : ZIdx → ESU → ℝ,
    (∀ p, f p = ∑ m, c m p • Z m p) ∧ ∀ m, SmoothTwo (c m)
  have const (a : ℝ) : SmoothTwo fun _ => a := ⟨fun _ => cmAt_const, fun _ => rfl⟩
  have basic (k : ZIdx) (r : ESU → ℝ) (h : SmoothTwo r) : P fun p => r p • Z k p := by
    refine ⟨fun m => if m = k then r else 0, fun p => ?_, fun m => ?_⟩
    · dsimp only
      rw [Finset.sum_eq_single k, ite_eq_left rfl]
      · intro m _ h
        rw [ite_eq_right h, Pi.zero_apply, zero_smul]
      · simp
    · dsimp only; split; exact h; exact const 0
  apply jBracket_closed P
  · intro a; simpa only [one_smul] using basic a _ (const 1)
  · intro i; apply basic
    exact ⟨fun p => ((dSin p 0).neg.mul (dX p 0 i)).cm, fun p => by
      simp only [ESU.shift, sin_add_two_pi]⟩
  · rintro f g ⟨a, ha, ca⟩ ⟨b, hb, cb⟩
    exact ⟨fun m p => a m p - b m p,
      fun p => by simp only [sub_smul, Finset.sum_sub_distrib, ha, hb],
      fun m => ⟨fun p => ((ca m).cm p).sub ((cb m).cm p),
        fun _ => by dsimp only; rw [(ca m).per, (cb m).per]⟩⟩
  · rintro r f ⟨a, ha, ca⟩
    exact ⟨fun m p => r * a m p,
      fun p => by simp only [mul_smul, ha, Finset.smul_sum],
      fun m => ⟨fun p => cmAt_const.mul ((ca m).cm p),
        fun _ => by dsimp only; rw [(ca m).per]⟩⟩

theorem makeZAPI : ZAPI where
  tangent := Z_tangent
  mirror k p := Z_mirror p k
  inversion k p := Z_inversion p k
  cm k := (Z_smooth k).cm
  coeff k := (Z_smooth k).coeff
  bracket k l := by
    obtain ⟨c, hc, h⟩ := Z_structure k l
    exact ⟨c, fun p => (Z_bracket p k l).trans (hc p), fun m => (h m).coeff⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.Rays.makeZAPI

/-! ## Marks and their width -/

lemma coord_le {n : ℕ} (v : V n) (i : Fin n) : |v i| ≤ ‖v‖ := norm_le_pi_norm v i

lemma rad_three (v : V 3) : rad v ≤ 2 * ‖v‖ :=
  (rad_le v).trans (mul_le_mul_of_nonneg_right (by norm_num [sqrt_le_iff]) (norm_nonneg _))

lemma imQ_le (v : V 4) : ‖imQ v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => coord_le v i.castSucc

lemma norm4_le {v : V 4} {A : ℝ} (hi : ‖imQ v‖ ≤ A) (hr : |reQ v| ≤ A) :
    ‖v‖ ≤ A := by
  refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans hr)).mpr ?_
  exact Fin.lastCases hr fun i => (coord_le (imQ v) i).trans hi

lemma vecT_le {t : ℝ} {v : V 3} {A : ℝ} (ht : |t| ≤ A) (hv : ‖v‖ ≤ A) :
    ‖vecT t v‖ ≤ A := by
  refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans ht)).mpr ?_
  intro i; cases i using Fin.cases
  · exact ht
  · rw [vecT_succ]; exact (coord_le _ _).trans hv

section
variable (p : ESU)

lemma axis_sq : axis p ^ 2 + z p ^ 2 = 1 := S3.sq_xyz_add_sq_z p.2

lemma z_le : |z p| ≤ 1 := abs_le.mpr (S3.z_mem p.2)

lemma axis_nonneg : 0 ≤ axis p := rad_nonneg _

lemma axis_le : axis p ≤ 1 :=
  (sq_le_sq₀ (axis_nonneg p) zero_le_one).mp (by rarith [axis_sq p, sq_nonneg (z p)])

lemma x_axis : ‖x p‖ ≤ axis p := norm_le_rad _

lemma z_gap : 1 - |z p| ≤ axis p := by
  rarith [axis_sq p, sq_abs (z p), mul_nonneg (abs_nonneg (z p))
    (sub_nonneg.mpr (z_le p)), mul_nonneg (axis_nonneg p) (sub_nonneg.mpr (axis_le p))]

lemma sin_width : |sin p.1| ≤ width p := le_add_of_nonneg_right (norm_nonneg _)

lemma x_width : ‖x p‖ ≤ width p := le_add_of_nonneg_left (abs_nonneg _)

lemma width_nonneg : 0 ≤ width p := (abs_nonneg _).trans (sin_width p)

/-- Nearest pole (either at the equator). -/
def north : S3 := if 0 ≤ z p then 1 else -1

lemma north_cases : north p = 1 ∨ north p = -1 := by unfold north; split <;> simp

lemma north_dist : dist p.2 (north p) ≤ axis p := by
  change dist p.2.1 (north p).1 ≤ _
  rw [dist_eq_norm]
  apply norm4_le
  · have : imQ (north p).1 = 0 := by
      rcases north_cases p with e|e <;> rw [e]
      · exact S3.xyz_one
      · exact (congrArg Neg.neg S3.xyz_one).trans (neg_zero)
    change ‖x p - imQ (north p).1‖ ≤ _
    rw [this, sub_zero]
    exact x_axis p
  · unfold north; split
    · change |z p - 1| ≤ _
      grind [z_gap, z_le]
    · change |z p - -1| ≤ _
      grind [z_gap, z_le]

lemma axis_width : axis p ≤ 2 * width p :=
  (rad_three _).trans (by gcongr; exact x_width p)

lemma width_zero : width p = 0 ↔ Mark p := by
  constructor
  · intro h
    have e : p.2 = north p := dist_le_zero.mp <|
      (north_dist p).trans ((axis_width p).trans (by rw [h, mul_zero]))
    refine ⟨abs_nonpos_iff.mp ((sin_width p).trans h.le), ?_⟩
    rw [e]; exact north_cases p
  · rintro ⟨h, hq⟩
    have v : S3.xyz p.2 = 0 := by
      rcases hq with e|e <;> rw [e]
      · exact S3.xyz_one
      · exact (congrArg Neg.neg S3.xyz_one).trans neg_zero
    rw [width, h, abs_zero, v, norm_zero, add_zero]

lemma near_mark : ∃ j : ℤ, dist p (j*π, north p) ≤ 5 * width p := by
  obtain ⟨m, ⟨lo, hi⟩, _⟩ := existsUnique_add_zsmul_mem_Ico pi_pos (p.1 : ℝ) (-(π/2))
  rw [zsmul_eq_mul] at lo hi
  refine ⟨-m, max_le ?_ ((north_dist p).trans ((axis_width p).trans ?_))⟩
  · have h := Real.mul_abs_le_abs_sin (abs_le.mpr ⟨lo, by rarith [hi]⟩)
    rw [sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      div_mul_eq_mul_div, div_le_iff₀ pi_pos] at h
    change |p.1 - ↑(-m)*π| ≤ _
    rw [Int.cast_neg, neg_mul, sub_neg_eq_add]
    rarith [h, mul_le_mul (sin_width p) pi_le_four pi_pos.le (width_nonneg p), width_nonneg p]
  · rarith [width_nonneg p]

lemma grad_le (i : Fin 4) : ‖zGrad i p‖ ≤ 1 := by
  refine (norm_le_rad _).trans ((sq_le_sq₀ (rad_nonneg _) zero_le_one).mp ?_)
  rw [rad_sq, grad_dot, ite_eq_left rfl, one_pow]
  exact sub_le_self _ (mul_self_nonneg _)

lemma grad_wall : zGrad 3 p = -x p := by
  rw [grad_im, threeQ, one_mulQ]
  exact S3.xyz_inv _

lemma boost_le (i : Fin 3) : ‖boost p i‖ ≤ width p := by
  apply vecT_le
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
      ((coord_le _ _).trans (x_width p))
  · rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (grad_le p _)).trans (sin_width p)

lemma rot_le (i j : Fin 3) : ‖rot p i j‖ ≤ ‖x p‖ + ‖x p‖ := by
  have h (i j : Fin 3) : ‖x p i • zGrad j.castSucc p‖ ≤ ‖x p‖ := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (grad_le p _)).trans (coord_le _ _)
  exact vecT_le (by rw [abs_zero]; positivity)
    ((norm_sub_le ..).trans (add_le_add (h i j) (h j i)))

lemma dil_le : ‖dil p‖ ≤ width p := by
  apply vecT_le
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (z_le p)).trans (sin_width p)
  · rw [norm_smul, grad_wall, norm_neg, norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)).trans (x_width p)

lemma Z_width (k : ZIdx) : ‖Z k p‖ ≤ 10 * width p := by
  have h : width p ≤ 10 * width p := by rarith [width_nonneg p]
  rcases k with (i|i)|⟨⟩
  · exact (boost_le p i).trans h
  · exact (rot_le p ..).trans (by rarith [x_width p, width_nonneg p])
  · change ‖z p • dil p‖ ≤ _
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (z_le p)).trans ((dil_le p).trans h)
end

/-! ## Polar Lipschitz estimates -/

section
variable [Request] [Design] [Moment] (p q : ESU)

lemma time_dist (f : ℝ → ℝ) (h : TwoPi fun q => f q.1)
    (k : ∀ x y, |f x - f y| ≤ |x - y|) :
    |f p.1 - f q.1| ≤ cdist p q := by
  apply le_max_of_le_left
  obtain ⟨n, hn⟩ := exists_fold (p.1 - q.1)
  have e : f (p.1 + n • Period.len) = f p.1 := h.per.zshift n p
  rw [arc, hn, sub_add_eq_add_sub, ← e]
  exact k ..

lemma sin_dist : |sin p.1 - sin q.1| ≤ cdist p q :=
  time_dist p q _ (fun _ => sin_add_two_pi _) abs_sin_sub_sin_le

lemma cos_dist : |cos p.1 - cos q.1| ≤ cdist p q :=
  time_dist p q _ (fun _ => cos_add_two_pi _) abs_cos_sub_cos_le

lemma space_dist : ‖p.2.1 - q.2.1‖ ≤ cdist p q := by
  rw [← dist_eq_norm]
  exact le_max_right ..

lemma z_dist : |z p - z q| ≤ cdist p q := (coord_le _ 3).trans (space_dist p q)
lemma x_dist : ‖x p - x q‖ ≤ cdist p q := (imQ_le _).trans (space_dist p q)

lemma axis_dist : |axis p - axis q| ≤ 2 * cdist p q :=
  (abs_rad_sub_rad_le ..).trans ((rad_three _).trans (by gcongr; exact x_dist p q))

lemma width_dist : |width p - width q| ≤ 2 * cdist p q := by
  rw [width, width, add_sub_add_comm, two_mul]
  exact (abs_add_le ..).trans (add_le_add
    ((abs_abs_sub_abs_le_abs_sub ..).trans (sin_dist p q))
    ((abs_norm_sub_norm_le ..).trans (x_dist p q)))

lemma su_dist (a : Sense) : |su a p - su a q| ≤ 10 * cdist p q := by
  have mul (x y z w : ℝ) (hz : |z| ≤ 1) (hy : |y| ≤ 1) :
      |x*y - z*w| ≤ |x-z| + |y-w| := by
    rw [show x*y-z*w = (x-z)*y + z*(y-w) by rarith]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hy)
      (mul_le_of_le_one_left (abs_nonneg _) hz)
  rw [su, su, mul_assoc, mul_assoc, sub_sub_sub_comm, ← mul_sub]
  refine (abs_sub ..).trans ?_
  rw [abs_mul, Sense.abs_val, one_mul]
  refine (add_le_add (mul _ _ _ _ (abs_sin_le_one _) (z_le p))
    (mul _ _ _ _ (abs_cos_le_one _) ?_)).trans ?_
  · rw [abs_of_nonneg (axis_nonneg p)]
    exact axis_le p
  · rw [show ESU.z q = z q from rfl]
    rarith [axis_dist p q, z_dist p q, sin_dist p q, cos_dist p q,
      abs_nonneg (axis p - axis q)]
end

lemma norm_dir_le {n : ℕ} (v : V n) : ‖dir v‖ ≤ 1 := by
  by_cases h : v = 0
  · simp [h]
  exact (norm_le_rad _).trans (rad_dir h).le

lemma nun_dist [Request] [Design] [Moment] (a : Sense) (p q : ESU) :
    axis p * ‖nun a p - nun a q‖ ≤ 10 * cdist p q := by
  rw [nun, nun, ← smul_sub, norm_smul, Real.norm_eq_abs, Sense.abs_val, one_mul]
  have : axis p • (dir (x p) - dir (x q)) =
      (x p - x q) - (axis p - axis q) • dir (x q) := by
    rw [sub_smul, smul_sub, show axis p • dir (x p) = _ from rad_smul_dir (x p),
      show axis q • dir (x q) = _ from rad_smul_dir (x q)]
    abel
  apply le_trans (b := ‖axis p • (dir (x p) - dir (x q))‖)
  · rw [norm_smul, Real.norm_of_nonneg (axis_nonneg p)]
  rw [this]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  refine (add_le_add (x_dist p q) ((mul_le_of_le_one_right (abs_nonneg _)
    (norm_dir_le _)).trans (axis_dist p q))).trans ?_
  rarith [x_dist p q, norm_nonneg (x p - x q)]

section
variable [Request] [Design] [Moment] {c : ESU} {R : ℝ} (h : Edge c R)
  {p : ESU} (hp : cdist p c ≤ 0.001 * R)

include h hp

lemma cart (k : ¬ Polar c R) :
    axis p ≤ 0.012 * R ∧ 0.08 * R ≤ |sin p.1| := by
  have lo := h.lo
  have dw := (abs_le.mp (width_dist p c)).1
  rw [show width p = |sin p.1| + ‖x p‖ from rfl] at dw
  have da := (abs_le.mp (axis_dist p c)).2
  have a : axis c < R / 100 := not_le.mp k
  constructor <;> linarith only [hp, lo, dw, da, a, x_axis p, h.pos]

lemma stripe_geometry :
    (Polar c R → R/200 ≤ axis p) ∧
    (¬ Polar c R → ∀ a : Sense, R/20 ≤ |su a p|) := by
  constructor
  · intro k; unfold Polar at k
    linarith only [hp, k, (abs_le.mp (axis_dist p c)).1, h.pos]
  intro k a
  obtain ⟨lo, hi⟩ := cart h hp k
  unfold su
  refine le_trans ?_ (abs_sub_abs_le_abs_sub ..)
  rw [abs_mul, abs_mul, abs_mul, Sense.abs_val, one_mul, abs_of_nonneg (axis_nonneg p),
    show ESU.z p = z p from rfl]
  linarith only [lo, hi, mul_le_of_le_one_left (axis_nonneg p) (abs_cos_le_one p.1),
    (mul_le_mul_of_nonneg_left (z_gap p) (abs_nonneg (sin p.1))).trans
      (mul_le_of_le_one_left (axis_nonneg p) (abs_sin_le_one p.1)), h.pos]
end

lemma s_sq (a : Sense) : a.val * a.val = 1 := by cases a <;> simp [Sense.val]

lemma su_sq (a : Sense) (p : ESU) : su a p ^ 2 + cu a p ^ 2 = 1 := by
  rw [su, cu, show ESU.z p = z p from rfl]
  cases a <;> simp only [Sense.val] <;> rarith
    [axis_sq p, sin_sq_add_cos_sq p.1 * (axis p ^ 2 + z p ^ 2)]

lemma axis_mirror (p : ESU) : axis (ESU.mirror p) = axis p := congrArg rad (xyz_mirror p)

lemma us_mirror (a : Sense) (p : ESU) :
    su a (ESU.mirror p) = -su (-a) p ∧ cu a (ESU.mirror p) = -cu (-a) p := by
  rw [su, su, cu, cu, ESU.z_mirror, axis_mirror, Sense.val_neg,
    show (ESU.mirror p).1 = p.1 from rfl]
  constructor <;> rarith

lemma stripe_per [Request] [Design] [Moment] (a : Sense) :
    Per (su a) ∧ Per (cu a) ∧ Per (nun a) := by
  refine ⟨TwoPi.per fun p => ?_, TwoPi.per fun p => ?_, fun _ => rfl⟩
    <;> simp only [su, cu, ESU.shift, sin_add_two_pi, cos_add_two_pi] <;> rfl

/-! ## Polar derivatives -/

lemma dXYZ (p : ESU) (u : V 4) :
    Along p u x (imQ (S3.basisAt p.2 (space u))) :=
  (dQ p u).lin imQ imQ_add fun _ _ => imQ_smul ..

lemma xy_smooth : SmoothTwo x := ⟨fun p => (dXYZ p 0).cm, fun _ => rfl⟩
lemma wall_smooth : SmoothTwo z := ⟨fun p => (dWall p 0).cm, fun _ => rfl⟩
lemma sin_smooth : SmoothTwo (fun p => sin p.1) :=
  ⟨fun p => (dSin p 0).cm, fun _ => sin_add_two_pi _⟩
lemma cos_smooth : SmoothTwo (fun p => cos p.1) :=
  ⟨fun p => (dCos p 0).cm, fun _ => cos_add_two_pi _⟩

lemma continuous_axis : Continuous axis := continuous_rad.comp xy_smooth.cm.continuous

section
variable {p : ESU}

lemma nun_rad (a : Sense) (hp : 0 < axis p) : rad (nun a p) = 1 := by
  rw [nun, rad_smul, Sense.abs_val, one_mul, rad_dir (rad_pos_iff.mp hp)]

def polarDot (p : ESU) (u : V 4) := dir (x p) ⬝ᵥ space u

lemma dZed (p : ESU) (u : V 4) : Along p u z (-axis p * polarDot p u) := by
  refine (dWall p u).cong ?_
  rw [grad_wall, polarDot, neg_dotProduct, neg_mul, ← smul_eq_mul, ← smul_dotProduct,
    show axis p • dir (x p) = _ from rad_smul_dir (x p)]

lemma dAxis (hp : 0 < axis p) (u : V 4) :
    Along p u axis (z p * polarDot p u) := by
  have e (q) : 1 - z q * z q = axis q ^ 2 := by rarith [axis_sq q]
  rw [show axis = sqrt ∘ (fun q => 1 - z q * z q) from funext fun q => by
    rw [Function.comp_apply, e, sqrt_sq (axis_nonneg q)]]
  have ne : 1 - z p * z p ≠ 0 := (e p).symm ▸ pow_ne_zero _ hp.ne'
  refine (((Along.const 1).sub ((dZed p u).mul (dZed p u))).comp
    (contDiffAt_sqrt ne) (hasDerivAt_sqrt ne)).cong ?_
  rw [e, sqrt_sq hp.le, div_mul_eq_mul_div, div_eq_iff (by positivity)]
  rarith

def polarTime (a : Sense) (p : ESU) (u : V 4) :=
  u 0 - a.val * polarDot p u

lemma polarTime_col (a : Sense) (p : ESU) (i : Fin 4) :
    polarTime a p (Pi.single i 1) = vecT 1 (-nun a p) i := by
  have e (u : V 4) : polarTime a p u = u ⬝ᵥ vecT 1 (-nun a p) := by
    rw [dot_vecT, mul_one, dotProduct_comm, neg_dotProduct, nun, smul_dotProduct]; rfl
  rw [e, single_dotProduct, one_mul]

lemma dSu (hp : 0 < axis p) (a : Sense) (u : V 4) :
    Along p u (su a) (cu a p * polarTime a p u) := by
  refine (((dSin p u).mul (dZed p u)).sub
    (((Along.const a.val).mul (dCos p u)).mul (dAxis hp u))).cong ?_
  rw [cu, show ESU.z p = z p from rfl, polarTime]
  rarith [s_sq a * (sin p.1 * axis p * polarDot p u)]

lemma dCu (hp : 0 < axis p) (a : Sense) (u : V 4) :
    Along p u (cu a) (-su a p * polarTime a p u) := by
  refine (((dCos p u).mul (dZed p u)).add
    (((Along.const a.val).mul (dSin p u)).mul (dAxis hp u))).cong ?_
  rw [su, show ESU.z p = z p from rfl, polarTime]
  rarith [s_sq a * (cos p.1 * axis p * polarDot p u)]

lemma dUs (hp : 0 < axis p) (a : Sense) (i : Fin 4) :
    Ederiv i (su a) p = cu a p * vecT 1 (-nun a p) i ∧
    Ederiv i (cu a) p = -su a p * vecT 1 (-nun a p) i := by
  rw [← polarTime_col]
  exact ⟨(dSu hp a _).col, (dCu hp a _).col⟩
end

/-! ## A lemma for smooth composition with scale bounds

For estimates on the polar geometry the variable scale at a point
is the length of the sine-radius vector.
-/

structure Window (ι : Type) where
  p : ι → ESU
  r : ι → ℝ
  pos i : 0 < r i
  top i : r i ≤ 1

namespace Window

open Set
open scoped Topology

variable {ι E F : Type} (w : Window ι)
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Focus (f : ι → ESU → E) : Prop where
  cm i : CmAt ESU ∞ (f i) (w.p i)
  bound (l : List (Fin 4)) : ∃ C, ∀ i,
    w.r i ^ l.length * ‖Ederivs l (f i) (w.p i)‖ ≤ C

lemma wsnoc (i : ι) (l : List (Fin 4)) (k : Fin 4) {f : ESU → E}
    (h : CmAt ESU ∞ f (w.p i)) :
    w.r i ^ (l ++ [k]).length * ‖Ederivs (l ++ [k]) f (w.p i)‖ =
      w.r i ^ l.length * ‖Ederivs l (fun q => w.r i • Ederiv k f q) (w.p i)‖ := by
  unfold Ederivs
  rw [ESU.isDFrame.frDs_const_smul l ((h.Ederiv k).order _), frDs_snoc, List.length_append,
    List.length_singleton, pow_succ, mul_assoc, norm_smul, Real.norm_of_nonneg (w.pos i).le]

namespace Focus
variable {w} {f : ι → ESU → E}

lemma compact [FiniteDimensional ℝ E] (h : w.Focus f) :
    ∃ s : Set E, IsCompact s ∧ ∀ i, f i (w.p i) ∈ s := by
  obtain ⟨C, hc⟩ := h.bound []
  exact ⟨_, isCompact_closedBall 0 C, fun i => by simpa using hc i⟩

lemma prod {g : ι → ESU → F} (h : w.Focus f) (k : w.Focus g) :
    w.Focus fun i q => (f i q, g i q) where
  cm i := (h.cm i).prodMk (k.cm i)
  bound l := by
    obtain ⟨A, ha⟩ := h.bound l
    obtain ⟨B, hb⟩ := k.bound l
    refine ⟨max A B, fun i => ?_⟩
    unfold Ederivs
    rw [ESU.isDFrame.frDs_prodMk l ((h.cm i).order _) ((k.cm i).order _),
      Prod.norm_def, mul_max_of_nonneg _ _ (pow_nonneg (w.pos i).le _)]
    exact max_le_max (ha i) (hb i)

lemma step (h : w.Focus f) (k : Fin 4) :
    w.Focus fun i q => w.r i • Ederiv k (f i) q where
  cm i := cmAt_const.smul ((h.cm i).Ederiv k)
  bound l := (h.bound (l ++ [k])).imp fun _ hb i => (w.wsnoc i l k (h.cm i)).ge.trans (hb i)

lemma map [FiniteDimensional ℝ E] (h : w.Focus f) (s : Set E) (hs : IsCompact s)
    (hf : ∀ i, f i (w.p i) ∈ s) (g : E → F) (hg : ∀ x ∈ s, ContDiffAt ℝ ∞ g x) :
    w.Focus fun i q => g (f i q) where
  cm i := (h.cm i).postcomp (hg _ (hf i))
  bound l := by
    induction l using List.reverseRecOn generalizing E with
    | nil =>
      obtain ⟨C, hc⟩ := hs.exists_bound_of_continuousOn fun x hx =>
        (hg x hx).continuousAt.continuousWithinAt
      exact ⟨C, fun i => by simpa using hc _ (hf i)⟩
    | append_singleton l k ih =>
      let G (x : E × E) := fderiv ℝ g x.1 x.2
      obtain ⟨t, ht, hf'⟩ := (h.step k).compact
      have cs (x) (hx : x ∈ s ×ˢ t) : ContDiffAt ℝ ∞ G x :=
        (((hg x.1 hx.1).fderiv_right (by simp)).comp x contDiffAt_fst).clm_apply contDiffAt_snd
      obtain ⟨C, hc⟩ := ih (h.prod (h.step k)) _ (hs.prod ht)
        (fun i => ⟨hf i, hf' i⟩) G cs
      refine ⟨C, fun i => ?_⟩
      have dg := hg _ (hf i)
      have e : (fun q => w.r i • Ederiv k (fun q => g (f i q)) q)
          =ᶠ[𝓝 (w.p i)] fun q => G (f i q, w.r i • Ederiv k (f i) q) := by
        have d : CmAt ESU 1 (f i) (w.p i) := (h.cm i).of_le (by simp)
        have d' : ContDiffAt ℝ 1 g (f i (w.p i)) := dg.of_le (by simp)
        filter_upwards [d.eventually ESU.isDFrame.reg (by simp),
          d.continuousAt.eventually (d'.eventually (by simp))] with q df dg
        dsimp only [G, Ederiv]
        rw [frD_postcomp _ df (dg.differentiableAt (by simp)), map_smul]
      rw [w.wsnoc i l k (f := fun q => g (f i q)) ((h.cm i).postcomp dg)]
      unfold Ederivs
      rw [frDs_congr _ _ e]
      exact hc i

lemma apply [FiniteDimensional ℝ E] (h : w.Focus f) (g : E → F) (cg : ContDiff ℝ ∞ g) :
    w.Focus fun i q => g (f i q) := by
  obtain ⟨s, hs, hf⟩ := h.compact
  exact h.map s hs hf g fun _ _ => cg.contDiffAt

lemma map_closed [FiniteDimensional ℝ E] (h : w.Focus f) (s : Set E) (hs : IsClosed s)
    (hf : ∀ i, f i (w.p i) ∈ s) (g : E → F) (hg : ∀ x ∈ s, ContDiffAt ℝ ∞ g x) :
    w.Focus fun i q => g (f i q) := by
  obtain ⟨t, ht, hf'⟩ := h.compact
  exact h.map _ (ht.inter_right hs) (fun i => ⟨hf' i, hf i⟩) g fun x hx => hg x hx.2

lemma cong (h : w.Focus f) {g} (e : ∀ i q, f i q = g i q) : w.Focus g :=
  (funext fun i => funext (e i)) ▸ h

lemma smul [FiniteDimensional ℝ E] {a : ι → ESU → ℝ}
    (ha : w.Focus a) (hf : w.Focus f) : w.Focus fun i q => a i q • f i q :=
  (ha.prod hf).apply _ (contDiff_fst.smul contDiff_snd)

variable {a b : ι → ESU → ℝ}

lemma add (ha : w.Focus a) (hb : w.Focus b) :
    w.Focus fun i q => a i q + b i q :=
  (ha.prod hb).apply _ (contDiff_fst.add contDiff_snd)

lemma sub (ha : w.Focus a) (hb : w.Focus b) :
    w.Focus fun i q => a i q - b i q :=
  (ha.prod hb).apply _ (contDiff_fst.sub contDiff_snd)

lemma mul (ha : w.Focus a) (hb : w.Focus b) :
    w.Focus fun i q => a i q * b i q :=
  (ha.prod hb).apply _ (contDiff_fst.mul contDiff_snd)

lemma neg (ha : w.Focus a) : w.Focus fun i q => -a i q :=
  ha.apply _ contDiff_id.neg

end Focus

lemma base (a : ι → E) (C : ℝ) (h : ∀ i, ‖a i‖ ≤ C) :
    w.Focus fun i _ => a i where
  cm _ := cmAt_const
  bound l := by
    by_cases hn : l = []
    · exact ⟨C, fun i => by simpa [hn] using h i⟩
    · exact ⟨0, fun i => by simp [Ederivs, frDs_const _ hn]⟩

lemma const (c : E) : w.Focus fun _ _ => c := w.base _ _ fun _ => le_rfl

lemma focus_r : w.Focus fun i _ => w.r i :=
  w.base _ 1 fun i => by rw [Real.norm_of_nonneg (w.pos i).le]; exact w.top i

lemma smooth {f : ESU → E} (h : SmoothTwo f) : w.Focus fun _ => f where
  cm _ := h.cm _
  bound l := by
    obtain ⟨C, hc⟩ := (h.per.Ederivs l).bound (h.cm.Ederivs l).continuous
    exact ⟨C, fun i => (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (w.pos i).le (w.top i))).trans (hc _)⟩

lemma magnify {f : ESU → E} (h : SmoothTwo f) (A : ℝ)
    (lo : ∀ i, ‖f (w.p i)‖ ≤ w.r i * A) :
    w.Focus fun i q => (w.r i)⁻¹ • f q where
  cm _ := cmAt_const.smul (h.cm _)
  bound l := by
    obtain ⟨C, hc⟩ := (h.per.Ederivs l).bound (h.cm.Ederivs l).continuous
    refine ⟨max A C, fun i => ?_⟩
    unfold Ederivs
    rw [ESU.isDFrame.frDs_const_smul l ((h.cm _).order _), norm_smul,
      norm_inv, Real.norm_of_nonneg (w.pos i).le]
    cases l with
    | nil =>
      rw [List.length_nil, pow_zero, one_mul]
      exact le_max_of_le_left ((inv_mul_le_iff₀ (w.pos i)).mpr (lo i))
    | cons j l =>
      rw [List.length_cons, pow_succ, mul_assoc, mul_inv_cancel_left₀ (w.pos i).ne']
      exact le_max_of_le_right ((mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (w.pos i).le (w.top i))).trans (hc _))

end Window

/-! ## Polar costs -/

structure PolarSpot where
  p : ESU
  pos : 0 < axis p
  a : Sense

namespace PolarSpot

def w : Window PolarSpot := ⟨p, fun i => axis i.p, pos, fun _ => axis_le _⟩

lemma focusA : w.Focus fun i _ => i.a.val := w.base _ 1 fun i => by simp

lemma magnifyX : w.Focus fun i q => (w.r i)⁻¹ • x q :=
  w.magnify xy_smooth 1 fun i => by rw [mul_one]; exact x_axis _

lemma radius (i : PolarSpot) : rad ((w.r i)⁻¹ • x (w.p i)) = 1 := by
  rw [rad_smul, abs_inv, abs_of_pos (w.pos i)]
  exact inv_mul_cancel₀ i.pos.ne'

lemma focusAxis : w.Focus fun _ => axis := by
  have h := magnifyX.map _ (isCompact_rad_eq 1) radius rad fun v hv =>
    contDiffAt_rad (rad_pos_iff.mp (lt_of_lt_of_eq zero_lt_one (Eq.symm hv)))
  refine (w.focus_r.mul h).cong fun i q => ?_
  rw [rad_smul, abs_inv, abs_of_pos (w.pos i), mul_inv_cancel_left₀ (w.pos i).ne']
  rfl

lemma focusNun : w.Focus fun i => nun i.a := by
  have h := magnifyX.map _ (isCompact_rad_eq 1) radius dir fun v hv =>
    contDiffAt_dir (rad_pos_iff.mp (lt_of_lt_of_eq zero_lt_one (Eq.symm hv)))
  refine (focusA.smul h).cong fun i q => ?_
  rw [dir_smul (inv_pos.mpr (w.pos i))]
  rfl

lemma focusSu : w.Focus fun i => su i.a :=
  ((w.smooth sin_smooth).mul (w.smooth wall_smooth)).sub
    ((focusA.mul (w.smooth cos_smooth)).mul focusAxis)

lemma focusCu : w.Focus fun i => cu i.a :=
  ((w.smooth cos_smooth).mul (w.smooth wall_smooth)).add
    ((focusA.mul (w.smooth sin_smooth)).mul focusAxis)

lemma col (k : Fin 4) : w.Focus fun i q => vecT 1 (-nun i.a q) k := by
  refine focusNun.apply (fun v => vecT 1 (-v) k) ?_
  cases k using Fin.cases
  · exact contDiff_const
  · simp only [vecT_succ]; fun_prop

lemma costUS (l : List (Fin 4)) (k : Fin 4) :
    ∃ C, ∀ i : PolarSpot, axis i.p ^ l.length *
      (|Ederivs (l ++ [k]) (su i.a) i.p| + |Ederivs (l ++ [k]) (cu i.a) i.p|) ≤ C := by
  obtain ⟨A, ha⟩ := (focusCu.mul (col k)).bound l
  obtain ⟨B, hb⟩ := (focusSu.neg.mul (col k)).bound l
  refine ⟨A+B, fun i => ?_⟩
  have h := continuous_axis.continuousAt.eventually (lt_mem_nhds i.pos)
  unfold Ederivs
  rw [frDs_snoc, frDs_snoc, mul_add]
  have s : frD ESU ESU.frame k (su i.a) =ᶠ[nhds i.p]
      fun q => cu i.a q * vecT 1 (-nun i.a q) k := h.mono fun _ hp => (dUs hp _ _).1
  have c : frD ESU ESU.frame k (cu i.a) =ᶠ[nhds i.p]
      fun q => -su i.a q * vecT 1 (-nun i.a q) k := h.mono fun _ hp => (dUs hp _ _).2
  rw [frDs_congr _ _ s, frDs_congr _ _ c]
  exact add_le_add (ha i) (hb i)
end PolarSpot

theorem makeStripe : Stripe where
  width_nonneg := width_nonneg
  width_eq_zero := width_zero
  nearest := near_mark
  width_dist := width_dist
  Z_width k p := Z_width p k
  su_sq := su_sq
  su_mirror a p := (us_mirror a p).1
  cu_mirror a p := (us_mirror a p).2
  periodic := stripe_per
  su_dist a p q := su_dist p q a
  nun_dist := nun_dist
  nun_rad a {p} := nun_rad a
  deriv a {p} hp := dUs hp a
  cm a {p} hp := ⟨(dSu hp a 0).cm, (dCu hp a 0).cm, PolarSpot.focusNun.cm ⟨p, hp, a⟩⟩
  polar := stripe_geometry
  cost l := by
    obtain ⟨C, hc⟩ := PolarSpot.focusNun.bound l
    choose A ha using PolarSpot.costUS l
    obtain ⟨B, hb⟩ := (Set.finite_range A).bddAbove
    exact ⟨max C B, fun a p hp =>
      ⟨le_max_of_le_left (hc ⟨p, hp, a⟩), fun i =>
        le_max_of_le_right ((ha i ⟨p, hp, a⟩).trans (hb ⟨i, rfl⟩))⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.Rays.makeStripe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays
