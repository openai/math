module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.SliceDefs
public import OAI.MathematicalPhysics.NewtonianGravity.RegMoreDefs
public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular
import OAI.MathematicalPhysics.NewtonianGravity.RotationCalculus
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.RegCharts
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
import OAI.MathematicalPhysics.NewtonianGravity.ChainTo

/-!
# Section geometry in a regularized chart

Transversality and constraint regularity, for use with the implicit passage
criterion. For a reduced section we work on the enlargement by yaw and
angular momentum label; the two additional parameters are a canonical pair.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Shooting

open Filter Function NC Symp Triple
open scoped ContDiff FastNormed FastBox FastBoxCLM FastCoord Topology RealInnerProductSpace

variable {d : ℕ} {m : M} {c : Option Split} {n : ℕ∞ω}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

/-- Differentiable plot of good points in a chosen chart. Energy may vary. -/
structure Plot (m : M) (e : P → ℝ) (c : Option Split) (y : P → RPt d) (p : P) : Prop where
  pos : m.Pos
  diff : DifferentiableAt ℝ y p
  good : ∀ᶠ q in 𝓝 p, (sys m d).Good (e q) (y q)
  has : (y p).Has c

def readAt (c : Option Split) (y : P → RPt d) (q : P) : Pt d :=
  (y q).read c

variable {y : P → RPt d} {e a j : P → ℝ} {h : ℝ}

namespace Plot

section
variable (hy : Plot m e c y p)
include hy

lemma valid : (sys m d).Valid := sys_valid hy.pos d

lemma mem : readAt c y p ∈ (sys m d).chartDom c :=
  hy.good.self_of_nhds.mem hy.valid hy.has

lemma has_eventually : ∀ᶠ q in 𝓝 p, (y q).Has c :=
  hy.diff.continuousAt.eventually ((RegPoint.isOpen_has c).mem_nhds hy.has)

lemma zero : ∀ᶠ q in 𝓝 p, (sys m d).K c (e q) (readAt c y q) = 0 := by
  filter_upwards [hy.good, hy.has_eventually] with q g hc using g.zero hy.valid hc

lemma momentum : ∀ᶠ q in 𝓝 p, J (readAt c y q) = regJ (y q) := by
  filter_upwards [hy.good, hy.has_eventually] with q g hc using (regJ_eq hy.pos g hc).symm

lemma diff_read : DifferentiableAt ℝ (readAt c y) p :=
  (RegPoint.analyticAt_read hy.has).differentiableAt.comp p hy.diff

lemma read_pull : pull (form d) (fderiv ℝ (readAt c y) p) = pull2 (regForm d) y p :=
  hy.valid.pull_read (Split.A.compatible m d) hy.diff (hy.good.mono fun _ g => ⟨_, g⟩) hy.has

private lemma dx_J (v : P) :
    Dx p v (fun q => J (readAt c y q))
      (fderiv ℝ J (readAt c y p) (fderiv ℝ (readAt c y) p v)) :=
  Dx.chainToF (Dx.fderiv hy.diff_read v) (ncAt_J _).analyticAt.differentiableAt

lemma vertical (hd : d = 2 ∨ d = 3) (hj : ∀ᶠ q in 𝓝 p, regJ (y q) = j q • north d)
    (v : P) :
    form d (mapPt (spin (north d)) (readAt c y p)) (fderiv ℝ (readAt c y) p v)
      = fderiv ℝ j p v := by
  rw [form_spin]
  refine ((hy.dx_J v).clm_comp (innerSL ℝ (north d)) |>.congr_of_eventuallyEq (g := j) ?_).eq.symm
  filter_upwards [hy.momentum, hj] with q eq hj
  change j q = ⟪north d, J (readAt c y q)⟫
  rw [eq, hj, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_north hd, one_pow, mul_one]

end

/-! Fixed energy: nondegeneracy of the pullback implies transversality. -/

variable (hy : Plot m (fun _ => h) c y p)
include hy

lemma diff_K : DifferentiableAt ℝ ((sys m d).K c h) (readAt c y p) :=
  (hy.valid.analyticAt_K h hy.mem).differentiableAt

lemma tangent_K (v : P) :
    fderiv ℝ ((sys m d).K c h) (readAt c y p) (fderiv ℝ (readAt c y) p v) = 0 :=
  Dx.eq_of_sameGerm (Dx.chainToF (Dx.fderiv hy.diff_read v) hy.diff_K) (Dx.const _ _ 0) hy.zero

theorem transverse (hs : IsSymp (pull2 (regForm d) y p)) (v : P) (u : ℝ)
    (hvu : fderiv ℝ (readAt c y) p v = u • (sys m d).XK c h (readAt c y p)) :
    v = 0 ∧ u = 0 := by
  have hv : v = 0 := hs.eq_zero fun w => by
    rw [← hy.read_pull, pull_apply, hvu, map_smul, smul_apply,
      (Split.A.compatible m d).apply_XK, hy.tangent_K, smul_zero]
  rw [hv, map_zero] at hvu
  exact ⟨hv, (smul_eq_zero.mp hvu.symm).resolve_right
    (XK_ne_zero hy.pos hy.mem hy.zero.self_of_nhds)⟩

lemma surj_K :
    Surjective (fderiv ℝ ((sys m d).K c h) (readAt c y p)) := by
  let L := fderiv ℝ ((sys m d).K c h) (readAt c y p)
  have hL : L ≠ 0 := fderiv_K_ne_zero hy.pos hy.mem hy.zero.self_of_nhds
  exact LinearMap.surjective_of_ne_zero (f := L.toLinearMap) fun e =>
    hL (ContinuousLinearMap.ext (LinearMap.congr_fun e))

end Plot

/-! ### Yaw -/

/-- Rotate by `a`. -/
def yaw (a : ℝ) (x : RPt d) := mapR (azimuth d a) x

lemma nc_yaw (w : ℝ × RPt d) : NCAt (fun w => yaw w.1 w.2) w :=
  ((ncAt_mapR _).comp (f := fun w => azimuth d w.1) (x := w)
    NCAt.id.fst.azimuth).clm_apply NCAt.id.snd

lemma diff_yaw (ha : DifferentiableAt ℝ a p) (hy : DifferentiableAt ℝ y p) :
    DifferentiableAt ℝ (fun q => yaw (a q) (y q)) p :=
  (nc_yaw _).analyticAt.differentiableAt.comp (f := fun q => (a q, y q)) p (ha.prodMk hy)

lemma good_yaw (hm : m.Pos) (hd : d = 2 ∨ d = 3)
    {x : RPt d} (hx : (sys m d).Good h x) (a : ℝ) :
    (sys m d).Good h (yaw a x) :=
  (good_mapR hm (isRot_azimuth hd _).norm_map).mpr hx

lemma J_yaw (hd : d = 2 ∨ d = 3) {x : RPt d} {r : ℝ}
    (hx : regJ x = r • north d) (a : ℝ) : regJ (yaw a x) = r • north d := by
  rw [yaw, regJ_mapR, hx, map_smul, wedgeMap_azimuth_north hd]

private lemma dx_azimuth' (hd : d = 2 ∨ d = 3) (a r : ℝ) :
    Dx a r (azimuth d) (r • ((azimuth d a).comp (spin (north d)))) :=
  (dx_azimuth hd a r).congr (by
    rw [map_smul]
    exact ContinuousLinearMap.ext fun x =>
      congrArg (r • ·) (turn_spin (north d) a x).symm)

private lemma dx_yaw_read (hd : d = 2 ∨ d = 3) {v : P} {r : ℝ} {u : Pt d}
    (ha : Dx p v a r) (hu : Dx p v (readAt c y) u) :
    Dx p v (readAt c (fun q => yaw (a q) (y q)))
      (mapPt (azimuth d (a p)) (r • mapPt (spin (north d)) (readAt c y p) + u)) := by
  have da := (dx_azimuth' hd _ _).comp ha
  have dz := Dx.bilinear (mapPtL d d) da hu
  refine (dz.congr ?_).congr_of_eventuallyEq (.of_forall fun q => read_mapR _ _ _)
  rw [map_smul, smul_apply, mapPtL_apply, mapPtL_apply,
    map_add, map_smul, mapPt_mapPt]

lemma Plot.yawed (hy : Plot m e c y p) (hd : d = 2 ∨ d = 3) (ha : DifferentiableAt ℝ a p) :
    Plot m e c (fun q => yaw (a q) (y q)) p :=
  ⟨hy.pos, diff_yaw ha hy.diff, hy.good.mono fun _ g => good_yaw hy.pos hd g _,
    (has_mapR _).mpr hy.has⟩

private lemma skew_pair {Ω : Bil P} (hs : IsSkew Ω) (a b : ℝ) (x u v : P) :
    Ω (a • x + u) (b • x + v) = Ω u v + (a * Ω x v - b * Ω x u) := by
  rw [map_add Ω, add_apply, map_smul, smul_apply, map_add, map_smul, hs.self,
    smul_zero, zero_add, map_add, map_smul, hs u x, smul_neg, smul_eq_mul, smul_eq_mul]
  rw [← add_assoc, add_comm _ (Ω u v), sub_eq_add_neg]

/-- Pulling back after a variable yaw adds `da ∧ dj`, because infinitesimal
yaw is Hamiltonian with momentum the vertical component of J. -/
theorem Plot.yaw_pull (hy : Plot m e c y p) (hd : d = 2 ∨ d = 3)
    (ha : DifferentiableAt ℝ a p)
    (hj : ∀ᶠ q in 𝓝 p, regJ (y q) = j q • north d) :
    pull2 (regForm d) (fun q => yaw (a q) (y q)) p =
      pull2 (regForm d) y p + wedge1 (fderiv ℝ a p) (fderiv ℝ j p) := by
  rw [← (hy.yawed hd ha).read_pull, ← hy.read_pull]
  apply bil_ext; intro v w
  have D (v) := (dx_yaw_read hd (Dx.fderiv ha v) (Dx.fderiv hy.diff_read v)).eq
  rw [pull_apply, D, D, form_mapPt (isRot_azimuth hd _).norm_map,
    skew_pair (isSymp_form d).skew, hy.vertical hd hj, hy.vertical hd hj,
    add_apply, add_apply, wedge1_apply, pull_apply]

/-! ### Surjectivity of the joint constraints -/

private lemma dK_spin (hm : m.Pos) (hd : d = 2 ∨ d = 3) {z : Pt d}
    (hk : DifferentiableAt ℝ ((sys m d).K c h) z) (b : Biv d) :
    fderiv ℝ ((sys m d).K c h) z (mapPt (spin b) z) = 0 := by
  -- K is invariant under rotations; realize spin b by a tangent in Cayley coordinates.
  obtain ⟨v, hv⟩ := (LinearMap.surjective_of_injective
    (f := (cayleyMC (0 : Biv d)).toLinearMap) (cayleyMC_injective hd _)) b
  change cayleyMC _ v = b at hv
  have dr : Dx 0 v cayleyRot (spin b) :=
    (Dx.fderiv (analyticAt_cayleyRot 0).differentiableAt v).congr
      (by rw [← mul_spin_cayleyMC hd, hv, cayleyRot_zero, one_mul])
  have dz : Dx 0 v (fun a => mapPt (cayleyRot a) z) (mapPt (spin b) z) :=
    dr.clm_comp ((mapPtL d d).flip z)
  exact Dx.eq_of_sameGerm (Dx.chainToF dz hk (by rw [cayleyRot_zero]; rfl))
    (Dx.const _ _ _) (.of_forall fun a => sys_K_mapPt hm (isRot_cayleyRot hd a).norm_map ..)

-- Supplement a unit vertical variation of J with rotations in d = 3.
private lemma momentum_range (hm : m.Pos) (hd : d = 2 ∨ d = 3)
    {z : Pt d} (hk : DifferentiableAt ℝ ((sys m d).K c h) z)
    {r : ℝ} (hz : J z = r • north d) (hne : d = 3 → r ≠ 0)
    {v : Pt d} (hv : fderiv ℝ ((sys m d).K c h) z v = 0)
    (hj : fderiv ℝ J z v = north d) (b : Biv d) :
    ∃ w, fderiv ℝ ((sys m d).K c h) z w = 0 ∧ fderiv ℝ J z w = b := by
  rcases hd with rfl | rfl
  · exact ⟨b 0 • v, by rw [map_smul, hv, smul_zero],
      by rw [map_smul, hj]; exact (biv_two_eq b).symm⟩
  · have hd : 3 = 2 ∨ 3 = 3 := .inr rfl
    let w := mapPt (spin (wedge (north 3) b)) z
    refine ⟨r⁻¹ • w + ⟪b, north 3⟫ • v, ?_, ?_⟩
    · rw [map_add, map_smul, dK_spin hm hd hk, smul_zero, zero_add, map_smul, hv, smul_zero]
    · rw [map_add, map_smul, fderiv_J_spin, hz, map_smul, inv_smul_smul₀ (hne rfl),
        wedge_wedge, real_inner_self_eq_norm_sq, norm_north hd, one_pow, one_smul,
        map_smul, hj, sub_add_cancel]

private theorem Plot.surj_joint (hy : Plot m (fun _ => h) c y p) (hd : d = 2 ∨ d = 3)
    (hj : ∀ᶠ q in 𝓝 p, regJ (y q) = j q • north d)
    (hne : d = 3 → j p ≠ 0) {v : P} (dj : Dx p v j 1) :
    Surjective (fderiv ℝ (fun z => ((sys m d).K c h z, J z)) (readAt c y p)) := by
  have hj' : ∀ᶠ q in 𝓝 p, J (readAt c y q) = j q • north d :=
    (hy.momentum.and hj).mono fun _ h => h.1.trans h.2
  have hv := Dx.eq_of_sameGerm (hy.dx_J v) (dj.smul_const _) hj'
  rw [one_smul] at hv
  rw [(hy.diff_K.hasFDerivAt.prodMk (ncAt_J _).analyticAt.differentiableAt.hasFDerivAt).fderiv]
  rintro ⟨r, b⟩
  obtain ⟨w, hw⟩ := hy.surj_K r
  obtain ⟨u, hu, e⟩ := momentum_range hy.pos hd hy.diff_K hj'.self_of_nhds hne
    (hy.tangent_K v) hv (b - fderiv ℝ J (readAt c y p) w)
  exact ⟨u + w, by rw [ContinuousLinearMap.prod_apply, map_add, map_add,
    hu, hw, zero_add, e, sub_add_cancel]⟩

/-! ### Extending a reduced section -/

theorem pull_slice {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : P → Z} {A : ℝ × Z → RPt d} {Ω : Bil Z}
    (hj : DifferentiableAt ℝ j p) (hx : DifferentiableAt ℝ x p)
    (hA : SliceAt n m h Ω A (j p, x p)) :
    pull2 (regForm d) (fun q => A (j q, x q)) p = pull Ω (fderiv ℝ x p) := by
  let f := fun q => (j q, x q)
  have df : DifferentiableAt ℝ f p := hj.prodMk hx
  have da : DifferentiableAt ℝ A (f p) :=
    hA.contDiffAt.differentiableAt (zero_lt_one.trans_le hA.one_le).ne'
  change pull2 _ (A ∘ f) _ = _
  rw [pull2_comp _ da df, pull2]
  rw [show pull2 _ A (f p) = _ from hA.pull_eq, ← pull_comp]
  exact congrArg _ ((hasFDerivAt_snd.comp p df.hasFDerivAt).fderiv).symm

variable {Z : Type} [FastBox Z] {A : ℝ × Z → RPt d} {Ω : Bil Z} {z : Z}

/-- A rotated reduced section at label `r` (arguments: section variable, yaw). -/
def turned (A : ℝ × Z → RPt d) (r : ℝ) (w : Z × ℝ) : RPt d :=
  yaw w.2 (A (r, w.1))

/-- Section geometry needed for shooting. -/
theorem turned_geometry {r θ : ℝ} (hA : SliceAt n m h Ω A (r, z))
    (hc : (turned A r (z, θ)).Has c) :
    let b := readAt c (turned A r) (z, θ)
    (∀ v (u : ℝ),
      fderiv ℝ (readAt c (turned A r)) (z, θ) v = u • (sys m d).XK c h b →
      v = 0 ∧ u = 0) ∧
    Surjective (fderiv ℝ (fun w => ((sys m d).K c h w, J w)) b) := by
  -- Extend from the target parameters (z,θ) to also vary the momentum label r.
  let p : Z × Pair := (z, θ, r)
  let f := fun q : Z × Pair => (q.2.2, q.1)
  let y := A ∘ f
  let Y := fun q => yaw q.2.1 (y q)
  have df : DifferentiableAt ℝ f p :=
    differentiableAt_snd.snd.prodMk differentiableAt_fst
  have hy : Plot m (fun _ => h) c y p := {
    pos := hA.pos
    diff := (hA.contDiffAt.differentiableAt (zero_lt_one.trans_le hA.one_le).ne').comp (f := f) p df
    good := df.continuousAt.eventually hA.eventually_good
    has := (has_mapR (azimuth d θ)).mp hc
  }
  have da : DifferentiableAt ℝ (fun q => q.2.1) p := differentiableAt_snd.fst
  have hj : ∀ᶠ q in 𝓝 p, regJ (y q) = q.2.2 • north d :=
    df.continuousAt.eventually hA.eventually_J
  have hY : Plot m (fun _ => h) c Y p := hy.yawed hA.hd da
  constructor
  · -- Pullback of the enlargement has an extra canonical pair (yaw,label).
    have pull_y : pull2 (regForm d) y p = pull Ω (fderiv ℝ Prod.fst p) :=
      pull_slice differentiableAt_snd.snd differentiableAt_fst hA
    have pull_Y : pull2 (regForm d) Y p = prodForm Ω (canon ℝ) := by
      unfold Y
      rw [hy.yaw_pull hA.hd da (j := fun q => q.2.2) hj, pull_y]
      apply bil_ext; intro v w
      have dv := Dx.id p v
      have dw := Dx.id p w
      rw [add_apply, add_apply, wedge1_apply, pull_apply,
        dv.fst.eq, dw.fst.eq, dv.snd.fst.eq, dw.snd.snd.eq, dw.snd.fst.eq, dv.snd.snd.eq,
        prodForm_apply, canon_apply, Real.inner_apply, Real.inner_apply]
    have hs : IsSymp (pull2 (regForm d) Y p) :=
      pull_Y.symm ▸ hA.symp.prodForm (isSymp_canon ℝ)
    -- Restrict the transversality from Y to the rotated section.
    intro v u htu
    have d := Dx.id (z, θ) v
    have de := d.fst.prodMk (d.snd.prodMk (Dx.const _ _ r))
    have dy : Dx (z, θ) v (readAt c (turned A r)) (fderiv ℝ (readAt c Y) p (v.1, v.2, 0)) :=
      Dx.chainToF de hY.diff_read
    obtain ⟨ev, eu⟩ := hY.transverse hs _ u (dy.eq.symm.trans htu)
    exact ⟨congrArg (fun v => (v.1, v.2.1)) ev, eu⟩
  · exact hY.surj_joint hA.hd (j := fun q => q.2.2)
      (hj.mono fun _ h => J_yaw hA.hd h _) hA.j_ne (Dx.id p (0, 0, 1)).snd.snd

end OAI.MathematicalPhysics.NewtonianGravity.Two.Shooting
