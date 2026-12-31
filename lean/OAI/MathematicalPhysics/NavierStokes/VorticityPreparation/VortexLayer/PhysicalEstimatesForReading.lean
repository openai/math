module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.ChartTheory
public import OAI.Analysis.IncompressibleFlow.Vorticity.PeriodicEvolution
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Path
public import OAI.Analysis.Calculus.JetBounds.Slopes
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Profiles
import OAI.Tactic.Cost.PolynomialLoss
import OAI.Analysis.Calculus.JointSpatial.ParametricInverse
import Mathlib.Topology.MetricSpace.Contracting
import OAI.Analysis.Calculus.JetBounds.Inverse


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Filter
open scoped ContDiff Topology FastVector

namespace VorticityPreparation.VortexLayer
namespace LonCoeff

/-- Values of the coefficients. -/
abbrev Data := Mat 3 3 × R3

/-- Inverse frame and its divergence, in flat labels. -/
def flat (c : Chart) (t : ℝ) (x : R3) : Data :=
  ((c.L t x).inverse,
    ∑ i : Fin 3, c.flatPD t i (fun y => (c.L t y).inverse (unitVec i)) x)

/-- Mask and extend to the whole space. -/
def field (c : Chart) (L : ℝ) (χ : R3 → ℝ) (t : ℝ) : R3 → Data :=
  c.push L t (fun x => χ x • flat c t x)

/-- Apply the coefficient to viscosity and perturbation velocity. -/
def apply (z : Data) (R ν : ℝ) (b : R3) : ℝ :=
  (R ^ 2)⁻¹ • (ν • z.2 - z.1 b) 2

variable {c : Chart} {I : Set ℝ} {t G : ℝ}

lemma flat_cx (hc : IsChart c I) : SpatialContDiffOn ∞ (flat c) (I ×ˢ c.dom) := by
  have h := hc.cx_inverse_L
  unfold flat
  apply h.prodMk
  simp only [Fin.sum_univ_three]
  refine SpatialContDiffOn.add (SpatialContDiffOn.add ?_ ?_) ?_
  all_goals exact hc.cx_flatPD le_rfl (by simpa using h.clm_apply (cxOn_const _)) _

lemma flat_descends (hc : IsChart c I) (ht : t ∈ I) : c.Descends (flat c t) := by
  have h := hc.descends_L ht
  intro x y hx hy he
  unfold flat
  rw [h hx hy he]
  congr 1
  exact Finset.sum_congr rfl fun i _ => hc.descends_flatPD ht
    (h.post (fun m => m.inverse (unitVec i))) i hx hy he

lemma flat_jet (hc : ChartBound c I G) (ht : t ∈ I)
    {x : R3} (hx : x ∈ c.dom) (k : ℕ) :
    JetBoundAt k 2 (32 * G)⁻¹ (fun z => flat c t (x + c.ax t z)) 0
      (10 ^ 11 * G ^ 9) := by
  have hin := hc.jet_inverse_L ht hx (k + 1)
  have h (i) := hin.clm_apply (JetBoundAt.const (unitVec i))
  simp only [norm_unitVec, mul_one] at h
  have hg := hc.one
  have he : (32 * G)⁻¹ ≤ (4 * G)⁻¹ := by pay [hg]
  have hd (i : Fin 3) : JetBoundAt k 2 (32 * G)⁻¹
      (fun z => c.flatPD t i (fun y => (c.L t y).inverse (unitVec i)) (x + c.ax t z)) 0
      (10 ^ 8 * G ^ 9) := by
    have df := (h i).fderiv_quarter (by pay [hg])
    rw [funext (fderiv_on_axis (hc.inv_ax ht)
      (fun y => (c.L t y).inverse (unitVec i)) x)] at df
    have ha := ((h i).shrink he).order (Nat.le_succ _)
    exact ((df.shrink (by pay [hg])).clm_apply ha).weaken (by pay [hg])
  refine (((hin.shrink he).order (Nat.le_succ _)).prodMk (JetBoundAt.sum fun i _ => hd i)).weaken ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  pay [hg]

/-- Setup for the extension. -/
structure Masked (c : Chart) (L : ℝ) (χ : R3 → ℝ) (I : Set ℝ) (S : Set R3) : Prop where
  fits : ChartFits c I L
  interior : c.Interior S
  smooth : ContDiff ℝ ∞ χ
  descends : c.Descends χ
  supported : c.Supported S χ

namespace Masked

variable {L : ℝ} {χ : R3 → ℝ} {S : Set R3} (h : Masked c L χ I S)
include h

lemma desc (ht : t ∈ I) : c.Descends (fun x => χ x • flat c t x) :=
  (h.descends.pair (flat_descends h.fits.toIsChart ht)).post (fun p => p.1 • p.2)

lemma supp : c.Supported S (fun x => χ x • flat c t x) := by
  intro x hx he; dsimp only; rw [h.supported x hx he, zero_smul]

lemma reg : CxPer ∞ L (field c L χ) I := by
  refine ⟨h.fits.cx_push h.interior le_rfl ?_
    (fun _ ht => h.desc ht) (fun _ _ => h.supp),
    fun _ ht => h.fits.per_push ht (h.desc ht)⟩
  exact (cxOn_space fun _ _ _ => h.smooth.contDiffAt).smul (flat_cx h.fits.toIsChart)

lemma eq (ht : t ∈ I) {x : R3} (hx : x ∈ c.dom) (hm : χ x = 1)
    (ν : ℝ) (b : R3 → R3) :
    apply (field c L χ t (c.F t x)) (c.R t) ν (b (c.F t x)) = c.lonSrc t ν b x := by
  simp only [field, h.fits.push_F ht (h.desc ht) hx, hm, one_smul]; rfl

lemma out (ht : t ∈ I) {x : R3} (hx : x ∉ c.inside L t S) :
    field c L χ t =ᶠ[𝓝 x] 0 :=
  h.fits.push_outside_space h.interior h.supp ht hx

lemma jet (hc : ChartBound c I G) (ht : t ∈ I) {k : ℕ} {r A : ℝ}
    (hr : 0 < r) (hr' : r ≤ (32 * G)⁻¹) (ha : 0 ≤ A)
    (hj : ∀ x, JetBoundAt k 2 r (fun z => χ (x + c.ax t z)) 0 A) :
    JetBoundOn k 2 (r / (800 * G ^ 11)) (field c L χ t) univ (A * (10 ^ 11 * G ^ 9)) := by
  intro y _
  by_cases hy : y ∈ c.inside L t S
  · obtain ⟨x, _, hx⟩ := hy
    exact h.fits.jet_push hc ht (h.desc ht) hx le_rfl hr (by pay [hr', hc.one])
      ((hj x).smul ((flat_jet hc ht hx.1 k).shrink hr'))
  · exact (JetBoundAt.zero.weaken (by pay [ha, hc.one])).congr (h.out ht hy)

end Masked

lemma jet_apply {k : ℕ} {r R A B : ℝ} {z : R3 → Data} {b : R3 → R3}
    (hz : JetBoundOn k 2 r z univ A) (hb : JetBoundOn k 2 r b univ B) (ν : ℝ) :
    JetBoundOn k 2 r (fun x => apply (z x) R ν (b x)) univ
      (‖(R ^ 2)⁻¹‖ * (‖ν‖ * A + A * B)) := by
  have hπ : ‖(EuclideanSpace.proj 2 : R3 →L[ℝ] ℝ)‖ ≤ 1 := norm_euc_proj_le _
  exact fun x hx =>
    (((hz.snd.const_smul ν).sub (hz.fst.clm_apply hb) x hx).map_of_le_one _ hπ).const_smul _

end LonCoeff

/-!
## Pulled state

Here the independent variables are still flat labels. We give:

* regularity for either frame;
* size and variation estimates for the longitude frame.
-/

namespace Frame

variable {q : Frame}

lemma readState_cx {I : Set ℝ} {m w : ℝ → R3 → R3} {δ : ℝ → R3 → ℝ} {n : ℕ∞ω}
    (hc : IsChart q.toChart I) (hq : q.fast = true → q.q0 ≠ 0 ∧ q.m0 ≠ 0) (hn : n ≤ ∞)
    (hm : SpatialContDiffOn n m (I ×ˢ univ)) (hw : SpatialContDiffOn n w (I ×ˢ univ))
    (hd : SpatialContDiffOn (n + 1) δ (I ×ˢ univ)) :
    SpatialContDiffOn n (fun t => q.readState t (m t) (w t) (δ t)) (I ×ˢ q.dom) := by
  let D := I ×ˢ q.dom
  have both t (ht : t ∈ I) : q.k t ≠ 0 ∧ q.m t ≠ 0 := by
    unfold k Frame.m
    split
    · exact hq ‹_›
    · exact and_self_iff.mpr (inv_ne_zero (pow_ne_zero _ (hc.R_pos ht).ne'))
  have M := hc.m_cont.inv₀ fun t ht => (both t ht).2
  have W := hc.k_cont.div hc.m_cont fun t ht => (both t ht).2
  have C := hc.c_cont.div hc.k_cont fun t ht => (both t ht).1
  have up {f : ℝ → ℝ} (h : ContinuousOn f I) : SpatialContDiffOn n (fun t _ => f t) D :=
    cxOn_param (h.comp continuousOn_fst (fun _ hp => hp.1))
  have F := hc.smooth.of_le hn
  have maps : MapsTo (fun p => (p.1, q.F p.1 p.2)) D (I ×ˢ univ) := fun _ hp => ⟨hp.1, trivial⟩
  have hcol := hc.col_cx.of_le hn
  have hT := hcol.postcomp _ (transpCLM ℝ).contDiff
  have hI : SpatialContDiffOn n (fun t x => (q.col t x).inverse) D :=
    hcol.postcompAt _ fun _ _ hx => (mat_isInvertible.mpr
      ((q.det_col hc hx.1 hx.2).trans_ne (both _ hx.1).1)).contDiffAt_map_inverse
  have hj : SpatialContDiffOn n (fun t => grad (δ t)) (I ×ˢ univ) :=
    (hd.fderiv le_rfl).postcomp _ (sharpCLM 3).contDiff
  refine (SpatialContDiffOn.prodMk ?_ (SpatialContDiffOn.prodMk ?_
    (SpatialContDiffOn.prodMk ?_ ?_))).postcomp _ GS.packL.contDiff
  · exact (up M).smul (hT.clm_apply (hm.comp F maps))
  · exact (up W).smul (hI.clm_apply (hw.comp F maps))
  · exact (up C).smul ((hd.of_le le_self_add).comp F maps)
  · exact (up C).smul (hT.clm_apply (hj.comp F maps))

/-- In a longitude frame, pull expressed using normalized frames L. -/
lemma state_graph {t : ℝ} (e : q.fast = false) (hr : q.R t ≠ 0)
    (x m w : R3) (δ : ℝ) (j : R3) :
    q.state t x m w δ j =
      let R := q.R t
      let L := q.L t x
      let c := R ^ (0.05 : ℝ)
      GS.pack (R ^ 2 • transp L m) (R • L.inverse w) ((c * R ^ 3) • δ)
        ((c * R ^ 2) • transp L j) := by
  unfold state pullM pullW
  rw [q.inverse_col_graph e hr, q.col_graph e hr]
  have ht (A : Mat 3 3) (z : ℝ) : transp (z • A) = z • transp A :=
    (transpCLM ℝ).map_smul _ _
  have h3 := inv_ne_zero (pow_ne_zero 3 hr)
  have he : q.R t ^ 3 * (q.R t)⁻¹ = q.R t ^ 2 := by field_simp
  simp only [Frame.k, Frame.m, Frame.c, e, Bool.false_eq_true, ite_false,
    ht, smul_apply, smul_smul, div_self h3, one_mul, div_eq_mul_inv, inv_inv,
    mul_assoc, he, smul_eq_mul]

lemma norm_state_graph {t : ℝ} (e : q.fast = false) (hr : q.R t ≠ 0)
    (x m w : R3) (δ : ℝ) (j : R3) :
    ‖q.state t x m w δ j‖ ≤
      let R := q.R t
      let L := q.L t x
      let c := R ^ (0.05 : ℝ)
      2 * max (‖R ^ 2‖ * (‖L‖ * ‖m‖))
        (max (‖R‖ * (‖L.inverse‖ * ‖w‖))
          (max (‖c * R ^ 3‖ * ‖δ‖) (‖c * R ^ 2‖ * (‖L‖ * ‖j‖)))) := by
  rw [state_graph e hr]
  refine (GS.packL.le_of_opNorm_le GS.norm_packL_le (_, _, _, _)).trans ?_
  dsimp only
  simp only [Prod.norm_def, norm_smul]
  have hT (A : Mat 3 3) (v : R3) : ‖transp A v‖ ≤ ‖A‖ * ‖v‖ := by
    simpa only [norm_transp] using (transp A).le_opNorm v
  gcongr
  · exact hT ..
  · exact ContinuousLinearMap.le_opNorm ..
  · exact hT ..

/-- Vary the physical fields, fixing the chart and time. -/
lemma readState_slopes (n : ℕ) : ∃ C : ℕ, ∀ {q : Frame} {t K : ℝ}
    {m w : ℝ → R3 → R3} {δ : ℝ → R3 → ℝ}, q.fast = false →
    2 ≤ K → 1 ≤ q.R t → q.R t ≤ K →
    JetBoundOn n 1 1 (q.F t) q.dom K →
    JetBoundOn n 1 1 (q.L t) q.dom K →
    JetBoundOn n 1 1 (fun x => (q.L t x).inverse) q.dom K →
    Slopes n m univ K → Slopes n w univ K → Slopes (n + 1) δ univ K →
    Slopes n (fun a => q.readState t (m a) (w a) (δ a)) q.dom (K ^ C) := by
  costs C =>
    intro q t K m w δ e hK hr hR hF hL hI hm hw hd
    have hj := ((hd.spatial isOpen_univ).map (sharpCLM 3)).pull
      hF (mapsTo_univ ..)
    have hT := Slopes.fixed (hL.map (transpCLM ℝ))
    let R := q.R t
    let c := R ^ (0.05 : ℝ)
    have cm := (Slopes.const (R ^ 2)).smul
      ((hm.pull hF (mapsTo_univ ..)).bilin (ContinuousLinearMap.apply ℝ _) hT)
    have cw := (Slopes.const R).smul
      ((hw.pull hF (mapsTo_univ ..)).bilin (ContinuousLinearMap.apply ℝ _) (.fixed hI))
    have cd := (Slopes.const (c * R ^ 3)).smul ((hd.order (by omega)).pull hF (mapsTo_univ ..))
    have cj := (Slopes.const (c * R ^ 2)).smul (hj.bilin (ContinuousLinearMap.apply ℝ _) hT)
    have rn : 0 < R := zero_lt_one.trans_le hr
    refine (((cm.prodMk (cw.prodMk (cd.prodMk cj))).map GS.packL).congr ?_).weaken ?_
    · intro a _ x _
      apply Eventually.of_forall
      intro y
      simp only [readState, state_graph e rn.ne']
      rfl
    · have cn : 0 < c := by positivity
      have hc : c ≤ K := (Real.rpow_le_self_of_one_le hr (by norm_num)).trans hR
      simp only [Real.norm_of_nonneg (by positivity : 0 ≤ R), norm_pow, norm_mul,
        Real.norm_of_nonneg cn.le]
      cost [hc, hR]

end Frame

/-!
## Inversion of a small vertical shift

We want to shift a function to read the state at fixed transported
longitude instead of fixed flat vertical coordinate (`invShift`,
`Graphing` in Profiles). Besides ordinary regularity, we want
secant estimates (`slopes`) for this shift. They cost orders of
smoothness; we don't mind, as they're not used in any bootstrap
at the top order. In the ascent we'll have additional regularity
with respect to variation and we'll use `joint`.
-/

namespace Vertical

/-- Shift, to add a correction to a longitude label. -/
def shear (d : R3 → ℝ) (x : R3) : R3 := x + d x • ez

/-- Strip-shaped chart domain. Can also work on all space. -/
structure Strip (S : Set R3) : Prop where
  isOpen : IsOpen S
  convex : Convex ℝ S
  vert {x} : x ∈ S → ∀ z : ℝ, x + z • ez ∈ S

/-- Once the displacement is small (in slope), the shift is invertible. -/
structure Small (d : R3 → ℝ) (S : Set R3) : Prop extends Strip S where
  diff : ∀ x ∈ S, DifferentiableAt ℝ d x
  bound : ∀ x ∈ S, ‖fderiv ℝ d x‖ ≤ 1 / 2

variable {S : Set R3} {d : R3 → ℝ} {x : R3}

lemma Strip.maps (h : Strip S) : MapsTo (shear d) S S :=
  fun _ hx => h.vert hx _

/-- Invertibility and bound for the skew shear. Only the component
in the privileged direction has to be small. -/
private lemma skew {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {e : P} {D : P →L[ℝ] ℝ} {A : ℝ}
    (he : ‖e‖ = 1) (hs : ‖D e‖ ≤ 1 / 2) (ha : ‖D‖ ≤ A) :
    let M := ContinuousLinearMap.id ℝ P + D.smulRight e
    M.IsInvertible ∧ ‖M.inverse‖ ≤ 1 + 2 * A := by
  intro M
  have low z : ‖z‖ ≤ (1 + 2 * A) * ‖M z‖ := by
    have hz : z = M z - D z • e := (add_sub_cancel_right ..).symm
    have hd : ‖D z‖ ≤ A * ‖M z‖ + ‖D z‖ * (1 / 2) := by
      nth_rw 1 [hz]; rw [map_sub, map_smul]
      refine (norm_sub_le ..).trans (add_le_add (D.le_of_opNorm_le ha _) ?_)
      rw [norm_smul]
      gcongr
    nth_rw 1 [hz]
    refine (norm_sub_le ..).trans ?_
    rw [norm_smul, he]
    linarith only [hd]
  have hi : M.IsInvertible := clm_isInvertible ((injective_iff_map_eq_zero M).mpr
    (fun z h => by simpa [h] using low z))
  have := (norm_nonneg _).trans ha
  exact ⟨hi, M.inverse.opNorm_le_bound (by positivity) fun z => by
    simpa [hi.self_apply_inverse] using low (M.inverse z)⟩


namespace Small

variable (h : Small d S)
include h

lemma lip {y} (hx : x ∈ S) (hy : y ∈ S) :
    ‖d x - d y‖ ≤ 1 / 2 * ‖x - y‖ :=
  h.convex.norm_image_sub_le_of_norm_fderiv_le h.diff h.bound hy hx

lemma inj : InjOn (shear d) S := by
  intro x hx y hy he
  have e : ‖x - y‖ = ‖d y - d x‖ := by
    have : x - y = (d y - d x) • ez := by
      rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm _ y]; exact he
    rw [this, norm_smul, norm_ez, mul_one]
  rw [norm_sub_rev (d y)] at e
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  linarith only [e, h.lip hx hy]

lemma onto (hx : x ∈ S) : ∃ y, shear d y = x := by
  let f := fun z : ℝ => -d (x + z • ez)
  have hc : ContractingWith ⟨1 / 2, by norm_num⟩ f := by
    refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    dsimp only [f]
    rw [dist_neg_neg, dist_eq_norm, dist_eq_norm]
    change _ ≤ 1 / 2 * _
    simpa only [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, norm_ez, mul_one] using
      h.lip (h.vert hx u) (h.vert hx v)
  obtain ⟨z, hz⟩ : ∃ z, f z = z := ⟨_, hc.fixedPoint_isFixedPt⟩
  refine ⟨x + z • ez, ?_⟩
  have : d (x + z • ez) = -z := neg_eq_iff_eq_neg.mp hz
  rw [shear, this, neg_smul, add_neg_cancel_right]

lemma displacement (hx : x ∈ S) : invShift d x = -d (shear (invShift d) x) := by
  let y := Function.invFun (shear d) x
  have he : y + d y • ez = x := Function.invFun_eq (h.onto hx)
  change -d y = -d (x + -d y • ez)
  rw [neg_smul, ← he, add_neg_cancel_right]

lemma right : RightInvOn (shear (invShift d)) (shear d) S := by
  intro x hx
  rw [shear, ← neg_eq_iff_eq_neg.mpr (h.displacement hx), neg_smul, shear,
    add_neg_cancel_right]

lemma left : LeftInvOn (shear (invShift d)) (shear d) S :=
  fun _ hx => h.inj (h.maps (h.maps hx)) hx (h.right (h.maps hx))

lemma small (hx : x ∈ S) : ‖fderiv ℝ d x ez‖ ≤ 1 / 2 := by
  simpa [norm_ez] using (fderiv ℝ d x).le_of_opNorm_le (h.bound _ hx) ez

lemma inv (hx : x ∈ S) :
    (fderiv ℝ (shear d) x).IsInvertible ∧ ‖(fderiv ℝ (shear d) x).inverse‖ ≤ 2 := by
  rw [show fderiv ℝ (shear d) x = _ from
    ((hasFDerivAt_id _).add ((h.diff _ hx).hasFDerivAt.smul_const ez)).fderiv]
  simpa only [show (1 + 2 * (1 / 2) : ℝ) = 2 by norm_num] using
    skew norm_ez (h.small hx) (h.bound _ hx)

end Small

variable {k : ℕ}

private lemma cx_aux {I : Set ℝ} {d : ℝ → R3 → ℝ} (hk : 1 ≤ k) (hS : Strip S)
    (hd : SpatialContDiffOn k (fun t => shear (d t)) (I ×ˢ S))
    (hs : ∀ t ∈ I, Small (d t) S) :
    SpatialContDiffOn k (fun t => shear (invShift (d t))) (I ×ˢ S) :=
  hd.inverse (by exact_mod_cast hk) (WithTop.coe_le_coe.mpr le_top) hS.isOpen hS.isOpen
    (fun t ht _ hx => ⟨hS.maps hx, (hs t ht).right hx⟩)
    (fun t ht _ hx => ((hs t ht).inv (hS.maps hx)).1)
    (fun t ht => (hs t ht).inj)

lemma cx {I : Set ℝ} {d : ℝ → R3 → ℝ} (hk : 1 ≤ k) (hS : Strip S)
    (hd : SpatialContDiffOn k d (I ×ˢ S)) (hs : ∀ t ∈ I, Small (d t) S) :
    SpatialContDiffOn k (fun t => shear (invShift (d t))) (I ×ˢ S) :=
  cx_aux hk hS (cxOn_id.add (hd.smul (cxOn_const _))) hs

lemma Small.jet {K : ℝ} (h : Small d S) (hk : 1 ≤ k)
    (hd : JetMap k (shear d) S S K) (hK : 2 ≤ K) :
    JetMap k (shear (invShift d)) S S (K ^ (6 * k)) := by
  have hc : SpatialContDiffOn k (fun _ : ℝ => shear (invShift d)) (univ ×ˢ S) :=
    cx_aux hk h.toStrip (cxOn_space fun _ _ hx => hd.smooth _ hx.2) (fun _ _ => h)
  refine ⟨h.maps, fun _ hx => hc.smooth ⟨mem_univ 0, hx⟩, ?_⟩
  intro x hx
  have hy : shear (invShift d) x ∈ S := h.maps hx
  refine jetSeminorm_rightInverse_unit (hd.smooth _ hy) (hc.smooth ⟨mem_univ 0, hx⟩)
    ?_ (hd.bound _ hy) (h.inv hy).1.inverse_apply_self ((h.inv hy).2.trans hK) hK
  filter_upwards [h.isOpen.mem_nhds hx] with y hy using h.right hy

lemma graphing {δ : R3 → ℝ} {F : R3 → R3}
    (h : Small (δ ∘ F) S) (hδ : ∀ x ∈ S, DifferentiableAt ℝ δ (F x))
    (hi : ∀ x ∈ S, DifferentiableAt ℝ (shear (invShift (δ ∘ F))) x) :
    Graphing F S δ (invShift (δ ∘ F)) where
  diff_delta := hδ
  diff_theta x hx := by
    apply ((h.diff _ (h.maps hx)).comp x (hi x hx)).neg.congr_of_eventuallyEq
    filter_upwards [h.isOpen.mem_nhds hx] with y hy using h.displacement hy
  inverse_delta _ hx := add_eq_zero_iff_eq_neg.mpr (h.displacement hx)
  inverse_theta x hx := by
    change _ + invShift (δ ∘ F) (shear (δ ∘ F) x) = _
    rw [h.displacement (h.maps hx), h.left hx, Function.comp_apply, add_neg_cancel]

lemma slopes (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    ∃ C : ℕ, ∀ {S d} {u : ℝ → R3 → E} {K : ℝ}, 2 ≤ K →
      (∀ a, |a| ≤ 1 → Small (d a) S) →
      Slopes (k + 2) d S K → Slopes (k + 2) u S K →
      Slopes k (fun a x => u a (shear (invShift (d a)) x)) S (K ^ C) := by
  obtain ⟨D, hD⟩ := Slopes.change R3 E k
  costs C =>
    intro S d u K hK hs hd hu
    have hS := (hs 0 (by simp)).toStrip
    have h := hd.smul (.const ez)
    rw [norm_ez, mul_one] at h
    have hle : K ≤ 1 + 4 * K := by linarith only [hK]
    have hK' := hK.trans hle
    have hi a (ha : |a| ≤ 1) :=
      (hs a ha).jet (by omega) ((h.slice ha).displace hS.maps) hK'
    have hl : 1 + 4 * K ≤ (1 + 4 * K) ^ (6 * (k + 2)) :=
      le_self_pow₀ (one_le_two.trans hK') (by omega)
    exact (hD hS.isOpen hS.convex (hK'.trans hl)
      (h.weaken ((le_add_of_nonneg_left zero_le_one).trans hl))
      (fun _ _ => hS.maps) hi (fun a ha => ⟨(hs a ha).left, (hs a ha).right⟩)
      (hu.weaken (hle.trans hl))).weaken (by cost)

end Vertical

namespace Vertical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {u K : ℝ} {d : ℝ → R3 → ℝ} {n : ℕ}

local notation "P" => ℝ × R3

/-- Shift, with joint jets in variation and space. -/
lemma joint (hn : 1 ≤ n) (hK : 2 ≤ K) (hs : ∀ᶠ a in 𝓝 u, Small (d a) univ)
    (hd : ∀ x, JetBoundAt n 1 1 (Function.uncurry d) (u, x) K)
    {g : ℝ → R3 → E} (hg : ∀ x, JetBoundAt n 1 1 (Function.uncurry g) (u, x) K)
    (y : R3) :
    JetBoundAt n 1 1 (fun z : P => g z.1 (shear (invShift (d z.1)) z.2))
      (u, y) ((1 + 2 * K) ^ (6 * n) * K) := by
  obtain ⟨x, rfl⟩ := hs.self_of_nhds.onto (mem_univ y)
  let p := (u, x)
  -- Work with a shifted map F, to keep the zeroth-order bound down too.
  let F := fun z : P => (-p + z) + d z.1 z.2 • (0, ez)
  have hj : JetBoundAt n 1 1 F p (1 + K) := by
    refine (JetBoundAt.id.shift.add ((hd x).smul (JetBoundAt.const (0, ez)))).weaken ?_
    simp [p, norm_ez]
  have df := ((hd x).smooth.differentiableAt (by simp; omega)).hasFDerivAt
  obtain ⟨hi, hb⟩ : (fderiv ℝ F p).IsInvertible ∧ ‖(fderiv ℝ F p).inverse‖ ≤ 1 + 2 * K := by
    have e := hs.self_of_nhds.small (mem_univ x)
    rw [show fderiv ℝ F p = _ from
      (((hasFDerivAt_id p).const_add (-p)).add (df.smul_const _)).fderiv]
    apply skew (by simp [norm_ez]) _ (by simpa using (hd x).fderiv_le zero_lt_one hn)
    rw [show fderiv ℝ (d u) x = _ from
      (df.comp _ (hasFDerivAt_prodMk_right u x)).fderiv] at e
    exact e
  let G := fun z : P => g z.1 (shear (invShift (d z.1)) z.2)
  have eq (z : P) : p + F z = (z.1, shear (d z.1) z.2) := by
    dsimp only [F]
    rw [← add_assoc, add_neg_cancel_left]
    exact Prod.ext (by simp) rfl
  have hy := JetBoundAt.left_of_comp (g := fun z => G (p + z)) (by omega)
    (hj.weaken (by linarith only [hK])) hi hb (by linarith only [hK]) ((hg x).congr (by
      filter_upwards [continuous_fst.continuousAt (x := p) hs] with z (hz : Small _ _)
      rw [Function.comp_apply, eq]; exact congrArg (g _) (hz.left (mem_univ _))))
  rw [show F p = -p + (u, shear (d u) x) by simpa using congrArg (-p + ·) (eq p)] at hy
  simpa using hy.shift

end Vertical

/-! ## An auxiliary lemma for crude estimates -/

/-- Return from axes jets to ordinary jets. -/
lemma IsChart.from_axis {c : Chart} {I : Set ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : R3 → E} {x : R3}
    {k : ℕ} {t σ r s A : ℝ}
    (hc : IsChart c I) (ht : t ∈ I)
    (h : JetBoundAt k σ r (fun z => f (x + c.ax t z)) 0 A)
    (hs : 0 ≤ s) (hr : c.R t ^ 2 * s ≤ r) :
    JetBoundAt k σ s f x A := by
  rw [← neg_add_cancel ((c.ax t).inverse x)] at h
  simpa only [map_add, map_neg, (hc.inv_ax ht).self_apply_inverse, add_neg_cancel_left] using
    h.pull (c.ax t).inverse ((mul_le_mul_of_nonneg_right (hc.norm_inverse_ax ht) hs).trans hr)

end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
