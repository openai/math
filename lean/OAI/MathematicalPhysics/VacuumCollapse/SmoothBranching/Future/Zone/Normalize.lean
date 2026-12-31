module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.Panels
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorEinstein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone.TubePlus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize

/-!
# Normalization about a null panel

Passage between the near-Minkowski experiment and manifold patches;
see SB "Local controls and common crossings" and An2 "The experiment".

* Straighten panel as `depth = 0` (`depth` is t+x¹) in a chart initially
  normalized to Minkowski at the center. Straighten twice: first with the
  defining function supplied (level zero null), then with an eikonal
  supplied by `TubePlusAPI` in these coordinates (all levels null).
* Zoom these coordinates with a homothety. Rescale the metric correspondingly
  to keep its components unchanged at corresponding points.
* Then we approach Minkowski on any required fixed box. Extend to
  all space by a smooth periodic wrapping of **components**, required
  to preserve vacuum only on a smaller box where wrapping is trivial.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

sb_fix_matrix

open Cone.Extensions SmoothBranching.Extensions

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {N : Mfd 4} {U M H : Set N} {g : Lor N} {x : N} {τ r Λ : ℝ}

/-! ## Straightening -/

section
variable {n m : ℕ} {L : Mfd n} {s : Set L} {y : L} {k : ℕ∞ω}

lemma as_chart {F : L → V n} (hk : 1 ≤ k)
    (hs : IsOpen s) (hy : y ∈ s) (hF : CdOn L (flat n) k F s)
    (hd : (jac L (flat n) F y).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph L (V n),
      F = e ∧ y ∈ e.source ∧ e.source ⊆ s ∧ IsChart L k e := by
  have : Nonempty L := ⟨y⟩
  have hc := hF.cdAt (hs.mem_nhds hy)
  obtain ⟨a, ha, rfl, _⟩ := hc.local_inverse' hk hd
  obtain ⟨t, ht, ho, hyt⟩ := mem_nhds_iff.mp (inter_mem
    (inter_mem (hs.mem_nhds hy) (a.open_source.mem_nhds ha)) (hc.eventually_det_ne hk hd))
  have sub : t ⊆ s := fun _ hz => (ht hz).1.1
  obtain ⟨e, he, rfl, he'⟩ := (hF.mono sub).inverse hk ho
    (fun _ hz => (ht hz).2) (a.injOn.mono fun _ hz => (ht hz).1.2)
  exact ⟨e, he, hyt, sub, he ▸ hF.mono sub, he'⟩

lemma mv_cd (A : Mat m n) : Cd (flat n) (flat m) k (A *ᵥ ·) :=
  cd_flat_iff.mpr (matCL m n A).contDiff

lemma mv_jac (A : Mat m n) {p} : HasJacAt (flat n) (flat m) (A *ᵥ ·) A p :=
  hasJacAt_flat_iff.mpr (matCL m n A).hasFDerivAt

/-- Extend f to chart e with P ∘ e = f and prescribed derivative. -/
lemma extend_chart {f : L → V m} {P : Mat m n} {B : Mat n m} {J : Mat n n}
    (hk : 1 ≤ k) (hs : IsOpen s) (hy : y ∈ s) (hr : CdOn L L k id s)
    (hf : CdOn L (flat m) k f s) (h0 : f y = 0)
    (hd : J.det ≠ 0) (hB : P * B = 1) (hJ : jac L (flat m) f y = P * J) :
    ∃ e : OpenPartialHomeomorph L (V n),
      y ∈ e.source ∧ e.source ⊆ s ∧ IsChart L k e ∧
      e y = 0 ∧ jac L (flat n) e y = J ∧ ∀ z, P *ᵥ e z = f z := by
  let t := s ∩ (L.chart y).source
  let R z := J *ᵥ (L.chart y z - L.chart y y)
  let F z := R z + B *ᵥ (f z - P *ᵥ R z)
  have hc : CdOn L (flat n) k (L.chart y) t := fun _ hz =>
    (cdAt_chart (hr.cdAt (hs.mem_nhds hz.1)) hz.2).cdWithinAt
  have cr : CdOn L (flat n) k R t := (mv_cd J).comp_cdOn (hc.sub cdOn_const)
  have cf : CdOn L (flat n) k F t :=
    cr.add ((mv_cd B).comp_cdOn ((hf.mono inter_subset_left).sub ((mv_cd P).comp_cdOn cr)))
  have dj : HasJacAt L (flat n) (fun z => L.chart y z - L.chart y y) 1 y := by
    simpa only [sub_zero] using hasJacAt_chart.sub (hasJacAt_const (y := L.chart y y) (x := y))
  have dr : HasJacAt L (flat n) R J y := by
    simpa only [mul_one] using! (mv_jac J).comp y dj
  have df := (hf.cdAt (hs.mem_nhds hy)).hasJacAt hk
  have fj : jac L (flat n) F y = J := by
    simpa only [hJ, sub_self, Matrix.mul_zero, add_zero] using!
      (dr.add ((mv_jac B).comp y (df.sub ((mv_jac P).comp y dr)))).jac
  obtain ⟨e, he, hye, sub, ce⟩ := as_chart hk (hs.inter (L.chart y).open_source)
    ⟨hy, L.mem y⟩ cf (fj.symm ▸ hd)
  refine ⟨e, hye, sub.trans inter_subset_left, ce, ?_, he ▸ fj, ?_⟩
  · rw [← he]
    simp [F, R, h0]
  · intro z
    rw [← he]
    unfold F
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec _ P B, hB, Matrix.one_mulVec, add_sub_cancel]

end

lemma one_inf : (1 : ℕ∞ω) ≤ ∞ := by simp

def P : Mat 1 4 := Matrix.replicateRow _ ν

lemma exists_B : ∃ B : Mat 4 1, P * B = 1 := by
  refine ⟨Matrix.replicateCol _ (Pi.single 0 1), ?_⟩
  ext i j
  rw [Subsingleton.elim i j, Matrix.one_apply_eq]
  change ν ⬝ᵥ Pi.single 0 1 = 1
  rw [ν_dotProduct]
  simp [depth]

lemma P_iff {D : Mat 1 4} {A : Mat 4 4} :
    D * A = P ↔ Aᵀ *ᵥ D 0 = ν := by
  rw [Matrix.mulVec_transpose]
  constructor
  · intro h
    exact congrArg (· 0) h
  · intro h
    ext i j
    rw [Subsingleton.elim i 0]
    exact congrFun h j

def vec (f : N → ℝ) (y : N) : V 1 := fun _ => f y

lemma vec_cd {f : N → ℝ} (hf : CdOn N line ∞ f U) :
    CdOn N (flat 1) ∞ (vec f) U :=
  (reg_line.isChart 0).cdOn.comp hf (fun _ _ => trivial)

lemma vec_jac {f : N → ℝ} :
    jac N (flat 1) (vec f) x = jac N line f x := rfl

variable {e : OpenPartialHomeomorph N (V 4)}

lemma row_mul (D : Mat 1 4) (A : Mat 4 4) :
    (D * A) 0 = Aᵀ *ᵥ D 0 := by rw [Matrix.mulVec_transpose]; rfl

def normCov (g : Lor N) (x : N) (D : Mat 1 4) := bil (g.mat x)⁻¹ (D 0) (D 0)

lemma normCov_mul (he : IsChart N 1 e) (hx : x ∈ e.source) (D : Mat 1 4) :
    normCov g x (D * jac N (flat 4) e x) = normCov (g.inChart e) (e x) D := by
  unfold normCov
  let A := jac (flat 4) N e.symm (e x)
  have hd : A.det ≠ 0 := he.det_jac_symm_ne (e.map_source hx)
  rw [← bil_inv_pull _ hd, ← row_mul, Matrix.mul_assoc, he.jac_right_inv hx, Matrix.mul_one]
  change _ = bil (pull (g.mat (e.symm (e x))) A)⁻¹ _ _
  rw [e.left_inv hx]

structure Straight (g : Lor N) (U M H : Set N) (x : N)
    (R : ℝ → Prop) (e : OpenPartialHomeomorph N (V 4)) : Prop where
  mem : x ∈ e.source
  sub : e.source ⊆ U
  chart : IsChart N ∞ e
  center : e x = 0
  side : ∀ y ∈ e.source, (y ∈ M ↔ depth (e y) < 0) ∧ (y ∈ H ↔ depth (e y) = 0)
  mink : (g.inChart e).cone 0 = Cone.minkowski 4
  null : ∀ p ∈ e.target, R (depth p) → bil ((g.inChart e).mat p)⁻¹ ν ν = 0

lemma straighten {f : N → ℝ} {S : Set N} {A : Mat 4 4} {R : ℝ → Prop}
    (hg : g.Regular ∞ U) (hx : x ∈ U)
    (ho : IsOpen S) (hs : x ∈ S) (hf : CdOn N line ∞ f S)
    (h0 : f x = 0) (side : ∀ y ∈ S, (y ∈ M ↔ f y < 0) ∧ (y ∈ H ↔ f y = 0))
    (null : ∀ y ∈ S, y ∈ U → R (f y) → normCov g y (jac N line f y) = 0)
    (hd : A.det ≠ 0) (hm : (g.cone x).pull A = Cone.minkowski 4)
    (hD : jac N line f x * A = P) :
    ∃ e, Straight g U M H x R e := by
  have hJ : jac N (flat 1) (vec f) x = P * A⁻¹ := by
    rw [vec_jac, ← hD, Matrix.mul_assoc, mat_mul_inv hd, Matrix.mul_one]
  obtain ⟨B, hB⟩ := exists_B
  obtain ⟨e, hmem, hsub, he, hex, heJ, heP⟩ := extend_chart one_inf (hg.isOpen.inter ho)
    (show x ∈ U ∩ S from ⟨hx, hs⟩) (hg.reg.mono inter_subset_left)
    (vec_cd (hf.mono inter_subset_right)) (funext fun _ => h0) (mat_inv_det_ne hd) hB hJ
  have he₁ := he.of_le one_inf
  have dep (y) : depth (e y) = f y := (ν_dotProduct _).symm.trans (congrFun (heP y) 0)
  refine ⟨e, hmem, hsub.trans inter_subset_left, he, hex, ?_, ?_, ?_⟩
  · intro y hy
    rw [dep]
    exact side _ (hsub hy).2
  · rw [← hex]
    change (g.cone (e.symm (e x))).pull (jac (flat 4) N e.symm (e x)) = _
    rw [e.left_inv hmem, he₁.jac_symm hmem, heJ, mat_inv_inv hd]
    exact hm
  · intro p hpt hp0
    have hy := e.map_target hpt
    obtain ⟨hu, hs⟩ := hsub hy
    rw [← e.right_inv hpt]
    change normCov (g.inChart e) _ P = 0
    have eq := ((mv_jac P).comp _ ((he₁.cdAt hy).hasJacAt le_rfl)).jac
    rw [show (P *ᵥ ·) ∘ e = vec f from funext heP, vec_jac] at eq
    rw [← normCov_mul he₁ hy, ← eq]
    exact null _ hs hu (by rw [← dep, e.right_inv hpt]; exact hp0)

lemma straighten_sheet (hg : g.Regular ∞ U) (hp : g.Panels M H) (hx : x ∈ U) (hxH : x ∈ H) :
    ∃ e, Straight g U M H x (· = 0) e := by
  obtain ⟨f, S, ho, hs, hf, side⟩ := hp x hxH
  have h0 := (side x hs).2.1.mp hxH
  obtain ⟨k, hne, hk, hn, hj⟩ := (side x hs).2.2 h0
  obtain ⟨A, hd, hm, hP⟩ :=
    (hg.good _ hx).exists_minkowski_null (m := 2) hk hne hn
  refine straighten hg hx ho hs hf h0 (fun y hy => ⟨(side y hy).1, (side y hy).2.1⟩)
    ?_ hd hm (P_iff.mpr (by rw [hj]; exact hP))
  intro y hy hyU h
  obtain ⟨_, _, _, hn, hj⟩ := (side y hy).2.2 h
  rw [normCov, hj, bil_neg_neg, (hg.good _ hyU).bil_lower]
  exact hn

variable {l : Lor (flat 4)} {S : Set (V 4)}

lemma coord_cd (h : l.Regular ∞ S) {p : V 4} (hp : p ∈ S) :
    ContDiffAt ℝ ∞ l.mat p := by
  have hc := h.smooth _ hp p trivial
  change ContDiffAt ℝ ∞ ((flat 4).inChart l.mat ((flat 4).chart p)) p at hc
  rwa [Mfd.inChart_flat] at hc

lemma sliced_near (h : l.Regular ∞ S) (h0 : (0 : V 4) ∈ S) (hm : l.cone 0 = Cone.minkowski 4) :
    ∀ᶠ p in 𝓝 (0 : V 4), Sliced (l.mat p) ∧ Cone.ofSlice (l.mat p) = l.cone p := by
  have ht : Tendsto l.cone (𝓝 0) (𝓝 (Cone.minkowski 4)) :=
    hm ▸ (Lor.coneLimit_flat.mp (h.coneLimit h0 tendsto_id)).2.2
  filter_upwards [h.isOpen.mem_nhds h0, ht.eventually_temporal tendsto_const_nhds
    (sliced_eta 4).temporal] with p hp ht
  exact ⟨(h.good _ hp).sliced ht, (h.good _ hp).slice_eq ht⟩

lemma jac_grad (φ : V 4 → ℝ) (p : V 4) (j) :
    jac (flat 4) line φ p j = grad φ p := by
  funext i
  have h := jac_mulVec (flat 4) line (f := φ) (x := p) (Pi.single i 1)
  rw [Matrix.mulVec_single_one] at h
  exact congrFun h j

lemma sign_neg {a : ℝ} : a < 0 ↔ Real.sign a = -1 := by
  unfold Real.sign
  split_ifs with h <;> simp only [h] <;> norm_num

variable {R : ℝ → Prop}

lemma Straight.zero (he : Straight g U M H x R e) : (0 : V 4) ∈ e.target :=
  he.center ▸ e.map_source he.mem

lemma straighten_optical [TubePlusAPI] (hg : g.Regular ∞ U) (hp : g.Panels M H)
    (hx : x ∈ U) (hxH : x ∈ H) :
    ∃ e, Straight g U M H x (fun _ => True) e := by
  obtain ⟨e, he⟩ := straighten_sheet hg hp hx hxH
  have he' := he.chart.of_le one_inf
  have hl := hg.inChart (e := e) (by simpa using he.chart) he.sub
  obtain ⟨φ, hgrad, hφ⟩ := TubePlusAPI.eikonal (g := (g.inChart e).mat)
    (congrArg Cone.g he.mink) (by
      filter_upwards [sliced_near hl he.zero he.mink, e.open_target.mem_nhds he.zero]
        with p hs hp
      exact ⟨hs.1, coord_cd hl hp, he.null p hp⟩)
  have ht : Tendsto e (𝓝 x) (𝓝 0) := he.center ▸ (he.chart.cdAt he.mem).continuousAt
  obtain ⟨S, sub, ho, hs⟩ := mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds he.mem) (ht.eventually hφ))
  have hc {y} (hy : y ∈ S) : CdAt (flat 4) line ∞ φ (e y) :=
    (cdAt_iff_contDiffAt (flat 4) line).mpr (sub hy).2.1
  have jac_eq {y} (hy : y ∈ S) :=
    (((hc hy).hasJacAt one_inf).comp y ((he.chart.cdAt (sub hy).1).hasJacAt one_inf)).jac
  have side (y) (hy : y ∈ S) : (y ∈ M ↔ φ (e y) < 0) ∧ (y ∈ H ↔ φ (e y) = 0) :=
    ⟨by rw [sign_neg, (sub hy).2.2.2, ← sign_neg]; exact (he.side _ (sub hy).1).1,
     by rw [← Real.sign_eq_zero_iff, (sub hy).2.2.2, Real.sign_eq_zero_iff]
        exact (he.side _ (sub hy).1).2⟩
  refine straighten (f := φ ∘ e) hg hx ho hs
    (fun _ hy => ((hc hy).comp _ (he.chart.cdAt (sub hy).1)).cdWithinAt)
    ((side x hs).2.mp hxH) side ?_ (he'.det_jac_symm_ne (e.map_source he.mem)) ?_ ?_
  · intro y hy _ _
    rw [jac_eq hy, normCov_mul he' (sub hy).1, normCov, jac_grad]
    exact (sub hy).2.2.1
  · have h := he.mink
    rw [← he.center] at h
    simpa only [Lor.inChart, Lor.pullback, e.left_inv he.mem] using h
  · rw [jac_eq hs, Matrix.mul_assoc, he'.jac_right_inv he.mem, Matrix.mul_one, he.center]
    exact Matrix.ext fun i _ => congrFun ((jac_grad φ 0 i).trans hgrad) _

/-! ## Zoom -/

/-- Transport a box metric to the manifold by homothety. -/
@[expose] public def back (f : N → V 4) (r : ℝ) (b : V 4 → Mat 4 4) : Lor N :=
  ((Lor.ofSlice b).scale (r^2)).pullback N f

/-- Relation of a box to the original geometry (x on H). -/
public structure Zoom (g : Lor N) (U M H : Set N) (x : N)
    (τ : ℝ) (m : V 4 → Mat 4 4) (e : OpenPartialHomeomorph N (V 4)) (r : ℝ) : Prop where
  mem : x ∈ e.source
  center : e x = center τ
  sub : e.source ⊆ U
  pos : 0 < r
  target : e.target = box 100 τ
  chart : IsChart N ∞ e
  side : ∀ y ∈ e.source, y ∈ M ↔ depth (e y) < 0
  panel : ∀ y ∈ e.source, y ∈ H ↔ depth (e y) = 0
  cone : EqOn (back e r m).cone g.cone e.source

def dil (τ r : ℝ) (p : V 4) := r • (p - center τ)

lemma depth_dil (p : V 4) : depth (dil τ r p) = r * depth p := by
  rw [← ν_dotProduct, dil, dotProduct_smul, dotProduct_sub, ν_dotProduct, ν_dotProduct,
    depth_center, sub_zero, smul_eq_mul]

lemma dil_cd : Cd (flat 4) (flat 4) ∞ (dil τ r) :=
  cd_const.smul (reg_flat.id.sub cd_const)

lemma dil_jac (p : V 4) : jac (flat 4) (flat 4) (dil τ r) p = r • 1 := by
  have hj := (hasJacAt_id.sub (hasJacAt_const (M := flat 4) (N := flat 4) (x := p)
    (y := center τ))).const_smul r
  rw [sub_zero] at hj
  exact hj.jac

lemma cone_cancel {c : Cone 4} (hc : c.Good) (hr : 0 < r) (J : Mat 4 4) :
    (c.pull (r⁻¹ • J)).scale (r^2) = c.pull J := by
  apply Cone.eq
  · rw [Cone.scale_g, Cone.pull_g, pull_smul, inv_pow, smul_inv_smul₀ (pow_ne_zero _ hr.ne'),
      Cone.pull_g]
  · intro v
    rw [Cone.scale_time, Cone.pull_time, Matrix.smul_mulVec, hc.time_smul_iff (inv_pos.mpr hr),
      Cone.pull_time]

lemma chart_cone (he : IsChart N 1 e) (hx : x ∈ e.source) :
    ((g.inChart e).cone (e x)).pull (jac N (flat 4) e x) = g.cone x := by
  simp only [Lor.inChart, Lor.pullback, e.left_inv hx, ← Cone.pull_mul, he.jac_left_inv hx,
    Cone.pull_one]

lemma make_zoom {m : V 4 → Mat 4 4} (he : Straight g U M H x R e) (hτ : 0 < τ) (hr : 0 < r)
    (maps : MapsTo (dil τ r) (box 100 τ) e.target)
    (boxCone : ∀ p ∈ box 100 τ, Cone.ofSlice (m p) = (g.inChart e).cone (dil τ r p))
    (good : (g.inChart e).GoodOn e.target) :
    ∃ f, Zoom g U M H x τ m f r := by
  let f y := r⁻¹ • e y + center τ
  let A := e.source ∩ f ⁻¹' box 100 τ
  have df : CdOn N (flat 4) ∞ f e.source :=
    (cdOn_const.smul he.chart.cdOn).add cdOn_const
  have jf {y} (hy : y ∈ e.source) :
      jac N (flat 4) f y = r⁻¹ • jac N (flat 4) e y := by
    have hj := (((he.chart.cdAt hy).hasJacAt one_inf).const_smul r⁻¹).add
      (hasJacAt_const (y := center τ))
    rw [add_zero] at hj
    exact hj.jac
  have di (y) : dil τ r (f y) = e y := by
    unfold f dil
    rw [add_sub_cancel_right, smul_inv_smul₀ hr.ne']
  have : Nonempty N := ⟨x⟩
  have hd : ∀ y ∈ A, (jac N (flat 4) f y).det ≠ 0 := by
    intro y hy
    rw [jf hy.1, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hr.ne'))
      ((he.chart.of_le one_inf).det_jac_ne hy.1)
  have df' : CdOn N (flat 4) ∞ f A := df.mono inter_subset_left
  obtain ⟨c, fc, ac, hc⟩ := df'.inverse one_inf
    (df.continuousOn.isOpen_inter_preimage e.open_source isOpen_box) hd
    (fun _ hy _ hz eq => e.injOn hy.1 hz.1 (by rw [← di, ← di, eq]))
  have img : f '' A = box 100 τ := by
    refine Set.Subset.antisymm (image_subset_iff.mpr inter_subset_right) ?_
    intro p hp
    have eq : f (e.symm (dil τ r p)) = p := by
      unfold f
      rw [e.right_inv (maps hp), dil, inv_smul_smul₀ hr.ne', sub_add_cancel]
    exact ⟨_, ⟨e.map_target (maps hp), show f _ ∈ _ from eq.symm ▸ hp⟩, eq⟩
  rw [ac, fc] at img df'
  rw [c.image_source_eq_target] at img
  have fx : f x = center τ := by simp only [f, he.center, smul_zero, zero_add]
  refine ⟨c, ?_, fc ▸ fx, ac ▸ inter_subset_left.trans he.sub, hr, img, ⟨df', hc⟩, ?_, ?_, ?_⟩
  · rw [← ac]
    have h : center τ ∈ box 100 τ := patch_subset_box (by norm_num) (center_mem_patch hτ)
    exact ⟨he.mem, show f _ ∈ _ from fx.symm ▸ h⟩
  · rw [← ac, ← fc]
    intro y hy
    rw [(he.side _ hy.1).1, ← di, depth_dil, ← not_le, mul_nonneg_iff_of_pos_left hr, not_le]
  · rw [← ac, ← fc]
    intro y hy
    rw [(he.side _ hy.1).2, ← di, depth_dil, mul_eq_zero, or_iff_right hr.ne']
  · rw [← ac, ← fc]
    intro y hy
    change ((Cone.ofSlice (m (f y))).scale _).pull _ = _
    rw [Cone.pull_scale]
    rw [boxCone _ hy.2, di, jf hy.1, cone_cancel (good.good _ (e.map_source hy.1)) hr,
      chart_cone (he.chart.of_le one_inf) hy.1]

lemma two_inf : (2 : ℕ∞ω) ≤ ∞ := by decide

lemma coord_ric {a : V 4 → Mat 4 4} {p : V 4} :
    (flat 4).ricci a p = Coord.ricci a p := by
  unfold Mfd.ricci
  rw [Mfd.inChart_flat]
  rfl

lemma ric_dil [CurvatureAPI] (hl : l.Einstein Λ ∞ S) (hr : 0 < r)
    (hm : MapsTo (dil τ r) (box 300 τ) S) {p} (hp : p ∈ box 300 τ) :
    Coord.ricci (l.mat ∘ dil τ r) p = (Λ * r^2) • (l.mat ∘ dil τ r) p := by
  have hf : ∀ y ∈ box 300 τ, (jac (flat 4) (flat 4) (dil τ r) y).det ≠ 0 := by
    intro y _
    rw [dil_jac, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hr.ne'
  have hv := (hl.pullback two_inf reg_flat isOpen_box hm
    (by simp; exact dil_cd.cdOn) hf).scale
    (inv_pos.mpr (sq_pos_of_pos hr))
  have he : l.mat ∘ dil τ r =
      ((l.pullback (flat 4) (dil τ r)).scale (r^2)⁻¹).mat := by
    funext y
    change l.mat (dil τ r y) = (r^2)⁻¹ • pull (l.mat (dil τ r y)) _
    rw [dil_jac, pull_smul, pull_one, inv_smul_smul₀ (pow_ne_zero _ hr.ne')]
  rw [he, ← coord_ric]
  rw [div_inv_eq_mul] at hv
  exact hv.ricci _ hp

/-- Wrap components periodically. -/
def wrap (l : Lor (flat 4)) (u : V 4 → V 4) (τ r : ℝ) (p : V 4) :=
  l.mat (dil τ r (u p))

variable {u : V 4 → V 4}

lemma tends_wrap (hl : ContDiffAt ℝ ∞ l.mat 0) (hm : l.mat 0 = eta 4)
    (hu : ContDiff ℝ ∞ u) {R : ℕ → ℝ} (hR : Tendsto R atTop (𝓝 0)) :
    TendsCOn ∞ atTop (fun n => wrap l u τ (R n)) mink univ := by
  intro p _
  have hd : TendsCAt ∞ atTop (fun n y => dil τ (R n) (u y)) (fun _ => 0) p := by
    simpa only [zero_smul] using! (tendsCAt_const hR).smul
      (((hu.contDiffAt (x := p)).sub (contDiffAt_const (c := center τ))).tendsCAt)
  simpa only [hm] using! hd.andThen hl.tendsCAt

lemma single_zoom [CurvatureAPI] (he : Straight g U M H x (fun _ => True) e)
    (hl : (g.inChart e).Einstein Λ ∞ e.target)
    (hτ : 0 < τ) (hr : 0 < r) (hu : ContDiff ℝ ∞ u) (hp : PDE.PerOn univ u)
    (hi : ∀ p ∈ box 300 τ, u p = p) (hd : ∀ p, dil τ r (u p) ∈ e.target)
    (hc : ∀ p, Cone.ofSlice ((g.inChart e).mat (dil τ r (u p))) =
      (g.inChart e).cone (dil τ r (u p))) :
    let m := wrap (g.inChart e) u τ r
    Mother τ (Λ * r^2) m ∧ Optical 300 τ m ∧ ∃ f, Zoom g U M H x τ m f r := by
  intro m
  have eqn : EqOn m ((g.inChart e).mat ∘ dil τ r) (box 300 τ) := fun p hp => by
    simp only [m, wrap, Function.comp_apply, hi p hp]
  have hm : MapsTo (dil τ r) (box 300 τ) e.target := fun p hp => hi p hp ▸ hd p
  have sub : box 100 τ ⊆ box 300 τ := box_mono (by norm_num)
  refine ⟨⟨?_, hp.comp ((g.inChart e).mat ∘ dil τ r),
    fun p => (hl.good _ (hd p)).isSymm, ?_⟩, ?_, make_zoom he hτ hr
      (fun _ h => hm (sub h)) ?_ hl.toGoodOn⟩
  · exact contDiff_iff_contDiffAt.mpr fun p =>
      (coord_cd hl.toRegular (hd p)).comp p ((cd_flat_iff.mp dil_cd).comp hu).contDiffAt
  · intro p hp
    rw [Coord.ricci_congr (eqn.eventuallyEq_of_mem (isOpen_box.mem_nhds hp)), eqn hp]
    exact ric_dil hl hr hm hp
  · intro p hp
    rw [eqn hp]
    exact he.null _ (hm hp) trivial
  · intro p hp
    simp only [m, wrap]
    rw [hc, hi p (sub hp)]

lemma box_dist (hτ : 0 < τ) (h : τ < 1 / 2000) :
    box 300 τ ⊆ Metric.closedBall (center τ) (1/4) := by
  intro p hp
  have ht : -τ < p 0 ∧ p 0 < 2 * τ := hp.1
  have hn : ‖p‖ ≤ 300 * τ := norm_le_of_coord
    (by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith only [ht, hτ]) hp.2.le
  rw [Metric.mem_closedBall, dist_eq_norm]
  linarith only [norm_sub_le p (center τ), hn, center_norm_le hτ.le, h]

/-- Normalization: a sequence of mother metrics approaching Minkowski
smoothly, with charts transferring their boxes to the manifold. -/
public theorem normalize [CurvatureAPI] [TubePlusAPI]
    (hg : g.Einstein Λ ∞ U) (hp : g.Panels M H) (hxU : x ∈ U) (hxH : x ∈ H)
    (hτ : 0 < τ) (hs : τ < 1 / 2000) :
    ∃ (m : ℕ → V 4 → Mat 4 4) (r : ℕ → ℝ), TendsCOn ∞ atTop m mink univ ∧
      Tendsto (fun n => Λ * r n ^ 2) atTop (𝓝 0) ∧
      ∀ n, Mother τ (Λ * r n ^ 2) (m n) ∧ Optical 300 τ (m n) ∧
        ∃ e, Zoom g U M H x τ (m n) e (r n) := by
  obtain ⟨e, he⟩ := straighten_optical hg.toRegular hp hxU hxH
  have hl := hg.inChart two_inf (e := e) (by simpa using he.chart) he.sub
  obtain ⟨ε, hε, sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds he.zero)
    (sliced_near hl.toRegular he.zero he.mink))
  obtain ⟨R, _, hR, ht⟩ := exists_seq_strictAnti_tendsto' hε
  obtain ⟨u, hp, hu, hr, hi⟩ := PDE.exists_contDiff_periodic_local_id_ball4 (center τ)
    (show 1 / 4 < _ by norm_num) zero_lt_one (by norm_num)
  have hd (n p) : dil τ (R n) (u p) ∈ Metric.ball (0 : V 4) ε := by
    rw [Metric.mem_ball, dist_zero_right, dil, norm_smul, Real.norm_of_nonneg (hR n).1.le,
      ← dist_eq_norm]
    exact (mul_lt_of_lt_one_right (hR n).1 (hr p)).trans (hR n).2
  let m n := wrap (g.inChart e) u τ (R n)
  refine ⟨m, R, tends_wrap (coord_cd hl.toRegular he.zero) (congrArg Cone.g he.mink) hu ht,
    ?_, fun n => single_zoom he hl hτ (hR n).1 hu hp (fun _ hq => hi (box_dist hτ hs hq))
      (fun p => (sub (hd n p)).1) (fun p => (sub (hd n p)).2.2)⟩
  simpa using (ht.pow 2).const_mul Λ

/-! ## Transport -/

variable {m b : V 4 → Mat 4 4}

public lemma Zoom.maps (hz : Zoom g U M H x τ m e r) : MapsTo e e.source (box 100 τ) := by
  rw [← hz.target]
  exact fun _ => e.map_source

public lemma Zoom.agree (hz : Zoom g U M H x τ m e r)
    {y} (hy : y ∈ e.source) (h : b (e y) = m (e y)) :
    (back e r b).cone y = g.cone y := by
  rw [← hz.cone hy]
  simp only [back, Lor.scale, Lor.pullback, Lor.ofSlice, h]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone
