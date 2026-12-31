module

public import OAI.Analysis.AsymptoticField.ConormalBounds.Extras
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.LabelVorticityAndFrameBounds
public import OAI.Analysis.AsymptoticField.ConormalBounds.Flow
public import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Pull
import OAI.Analysis.AsymptoticField.Hyperfinite.SumAnalysis
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscBasic
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Tip conormal calculus

Over marked cells in the sharp formulation of Paper II A5.

We mainly work in label coordinates rather than cell coordinates:
`Shape.Co` automatically passes to box coordinates (`pos`) to measure
bounds.

* Algebra operations
* Geometry of the scaled tangential directions
* Flow criterion and interpolation for cell-wise conormal bounds
* Comparison with ordinary derivatives
* Estimates for directional differentiation
* Passage through integrals, sums and limits

Significant for preserving analytic discs despite the near-loss of
derivatives for advection, and for analytic families of singular kernel
estimates.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField Set Filter
open scoped Topology

variable [Scale]

theorem small_nhds {v : AsymptoticVector3} (hv : ‖v‖ < 1) : small ∈ 𝓝 v :=
  Metric.isOpen_ball.mem_nhds (mem_small.mpr hv)

/-! ## Algebra -/

namespace Shape.Co

variable [Params]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {s : Shape} {x : AsymptoticVector3} {A B : ℝ} {f g : AsymptoticVector3 → Y}

theorem congr (hf : s.Co x f A)
    (h : ∀ v, ‖v‖ < 1 → g (pos x v) = f (pos x v)) :
    s.Co x g A where
  reg := hf.reg.congr fun v hv => h v (mem_small.mp hv)
  jets _ hv := (hf.jets hv).congr (by
    filter_upwards [small_nhds hv] with w hw
    exact h w (mem_small.mp hw))

theorem const {z : Y} (hz : ‖z‖ ≤ A) : s.Co x (fun _ => z) A :=
  ⟨.const _, fun _ _ => coAt_const hz⟩

theorem zero (h : 0 ≤ A) : s.Co x (fun _ => (0 : Y)) A :=
  .const (by simpa using h)

section Add
variable [ModelVectorSpace Y Y₀]

theorem neg (hf : s.Co x f A) : s.Co x (fun y => -f y) A :=
  ⟨hf.reg.neg, fun _ hv => (hf.jets hv).neg⟩

theorem add (hf : s.Co x f A) (hg : s.Co x g B) :
    s.Co x (fun y => f y + g y) (max A B) :=
  ⟨hf.reg.add hg.reg, fun _ hv => (hf.jets hv).add (hg.jets hv)⟩

theorem add_same (hf : s.Co x f A) (hg : s.Co x g A) :
    s.Co x (fun y => f y + g y) A :=
  (hf.add hg).mono (max_le le_rfl le_rfl)

theorem sub (hf : s.Co x f A) (hg : s.Co x g B) :
    s.Co x (fun y => f y - g y) (max A B) :=
  ⟨hf.reg.sub hg.reg, fun _ hv => (hf.jets hv).sub (hg.jets hv)⟩

theorem sub_same (hf : s.Co x f A) (hg : s.Co x g A) :
    s.Co x (fun y => f y - g y) A :=
  (hf.sub hg).mono (max_le le_rfl le_rfl)

theorem sum {ι : Type} {t : Finset ι} {p : ι → AsymptoticVector3 → Y}
    (hA : 0 ≤ A) (hp : ∀ i ∈ t, s.Co x (p i) A) :
    s.Co x (fun y => ∑ i ∈ t, p i y) A :=
  ⟨.sum (fun _ hi => (hp _ hi).reg), fun _ hv => .sum hA fun _ hi => (hp _ hi).jets hv⟩

theorem smul {a : AsymptoticVector3 → 𝓡} (ha : s.Co x a A) (hf : s.Co x f B) :
    s.Co x (fun y => a y • f y) (A * B) :=
  ⟨ha.reg.smul hf.reg, fun _ hv => (ha.jets hv).smul (hf.jets hv)⟩

theorem const_smul (hf : s.Co x f B) (c : 𝓡) :
    s.Co x (fun y => c • f y) (‖c‖ * B) :=
  smul (const le_rfl) hf

end Add

section Scalar
variable {u v : AsymptoticVector3 → 𝓡}

theorem mul (hu : s.Co x u A) (hv : s.Co x v B) :
    s.Co x (fun y => u y * v y) (A * B) :=
  hu.smul hv

theorem inv (hu : s.Co x u A) (hA : 0 < A)
    (hl : ∀ w, ‖w‖ < 1 → A ≤ ‖u (pos x w)‖) :
    s.Co x (fun y => (u y)⁻¹) (A⁻¹) :=
  have hn w hw := norm_pos_iff.mp (hA.trans_le (hl w hw))
  ⟨hu.reg.inv (fun w hw => hn w (mem_small.mp hw)), fun _ hw =>
    (hu.jets hw).inv (hn _ hw) (hl _ hw)⟩

end Scalar

section Pi
variable {ι : Type} [Fintype ι] {Z : ι → Type} {Z₀ : ι → ℕ → Type}
  [∀ i, Model (Z i) (Z₀ i)] [∀ i, NormedAddCommGroup (Z i)]
  [∀ i, NormedSpace 𝓡 (Z i)] {p : AsymptoticVector3 → ∀ i, Z i}

theorem apply (hp : s.Co x p A) (i : ι) :
    s.Co x (fun y => p y i) A :=
  ⟨hp.reg.apply i, fun _ hv => (hp.jets hv).apply i⟩

theorem pi (hA : 0 ≤ A) (hp : ∀ i, s.Co x (fun y => p y i) A) :
    s.Co x p A :=
  ⟨.pi (fun i => (hp i).reg), fun _ hv => .pi hA (fun i => (hp i).jets hv)⟩

end Pi

section Linear
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
variable [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y] [ModelVectorSpace Z Z₀]

theorem clm (hf : s.Co x f A) (L : Y →L[𝓡] Z) :
    s.Co x (fun y => L (f y)) (‖L‖ * A) :=
  ⟨hf.reg.clm L, fun _ hv => (hf.jets hv).clm L⟩

theorem clm_unit (hf : s.Co x f A) (L : Y →L[𝓡] Z) (hL : ‖L‖ ≤ 1) :
    s.Co x (fun y => L (f y)) A :=
  (hf.clm L).mono (mul_le_of_le_one_left hf.nonneg hL)

variable [FiniteDimensional 𝓡 Z] {p : AsymptoticVector3 → Y × Z}

theorem fst (hp : s.Co x p A) :
    s.Co x (fun y => (p y).1) A :=
  hp.clm_unit _ (ContinuousLinearMap.norm_fst_le ..)

theorem snd (hp : s.Co x p A) :
    s.Co x (fun y => (p y).2) A :=
  hp.clm_unit _ (ContinuousLinearMap.norm_snd_le ..)

theorem prodMk {g : AsymptoticVector3 → Z} (hf : s.Co x f A) (hg : s.Co x g B) :
    s.Co x (fun y => (f y, g y)) (max A B) := by
  have h₁ := hf.clm_unit (.inl 𝓡 Y Z) (ContinuousLinearMap.norm_inl_le_one ..)
  have h₂ := hg.clm_unit (.inr 𝓡 Y Z) (ContinuousLinearMap.norm_inr_le_one ..)
  exact (h₁.add h₂).congr (fun _ _ => Prod.ext (add_zero _).symm (zero_add _).symm)

theorem prodMk_same {g : AsymptoticVector3 → Z} (hf : s.Co x f A) (hg : s.Co x g A) :
    s.Co x (fun y => (f y, g y)) A :=
  (hf.prodMk hg).mono (max_le le_rfl le_rfl)

end Linear

section Matrix

open scoped Matrix Matrix.Norms.Elementwise

variable {m n k : ℕ} {M : AsymptoticVector3 → AsymptoticMatrix m n}

theorem row (h : s.Co x M A) (i) :
    s.Co x (fun y => M y i) A :=
  apply (p := fun y i => M y i) h i

theorem matrix (hA : 0 ≤ A) (h : ∀ i j, s.Co x (fun y => M y i j) A) :
    s.Co x M A :=
  pi (p := fun y i => M y i) hA fun i => pi hA (h i)

theorem transpose (h : s.Co x M A) : s.Co x (fun y => (M y)ᵀ) A :=
  matrix h.nonneg fun i j => (h.row j).apply i

theorem dot {p q : AsymptoticVector3 → AsymptoticVector n} (hp : s.Co x p A) (hq : s.Co x q B) :
    s.Co x (fun y => p y ⬝ᵥ q y) (A * B) :=
  sum (mul_nonneg hp.nonneg hq.nonneg) fun _ _ => (hp.apply _).mul (hq.apply _)

theorem mulVec {p : AsymptoticVector3 → AsymptoticVector n} (h : s.Co x M A) (hp : s.Co x p B) :
    s.Co x (fun y => M y *ᵥ p y) (A * B) :=
  pi (mul_nonneg h.nonneg hp.nonneg) fun i => (h.row i).dot hp

theorem mat_mul {N : AsymptoticVector3 → AsymptoticMatrix n k} (h : s.Co x M A) (hn : s.Co x N B) :
    s.Co x (fun y => M y * N y) (A * B) :=
  matrix (mul_nonneg h.nonneg hn.nonneg) fun i j => (h.row i).dot (hn.transpose.row j)

theorem submatrix {d e : ℕ} (h : s.Co x M A)
    (a : Fin d → Fin m) (b : Fin e → Fin n) :
    s.Co x (fun y => (M y).submatrix a b) A :=
  matrix h.nonneg fun _ _ => (h.row _).apply _

private theorem sign_mul {u : AsymptoticVector3 → 𝓡} (h : s.Co x u A) (k : ℕ) :
    s.Co x (fun y => (-1) ^ k * u y) A := by
  simpa [smul_eq_mul] using h.const_smul ((-1) ^ k)

theorem det {M : AsymptoticVector3 → AsymptoticMatrix n n} (h : s.Co x M A) :
    s.Co x (fun y => (M y).det) (A ^ n) := by
  conv_rhs => rw [← Fintype.card_fin n]
  exact det_price_rule (fun f => s.Co x f) (.const norm_one.le) mul neg sum
    h.nonneg (fun i j => (h.row i).apply j)

theorem adjugate {M : AsymptoticVector3 → AsymptoticMatrix (n + 1) (n + 1)} (h : s.Co x M A) :
    s.Co x (fun y => (M y).adjugate) (A ^ n) := by
  refine matrix (pow_nonneg h.nonneg _) fun i j => ?_
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact (h.submatrix _ _).det.sign_mul _

end Matrix

theorem vec3 {u v w : AsymptoticVector3 → 𝓡} (hu : s.Co x u A) (hv : s.Co x v A) (hw : s.Co x w A) :
    s.Co x (fun y => ![u y, v y, w y]) A := by
  refine pi hu.nonneg fun i => ?_
  fin_cases i
  · exact hu
  · exact hv
  · exact hw

theorem cross {p q : AsymptoticVector3 → AsymptoticVector3} (hp : s.Co x p A) (hq : s.Co x q B) :
    s.Co x (fun y => crossProduct (p y) (q y)) (A * B) := by
  simp only [cross_apply]
  have term i j := ((hp.apply i).mul (hq.apply j)).sub_same ((hp.apply j).mul (hq.apply i))
  exact vec3 (term _ _) (term _ _) (term _ _)

end Shape.Co

namespace Shape

/-! ## Conormal vector fields -/
variable {s : Shape} {x v : AsymptoticVector3} [Params]

private theorem field_reg (hs : s.Good) (hx : s.mark x)
    {w} (hw : w ∈ s.fields x) : RegularOn w small := by
  rcases Mask.cases_fields (m := s.mask x) hw with ⟨i, rfl⟩ | ⟨hc, i, rfl⟩
  · fun_prop
  · change RegularOn (fun v => ts (-1) •
      (asymptoticUnitVec i - (s.patch x).n v i • asymptoticUnitVec (s.patch x).i)) _
    have := (hs.slope hx hc).reg
    fun_prop

theorem Good.field_diff (hs : s.Good) (hx : s.mark x)
    {w} (hw : w ∈ s.fields x) (hv : ‖v‖ < 1) :
    ‖fderiv 𝓡 w v‖ ≤ te (-1) := by
  have key (j) : ‖dirDerivWithin univ (asymptoticUnitVec j) w v‖ ≤ te (-1) := by
    rcases Mask.cases_fields (m := s.mask x) hw with ⟨i, rfl⟩ | ⟨hc, i, rfl⟩
    · rw [dirDerivWithin_const, norm_zero]
      exact (Real.exp_pos _).le
    have hp := hs.slope hx hc
    have ha := (((hp.co hv).reg.cdat (asymptoticUnitVec j)).apply i).smul_const
      (asymptoticUnitVec (s.patch x).i)
    apply le_of_eq_of_le (congrArg norm
      (((HasRegularDerivAlongAt.const (asymptoticUnitVec i)).sub ha).const_smul (ts (-1))).eqn)
    trop [norm_asymptoticUnitVec (s.patch x).i, ((hp.co_dirDerivWithin j hv).apply i).le]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun d => ?_
  conv_lhs => rw [← sum_smul_asymptoticUnitVec d, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by trop []) fun i _ => ?_
  rw [map_smul, ← dirDerivWithin_univ]
  trop [key i, norm_le_pi_norm d i]

variable [FarApart]

theorem Good.field_co (hs : s.Good) (hx : s.mark x)
    {w} (hw : w ∈ s.fields x) (hv : ‖v‖ < 1) :
    CoAt (s.fields x) w v (te (-1)) :=
  coAt_iff_coLe.mpr fun k => (hs.through hx hv k).letters hw

theorem Good.coChart (hs : s.Good) (hx : s.mark x) :
    CoChart (s.fields x) small 1 where
  pos := one_pos
  thick := by
    intro v hv d hd
    rw [Metric.mem_ball, dist_eq_norm] at hd
    apply mem_small.mpr
    trop [hd, mem_small.mp hv]
  reg := fun _ => field_reg hs hx
  norm := fun _ hw _ hv => (hs.field_co hx hw (mem_small.mp hv)).le.trans (by trop [])
  diff := fun _ hw _ hv => (hs.field_diff hx hw (mem_small.mp hv)).trans (by trop [])

namespace Co

/-! ## Comparison with ordinary jets -/

omit [FarApart] in
private theorem axis_ne : (fineAxis : 𝓡) ≠ 0 := norm_ne_zero_iff.mp (by trop [])

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] {f : AsymptoticVector3 → Y} {A : ℝ}

omit [FarApart] in
/-- Ordinary jet estimate in box units. -/
theorem cjet_box (hf : s.Co x f A) (hv : ‖v‖ < 1) :
    JetBound {w | ‖w‖ ≤ ‖fineAxis‖} (fun w => f (pos x w)) v A := by
  refine CoAt.cjet (coAt_iff_coLe.mpr fun k => ?_)
  have e : CoExpansion k (constFields {w | ‖w‖ ≤ ‖fineAxis‖}) (s.fields x) id v :=
    expand_id fineAxis axis_ne (by rintro _ ⟨_, h, rfl⟩; exact (coAt_const h).coLe k)
      (s.mask x).fin
  exact e.push ((hf.jets hv).coLe k) (Nat.le_succ k)

theorem of_box_jet (hs : s.Good) (hx : s.mark x)
    (hr : RegularOn (fun v => f (pos x v)) small)
    (hj : ∀ v, ‖v‖ < 1 →
      JetBound {w | ‖w‖ ≤ te (-1)} (fun w => f (pos x w)) v A) :
    s.Co x f A := by
  exact ⟨hr, fun v hv => coAt_iff_coLe.mpr fun k =>
    ((hs.through hx hv k).of_jet (hj v hv)).pred⟩

omit [FarApart] in
/-- Isotropic estimate in label units (using a `fineAxis` fraction of the shorter length). -/
theorem cjet (hf : s.Co x f A) (hx : Spot x) (hv : ‖v‖ < 1) :
    JetBound {w | ‖w‖ ≤ shortLen x * ‖fineAxis‖} f (pos x v) A := by
  let a := -Sinv x x
  have e y : a + Sinv x y = coord x y := by
    simp [a, coord, sub_eq_add_neg, add_comm]
  have h := cjet_box hf hv
  have he : v = a + Sinv x (pos x v) := by rw [e, hx.coord_pos]
  rw [he] at h
  have hm : MapsTo (Sinv x) {w | ‖w‖ ≤ shortLen x * ‖fineAxis‖} {w | ‖w‖ ≤ ‖fineAxis‖} := by
    intro w hw
    simp only [mem_ofPred_eq] at hw ⊢
    trop [hw, (Sinv x).le_opNorm w, hx.norm_Sinv_le]
  simpa only [e, hx.pos_coord] using h.comp_affine a (Sinv x) hm

theorem of_jet (hs : s.Good) (hx : s.mark x) (hr : Regular f)
    (hj : ∀ v, ‖v‖ < 1 →
      JetBound {w | ‖w‖ ≤ longLen x * te (-1)} f (pos x v) A) :
    s.Co x f A := by
  refine of_box_jet hs hx (hr.comp ((regular_pos x).mono (subset_univ _)) (mapsTo_univ ..)) ?_
  intro v hv
  refine (hj v hv).comp_affine x (S x) ?_
  intro w hw
  simp only [mem_ofPred_eq] at hw ⊢
  trop [hw, (S x).le_opNorm w, norm_S_le x]

section
omit [FarApart]

private theorem deriv_pos (hf : s.Co x f A) (hx : Spot x) (hv : ‖v‖ < 1) (u : AsymptoticVector3) :
    dirDerivWithin univ (S x u) f (pos x v) = fderiv 𝓡 (fun w => f (pos x w)) v u := by
  rw [fderiv_fun_comp v (cjet hf hx hv).reg.diff (differentiableOn_univ.mp (regular_pos x).diff v),
    fderiv_pos, dirDerivWithin_univ]
  rfl

/-- Conormal estimate for differentiation in box directions. -/
theorem dirDerivWithin_box (hf : s.Co x f A) (hx : Spot x) (u : AsymptoticVector3) :
    s.Co x (dirDerivWithin univ (S x u) f) (‖u‖ / ‖fineAxis‖ * A) := by
  constructor
  · have h : RegularOn (dirDerivWithin univ u (fun w => f (pos x w))) small :=
      hf.reg.cds_univ Metric.isOpen_ball [u]
    refine h.congr fun w hw => ?_
    rw [deriv_pos hf hx (mem_small.mp hw), dirDerivWithin_univ]
  · intro v hv
    let g w := f (pos x w)
    have H : CoAt (s.fields x)
        (fun w => ∑ i, (fineAxis⁻¹ * u i) • cv (fun _ => fineAxis • asymptoticUnitVec i) g w)
        v (‖u‖ / ‖fineAxis‖ * A) := by
      refine CoAt.sum (by trop [hf.nonneg]) (fun i _ => ?_)
      exact (coAt_const (by trop [norm_le_pi_norm u i])).smul ((hf.jets hv).cv ((s.mask x).fin i))
    apply H.congr
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_small.mpr hv)] with w hw
    rw [deriv_pos hf hx (mem_small.mp hw)]
    conv_lhs => rw [expand_asymptoticUnitVec fineAxis axis_ne u, map_sum]
    simp only [cv, g, map_smul]

/-- Directional derivative estimate. Resolve into tangent and normal;
the former only pays `N`, the latter `DP` (both in short units). -/
theorem dirDerivWithin_est (hf : s.Co x f A) (hs : s.Good) (hx : s.mark x) (hc : ¬s.cap x)
    (hv : ‖v‖ < 1) (d : AsymptoticVector3) :
    ‖dirDerivWithin univ d f (pos x v)‖ ≤
      A / shortLen x * max (te 1 * ‖d‖) (‖s.normal x v d‖ / ‖fineAxis‖) := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  let u := Sinv x d
  let J := fderiv 𝓡 (fun w => f (pos x w)) v
  have hLetter (w : AsymptoticVector3 → AsymptoticVector3) (hw : w ∈ s.fields x) :
      ‖J (w v)‖ ≤ A := ((hf.jets hv).cv hw).le
  have ht (i) : ‖J ((s.patch x).tg i v)‖ ≤ te 1 * A := by
    have h : ‖J (ts (-1) • (s.patch x).tg i v)‖ ≤ A :=
      hLetter _ (Mask.tg (m := s.mask x) hc i)
    rw [map_smul] at h
    trop [h]
  have he (i) : ‖J (asymptoticUnitVec i)‖ ≤ A / ‖fineAxis‖ := by
    have h : ‖J (fineAxis • asymptoticUnitVec i)‖ ≤ A := hLetter _ ((s.mask x).fin i)
    rw [map_smul] at h
    trop [h]
  conv_lhs => rw [← (hs.box hx).S_Sinv d, deriv_pos hf (hs.box hx) hv]
  change ‖J u‖ ≤ _
  rw [Patch.split_tg (s.patch x) v u, map_add, map_sum, map_smul]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by trop [hf.nonneg]) fun i _ => ?_
    rw [map_smul]
    trop [hf.nonneg, ht i, norm_le_pi_norm u i, (Sinv x).le_opNorm d, (hs.box hx).norm_Sinv_le]
  · have : ‖s.normal x v d‖ = shortLen x * ‖(s.patch x).n v ⬝ᵥ u‖ :=
      hs.norm_normal hx hc d
    trop [this, hf.nonneg, (hs.box hx).short_pos, he (s.patch x).i]

theorem cd (hf : s.Co x f A) (hx : Spot x) (d : AsymptoticVector3) :
    s.Co x (dirDerivWithin univ d f) (‖d‖ / (shortLen x * ‖fineAxis‖) * A) := by
  have h := dirDerivWithin_box hf hx (Sinv x d)
  rw [hx.S_Sinv] at h
  apply h.mono
  trop [(Sinv x).le_opNorm d, hx.norm_Sinv_le, hf.nonneg]

end

/-- Global jet estimate at a coarse rate. -/
theorem global_jet (hs : s.Good) (hsupp : ∀ x, ¬s.mark x → f x = 0)
    (ha : 0 ≤ A) (hf : ∀ x, s.mark x → s.Co x f A) (x) :
    JetBound {v | ‖v‖ ≤ de (-200)} f x A := by
  by_cases hx : s.mark x
  · have h := cjet (hf x hx) (hs.box hx) (v := 0) (by simp)
    rw [pos_zero] at h
    have ha : de (-200) ≤ shortLen x * ‖fineAxis‖ := by
      unfold fineAxis
      rw [norm_mul]
      trop [hs.short_ge hx]
    exact h.mono_set (fun _ hw => le_trans hw ha)
  · exact ((JetBound.const (0 : Y)).mono (by simpa)).congr (by
      filter_upwards [hs.open_unmark.mem_nhds hx] with y hy using hsupp y hy)

theorem global_regular (hs : s.Good) (hn : NearlyInternal f) (hsupp : ∀ x, ¬s.mark x → f x = 0)
    (hf : ∀ x, s.mark x → s.Co x f A) :
    Regular f := by
  have hr : 0 < de (-200) := by trop []
  refine regular_of_rigOn_ball hr hn fun x => ?_
  have hj := global_jet hs hsupp (le_max_left 0 A) (fun y hy => (hf y hy).mono (le_max_right ..))
  refine rigOn_ball_of_cjet hr ?_ (fun y _ => hj y)
  by_cases hx : s.mark x
  · have hm : MapsTo (coord x) (Metric.ball x (de (-200))) small := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact mem_small.mpr ((hs.box hx).mem_cell_of_dist_lt (hy.trans_le (by trop [hs.short_ge hx])))
    have hc := (hf x hx).reg.comp ((regular_coord x).mono (subset_univ _)) hm
    simpa only [Function.comp_def, (hs.box hx).pos_coord] using hc
  · refine RegularOn.congr (f := fun _ => 0) (by fun_prop) fun y hy => hsupp y ?_
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
    exact fun h => hx (hs.mark_of_dist_lt h (hy.trans (by trop [])))

/-! ## Flow criterion: closure properties -/

/-- Closure in a marked cell, assuming closure on disc tests. -/
private theorem of_tests (hs : s.Good) (hx : s.mark x)
    (hn : NearlyInternalOn (fun v => f (pos x v)) small)
    (tests : ∀ p : 𝓡 → AsymptoticVector3,
      (∀ g : AsymptoticVector3 → Y, s.Co x g A → BDisc (g ∘ p) A) →
      BDisc (f ∘ p) A) :
    s.Co x f A := by
  have hR : DiscRegion 𝓡 small {v : AsymptoticVector3 | ‖v‖ ≤ ‖fineAxis‖} :=
    discRegion_ball (norm_pos_iff.mpr axis_ne) (by trop [])
  have hd : DiscMap 𝓡 small {v | ‖v‖ ≤ ‖fineAxis‖} (fun v => f (pos x v)) A := by
    intro v hv d hd
    refine tests (fun z => pos x (v + z • d)) fun g hg => ?_
    exact DiscMap.of_cjet hR hg.reg (fun _ hw => cjet_box hg (mem_small.mp hw)) hv hd
  have hr := hd.regOn hR hn
  refine ⟨hr, fun v hv => (hs.coChart hx).of_disc ?_ hr
    (fun _ hw => hd.norm_le hR hw) ?_ (mem_small.mpr hv)⟩
  · exact fun _ hw => ⟨_, fun _ hy => hs.field_co hx hw (mem_small.mp hy)⟩
  · intro w hw y hy
    refine (tests (fun z => pos x (coFlow w z y)) fun g hg => ?_).disc
    exact (hs.coChart hx).bdisc hg.reg (fun _ hz => hg.jets (mem_small.mp hz)) hw hy

theorem of_limit (hs : s.Good) (hx : s.mark x)
    {f : ℕ → AsymptoticVector3 → Y} (hf : ∀ n, s.Co x (f n) A) {g}
    (hl : TendstoUniformlyOn f g atTop univ) :
    s.Co x g A := by
  refine of_tests hs hx (niOn_of_tendstoUniformlyOn (fun n => (hf n).reg.ni) ?_) ?_
  · exact fun _ hd => (hl _ hd).mono fun _ h _ _ => h _ trivial
  · intro p hp
    have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
    have : CompleteSpace Y := ModelVectorSpace.complete
    exact BDisc.of_pointwise_limit (Eventually.of_forall fun n => hp _ (hf n))
      (fun _ _ => hl.tendsto_at trivial)

theorem ci (hs : s.Good) (hx : s.mark x)
    {f : 𝓡 → AsymptoticVector3 → Y} (hf : ∀ t ∈ Icc 0 1, s.Co x (f t) A)
    (hn : NearlyInternalOn (Function.uncurry f) (Icc 0 1 ×ˢ univ)) :
    s.Co x (fun y => intervalIntegral 0 1 (fun t => f t y)) A := by
  rw [← uIcc_of_le zero_le_one] at hf hn
  refine of_tests hs hx ?_ ?_
  · apply NearlyInternalOn.intervalIntegral_const
    refine (hn.comp (S := small ×ˢ uIcc 0 1) (f := fun p => (p.2, pos x p.1)) ?_
      (fun p h => ⟨h.2, trivial⟩))
    exact NearlyInternalOn.id.snd.prod
      ((regular_pos x).ni.comp NearlyInternalOn.id.fst (mapsTo_univ ..))
  · intro p hp
    simpa [Function.comp_def] using (BDisc.ci (f := fun z t => f t (p z))
      (fun t ht => hp _ (hf t ht)) (fun z _ => hn.comp (NearlyInternalOn.id.prod (.const (p z)))
        (fun _ ht => ⟨ht, trivial⟩)))

theorem hyperSum (hs : s.Good) (hx : s.mark x)
    {J : Hyper (Finset ℕ)} (hJ : J.card.Small)
    {f : Hyper ℕ → AsymptoticVector3 → Y} (ha : 0 ≤ A) (hf : ∀ i ∈ J, s.Co x (f i) A)
    (hn : NearlyInternalOn (Function.uncurry f) (J.carrier ×ˢ univ)) :
    s.Co x (fun y => J.sum (fun i => f i y)) A := by
  refine of_tests hs hx ?_ ?_
  · apply NearlyInternalOn.hyperSum hJ.poly
    refine (hn.comp (S := small ×ˢ J.carrier) (f := fun p => (p.2, pos x p.1)) ?_
      (fun p h => ⟨h.2, trivial⟩))
    exact NearlyInternalOn.id.snd.prod
      ((regular_pos x).ni.comp NearlyInternalOn.id.fst (mapsTo_univ ..))
  · intro p hp
    exact BDisc.hyperSum_small hJ ha (fun i hi => hp _ (hf i hi))
      (fun z _ => hn.comp (NearlyInternalOn.id.prod (.const (p z))) (fun _ hi => ⟨hi, trivial⟩))

/-- Interpolate without loss of derivatives: improve the conormal estimate
based only on pointwise values. -/
theorem interp (hf : s.Co x f A) (hs : s.Good) (hx : s.mark x)
    {B} (hb : ∀ v, ‖v‖ < 1 → ‖f (pos x v)‖ ≤ B) :
    s.Co x f B :=
  ⟨hf.reg, fun _ hv => (hs.coChart hx).interp hf.reg
    (fun _ hw => hf.jets (mem_small.mp hw)) (fun _ hw => hb _ (mem_small.mp hw)) (mem_small.mpr hv)⟩

end Co
end Shape
end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
