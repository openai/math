module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedOps

/-!
# Naturality and regularity
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

open Filter Ax Chart Reduced

namespace Proof
open SmoothBranching.Extensions

open Cal EE.Spot

/-! ## Naturality

Apply smooth-calculus identities to analytic test data.
-/

variable {φ : V 4 → V 4} {x : V 4} {g : V 4 → CM₄} {v : V 4 → Rank.v.C}

private lemma nice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : V 4 → E} (hu : ContDiff ℝ ω u) (y) :
    SmoothNear u y :=
  .of_contDiff (hu.of_le le_top)

private lemma nice' {k : Rank} {u : V 4 → k.C} (d : IsChange φ x) (hu : ContDiff ℝ ω u) :
    SmoothNear (back k φ u) x := by
  have j := Rank.m.cast.contDiff.contDiffAt.comp x
    (d.cd.jacmat (r := ω) le_top)
  have c : ContDiffAt ℝ ω (back k φ u) x :=
    k.contDiffAt_pull j (hu.contDiffAt.comp x d.cd)
  exact (c.eventually (by decide)).mono fun _ cy => cy.of_le le_top

private lemma pairM (d : IsChange φ x) (hg : GoodTwo .m true g (φ x)) (cg : ContDiff ℝ ω g) :
    IsMetricAt g (φ x) ∧ IsMetricAt (back .m φ g) x :=
  ⟨spot_metric hg (nice cg _), spot_metric (hg.back d) (nice' d cg)⟩

private lemma pairS (d : IsChange φ x) (hg : GoodTwo .m false g (φ x)) (cg : ContDiff ℝ ω g) :
    IsSymmAt g (φ x) ∧ IsSymmAt (back .m φ g) x :=
  ⟨spot_symm hg (nice cg _), spot_symm (hg.back d) (nice' d cg)⟩

private lemma pairV (d : IsChange φ x) (cv : ContDiff ℝ ω v) :
    niceV v (φ x) ∧ niceV (back .v φ v) x :=
  ⟨niceV_real.mpr (nice cv _), niceV_real.mpr (nice' d cv)⟩

private lemma em (d : IsChartAt φ x) : back .m φ g =ᶠ[hood x] EE.Spot.pull φ g :=
  d.nice.eventually.mono fun _ hy => back_m hy

private lemma ev (d : IsChartAt φ x) : back .v φ v =ᶠ[hood x] pullOne φ v :=
  d.nice.eventually.mono fun _ hy => back_v hy

private lemma bm (d : IsChartAt φ x) {h} (e : g (φ x) = h (φ x)) :
    EE.Spot.pull φ g x = back .m φ h x := by
  rw [back_m d.nice, EE.Spot.pull, EE.Spot.pull, e]

private lemma bv (d : IsChartAt φ x) {w} (e : v (φ x) = w (φ x)) :
    pullOne φ v x = back .v φ w x := by
  rw [back_v d.nice, pullOne, pullOne, e]

variable [GaugeTheory]

lemma natural_red :
    Natural .m .m true ReducedRic ReducedRic (fun s => redForm s.1 s.2) where
  analytic _ d d' :=
    (contDiffAt_redForm (n := ω) contDiffAt_fst d contDiffAt_snd d').analyticAt
  real {_ _ _} _ _ := map_redForm Complex.ofRealHom _ _
  complex _ _ := rfl
  sym_test hg hb cg cb := by
    have m := spot_metric hg (nice cg _)
    have n := spot_metric hb (nice cb _)
    rw [reducedRic_eq m n]
    exact (m.reduced.red_nice n (niceV.const _)).isSymm
  back_test d hg hb cg cb := by
    obtain ⟨m,m'⟩ := pairM d hg cg
    obtain ⟨n,n'⟩ := pairM d hb cb
    have c := spot_chart d
    rw [reducedRic_eq m' n']
    refine ((c.reduced m (em c)).red_pull (v := 0) n (niceV.const _) (em c) ?_).trans
      (bm c (reducedRic_eq m n).symm)
    exact Eventually.of_forall fun y => (Matrix.mulVec_zero _).symm

lemma natural_w :
    Natural .m .v true GaugeW GaugeW (fun s => wForm s.1 s.2) where
  analytic _ d d' :=
    (contDiffAt_wForm (n := ω) contDiffAt_fst d contDiffAt_snd d').analyticAt
  real _ _ := map_wForm Complex.ofRealHom _ _
  complex _ _ := rfl
  sym_test _ _ _ _ := True.intro
  back_test d hg hb cg cb := by
    obtain ⟨m,m'⟩ := pairM d hg cg
    obtain ⟨n,n'⟩ := pairM d hb cb
    have c := spot_chart d
    rw [gaugeW_eq m' n']
    exact ((c.reduced m (em c)).w_pull n (em c)).trans (bv c (gaugeW_eq m n).symm)

lemma natural_b :
    Natural .m .v false GaugeB GaugeB (fun s => bForm s.1 s.2) where
  analytic _ d _ :=
    (contDiffAt_bForm (n := ω) contDiffAt_fst d contDiffAt_snd).analyticAt
  real _ _ := map_bForm Complex.ofRealHom _ _
  complex _ _ := rfl
  sym_test _ _ _ _ := True.intro
  back_test d hg hb cg cb := by
    obtain ⟨m,m'⟩ := pairM d hg cg
    obtain ⟨n,n'⟩ := pairS d hb cb
    have c := spot_chart d
    rw [gaugeB_eq m' n']
    exact ((c.reduced m (em c)).bGauge_pull n (em c)).trans (bv c (gaugeB_eq m n).symm)

lemma natural_sym :
    Natural .v .m false SymD SymD (fun s => symForm s.1 s.2) where
  analytic _ d _ :=
    (contDiffAt_symForm (n := ω) contDiffAt_fst d contDiffAt_snd).analyticAt
  real _ _ := map_symForm Complex.ofRealHom _ _
  complex _ _ := rfl
  sym_test {_ _ p} hg _ cg cv := by
    have m := spot_metric hg (nice cg _)
    have n := niceV_real.mpr (nice cv p)
    rw [symD_eq m.nice n]
    exact (m.reduced.symD_nice n).isSymm
  back_test d hg _ cg cv := by
    obtain ⟨m,m'⟩ := pairM d hg cg
    obtain ⟨n,n'⟩ := pairV d cv
    have c := spot_chart d
    rw [symD_eq m'.nice n']
    exact ((c.reduced m (em c)).symD_pull n (ev c)).trans (bm c (symD_eq m.nice n).symm)

lemma natural_L (k : Rank) :
    Natural k k false (L k) (L k) (fun s => LForm k s.1 s.2) where
  analytic _ d _ := by
    cases k
    · exact (contDiffAt_vecForm (n := ω) contDiffAt_fst d contDiffAt_snd).analyticAt
    · exact (contDiffAt_waveForm (n := ω) contDiffAt_fst d contDiffAt_snd).analyticAt
  real _ _ := by
    cases k
    · exact map_vecForm Complex.ofRealHom _ _
    · exact map_waveForm Complex.ofRealHom _ _
  complex _ _ := rfl
  sym_test hg hu cg cu := by
    cases k
    · exact True.intro
    · have m := spot_metric hg (nice cg _)
      have n := spot_symm hu (nice cu _)
      rw [L_Lich m.nice n.nice]
      exact (m.reduced.Lich_nice n).isSymm
  back_test d hg hu cg cu := by
    obtain ⟨m,m'⟩ := pairM d hg cg
    have c := spot_chart d
    cases k
    · obtain ⟨n,n'⟩ := pairV d cu
      rw [L_Vect m'.nice n']
      exact ((c.reduced m (em c)).Vect_pull n (ev c)).trans (bv c (L_Vect m.nice n).symm)
    · obtain ⟨n,n'⟩ := pairS d hu cu
      rw [L_Lich m'.nice n'.nice]
      exact ((c.reduced m (em c)).Lich_pull n (em c)).trans (bm c (L_Lich m.nice n.nice).symm)

end Proof

/-! ## Inversion -/

lemma inversion_time (x : V 4) : (inversion *ᵥ x) 0 = x 0 := by
  rw [inversion, Matrix.mulVec_diagonal, vec4_0, one_mul]

lemma inversion_sp (x : V 4) : sp (inversion *ᵥ x) = -sp x := by
  funext i
  have c : vec4 (1:ℝ) (-1) (-1) (-1) i.succ = -1 := by fin_cases i <;> rfl
  rw [sp, inversion, Matrix.mulVec_diagonal, c, neg_one_mul]; rfl

lemma inversion_srad (x : V 4) : srad (inversion *ᵥ x) = srad x := by
  rw [srad, inversion_sp, rad_neg]

lemma inversion_dr (x : V 4) : dr (inversion *ᵥ x) = -dr x := by
  simp [dr, inversion_sp, inversion_srad]
  funext i; fin_cases i
  · exact (neg_zero).symm
  all_goals rfl

lemma inversion_sq : inversion * inversion = 1 := by
  rw [inversion, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; fin_cases i
  · exact one_mul _
  all_goals exact (neg_mul_neg (1:ℝ) 1).trans (one_mul _)

lemma inversion_jac (x : V 4) : jacmat (inversion.mulVec) x = inversion := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jacmat_mulVec]
  exact congrArg (fun L => L (Pi.single i 1))
    (inversion.mulVecLin.toContinuousLinearMap.fderiv (x := x))

lemma inversion_change (x : V 4) : IsChange inversion.mulVec x := by
  refine ⟨inversion.mulVecLin.toContinuousLinearMap.contDiff.contDiffAt, ?_⟩
  rw [inversion_jac]
  intro h
  have e := congrArg Matrix.det inversion_sq
  rw [Matrix.det_mul,h,zero_mul,Matrix.det_one] at e
  exact zero_ne_one e

open Kerr

variable [BLTheory] {x : V 4}

lemma inversion_schwarz (hx : x ∈ extDom) : bl 0 (inversion *ᵥ x) = bl 0 x := by
  have hx' : 2 < srad (inversion *ᵥ x) := by rw [inversion_srad]; exact hx
  rw [bl_zero hx', bl_zero hx, inversion_dr, inversion_srad]
  have : square (-dr x) = square (dr x) := by
    ext i j; exact neg_mul_neg _ _
  rw [this]

lemma parity_schwarz (hx : x ∈ extDom) :
    Rank.m.pull inversion (bl 0 (inversion *ᵥ x)) = bl 0 x := by
  have neg (i) (hi : i ≠ 0) : vec4 (1:ℝ) (-1) (-1) (-1) i = -1 := by
    fin_cases i <;> first | rfl | exact (hi rfl).elim
  rw [inversion_schwarz hx, Rank.pull_m, inversion, Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · simp [hi,hj]
  · rw [hi, bl_time_off hx hj, mul_zero, zero_mul]
  · rw [hj, (symm_bl 0 x).apply, bl_time_off hx hi, mul_zero, zero_mul]
  · rw [neg i hi, neg j hj, neg_one_mul, mul_neg_one, neg_neg]

lemma metric_schwarz (hx : x ∈ extDom) : Coord.IsMetricAt ω (bl 0) x :=
  metric_bl (by norm_num) (by rw [rplus_zero]; exact hx)

lemma good_schwarz (hx : x ∈ extDom) : GoodTwo .m true (bl 0) x :=
  let h := metric_schwarz hx
  ⟨h.contDiffAt.of_le le_top, h.eventually_isSymm, h.det_ne⟩

namespace Proof

variable [GaugeTheory] {k : Rank} {R : ℝ} {s : Set (V 4)}

structure Situs (s : Set (V 4)) (u : V 4 → k.R) : Prop where
  sub : s ⊆ extDom
  unique : UniqueDiffOn ℝ s
  radial {x y} : x ∈ s → srad y = srad x → y ∈ s
  symm : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, k.Symm (u y)
  cd : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y
  time : ∀ x ∈ s, StationaryAt u x

namespace Situs

variable {u : V 4 → k.R} (site : Situs s u)
include site

omit [BLTheory] [GaugeTheory] in
private lemma good (hx : x ∈ s) : ∀ᶠ y in 𝓝 x, GoodTwo k false u y := by
  filter_upwards [site.cd x hx, eventually_eventually_nhds.mpr (site.symm x hx)] with y cy sy
  exact ⟨ContDiffAt.of_le cy (by decide), sy, True.intro⟩

private lemma op_symm (hx : x ∈ s) : ∀ᶠ y in 𝓝 x, k.Symm (schwarzOp k u y) := by
  filter_upwards [site.good hx, isOpen_extDom.eventually_mem (site.sub hx)] with y g hy
  exact (natural_L k).real_symm (good_schwarz hy) g

omit [GaugeTheory] in
private lemma op_cd (hx : x ∈ s) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (schwarzOp k u) y := by
  filter_upwards [site.cd _ hx, isOpen_extDom.eventually_mem (site.sub hx)] with y c hy
  have m := metric_schwarz hy
  exact cd_L (m.contDiffAt.of_le le_top) m.det_ne c le_rfl

private lemma invariant (hx : x ∈ s) (J : M₄) (φ : V 4 → V 4)
    (h : IsChange φ x) (hr : srad (φ x) = srad x) (hj : ∀ y, jacmat φ y = J)
    (g : ∀ y ∈ extDom, Rank.m.pull J (bl 0 (φ y)) = bl 0 y)
    (i : ∀ y ∈ s, k.pull J (u (φ y)) = u y) :
    k.pull J (schwarzOp k u (φ x)) = schwarzOp k u x := by
  have hy := site.radial hx hr
  have gy := good_schwarz (site.sub hy)
  have uy := (site.good hy).self_of_nhds
  have eg : back .m φ (bl 0) =ᶠ[𝓝 x] bl 0 := by
    filter_upwards [isOpen_extDom.eventually_mem (site.sub hx)] with _ hz
    rw [back_real, hj, g _ hz]
  have eu := jetTwo_eqOn (uy.back h).cd (site.good hx).self_of_nhds.cd site.unique hx
    (fun _ hz => by rw [back_real, hj, i _ hz])
  have e := (natural_L k).real_back h gy uy
  rw [back_real, hj] at e
  refine e.symm.trans ?_
  rw [L, jetTwo_congr eg, eu]; rfl

private lemma op_time (hx : x ∈ s) : StationaryAt (schwarzOp k u) x := by
  intro t
  have d : IsChange (shiftT t) x :=
    ⟨(contDiff_shiftT _).contDiffAt, by rw [jacmat_shiftT, Matrix.det_one]; simp⟩
  rw [← k.pull_one (schwarzOp k u (shiftT _ _))]
  exact site.invariant hx 1 _ d (srad_shiftT ..) (jacmat_shiftT t)
    (fun _ _ => by rw [Rank.pull_one]; exact (both_bl ..).time _)
    (fun _ hz => by rw [Rank.pull_one]; exact site.time _ hz _)

end Situs

lemma schwarz_regular (hr : GoodR R) {u} (hu : SOK k R u) :
    SOK k R (schwarzOp k u) := by
  have s : Situs (screenDom R) u :=
    ⟨screenDom_sub, uniqueDiffOn_screenDom hr,
      fun hx hy => by simpa [screenDom,hy],
      hu.symm, hu.near_cd, hu.time⟩
  exact ⟨fun _ => s.op_symm, fun _ => s.op_cd, fun _ => s.op_time,
    fun x hx => s.invariant hx _ _ (inversion_change x) (inversion_srad _) inversion_jac
      (fun _ => parity_schwarz) hu.parity⟩

variable [ChartTheory]

lemma bolt_regular (hr : GoodR R) {u} (hu : BOK k R u) :
    BOK k R (boltOp k u) := by
  have s : Situs (boltDom R) u.1 :=
    ⟨boltDom_sub, uniqueDiffOn_boltDom hr,
      fun hx hy => by simpa [boltDom,hy],
      hu.symm, hu.near_cd, fun _ hz => (hu.both _ hz).time⟩
  have a : |(0 : ℝ)| < 1 := by norm_num
  have m := model_input a
  have w : ∀ y ∈ wickDom, GoodTwo k false u.2 y :=
    fun _ hy => ⟨(hu.wick_cd _ hy).of_le (by decide),
      (isOpen_wickDom.eventually_mem hy).mono hu.wick_symm, True.intro⟩
  refine ⟨fun _ => s.op_symm, fun _ => s.op_cd, ?_,
    fun _ hy => (natural_L k).complex_symm (m.complex _ hy) (w _ hy),
    fun _ hy => cd_L ((wick_cd a hy).of_le le_top) (wick_nonzero a hy) (hu.wick_cd _ hy) le_rfl,
    ?_⟩
  · intro y hy
    refine ⟨s.op_time hy, ?_, ?_⟩
    · intro t
      have d : IsChange (rot t) y :=
        ⟨(contDiff_rot_const _).contDiffAt, by rw [jacmat_rot, det_rotM]; simp⟩
      exact s.invariant hy _ _ d (srad_rot ..) (jacmat_rot _)
        (fun _ _ => (both_bl ..).axial t) (fun _ hz => (hu.both _ hz).axial t)
    · have d : IsChange rev y :=
        ⟨contDiff_rev.contDiffAt, by rw [jacmat_rev, det_revM]; simp⟩
      exact s.invariant hy _ _ d (srad_rev ..) jacmat_rev
        (fun _ _ => (both_bl ..).reverse) (fun _ hz => (hu.both _ hz).reverse)
  · intro p hp
    have n := isOpen_overlap.eventually_mem hp
    have e := (natural_L k).link_normalized hp m.linked hu.linked
      (m.real _ hp.1) ((s.good (overlap_bolt hr hp)).self_of_nhds)
      (m.complex _ (whirl_mem hp)) (w _ (whirl_mem hp))
      (n.mono fun _ hz => (m.both _ hz.1).time)
      (n.mono fun _ hz => s.time _ (overlap_bolt hr hz))
    rw [model_fst_zero] at e
    exact e

end Proof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine
