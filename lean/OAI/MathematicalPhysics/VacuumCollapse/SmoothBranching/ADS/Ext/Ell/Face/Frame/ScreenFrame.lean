module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ScreenWall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation

/-!
# Linear symbols at the round boundary

We put all boundary operators in the form of smooth coefficient
matrices acting on the value or the first jet and the auxiliary
parameters. In the scalar slots the symbol gives a density to integrate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Face.Frame

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter Ax Chart Engine
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Tangential projections -/

section Proj
open _root_.Matrix
variable (n : S2)

private theorem rad_dot : radV n ⬝ᵥ radV n = 1 := by
  simp only [dotProduct, Fin.sum_univ_succ, radV, tx_zero, tx_succ, zero_mul, zero_add]
  exact n.property

private theorem tang_t : (tang n)ᵀ = tang n := by
  simp [tang, transpose_vecMulVec]
private theorem tang_sq : tang n * tang n = tang n := by
  rw [tang, mul_sub, mul_one, sub_mul, one_mul,
    vecMulVec_mul_vecMulVec, rad_dot, one_smul, sub_self, sub_zero]

private theorem dt_tang : vecMulVec dt dt * tang n = vecMulVec dt dt := by
  rw [tang, mul_sub, mul_one, vecMulVec_mul_vecMulVec, dt_dotProduct]
  simp [radV]
private theorem tang_dt : tang n * vecMulVec dt dt = vecMulVec dt dt := by
  simpa only [transpose_mul, tang_t, transpose_vecMulVec] using
    congrArg transpose (dt_tang n)

private theorem gam_t : (gam n)ᵀ = gam n := by
  simp [gam, tang_t, transpose_vecMulVec]
private theorem up_t : (gamUp n)ᵀ = gamUp n := by
  simp [gamUp, tang_t, transpose_vecMulVec]

private theorem up_gam : gamUp n * gam n = tang n := by
  rw [gamUp, gam, mul_sub, sub_mul, tang_sq, smul_mul_assoc, dt_tang, mul_smul_comm,
    sub_mul, tang_dt, smul_mul_assoc, vecMulVec_mul_vecMulVec, dt_dotProduct]
  change _ - _ • (_ - _ • vecMulVec dt ((1:ℝ) • dt)) = _
  rw [one_smul]
  module

theorem cut_linear : IsLinearMap ℝ (cut n) where
  map_add := by intros; simp only [cut, mul_add, add_mul]
  map_smul := by intros; simp only [cut, mul_smul_comm, smul_mul_assoc]

theorem tr_linear : IsLinearMap ℝ (tr n) where
  map_add := EE.pair_add _
  map_smul c u := EE.pair_smul _ u c

theorem tf_linear : IsLinearMap ℝ (tf n) where
  map_add u v := by
    rw [tf, tf, tf, (cut_linear n).map_add, (tr_linear n).map_add, add_div, add_smul]
    abel
  map_smul c u := by
    rw [tf, tf, (cut_linear n).map_smul, (tr_linear n).map_smul, smul_eq_mul,
      mul_div_assoc, mul_smul, smul_sub]

theorem projections : Projections n := by
  have s {u : M₄} (h : u.IsSymm) : (cut n u).IsSymm := by
    simp only [cut, Matrix.IsSymm, transpose_mul, tang_t, h.eq, mul_assoc]
  have i u : cut n (cut n u) = cut n u := by
    rw [cut, cut, ← mul_assoc, ← mul_assoc, tang_sq, mul_assoc, tang_sq]
  have g : cut n (gam n) = gam n := by
    rw [cut, gam, mul_sub, tang_sq, mul_smul_comm, tang_dt, sub_mul, tang_sq,
      smul_mul_assoc, dt_tang]
  have tc u : tr n (cut n u) = tr n u := by
    have l : tang n * gamUp n = gamUp n := by
      rw [gamUp, mul_sub, tang_sq, mul_smul_comm, tang_dt]
    have r : gamUp n * tang n = gamUp n := by
      rw [gamUp, sub_mul, tang_sq, smul_mul_assoc, dt_tang]
    rw [tr, tr, cut, EE.pair_eq_trace, EE.pair_eq_trace, up_t, ← mul_assoc,
      ← mul_assoc, r, trace_mul_comm, ← mul_assoc, l]
  have tg : tr n (gam n) = 3 := by
    rw [tr, EE.pair_eq_trace, up_t, up_gam, tang, trace_sub, trace_one,
      trace_vecMulVec, rad_dot]
    norm_num
  have cf u : cut n (tf n u) = tf n u := by
    rw [tf, (cut_linear n).map_sub, i, (cut_linear n).map_smul, g]
  have t u : tr n (tf n u) = 0 := by
    rw [tf, (tr_linear n).map_sub, tc, (tr_linear n).map_smul, tg, smul_eq_mul]
    ring
  refine ⟨(cut_linear n).map_add, (cut_linear n).map_smul, @s, i, g,
    (tr_linear n).map_add, (tr_linear n).map_smul, tc, tg,
    (tf_linear n).map_add, (tf_linear n).map_smul, ?_, cf, t, ?_, ?_, ?_⟩
  · intro u h
    simp only [tf, Matrix.IsSymm, transpose_sub, (s h).eq, transpose_smul, gam_t]
  · rw [tf, g, tg]; norm_num
  · intro u; rw [tf, i, tc]; rfl
  · intro u; rw [tf, cf, t, zero_div, zero_smul, sub_zero]

end Proj

/-! ## Smooth coefficients -/

variable {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : D} {m : ℕ∞ω}

/-- Pointwise version by the same coordinate argument as `contDiffOn_clm_apply`. -/
theorem cd_clm [FiniteDimensional ℝ E] {f : D → E →L[ℝ] F}
    (h : ∀ y, ContDiffAt ℝ m (fun z => f z y) x) : ContDiffAt ℝ m f x := by
  let ι := Fin (Module.finrank ℝ E)
  let e : E ≃L[ℝ] (ι → ℝ) := .ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let coords : (E →L[ℝ] F) ≃L[ℝ] (ι → F) :=
    (e.arrowCongr (ContinuousLinearEquiv.refl ℝ F)).trans (.piRing ι)
  have p : ContDiffAt ℝ m (coords ∘ f) x := contDiffAt_pi.mpr fun _ => h _
  have e' : coords.symm ∘ (coords ∘ f) = f := funext fun _ => coords.symm_apply_apply _
  exact e' ▸ (coords.symm.contDiff.contDiffAt.comp x p)

def On (m : ℕ∞ω) (f : S2 → E) : Prop :=
  ∀ n : S2, ContDiffAt ℝ m (fun x => f (sph.toSph x)) n.1

def clm [FiniteDimensional ℝ E] (f : E → F) (h : IsLinearMap ℝ f) : E →L[ℝ] F :=
  (h.mk' _).toContinuousLinearMap

theorem incl_cd {v : V 3} (hv : v ≠ 0) :
    ContDiffAt ℝ m (sph.incl ∘ sph.toSph) v :=
  (contDiffAt_dir hv).congr_of_eventuallyEq (sph.eventually_incl_toSph hv)

theorem to_val (n : S2) : sph.toSph n.1 = n := sph.toSph_incl n

theorem On.comp {f : S2 → E} {n : D → S2} (h : On m f)
    (hn : ContDiffAt ℝ m (fun z => (n z).1) x) : ContDiffAt ℝ m (fun z => f (n z)) x := by
  simpa only [Function.comp_def, to_val] using (h (n x)).comp x hn

theorem On.cd {f : S2 → E} (h : On m f) {v : V 3} (hv : v ≠ 0) :
    ContDiffAt ℝ m (f ∘ sph.toSph) v :=
  h.comp (incl_cd hv)

theorem On.continuous {f : S2 → E} (h : On m f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun n => ?_
  have t := (h n).continuousAt.comp
    (sph.isometry_incl.continuous.continuousAt (x := n))
  simpa only [Function.comp_def, to_val] using t

theorem incl_on : On m (fun n : S2 => n.1) :=
  fun n => incl_cd (sph.incl_ne_zero n)
theorem pt_on : On m pt :=
  fun n => contDiffAt_const.tx (contDiffAt_const.fun_smul (incl_on n))
theorem radV_on : On m radV :=
  fun n => contDiffAt_const.tx (incl_on n)

private theorem outer {u v : D → V 4} (hu : ContDiffAt ℝ m u x)
    (hv : ContDiffAt ℝ m v x) :
    ContDiffAt ℝ m (fun z => Matrix.vecMulVec (u z) (v z)) x :=
  contDiffAt_matrix.mpr fun i j => (contDiffAt_pi.mp hu i).mul (contDiffAt_pi.mp hv j)

theorem tang_on : On m tang :=
  fun n => contDiffAt_const.sub (outer (radV_on n) (radV_on n))
theorem gam_on : On m gam :=
  fun n => (tang_on n).sub contDiffAt_const
theorem gamUp_on : On m gamUp :=
  fun n => (tang_on n).sub contDiffAt_const

private theorem cd_pair {u v : D → M₄} (hu : ContDiffAt ℝ m u x)
    (hv : ContDiffAt ℝ m v x) :
    ContDiffAt ℝ m (fun z => EE.pair (u z) (v z)) x :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (hu.matrix_elem i j).mul (hv.matrix_elem i j)

theorem cd_cut {n : D → S2} {u : D → M₄} (hn : ContDiffAt ℝ m (fun z => (n z).1) x)
    (hu : ContDiffAt ℝ m u x) : ContDiffAt ℝ m (fun z => cut (n z) (u z)) x :=
  ((tang_on.comp hn).matrix_mul hu).matrix_mul (tang_on.comp hn)

theorem cd_tr {n : D → S2} {u : D → M₄} (hn : ContDiffAt ℝ m (fun z => (n z).1) x)
    (hu : ContDiffAt ℝ m u x) : ContDiffAt ℝ m (fun z => tr (n z) (u z)) x :=
  cd_pair (gamUp_on.comp hn) hu

theorem cd_tf {n : D → S2} {u : D → M₄} (hn : ContDiffAt ℝ m (fun z => (n z).1) x)
    (hu : ContDiffAt ℝ m u x) : ContDiffAt ℝ m (fun z => tf (n z) (u z)) x :=
  (cd_cut hn hu).sub (((cd_tr hn hu).div_const 3).fun_smul (gam_on.comp hn))

theorem srad_pt (n : S2) : srad (pt n) = 3 := by
  have h : rad n.1 = 1 := sph.rad_incl n
  rw [srad, pt, sp_tx, rad_smul, h]; norm_num

theorem pt_mem {R} (hR : GoodR R) (n : S2) : pt n ∈ screenDom R := by
  refine ⟨(srad_pt _).ge, hR.imp_right fun h => ?_⟩
  rw [srad_pt]
  exact (by norm_num : (3:ℝ) ≤ 10).trans h

theorem bl_metric [Kerr.BLTheory] (n : S2) : Coord.IsMetricAt ω (Kerr.bl 0) (pt n) :=
  Kerr.metric_bl (by norm_num) (by rw [Kerr.rplus_zero, srad_pt]; norm_num)

/-! ## Low rows -/

theorem adjust_add (n) (l v l' v') :
    adjust n (l+l') (v+v') = adjust n l v + adjust n l' v' := by
  simp only [adjust]
  rw [neg_add, add_div, add_smul, add_smul, add_add_add_comm (_ • dt),
    Matrix.vecMulVec_add, Matrix.add_vecMulVec, add_add_add_comm]

theorem adjust_smul (n) (c l v) :
    adjust n (c*l) (c*v) = c • adjust n l v := by
  simp only [adjust]
  rw [← mul_neg, mul_div_assoc, mul_smul, mul_smul, ← smul_add, Matrix.vecMulVec_smul,
    Matrix.smul_vecMulVec, smul_add]

theorem adjust_on (l v) : On m (fun n => adjust n l v) := by
  intro n
  have hp := contDiff_axis.contDiffAt.comp _ (pt_on (m := m) n)
  have hg := (contDiffAt_const (c := (-l/3) • dt)).add
    ((contDiffAt_const (c := v)).fun_smul hp)
  exact (outer contDiffAt_const hg).add (outer hg contDiffAt_const)

def low : (k : Rank) → S2 → ((k.R × Aux) →L[ℝ] k.R)
  | .v, _ => ContinuousLinearMap.fst ℝ _ _
  | .m, n => clm (fun p => tf n (p.1 - adjust n p.2.1 p.2.2.1)) {
      map_add := by
        rintro ⟨u, a⟩ ⟨v, b⟩
        simp only [Prod.fst_add, Prod.snd_add, adjust_add]
        rw [← (tf_linear n).map_add, add_sub_add_comm]
      map_smul := by
        rintro c ⟨u, a⟩
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [adjust_smul, ← smul_sub, (tf_linear n).map_smul]
    }

theorem low_on (k) : On m (low k) := by
  cases k with
  | v => exact fun _ => contDiffAt_const
  | m =>
    exact fun n => cd_clm fun p =>
      cd_tf (n := sph.toSph) (incl_on n) (contDiffAt_const.sub (adjust_on _ _ n))

theorem low_zero (n : S2) (v : M₄) : low .m n (v, 0) = tf n v := by
  change tf n (v - adjust n 0 0) = _
  simp [adjust]

/-! ## Trace on a first jet -/

abbrev J (E : Type) := E × (Fin 4 → E)
def jet (u : V 4 → E) (x : V 4) : J E := (u x, fun i => pd i u x)

section
variable {u v : V 4 → E} {x : V 4}

theorem jet_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    jet (u+v) x = jet u x + jet v x :=
  Prod.ext rfl (funext fun _ => pd_add hu hv)

theorem jet_smul (c : ℝ) : jet (c • u) x = c • jet u x :=
  Prod.ext rfl (funext fun _ => pd_const_smul _)

theorem cd_jet {d} (hu : ContDiffAt ℝ d u x) (hm : m+1 ≤ d) :
    ContDiffAt ℝ m (jet u) x :=
  (hu.of_le (le_self_add.trans hm)).prodMk (contDiffAt_pi.mpr fun i => hu.pd i hm)

theorem dm {g : V 4 → M₄} (hg : DifferentiableAt ℝ g x) :
    EE.Spot.dm g x = (jet g x).2 :=
  funext fun _ => Matrix.ext (pd_matrix_elem hg)

end

def christL (g : J M₄) (i : Fin 4) : J M₄ →L[ℝ] M₄ :=
  clm (fun v => Matrix.of (EE.linChrist g.1⁻¹ g.2 v.1 v.2 i)) {
    map_add := by
      intros
      rw [Prod.fst_add, Prod.snd_add, (EE.linChrist_linear ..).add]; rfl
    map_smul := by
      intros
      rw [Prod.smul_fst, Prod.smul_snd, (EE.linChrist_linear ..).smul]; rfl
  }

private theorem cd_christ {u : D → M₄} {v : D → Fin 4 → M₄}
    (hu : ContDiffAt ℝ m u x) (hv : ContDiffAt ℝ m v x) (i j k : Fin 4) :
    ContDiffAt ℝ m (fun z => EE.christ (u z) (v z) i j k) x := by
  let h a := (contDiffAt_pi.mp hv a).matrix_elem
  exact contDiffAt_const.mul (.sum fun a _ => (hu.matrix_elem i a).mul
    (((h j k a).add (h k j a)).sub (h a j k)))

theorem cd_christL {g : D → J M₄} (hg : ContDiffAt ℝ m g x) (hd : (g x).1.det ≠ 0)
    (i : Fin 4) :
    ContDiffAt ℝ m (fun z => christL (g z) i) x := by
  refine cd_clm fun v => contDiffAt_matrix.mpr fun j k => ?_
  have t := hg.fst.matrix_inv hd
  exact (cd_christ t (contDiffAt_const (c := v.2)) i j k).add
    (cd_christ ((t.matrix_mul (contDiffAt_const (c := v.1))).matrix_mul t).neg hg.snd i j k)

def bendL (n : S2) (g : J M₄) (v : J M₄) : M₄ :=
  cut n ((∑ i, radV n i • christL g i v) +
    (1/9:ℝ) • (v.1 - ((radV n ⬝ᵥ (v.1 *ᵥ radV n))/6) • gam n))

def gaugeL (g : J M₄) (v : J M₄) : V 4 :=
  g.1 *ᵥ (fun i => EE.pair g.1⁻¹ (christL g i v))

theorem bend_linear (n g) : IsLinearMap ℝ (bendL n g) where
  map_add u v := by
    simp only [bendL, map_add, Prod.fst_add, Matrix.add_mulVec, dotProduct_add, add_div,
      add_smul, ← (cut_linear n).map_add]
    rw [add_sub_add_comm]
    simp only [smul_add, Finset.sum_add_distrib]
    rw [add_add_add_comm]
  map_smul c u := by
    simp only [bendL, map_smul, Prod.smul_fst, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, mul_div_assoc, mul_smul]
    rw [← smul_sub, smul_comm (1/9:ℝ), ← (cut_linear n).map_smul, smul_add,
      Finset.smul_sum]
    simp only [smul_comm c]

theorem gauge_linear (g) : IsLinearMap ℝ (gaugeL g) where
  map_add u v := by
    simp only [gaugeL, map_add, EE.pair_add]
    rw [← Matrix.mulVec_add]; rfl
  map_smul c v := by
    simp only [gaugeL, map_smul, EE.pair_smul]
    rw [← Matrix.mulVec_smul]; rfl

def hinge (n : S2) : J M₄ →L[ℝ] (M₄ × V 4) :=
  let g := jet (Kerr.bl 0) (pt n)
  (clm _ (bend_linear n g)).prod (clm _ (gauge_linear g))

theorem hinge_on [Kerr.BLTheory] : On m hinge := by
  intro n
  let s : V 3 → S2 := sph.toSph
  let g (z : V 3) := jet (Kerr.bl 0) (pt (s z))
  have hg : ContDiffAt ℝ m g n.1 :=
    (cd_jet (bl_metric (s n.1)).contDiffAt le_top).comp n.1 (pt_on n)
  have hd : (g n.1).1.det ≠ 0 := (bl_metric (s n.1)).det_ne
  refine cd_clm fun v => ?_
  have hv := contDiffAt_const (𝕜 := ℝ) (n := m) (c := v.1) (x := n.1)
  have a := radV_on (m := m) n
  have h i := (cd_christL hg hd i).clm_apply (contDiffAt_const (c := v))
  have r := (a.dotProduct (hv.matrix_mulVec a)).div_const 6
  have b : ContDiffAt ℝ m (fun z => bendL (s z) (g z) v) n.1 :=
    cd_cut (incl_on n)
      ((ContDiffAt.sum fun i _ => (contDiffAt_pi.mp a i).fun_smul (h i)).add
        (contDiffAt_const.fun_smul (hv.sub (r.fun_smul (gam_on n)))))
  have c : ContDiffAt ℝ m (fun z => gaugeL (g z) v) n.1 :=
    hg.fst.matrix_mulVec (contDiffAt_pi.mpr fun i => cd_pair (hg.fst.matrix_inv hd) (h i))
  exact b.prodMk c

theorem hinge_trace [Kerr.BLTheory] {n : S2} {h : V 4 → M₄}
    (hh : DifferentiableAt ℝ h (pt n)) :
    hinge n (jet h (pt n)) = (bend h n, B h (pt n)) := by
  have hg := (bl_metric n).contDiffAt.differentiableAt (by decide)
  simp only [bend, B, EE.Spot.linChrist, dm hg, dm hh]
  rfl

/-! ## Upper rows -/

theorem kill_linear (x) : IsLinearMap ℝ (kill · x) where
  map_add := by intros; simp only [kill, Pi.add_apply, sp_add, add_cross3, tx_add]
  map_smul := by
    intros; simp only [kill, Pi.smul_apply, sp_smul, smul_cross3, smul_eq_mul, tx_smul]

theorem kill_cd (c) : ContDiff ℝ m (kill c) := by
  let A := clm (cross3 (sp c)) {
    map_add := cross3_add _
    map_smul := fun _ _ => cross3_smul _ _ _
  }
  exact contDiff_const.tx (A.contDiff.comp contDiff_sp)

theorem post_linear (n) : IsLinearMap ℝ (post · n) where
  map_add := by intros; simp only [post, (kill_linear _).map_add, Matrix.mulVec_add]
  map_smul := by intros; simp only [post, (kill_linear _).map_smul, Matrix.mulVec_smul]

theorem post_on (c) : On m (post c) :=
  fun n => (gam_on n).matrix_mulVec ((kill_cd c).contDiffAt.comp _ (pt_on n))

abbrev Rung := ℝ × V 4

def high : (k : Rank) → S2 → ((J k.R × Aux) →L[ℝ] Rung)
  | .v, _ => 0
  | .m, n => clm (fun p =>
      (tr n (hinge n p.1).1, (hinge n p.1).2 - post p.2.2.2 n)) {
    map_add := by
      intros
      simp only [Prod.fst_add, Prod.snd_add, map_add, (tr_linear n).map_add,
        (post_linear n).map_add, add_sub_add_comm]; rfl
    map_smul := by
      intros
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, (tr_linear n).map_smul,
        (post_linear n).map_smul, ← smul_sub]; rfl
  }

theorem high_on [Kerr.BLTheory] (k) : On m (high k) := by
  cases k with
  | v => exact fun _ => contDiffAt_const
  | m =>
    refine fun n => cd_clm fun p => ?_
    have a := (hinge_on (m := m) n).clm_apply (contDiffAt_const (c := p.1))
    exact (cd_tr (incl_on n) a.fst).prodMk (a.snd.sub (post_on _ n))

theorem high_zero (n : S2) (v : J M₄) :
    high .m n (v, 0) = (tr n (hinge n v).1, (hinge n v).2) := by
  change (_, _ - post 0 n) = _
  rw [(post_linear n).map_zero, sub_zero]

/-! ## Scalar rows -/

def accent : (k : Rank) → S2 → (J k.R →L[ℝ] Aux)
  | .v, _ => 0
  | .m, n => clm (fun v =>
    ((hinge n v).1 0 0, ((hinge n v).1 *ᵥ axis (pt n)) 0,
      fun i => radV n ⬝ᵥ (v.1 *ᵥ kill (Pi.single i 1) (pt n)))) {
    map_add := by
      intros
      simp only [map_add, Prod.fst_add, Matrix.add_mulVec, dotProduct_add]; rfl
    map_smul := by
      intros
      simp only [map_smul, Prod.smul_fst, Matrix.smul_mulVec, dotProduct_smul]; rfl
  }

theorem accent_on [Kerr.BLTheory] (k) : On m (accent k) := by
  cases k with
  | v => exact fun _ => contDiffAt_const
  | m =>
    refine fun n => cd_clm fun v => ?_
    have b := ((hinge_on (m := m) n).clm_apply (contDiffAt_const (c := v))).fst
    have t := b.matrix_mulVec (contDiff_axis.contDiffAt.comp _ (pt_on n))
    exact (b.matrix_elem _ _).prodMk ((contDiffAt_pi.mp t _).prodMk
      (contDiffAt_pi.mpr fun i => (radV_on n).dotProduct
        (contDiffAt_const.matrix_mulVec ((kill_cd _).contDiffAt.comp _ (pt_on n)))))

def offset : Rank → (Aux →L[ℝ] Aux)
  | .v => .id ℝ _
  | .m => 0

/-! ## Evaluating the rows -/

section
open MeasureTheory

variable [Kerr.BLTheory] {k : Rank} {R : ℝ} {u v : V 4 → k.R} {a b : Aux}

omit [Kerr.BLTheory] in
theorem bc_low (n : S2) :
    (bc k u a).1 n = low k n (u (pt n), a) := by cases k <;> rfl

def upper {k : Rank} (d : Door k) (n : S2) : Rung := (d.2.1 n, d.2.2.1 n)

theorem bc_upper {n} (hu : DifferentiableAt ℝ u (pt n)) :
    upper (bc k u a) n = high k n (jet u (pt n), a) := by
  cases k with
  | v => rfl
  | m =>
    change _ = (tr n (hinge n (jet u (pt n))).1, (hinge n (jet u (pt n))).2 - _)
    rw [hinge_trace hu]; rfl

omit [Kerr.BLTheory] in
theorem df (hR : GoodR R) (hu : SWeak k R u) (n) :
    DifferentiableAt ℝ u (pt n) :=
  (hu.cd _ (pt_mem hR n)).differentiableAt (by decide)

omit [Kerr.BLTheory] in
theorem jet_on {d} (hR : GoodR R) (hu : SRegular k d R u) (hm : m+1 ≤ d) :
    On m (fun n => jet u (pt n)) :=
  fun n => (cd_jet (hu.cd _ (pt_mem hR (sph.toSph n.1))) hm).comp n.1 (pt_on n)

def beat (k : Rank) (u : V 4 → k.R) (n : S2) : Aux :=
  accent k n (jet u (pt n))

theorem beat_cts (hR : GoodR R) (hu : SWeak k R u) :
    Continuous (beat k u) :=
  (accent_on (m := 1) k).continuous.clm_apply
    (jet_on (m := 1) hR hu (by decide)).continuous

theorem beat_int (hR : GoodR R) (hu : SWeak k R u) :
    Integrable (beat k u) area2 :=
  (beat_cts hR hu).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem bc_aux (hR : GoodR R) (hu : SWeak k R u) :
    (bc k u a).2.2.2 = offset k a + ∫ n, beat k u n ∂area2 := by
  cases k with
  | v =>
    change a = a + ∫ _ : S2, (0 : Aux) ∂area2
    rw [integral_zero, add_zero]
  | m =>
    have h := beat_int hR hu
    change _ = 0 + ∫ n, beat _ u n ∂area2
    rw [zero_add]
    refine Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_))
    · rw [fst_integral h]
      apply integral_congr_ae
      refine Eventually.of_forall fun n => ?_
      change bend u n 0 0 = (hinge n (jet u (pt n))).1 0 0
      rw [hinge_trace (df hR hu n)]
    · rw [snd_integral h, fst_integral h.snd]
      apply integral_congr_ae
      refine Eventually.of_forall fun n => ?_
      change (bend u n *ᵥ axis (pt n)) 0 = ((hinge n (jet u (pt n))).1 *ᵥ _) 0
      rw [hinge_trace (df hR hu n)]
    · rw [snd_integral h, snd_integral h.snd]
      exact (ContinuousLinearMap.proj i : V 4 →L[ℝ] ℝ).integral_comp_comm h.snd.snd

omit [Kerr.BLTheory] in
theorem door_ext {d e : Door k} (h : ∀ n, d.1 n = e.1 n)
    (h' : ∀ n, upper d n = upper e n) (ha : d.2.2.2 = e.2.2.2) :
    d = e :=
  Prod.ext (funext h) (Prod.ext (funext fun n => congrArg Prod.fst (h' n))
    (Prod.ext (funext fun n => congrArg Prod.snd (h' n)) ha))

theorem bc_sum (hR : GoodR R) (hu : SWeak k R u) (hv : SWeak k R v) :
    bc k (u+v) (a+b) = bc k u a + bc k v b := by
  refine door_ext (fun n => ?_) (fun n => ?_) ?_
  · rw [bc_low, Prod.fst_add, Pi.add_apply, Pi.add_apply, bc_low, bc_low, ← map_add]; rfl
  · change _ = upper (bc k u a) n + upper (bc k v b) n
    rw [bc_upper (df hR (hu.add hv) n), bc_upper (df hR hu n), bc_upper (df hR hv n),
      jet_add (df hR hu n) (df hR hv n), ← map_add]; rfl
  · have e n : beat k (u+v) n = beat k u n + beat k v n := by
      rw [beat, jet_add (df hR hu n) (df hR hv n), map_add]; rfl
    simp only [Prod.snd_add, bc_aux hR (hu.add hv), bc_aux hR hu, bc_aux hR hv, e]
    rw [integral_add (beat_int hR hu) (beat_int hR hv), map_add, add_add_add_comm]

theorem bc_scale (hR : GoodR R) (hu : SWeak k R u) (c : ℝ) :
    bc k (c • u) (c • a) = c • bc k u a := by
  refine door_ext (fun n => ?_) (fun n => ?_) ?_
  · rw [bc_low, Prod.smul_fst, Pi.smul_apply, Pi.smul_apply, bc_low, ← map_smul]; rfl
  · change _ = c • upper (bc k u a) n
    rw [bc_upper (df hR (hu.smul c) n), bc_upper (df hR hu n), jet_smul, ← map_smul]; rfl
  · have e n : beat k (c • u) n = c • beat k u n := by
      rw [beat, jet_smul, map_smul]; rfl
    simp only [Prod.smul_snd, bc_aux hR (hu.smul c), bc_aux hR hu, e]
    rw [integral_smul, map_smul, smul_add]

theorem bc_eq (hR : GoodR R) (hu : SWeak k R u) (hv : SWeak k R v)
    (h : Set.EqOn u v (screenDom R)) :
    bc k u a = bc k v a := by
  have e n : jet u (pt n) = jet v (pt n) := by
    have p := pt_mem hR n
    refine Prod.ext (h p) (funext fun i => ?_)
    have s := uniqueDiffOn_screenDom hR _ p
    change pd i u _ = pd i v _
    rw [← pdWithin_eq_pd s (df hR hu n), ← pdWithin_eq_pd s (df hR hv n)]
    rw [pdWithin, pdWithin, fderivWithin_congr h (h p)]
  refine door_ext (fun n => ?_) (fun n => ?_) ?_
  · rw [bc_low, bc_low, h (pt_mem hR n)]
  · rw [bc_upper (df hR hu n), bc_upper (df hR hv n), e]
  · rw [bc_aux hR hu, bc_aux hR hv]; simp only [beat, e]

theorem polished (hR : GoodR R) (hu : SOK k R u) : Polished (bc k u a) := by
  have w : SWeak k R u := hu.of_le (by decide)
  have j := jet_on (m := ∞) hR hu (by simp)
  have t : On ∞ (upper (bc k u a)) := by
    intro n
    simp only [bc_upper (df hR w _)]
    exact (high_on k n).clm_apply ((j n).prodMk contDiffAt_const)
  refine ⟨?_, fun n => (t n).fst, fun n => (t n).snd⟩
  intro n
  simp only [Function.comp_def, bc_low]
  exact (low_on k n).clm_apply ((j n).fst.prodMk contDiffAt_const)

end

/-! ## Data -/

variable {k : Rank}

private theorem ok_zero (k) : OK k 0 := by
  refine ⟨fun _ => contDiffAt_const, fun _ => contDiffAt_const, fun _ => contDiffAt_const, ?_⟩
  cases k with
  | v => exact ⟨fun _ => (Matrix.mulVec_zero parityM).symm, rfl, rfl⟩
  | m =>
    refine ⟨fun _ => ?_, fun n => ⟨Matrix.isSymm_zero, (tf_linear n).map_zero⟩,
      fun _ => rfl, fun _ => (Matrix.mulVec_zero parityM).symm⟩
    change 0 = _ * 0 * _
    rw [mul_zero, zero_mul]

private theorem ok_add {d e : Door k} (hd : OK k d) (he : OK k e) : OK k (d+e) := by
  refine ⟨fun n => (hd.1 n).add (he.1 n), fun n => (hd.2.1 n).add (he.2.1 n),
    fun n => (hd.2.2.1 n).add (he.2.2.1 n), ?_⟩
  have h := hd.2.2.2
  have i := he.2.2.2
  cases k <;> simp only [Plausible, Pi.add_apply] at *
  case v =>
    simp [h.1, i.1, Matrix.mulVec_add, h.2.1, i.2.1, h.2.2, i.2.2]
  case m =>
    refine ⟨fun _ => ?_, fun n => ⟨(h.2.1 n).1.add (i.2.1 n).1, ?_⟩, fun _ => ?_, fun _ => ?_⟩
    · rw [h.1, i.1, mul_add, add_mul]
    · rw [(tf_linear n).map_add, (h.2.1 n).2, (i.2.1 n).2]
    · rw [h.2.2.1, i.2.2.1]
    · rw [h.2.2.2, i.2.2.2, Matrix.mulVec_add]

private theorem ok_smul {d : Door k} (hd : OK k d) (c : ℝ) : OK k (c • d) := by
  refine ⟨fun n => (contDiffAt_const (c := c)).fun_smul (hd.1 n),
    fun n => (contDiffAt_const (c := c)).fun_smul (hd.2.1 n),
    fun n => (contDiffAt_const (c := c)).fun_smul (hd.2.2.1 n), ?_⟩
  have h := hd.2.2.2
  cases k <;> simp only [Plausible, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply] at *
  case v =>
    simp [h.1, Matrix.mulVec_smul, h.2.1, h.2.2]
  case m =>
    refine ⟨fun _ => ?_, fun n => ⟨(h.2.1 n).1.smul c, ?_⟩, fun _ => ?_, fun _ => ?_⟩
    · rw [h.1, mul_smul_comm, smul_mul_assoc]
    · rw [(tf_linear n).map_smul, (h.2.1 n).2]
    · rw [h.2.2.1]
    · rw [h.2.2.2, Matrix.mulVec_smul]

variable {u v : S2 → E} {j : ℕ} {α C C' : ℝ}

theorem norm_mono (h : NormLE j α C u) (e : C ≤ C') :
    NormLE j α C' u := by
  intro i hi d n
  exact ⟨(h i hi n).1.trans e, fun p =>
    ((h i hi n).2 p).trans (mul_le_mul_of_nonneg_right e (by positivity))⟩

theorem finite (i : ℕ) : (i : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤)

theorem norm_add (h : NormLE j α C u) (h' : NormLE j α C' v) (hu : Smooth u) (hv : Smooth v) :
    NormLE j α (C+C') (u+v) := by
  intro i hi d n
  have e (p : S2) : d p.1 =
      iteratedFDeriv ℝ i (u ∘ sph.toSph) p.1 + iteratedFDeriv ℝ i (v ∘ sph.toSph) p.1 :=
    iteratedFDeriv_add_apply ((hu p).of_le (finite i)) ((hv p).of_le (finite i))
  rw [e]
  refine ⟨(norm_add_le ..).trans (add_le_add (h i hi n).1 (h' i hi n).1), fun p => ?_⟩
  rw [e, add_sub_add_comm, add_mul]
  exact (norm_add_le ..).trans (add_le_add ((h i hi n).2 p) ((h' i hi n).2 p))

theorem scale_le (h : NormLE j α C u) (hu : Smooth u) (c : ℝ) :
    NormLE j α (|c| * C) (c • u) := by
  intro i hi d n
  have e (p : S2) : d p.1 = c • iteratedFDeriv ℝ i (u ∘ sph.toSph) p.1 :=
    iteratedFDeriv_const_smul_apply ((hu p).of_le (finite i))
  rw [e, norm_smul, Real.norm_eq_abs]
  refine ⟨mul_le_mul_of_nonneg_left (h i hi n).1 (abs_nonneg c), fun p => ?_⟩
  rw [e, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h i hi n).2 p) (abs_nonneg c)

theorem zero_le' : NormLE j α 0 (0 : S2 → E) := by
  intro i _ d n
  have e : d = 0 := iteratedFDeriv_zero
  simp [e]

theorem holder_exists {s : Set D} (hs : IsCompact s) {f : D → E}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (ha : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C, ∀ x ∈ s, ‖f x‖ ≤ C ∧ ∀ y ∈ s, ‖f x - f y‖ ≤ C * ‖x-y‖ ^ α := by
  obtain ⟨C, h⟩ := hs.exists_bound_of_continuousOn (fun x hx =>
    (hf x hx).continuousAt.continuousWithinAt)
  have l : LocallyLipschitzOn s f := by
    intro x hx
    obtain ⟨B, t, ht, hb⟩ := (hf x hx).exists_lipschitzOnWith
    exact ⟨B, t, mem_nhdsWithin_of_mem_nhds ht, hb⟩
  obtain ⟨B, t⟩ := l.exists_lipschitzOnWith_of_compact hs
  refine ⟨max B (C+C), fun x hx => ?_⟩
  have hC := (norm_nonneg _).trans (h x hx)
  refine ⟨((h x hx).trans (le_add_of_nonneg_right hC)).trans (le_max_right _ _), fun y hy => ?_⟩
  rcases le_total ‖x-y‖ 1 with he | he
  · have g := t.dist_le_mul x hx y hy
    rw [dist_eq_norm_sub, dist_eq_norm_sub] at g
    exact g.trans (mul_le_mul_of_nonneg (le_max_left ..)
      (Real.self_le_rpow_of_le_one (by positivity) he ha.2) (by positivity) (by positivity))
  · calc
      _ ≤ C+C := (norm_sub_le ..).trans (add_le_add (h x hx) (h y hy))
      _ ≤ _ := (le_max_right (B:ℝ) _).trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow he ha.1))

theorem norm_exists (hu : Smooth u) (ha : Goodα α) (j : ℕ) : ∃ C, NormLE j α C u := by
  let f i := iteratedFDeriv ℝ i (u ∘ sph.toSph)
  let s := Set.range (fun n : S2 => n.1)
  have hs : IsCompact s := isCompact_range sph.isometry_incl.continuous
  have g i : ∀ x ∈ s, ContDiffAt ℝ 1 (f i) x := by
    rintro _ ⟨n, rfl⟩
    exact (hu n).iteratedFDeriv_right (by exact_mod_cast finite (1+i))
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.1.le, ha.2.trans (by norm_num)⟩
  choose C h using fun i => holder_exists hs (g i) hα
  obtain ⟨B, hB⟩ := ((Set.finite_Iic j).image C).bddAbove
  refine ⟨B, ?_⟩
  intro i hi d n
  have e : C i ≤ B := hB ⟨i, hi, rfl⟩
  have z := h i n.1 ⟨n, rfl⟩
  exact ⟨z.1.trans e, fun p =>
    (z.2 _ ⟨p, rfl⟩).trans (mul_le_mul_of_nonneg_right e (by positivity))⟩

/-! ## Assembly -/

variable [Kerr.BLTheory]

private theorem hinge_add {h g : V 4 → M₄} {n : S2}
    (hh : DifferentiableAt ℝ h (pt n)) (hg : DifferentiableAt ℝ g (pt n)) :
    (bend (h+g) n, B (h+g) (pt n)) =
      (bend h n, B h (pt n)) + (bend g n, B g (pt n)) := by
  rw [← hinge_trace (hh.add hg), jet_add hh hg, map_add, hinge_trace hh, hinge_trace hg]

private theorem hinge_smul {h : V 4 → M₄} {n : S2}
    (hh : DifferentiableAt ℝ h (pt n)) (c : ℝ) :
    (bend (c • h) n, B (c • h) (pt n)) =
      c • (bend h n, B h (pt n)) := by
  rw [← hinge_trace (hh.const_smul c), jet_smul, map_smul, hinge_trace hh]

theorem boundaryAlgebra : BoundaryAlgebra where
  proj := projections
  kin_add h g l v s t := by
    funext n
    exact (low .m n).map_add (h (pt n), l, v, 0) (g (pt n), s, t, 0)
  kin_smul h c l v := by
    funext n
    exact (low .m n).map_smul c (h (pt n), l, v, 0)
  trace_exists := ⟨hinge, hinge_on, fun _ _ => hinge_trace⟩
  B_add hh hg := congrArg Prod.snd (hinge_add hh hg)
  B_smul hh c := congrArg Prod.snd (hinge_smul hh c)
  bend_add hh hg := congrArg Prod.fst (hinge_add hh hg)
  bend_smul hh c := congrArg Prod.fst (hinge_smul hh c)
  bc_add hR hu hv _ _ := bc_sum hR hu hv
  bc_smul hR hu _ := bc_scale hR hu
  bc_polished hR hu _ := polished hR hu
  bc_congr hR hu hv h _ := bc_eq hR hu hv h

  ok_zero := ok_zero
  ok_add := ok_add
  ok_smul := ok_smul
  bound_mono h e :=
    ⟨norm_mono h.1 e, norm_mono h.2.1 e, norm_mono h.2.2.1 e, h.2.2.2.trans e⟩
  bound_add h i u v := ⟨norm_add h.1 i.1 u.1 v.1, norm_add h.2.1 i.2.1 u.2.1 v.2.1,
    norm_add h.2.2.1 i.2.2.1 u.2.2 v.2.2, (norm_add_le ..).trans (add_le_add h.2.2.2 i.2.2.2)⟩
  bound_smul h u c := by
    refine ⟨scale_le h.1 u.1 c, scale_le h.2.1 u.2.1 c, scale_le h.2.2.1 u.2.2 c, ?_⟩
    simp only [Prod.smul_snd, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h.2.2.2 (abs_nonneg c)
  bound_zero _ _ := ⟨zero_le', zero_le', zero_le', (norm_zero).le⟩
  exists_bound {k α d} h ha := by
    obtain ⟨C, t⟩ := norm_exists h.1 ha 2
    obtain ⟨D, r⟩ := norm_exists h.2.1 ha 1
    obtain ⟨E, s⟩ := norm_exists h.2.2 ha 1
    refine ⟨max C (max D (max E ‖d.2.2.2‖)), norm_mono t ?_, norm_mono r ?_, norm_mono s ?_, ?_⟩
    all_goals simp

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Face.Frame.boundaryAlgebra

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Face.Frame
