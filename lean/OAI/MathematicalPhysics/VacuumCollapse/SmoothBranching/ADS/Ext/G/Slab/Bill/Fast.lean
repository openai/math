module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Masks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Ellipse

/-!
# Fast coercivity

Mask a putative low-energy phase. We have already compared the energies
and constraints. Now compare the gauge expressions; apply positivity
in each model to conclude fast coercivity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Ultra Filter MeasureTheory Topology
open Cal (SmoothNear)
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Aligning the gauge expressions -/

section
variable {u : FieldPair} {x : X3}

theorem check_blank (e : u =ᶠ[𝓝 x] 0) (m f) : checkP m f u x = 0 := by
  have t : tf 0 = 0 := by simpa using tf_smul 0 0
  have k : (fun y => ((f y)^4)⁻¹ • tf (u y).1) =ᶠ[𝓝 x] fun _ => 0 :=
    e.mono fun _ h => by simp [h,t]
  simp [checkP,e.eq_of_nhds]
  funext i; simp [divW,e.eq_of_nhds,t,D_congr k,D_const]

theorem size_blank {U} {y : Smearing} (h : Test U y) (e : x ∉ U) (m) :
    size2 m y x = 0 := by
  rw [size2,hblank m (h.off e),h.der.der.eq_zero e]
  simp

open scoped Real in
private theorem mask_true_nn (m x) : 0 ≤ mask m true x := by
  refine mul_nonneg (Real.smoothTransition.nonneg _) (Real.cos_nonneg_of_mem_Icc ?_)
  exact ⟨by nlinarith [Real.pi_pos,Real.smoothTransition.nonneg (blend m x)],
    by nlinarith [Real.pi_pos,Real.smoothTransition.le_one (blend m x)]⟩

end

def pit : Set X3 := {x | rad x < 3}
variable {d : Hy Data} {p : Hy Params} {m : Hy ℝ} {x : Hy X3}
variable {u : Hy FieldPair} {y : Hy Smearing}

theorem Rhythm.size2 {ρ} {n : Hy ℝ} (k : Rhythm ρ m n x) (y : Hy Smearing) :
    size2 n y x ≲ size2 m y x := by
  have h := (k.hval (Drift.self_norm (Slab.hval m y x))).right.big
  have v := size_info y k.left
  change (ℓ n x)⁻¹ * ‖Slab.hval n y x‖ + ‖D (D y) x‖ ≲ Slab.size2 m y x
  ugrow [h,v,k.tempo.right.big_real]

namespace FineMass
variable (h : FineMass m)
include h

theorem bound : m ≲ 1 := by ugrow [h.tiny]

theorem fit : Ev (pit ⊆ ball m) :=
  (fitting h.tiny 3).mono fun a x b => a (show rad x ≤ 3 from le_of_lt b)

theorem small_pit (e : Ev (x ∈ pit)) : R x ≲ 1 := by
  have p : rad x ≲ 1 := by
    ugrow [show Ev (rad x < 3) from e, show Ev (0 ≤ rad x) from .of_forall (Real.sqrt_nonneg _)]
  exact (central_bound h.tiny p).2.1.1

theorem tune_pit (e : Ev (x ∈ pit)) : Tuning m 0 ψ ψ x :=
  tune_af h.bound (by ugrow [h.tiny,h.small_pit e])

theorem pit_size (k : Ev (Test pit y)) : size2 m y x ≐ size2 0 y x := by
  rcases caseEv (x ∈ pit) with e | e
  · have r := (h.tune_pit e).toRhythm
    ugrow [r.symm.size2 y,r.size2 y]
  have p (n : Hy ℝ) : Ev (size2 n y x = 0) := by
    filter_upwards [k,e] with _ a b using size_blank a b _
  ugrow [p m,p 0]

theorem y_test (k : Ev (Test pit y)) : Ev (Test (ball m) y) := by
  filter_upwards [k,h.fit] with _ p q using p.mono q

theorem pit_cost (k : Ev (Test pit y)) : cost 0 y ≲ cost m y := by
  apply Pool.ltwo
  pool_with [cost_pool (h.y_test k)]
  intro x w a
  ugrow [a,h.pit_size (x:=x) k]

theorem inside (k : Ev (Test pit y)) : inside2 m y ≲ inside2 0 y := by
  classical
  unfold inside2
  have i : Ev (Integrable (fun x => ‖fill.indicator (size2 0 y) x‖^2)) := by
    filter_upwards [k] with _ p
    have c := size2_cont (p.mono (fun _ _ => ball_zero _))
    have g := ((c.norm.pow 2).continuousOn.integrableOn_compact fill_compact
      (μ:=volume)).integrable_indicator fill_compact.measurableSet
    refine g.congr (.of_forall fun x => ?_)
    by_cases e : x ∈ fill <;> simp [e]
  apply Pool.ltwo
  pool_with [Pool.ltwo_bound i]
  intro x w a
  refine Bound.trans ?_ a
  rcases caseEv (x ∈ fill) with e | e
  · have p (n : Hy ℝ) : Ev (fill.indicator (size2 n y) x = size2 n y x) :=
      e.mono fun j => Set.indicator_of_mem j _
    ugrow [p m,p 0,h.pit_size (x:=x) k]
  ugrow [show Ev (fill.indicator (size2 m y) x = 0) from
    e.mono fun j => Set.indicator_of_notMem j _]

theorem normal_elliptic (k : Ev (Test pit y)) : Ev (Test pit (elliptic m y)) := by
  filter_upwards [k,h.fit] with _ a b using test_elliptic b a

theorem corner (k : Ev (Test pit y)) (c : cost m y ≲ 1) :
    Crumb (elliptic m y - elliptic 0 y) := by
  apply drift_of_region (U:=pit)
  · filter_upwards [k,h.normal_elliptic k] with _ a b
    exact b.sub' (test_elliptic (fun _ _ => ball_zero _) a)
  pool_with [antenna_pool (h.y_test k)]
  intro x w z e
  refine ((h.tune_pit e).elliptic (test_near k x)
    ((z (h.tune_pit e).left).trans ?_)).gap
  ugrow [c,show Ev (1 ≤ R x) by exact .of_forall (one_le_R _)]

theorem corner_off (e : Ev (x ∈ pit)) : Ev (mask m false x = 0) := by
  rcases caseEv (x ∈ tsupport (mask m false)) with i | i
  · ugrow [h.outer i,h.small_pit e]
  exact i.mono fun p => image_eq_zero_of_notMem_tsupport p

theorem corner_on (e : Ev (x ∈ pit)) (a : Ev (x ∈ exterior m)) :
    Ev (mask m true x = 1) := by
  filter_upwards [a,h.corner_off e] with _ g b
  have v := mask_sum g
  rw [b] at v
  nlinarith [mask_true_nn m x]

theorem tune_mask (a : Ev (x ∈ ball m)) {i} (b : Ev (x ∈ tsupport (mask m i))) :
    Tuning m (massOf m i) ψ (weightOf i) x := by
  cases i
  · exact tune_hyp h.bound a (h.outer b)
  · exact tune_af h.bound (h.inner b)

end FineMass

def sideP (m : ℝ) (i) (u : FieldPair) :=
  checkP (massOf m i) (weightOf i) (coverY m i u)

theorem mask_light (m : Hy ℝ) (i) (x : Hy X3) : Light 1 (mask m i x) := by
  apply Drift.of_real
  unfold mask
  ugrow [FineMass.gate_price x,FineMass.pitch_price m i x]

namespace Rehearsal
variable (h : Rehearsal d p u)
include h

theorem side_gauge (i) :
    Crumb (sideP d.m i u - veil (mask d.m i) (gauge d.m u)) := by
  pool_with [h.pocket,h.off_stage,h.off_cover i]
  intro x w a b c
  by_cases e : Ev (x ∈ tsupport (mask d.m i))
  swap
  · refine Drift.zero.via ?_
    filter_upwards [(caseEv _).resolve_left e] with _ k
    rw [Pi.sub_apply,sideP,coverY,check_blank (veil_off k),veil,image_eq_zero_of_notMem_tsupport k,
      zero_smul,sub_zero]
  rcases caseEv (x ∈ ball d.m) with g | g
  swap
  · refine Drift.zero.via ?_
    filter_upwards [h.test,g] with _ p q
    have r : coverY d.m i u =ᶠ[𝓝 x] 0 := by
      filter_upwards [p.off q] with _ j
      simp [coverY,veil,j]
    have z : gauge d.m u x = 0 := check_blank (p.off q) _ _
    rw [Pi.sub_apply,sideP,check_blank r,veil,z,smul_zero,sub_zero]
  refine ((h.fine.tune_mask g e).check_scaled (pair_near h.test _) (pair_near (h.test_cover i) _)
    (d:=mask d.m i x) ?_).symm.gap
  rcases caseEv (x ∈ exterior d.m) with f | f
  · exact h.fine.y_echo (pair_near h.test _) f a i
  · exact .dust (((mask_light ..).scale (b f)).to (by ugrow [])) (c f)

variable (v : Ev (Test pit y)) (c : cost d.m y ≲ 1)
variable (D : Crumb (gauge d.m u - elliptic d.m y))
include D

theorem side_elliptic (i) :
    Crumb (sideP d.m i u - veil (mask d.m i) (elliptic d.m y)) := by
  pool_with [h.side_gauge i,D]
  intro x w a b
  refine (a.add (((mask_light d.m i x).scale b).to (by ugrow []))).via ?_
  exact .of_forall (by simp [veil,smul_sub])

include v

theorem hyp_gauge : Crumb (sideP d.m false u) := by
  refine (h.side_elliptic D false).mono fun x _ a => a.via ?_
  rcases caseEv (x ∈ pit) with e | e
  · filter_upwards [h.fine.corner_off e] with _ k
    simp [veil,k]
  · filter_upwards [h.fine.normal_elliptic v,e] with _ p b
    simp [veil,p.eq_zero b]

include c

theorem af_gauge : Crumb (sideP d.m true u - elliptic 0 y) := by
  pool_with [h.side_elliptic D true,h.off_stage,D,h.fine.corner v c]
  intro x w a b n z
  suffices j : Dust w (mask d.m true x • elliptic d.m y x - elliptic d.m y x) by
    refine ((a.add j).add z).via ?_
    exact .of_forall (by simp [veil])
  rcases caseEv (x ∈ pit) with e | e
  swap
  · refine Drift.zero.via ?_
    filter_upwards [h.fine.normal_elliptic v,e] with _ k j
    simp [k.eq_zero j]
  rcases caseEv (x ∈ exterior d.m) with g | g
  · exact Drift.zero.via ((h.fine.corner_on e g).mono fun p => by simp [p])
  have m := (b g).smaller (gauge_bound h.fine.bound (h.fine.tune_pit e).left
    (h.test.mono fun k => k.toTest))
  have q : Dust w (elliptic d.m y x) := (m.sub n).via (.of_forall (by simp))
  exact (((mask_light ..).scale q).to (by ugrow [])).sub q

end Rehearsal

/-! ## Hyperbolic coercivity

The scalar constraint tested on the trace gives smallness of the
trace: by `Hyper.credit` the tracefree part of the input pairs to
little in this test (when the gauge expression is small), and the
pure-trace contribution is elliptic. We can thus discard the trace
and apply `Hyper.bound`.
-/

namespace Hyper

def readL : M3 →L[ℝ] Smear := LinearMap.toContinuousLinearMap
  { toFun := fun a => (-2*a.trace/3,0)
    map_add' := by intros; simp; ring
    map_smul' := by intros; simp; ring }

def writeL : Smear →L[ℝ] M3 := LinearMap.toContinuousLinearMap
  { toFun := fun a => (-a.1/2) • (1:M3)
    map_add' := by intros; rw [← add_smul,Prod.fst_add]; congr 1; ring
    map_smul' := by intros; simp only [Prod.smul_fst,smul_eq_mul,RingHom.id_apply,smul_smul]; congr 1; ring }

def ribbon (u : FieldPair) : Smearing := fun x => readL (u x).1
def hem (u : FieldPair) : FieldPair := fun x => (writeL (ribbon u x),0)
def cut (u : FieldPair) := u - hem u

section
variable {m : ℝ} {U : Set X3} {u : FieldPair}

theorem ribbon_test (h : PairTest U u) : Test U (ribbon u) :=
  ((Stencil.of_test h.toTest.fst).clm readL).test

theorem hem_test (h : PairTest U u) : PairTest U (hem u) :=
  ⟨((Stencil.of_test (ribbon_test h)).clm writeL).test.prod Test.zero,
    fun x => ⟨show Matrix.IsSymm ((-(ribbon u x).1/2) • (1:M3)) from Matrix.isSymm_one.smul _,
      Matrix.isSymm_zero⟩⟩

theorem cut_test (h : PairTest U u) : PairTest U (cut u) :=
  PairTest.domain.sub h (hem_test h)

theorem cut_tf {x} (h : (u x).1.IsSymm) : (cut u x).1 = tf (u x).1 := by
  change (u x).1 - (-(-2 * (u x).1.trace/3)/2) • 1 = _
  ext i j
  simp [tf,Matrix.one_apply,h.apply i j]; split <;> ring

theorem cut_thin (h : PairTest U u) (x) : Thin (metricPart (cut u)) x := by
  have k := cut_test h
  exact ⟨⟨test_point k.toTest.fst _,.of_forall fun y => (k.sym y).1⟩,
    .of_forall fun y => by rw [metricPart,cut_tf (h.sym y).1,tf_trace]⟩

theorem cut_gauge (h : PairTest U u) (m) :
    gaugeOne m (cut u) = gaugeOne m u := by
  have a (x) : tf (cut u x).1 = tf (u x).1 := by rw [cut_tf (h.sym x).1,tf_twice]
  have c (x) : (cut u x).2 = (u x).2 := sub_zero _
  funext x; simp only [gaugeOne, checkP,a,c]

theorem d_ribbon (h : PairTest U u) (x) :
    D (ribbon u) x = fun i => readL (D (metricPart u) x i) :=
  ((Stencil.of_global Set.univ h.toTest.fst.smooth).clm readL).eval (Set.mem_univ x)

theorem hem_lift (h : PairTest U u) (m) :
    lifted m (fun _ => 1) (ribbon u) = hem u := by
  funext x
  rw [lifted, hem]
  have k : strainArg m 2 (ribbon u) x = 0 := by
    ext i j
    rw [strainArg,Matrix.of_apply,d_ribbon h]
    change 0 + _ * 0 = 0
    simp
  have z : tf 0 = 0 := by simpa using tf_smul 0 0
  simp only [strain_eq,k,z,smul_zero,one_pow,neg_mul,one_mul]
  rfl

theorem h_ribbon (h : PairTest U u) (m x) :
    hval m (ribbon u) x =
      (readL (yval m u x).1, fun i => readL ((yval m u x).2.1 i)) := by
  rw [hval,d_ribbon h]
  simp only [yval,map_smul]; rfl

theorem y_hem (h : PairTest U u) (m x) :
    yval m (hem u) x =
      (writeL (hval m (ribbon u) x).1, fun i => writeL ((hval m (ribbon u) x).2 i),0) := by
  have a : D (fun x => (hem u x).1) x = fun i => writeL (D (ribbon u) x i) :=
    ((Stencil.of_global Set.univ (ribbon_test h).smooth).clm writeL).eval (Set.mem_univ x)
  rw [yval,a]; simp only [hval,map_smul]; rfl

theorem y_cut (h : PairTest U u) (m x) :
    yval m (cut u) x = yval m u x - yval m (hem u) x :=
  congrFun ((line_yval m _).sub h.toTest (hem_test h).toTest) x

variable (h : PairTest (exterior m) u)
include h

def complaint (m t : ℝ) (u : FieldPair) :=
  book (exterior m) ((hyp m).credit t u (ribbon u))

def scar (m : ℝ) (u : FieldPair) (x : X3) :=
  2 * ((gaugeOne m u x).2 ⬝ᵥ (fun i => (D (ribbon u) x i).1))

theorem trace_eq (t : ℝ) :
    complaint m t u = book (ball m) (scar m u) + lRaw m (ribbon u) (ribbon u) := by
  have r := ribbon_test h
  have c : book (exterior m) ((hyp m).credit t (cut u) (ribbon u)) =
      book (ball m) (scar m u) := by
    rw [← book_narrow (exterior_sub m) (fun _ _ e => credit_right (r.off e) _ _ _),
      credit (.of_test (ball_open m) ((cut_test h).mono (exterior_sub m)).toTest)
        (fun _ _ => cut_thin h _) (fun _ _ => test_point r _) (fun _ => rfl),
      cut_gauge h]
    rfl
  rw [← c,lRaw,←test_book (test_lDensity (exterior_sub m) r r)]
  rw [← sub_eq_zero]
  apply Eq.trans _ (in_tune false t (r.full) r)
  unfold complaint
  book_in
  refine book_eq (fun x _ => ?_)
  change _ = (hyp m).credit t (lifted m (fun _ => 1) (ribbon u)) (ribbon u) x - _
  rw [hem_lift h]
  unfold Scene.credit
  rw [y_cut h]
  rw [show ∀ a b : YVal, ((a-b,0) : Net) = (a,0)-(b,0) from fun a b => by simp,
    map_sub,sub_apply,show (reference m false).m = m from rfl]
  ring

omit h in
theorem hardy_phase [Ellipse] (k : PairTest (ball m) u) :
    ‖(yCore m).ι u‖^2 ≤ 5 * book (ball m) (basic u) := by
  rw [← real_inner_self_eq_norm_sq,(yValid m).inner k k]
  have y := test_yval k.toTest
  change (∫ x, ydot (yval m u x) (yval m u x)) ≤ _
  let f : X3 → ℝ := fun x => ff (yval m u x).1
  let g : X3 → ℝ := fun x => grad2 (j1 (metricPart u) x)
  let p : X3 → ℝ := fun x => ff (u x).2
  have a : book (ball m) f ≤ 4 * book (ball m) g := by
    rw [test_book (show Test _ f from dotM.test y.fst y.fst),
      test_book (show Test _ g from (dotM.pi I3).test y.snd.fst y.snd.fst)]
    exact Ellipse.hardy dotM k.toTest.fst
  have b : 0 ≤ book (ball m) p := by
    rw [test_book (show Test _ p from dotM.test k.toTest.snd k.toTest.snd)]
    exact integral_nonneg fun _ => ff_nn _
  rw [← test_book (dotY.test y y)]
  change book (ball m) (fun x => f x + g x + p x) ≤ 5 * book (ball m) (fun x => g x + p x)
  rw [← book_add,← book_add,← book_add]
  linarith

def outlay (m t : ℝ) (u : FieldPair) :=
  book (exterior m) ((hyp m).charge t u)

theorem inequality [Ellipse] (t : ℝ) :
    ‖(yCore m).ι (cut u)‖^2 / 500 ≤ outlay m t (cut u) + 8 * book (ball m) (pen m u) := by
  have a := (cut_test h).mono (exterior_sub m)
  have c := bound (.of_test (ball_open m) a.toTest) (fun _ _ => cut_thin h _) t
  rw [book_narrow (exterior_sub m) (fun _ _ e => charge_blank ((cut_test h).off e) _ _),
    show pen m (cut u) = pen m u by funext; rw [pen,cut_gauge h]; rfl] at c
  unfold outlay
  linarith [hardy_phase a]

end

variable {U : Hy (Set X3)}

theorem ribbon_bound (h : Ev (PairTest U u)) (m : Hy ℝ) (x : Hy X3) :
    ‖hval m (ribbon u) x‖ ≲ ‖yval m u x‖ := by
  refine via_norm (h.mono fun p => h_ribbon p m x) ?_
  have t : ‖(fun i => readL ((yval m u x).2.1 i))‖ ≲ ‖yval m u x‖ := by
    apply pi_bound; intro i; vgrow [show ‖(yval m u x).2.1 i‖ ≲ ‖(yval m u x).2.1‖ from
      .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm _ i))]
  vgrow [t]

theorem hem_bound (h : Ev (PairTest U u)) (m : Hy ℝ) (x : Hy X3) :
    ‖yval m (hem u) x‖ ≲ ‖hval m (ribbon u) x‖ := by
  refine via_norm (h.mono fun p => y_hem p m x) ?_
  have t : ‖(fun i => writeL ((hval m (ribbon u) x).2 i))‖ ≲ ‖hval m (ribbon u) x‖ := by
    apply pi_bound; intro i; vgrow [show ‖(hval m (ribbon u) x).2 i‖ ≲ ‖(hval m (ribbon u) x).2‖ from
      .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm _ i))]
  vgrow [t]

structure SoftTest (m t : Hy ℝ) (u : Hy FieldPair) : Prop where
  fine : FineMass m
  test : Ev (PairTest (exterior m) u)
  pocket : Pocket (yval m u)
  soft : Soft (hyp m) t (exterior m) u
  crumb : Crumb (gaugeOne m u)

namespace SoftTest
variable {t : Hy ℝ} (h : SoftTest m t u)
include h

theorem thread : Ev (Test (ball m) (ribbon u)) :=
  h.test.mono fun p => (ribbon_test p).full

theorem spool : Pocket (hval m (ribbon u)) :=
  h.pocket.mono fun _ _ k => k.smaller (ribbon_bound h.test ..)

theorem tiny_complaint : complaint m t u ≺ 1 := h.soft _ h.thread h.spool

omit h in
private theorem strip (a : Hy (I3 → Smear)) :
    ‖(fun i => (a i).1)‖ ≲ ‖a‖ := by
  apply pi_bound
  intro i
  vgrow [show ‖a i‖ ≲ ‖a‖ from
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm _ i))]

theorem tiny_scar : book (ball m) (scar m u) ≺ 1 := by
  refine book_tiny (h.crumb.and h.spool) (fun x w k _ => ?_)
  have r := (strip _).trans k.2.snd.big
  change ‖(fun i => (D (ribbon u) x i).1)‖ ≲ w at r
  unfold scar
  ugrow [r,k.1.snd.tiny,dotX.bound (gaugeOne m u x).2 (fun i => (D (ribbon u) x i).1)]

theorem tiny_pen : book (ball m) (pen m u) ≺ 1 := by
  refine book_tiny h.crumb (fun x w k _ => ?_)
  unfold pen
  ugrow [dotSmear.size (gaugeOne m u x),k.tiny]

variable [Ellipse]

theorem thin : Crumb (hval m (ribbon u)) := by
  have l : lRaw m (ribbon u) (ribbon u) ≺ 1 := by
    ugrow [h.tiny_complaint,h.tiny_scar,h.test.mono fun p => trace_eq p t]
  have q : ‖(hCore m).ι (ribbon u)‖ ≺ 1 := by
    ugrow [l,h.thread.mono Ellipse.coercive]
  apply Bill.crumb (h.thread.mono fun p => (test_hval p).norm_sq)
  ugrow [q,h_size h.thread]

theorem trace_small : Crumb (yval m (hem u)) :=
  h.thin.mono fun _ _ p => p.smaller (hem_bound h.test ..)

theorem discount : outlay m t (cut u) - outlay m t u ≺ 1 := by
  apply book_discrepancy
  pool_with [h.pocket,h.trace_small]
  intro x w a b e
  have c := h.fine.price (i:=false) e t
  have k : Echo w (yval m (cut u) x) (yval m u x) :=
    Duet.left_of_right a (b.neg.via (h.test.mono fun p => by rw [y_cut p]; abel))
  exact (((Duet.refl c).apply (k.prod .zero)).app (k.prod .zero)).gap.to (by ugrow [])

theorem loss : max (-outlay m t u) 0 ≺ 1 := by
  let w : Hy ℝ := outlay m t (cut u) - outlay m t u + 8 * book (ball m) (pen m u)
  have a : w ≺ 1 := by unfold w; ugrow [h.discount,h.tiny_pen]
  have e : Ev (|max (-outlay m t u) 0| ≤ |w|) := by
    filter_upwards [h.test] with _ p
    rw [abs_of_nonneg (le_max_right ..)]
    refine max_le (le_trans ?_ (le_abs_self w)) (abs_nonneg w)
    unfold w
    linarith [inequality p t,sq_nonneg ‖(yCore m).ι (cut u)‖]
  ugrow [e,a]

theorem loss_crumb (k : outlay m t u ≺ 1) : Crumb (yval m u) := by
  have c : outlay m t (cut u) ≺ 1 := by ugrow [k,h.discount]
  have q : Crumb (yval m (cut u)) := by
    apply (y_crumb (h.test.mono fun p => (cut_test p).mono (exterior_sub m))).mpr
    ugrow [c,h.tiny_pen,h.test.mono fun p => inequality p t]
  pool_with [q,h.trace_small]
  intro x w a b
  exact (a.add b).via (h.test.mono fun p => by simp only [y_cut p,sub_add_cancel])

end SoftTest
end Hyper

/-! ## Combining with AF positivity -/

def Depressed (x : Hy ℝ) := max x 0 ≺ 1

namespace Depressed
variable {a b c : Hy ℝ}

theorem either (h : Depressed a) (k : Depressed b) (e : Ev (c ≤ a + b)) : Depressed c := by
  have i : Ev (max c 0 ≤ max a 0 + max b 0) := e.mono fun g =>
    max_le (g.trans (add_le_add (le_max_left ..) (le_max_left ..)))
      (add_nonneg (le_max_right ..) (le_max_right ..))
  unfold Depressed at *
  ugrow [h,k,i,show Ev (0 ≤ max c 0) from .of_forall (le_max_right ..)]

theorem tiny (e : a ≺ 1) : Depressed a := by
  unfold Depressed
  have k : Ev (|max a 0| ≤ |a|) := .of_forall (by
    intro
    rw [abs_of_nonneg (le_max_right ..)]
    exact max_le (le_abs_self _) (abs_nonneg _))
  ugrow [k,e]

theorem dent (h : Depressed a) (e : a - b ≺ 1) : Depressed b :=
  h.either (tiny (show -(a-b) ≺ 1 by ugrow [e])) (.of_forall (by intro; linarith))

theorem both (h : Depressed a) (k : Depressed (-a)) : a ≺ 1 := by
  unfold Depressed at *
  ugrow [h,k,show Ev (max a 0 - max (-a) 0 = a) from .of_forall (by
    intro
    rcases le_total a 0 with p | p
    · rw [max_eq_right p,max_eq_left (neg_nonneg.mpr p),zero_sub,neg_neg]
    · rw [max_eq_left p,max_eq_right (neg_nonpos.mpr p),sub_zero])]

end Depressed

variable [EE.Theory]

theorem Soft.quiet {t : Hy ℝ} (h : Soft af t Mass.far u) (k : Ev (PairTest Mass.far u))
    (e : Depressed (book Mass.far (af.charge t u))) : Mass.Quiet u := by
  intro ξ Y Z a b c i
  apply e.dent
  have r := a.mono fun p => p.mono (fun _ _ => ball_zero _)
  have v : Ev (book Mass.far (af.charge t u) - Mass.value u ξ Y Z =
      book Mass.far (af.credit t u ξ)) := by
    filter_upwards [k,a,b,c] with _ p g j z
    rw [Split.schwarzschild p g j z t,sub_sub_cancel]
  ugrow [v,h _ r ((h_pocket r).mpr i)]

variable [Ellipse] [Mass.Theory]

namespace Rehearsal
variable (h : Rehearsal d p u)
include h

omit [Ellipse] [Mass.Theory] [EE.Theory] in
theorem small_part (i) (k : Crumb (yval (massOf d.m i) (coverY d.m i u))) :
    partCharge d p u i ≺ 1 := by
  refine book_tiny k fun x w j e => ?_
  have q := (((h.fine.price e (d.atTime p)).eval (j.prod .zero)).app (j.light.prod .zero))
  exact (q.to (by ugrow [])).tiny_real

theorem positive (a : Ev (Test pit y)) (c : cost d.m y ≲ 1)
    (g : Crumb (gauge d.m u - elliptic d.m y))
    (v : ‖moments y‖ ≺ 1) (w : Depressed (totalCharge d p u)) :
    (inside2 d.m y ≺ 1) ∧ ((cost d.m y ≺ 1) → Crumb (yval d.m u)) := by
  have j : Hyper.SoftTest d.m (d.atTime p) (coverY d.m false u) :=
    ⟨h.fine,h.test_cover false,h.pocket_cover false,h.soft_cover false,h.hyp_gauge a g⟩
  have lo := w.dent h.split
  have lh : Depressed (-partCharge d p u false) := j.loss
  have e : Depressed (partCharge d p u true) :=
    lo.either lh (.of_forall (by intro; linarith))
  have r : Mass.Quiet (coverY d.m true u) :=
    Soft.quiet (h.soft_cover true) (h.test_cover true) e
  have t : Ev (PairTest (ball 0) (coverY d.m true u)) :=
    (h.test_cover true).mono fun p => p.mono (fun _ _ => ball_zero _)
  obtain ⟨i,k⟩ := Mass.Theory.positivity _ _ (h.test_cover true) a
    ((y_pocket t).mp (h.pocket_cover true)) ((h.fine.pit_cost a).trans c)
    (h.fill_cover true) (h.af_gauge a c g).size v r
  refine ⟨by ugrow [i,h.fine.inside a], fun b => ?_⟩
  have z := (y_crumb t).mpr (k (by ugrow [b,h.fine.pit_cost a]))
  have neg : Depressed (-partCharge d p u true) :=
    .tiny (by ugrow [h.small_part true z])
  have nil : Depressed (partCharge d p u false) :=
    lo.either neg (.of_forall (by intro; linarith))
  apply h.combine
  rintro (_|_)
  · exact j.loss_crumb (nil.both lh)
  · exact z

end Rehearsal

theorem Shape.fast (h : Shape d p) : Fast (office.form d p) := by
  intro u y t a b c f q g v w
  have k : Rehearsal d p u := ⟨h,t,(y_pocket t).mpr b,f,q⟩
  have r : Crumb (gauge d.m u - elliptic d.m y) := by
    refine crumb ?_ g
    filter_upwards [t,h.fine.y_test a] with _ l j
    exact ((test_gauge (Set.Subset.refl _) l.toTest).sub' (test_elliptic (Set.Subset.refl _) j)).norm_sq
  obtain ⟨i,z⟩ := k.positive a c r v w
  exact ⟨i,fun m => (y_crumb t).mp (z m)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill
