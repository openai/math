module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Green.GreenSlab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionEstimate

/-!
# Quartic construction

Solve the quadratic and cubic, and project homogeneous fields in the
temporal pairing, using the secular response.

Construct the quartic vertex and prove its invariances.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Green

set_option autoImplicit false

-- Internal lemmas under common assembly hypotheses.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section

open RSec hiding Free
open Filter MeasureTheory Ext Cal
open WAction hiding N
open Ext.EE.Spot
open Collar (z)
open FG hiding wall
open scoped Real ContDiff Topology Matrix Matrix.Norms.Elementwise

variable [Collar.Theory] [WAction.Theory] [FG.Theory]

variable [Echo.RealOps] [Echo.RealTheory]

variable {h k g f a b c : TDisk} {x : V 4}

lemma slope (A : Slope h) : Homogeneous h :=
  ⟨exact_normal A.exactDisk, fun _ hx => A.L_zero _ (zin hx)⟩

/-! ## Applying the secular solver -/

structure Target (f : TDisk) : Prop extends Good 4 f where
  bal (x : V 4) : 0 < z x → BalanceB z baseB x f

def src (f : TDisk) := -stripM 4 f

def solve (f : TDisk) := Echo.realSec (src f)

lemma strip_wild (A : Wild 4 f) : Wild 0 (stripM 4 f) := by
  refine .of_sym fun x hx => ⟨(A.order _ hx).strip, ?_⟩
  filter_upwards [(A.sym _ hx).eventually] with y hy
  by_cases d : z y = 0
  · exact (.of_sym hy : SymSide f y).stripM d.ge 4
  · rw [stripM_of_ne d]; exact hy.isSymm.smul _

lemma Wild.neg {m} (A : Wild m f) : Wild m (-f) := by
  simpa using! A.weight (fun _ _ => nice_const (-1))

lemma div_nice (A : niceM f x) : niceV (divB z baseB f) x := by
  have b : IsMetricAt baseB x := metric_base
  have d : niceV (divDen baseB f) x := fun i =>
    (nice_sum fun j => nice_dm A j j i).add
      (nice_sum fun j => nice_sum fun k => (b.frame.christ i j k).nice.mul (A j k))
  exact (d.smul_base (zNice x)).add (((b.nice.inv b.det_ne).mulVec
    (nice_dz (zNice x))).smul (nice_pair b.nice A))

lemma div_neg (A : niceM f x) : divB z baseB (-f) x = -divB z baseB f x := by
  have e : divDen baseB (-f) x = -divDen baseB f x := by
    have d : dm (-f) x = -dm f x := dm_neg A
    funext i
    simp [divDen, EE.divDen, d, add_comm]
  simp [divB, e, EE.pair_neg, add_comm]

lemma src_int (f) {x} (d : 0 < z x) :
    src f x = -(((z x)^4)⁻¹ • f x) := by rw [src, Pi.neg_apply, stripM_of_ne d.ne']

namespace Target

lemma src_wild (A : Target f) : Wild 0 (src f) := (strip_wild A.toWild).neg

lemma compat (A : Target f) : TCompatible (src f) := by
  have p : Loop (src f) := by
    refine (A.src_wild.shift _).eq A.src_wild (fun x d => ?_)
    have d' : 0 < z (later (2*π) x) := by rwa [z_later]
    have e : f (later (2*π) x) = f x := A.loop (zin d)
    rw [shift_eval, src_int _ d', src_int _ d, z_later, e]
  refine ⟨(Good.mk A.src_wild p).local_disk, fun x hx => ?_⟩
  rw [src, div_neg (A.order _ hx).strip, neg_eq_zero]
  let s := strip_wild A.toWild
  exact side_eqV (div_nice (s.nice _ hx)) (.const _) (defZ_nonneg.mpr hx)
    (side_pos.mono fun y d =>
      (balanceB_iff (by decide) (zNice y) metric_base d.ne' (s.sym _ (zin d))
        (A.order _ (zin d)).eqn).mp (A.bal _ d))

lemma exact_sol (A : Target f) : Exact (solve f).1 :=
  Echo.RealTheory.sec A.compat

lemma slope_sol (A : Target f) : Slope (solve f).2 :=
  Echo.RealTheory.sec_slope A.compat

lemma sol (A : Target f) (hx : x ∈ tube) :
    L (affine (solve f).1 (solve f).2) x + f x = 0 := by
  rw [solve, Echo.RealTheory.sec_L A.compat x hx, src, Pi.neg_apply, smul_neg]
  exact neg_add_eq_zero.mpr (hood_self (A.order _ hx).eqn).symm

lemma congr_sol (A : Target f) (B : Target g) (e : ∀ x, 0 < z x → f x = g x) :
    solve f = solve g :=
  Echo.RealTheory.sec_congr (A.src_wild.eq B.src_wild fun _ d => by
    rw [src_int _ d, src_int _ d, e _ d])

lemma add_sol (A : Target f) (B : Target g) (C : Target h)
    (e : ∀ x, 0 < z x → h x = f x + g x) :
    solve h = solve f + solve g := by
  refine Eq.trans (Echo.RealTheory.sec_congr ?_) (Echo.RealTheory.sec_add A.compat B.compat)
  exact C.src_wild.eq (A.src_wild.add B.src_wild) fun x d => by
    rw [Pi.add_apply, src_int _ d, src_int _ d, src_int _ d, e _ d, smul_add, neg_add]

lemma smul_sol (A : Target f) (B : Target g) (r : ℂ)
    (e : ∀ x, 0 < z x → g x = r • f x) :
    solve g = r • solve f := by
  refine Eq.trans (Echo.RealTheory.sec_congr ?_) (Echo.RealTheory.sec_smul A.compat r)
  exact B.src_wild.eq (A.src_wild.weight fun _ _ => nice_const r) fun x d => by
    rw [Pi.smul_apply, src_int _ d, src_int _ d, e _ d, smul_neg, smul_comm]

lemma invert_sol (A : Target f) (B : Target g)
    (e : ∀ x, 0 < z x → g x = invert f x) :
    solve g = (invert (solve f).1, invert (solve f).2) := by
  refine Eq.trans (Echo.RealTheory.sec_congr ?_) (Echo.RealTheory.sec_invert A.compat)
  refine B.src_wild.eq A.src_wild.inversion fun x d => ?_
  rw [src_int _ d, e _ d, invert_eq, invert_eq, src_int _ (by rwa [z_rev]), z_rev]
  simp

lemma shift_sol (A : Target f) (B : Target g) (s : ℝ)
    (e : ∀ x, 0 < z x → g x = shiftT s f x) :
    solve g = (shiftT s (solve f).1, shiftT s (solve f).2) := by
  refine Eq.trans (Echo.RealTheory.sec_congr ?_) (Echo.RealTheory.sec_time A.compat s)
  exact B.src_wild.eq (A.src_wild.shift _) fun x d => by
    rw [src_int _ d, e _ d, shift_eval, shift_eval, src_int _ (by rwa [z_later]), z_later]

lemma dag_sol (A : Target f) (B : Target g)
    (e : ∀ x, 0 < z x → g x = dag f x) :
    solve g = (dag (solve f).1, dag (solve f).2) := by
  have sa : Set.EqOn (src g) (dag (src f)) tube := by
    refine B.src_wild.eq A.src_wild.conj fun x d => ?_
    rw [src_int _ d, e _ d]
    ext; simp [dag, src_int _ d]
  trans star (solve f)
  · exact (Echo.RealTheory.sec_congr (sa.trans
      (fun x hx => (star_of_sym (A.compat.symm x hx)).symm))).trans
        (Echo.RealTheory.sec_star A.compat)
  · exact Prod.ext (funext fun _ => star_of_sym (A.exact_sol.symm _))
      (funext fun _ => star_of_sym (A.slope_sol.exactDisk.symm _))

end Target

lemma aff_wild (A : Normal h) (B : Normal k) : Wild 3 (affine h k) := by
  rw [aff]; exact (good A).toWild.add (good B).tilted

lemma Target.pays_sol (A : Target f) (B : Homogeneous h) :
    Pays h f (-flux h (solve f).2) := by
  have d := slope A.slope_sol
  have e := exact_normal A.exact_sol
  exact (flux_aff1 B d ((aff_wild e d.1).mono (by decide))
    (drift_aff e.per d.1.per)).neg.congr fun _ hx =>
      neg_eq_of_add_eq_zero_right (A.sol (zin hx))

/-! ## Drive pairings detect corners -/

lemma flux_drive (A : Homogeneous h) {w} (hw : Drive w) :
    flux h (Echo.realDrive w).2 = 3 * ∫ p, charge (corner h) w p ∂Dia.wallVol := by
  obtain ⟨d, e, f⟩ := Echo.RealTheory.drive hw
  have i := gentle_of_clean d e f
  have j := slope (Echo.RealTheory.drive_slope hw)
  have p : Pays h (L (Echo.realDrive w).1) (-flux h (Echo.realDrive w).2) := by
    refine (pf A j).neg.congr fun x hx => ?_
    have a := Echo.RealTheory.drive_L hw x (zin hx)
    rw [aff, (L_slot _).add (i.nice x (zin hx)) ((til j).nice x (zin hx))] at a
    exact neg_eq_of_add_eq_zero_left a
  have r := green_full (mild_of_normal A.1) i p (.free A.2)
  have z : coins (Echo.realDrive w).1 h = 0 := by simp [coins, charge, wall_zero A.1]
  rwa [z, sub_zero, sub_zero, neg_mul, neg_inj, coins, Echo.RealTheory.drive_wall hw] at r

lemma corner_lp (A : Gentle h) : wallShift (2*π) (corner h) = corner h :=
  (corner_shift _ _).symm.trans
    (corner_congr ((mild A).shift _) (mild A).toWild A.per)

open scoped ComplexOrder

def test (w : TWall) : TWall := fun p => edge p * (w p)ᴴ * edge p

lemma cm_rows (w : TWall) : Cm cyl ∞ w ↔ ∀ i j, Cm cyl ∞ (fun p => w p i j) :=
  cm_pi.trans (forall_congr' fun _ => cm_pi)

lemma cm_mul {w v : TWall} (a : Cm cyl ∞ w) (b : Cm cyl ∞ v) :
    Cm cyl ∞ (fun p => w p * v p) :=
  (cm_rows _).mpr fun i j => Cm.sum (I := Finset.univ) (p := fun k p => w p i k * v p k j)
    (fun k _ => ((cm_rows _).mp a i k).mul ((cm_rows _).mp b k j))

lemma test_drive (A : Gentle h) : Drive (test (corner h)) := by
  have c : Cm cyl ∞ (fun p => (corner h p)ᴴ) :=
    (cm_rows _).mpr fun i j => ((cm_rows (corner h)).mp (cm_coef A 3) j i).postcomp
      Complex.conjCLE.contDiff
  refine ⟨cm_mul (cm_mul cm_edge c)
    cm_edge, fun p => sand_sym (edge_symm p) (corner_symm A p).conjTranspose, ?_⟩
  exact congrArg test (corner_lp A)

lemma detected (A : Homogeneous h)
    (a : ∀ {f}, Homogeneous f → flux h f = 0) : corner h = 0 := by
  have B := mild_of_normal A.1
  let w := corner h
  have d : Drive (test w) := test_drive B
  let F := charge w (test w)
  have z : (∫ p, F p ∂Dia.wallVol) = 0 :=
    (mul_eq_zero.mp ((flux_drive A d).symm.trans
      (a (slope (Echo.RealTheory.drive_slope d))))).resolve_left (by norm_num)
  have e p : F p = ((w p)ᴴ * w p).trace := by
    unfold F charge test
    rw [Matrix.trace_mul_comm ((w p)ᴴ)]
    simp only [mul_assoc, edge_sq, mul_one]
    rw [← mul_assoc (edge p), edge_sq, one_mul]
  have po p : 0 ≤ F p := e p ▸ (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  have c := corner_cont B
  have i : Integrable F Dia.wallVol := wall_integrable (cont_charge c d.smooth.continuous)
  have ze : (∫ p, (F p).re ∂Dia.wallVol) = 0 := (integral_re i).trans (by rw [z]; rfl)
  have ae : w =ᵐ[Dia.wallVol] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg
      (fun p => (Complex.nonneg_iff.mp (po p)).1) i.re).mp ze] with p hp
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      ((e p).symm.trans (Complex.ext hp (Complex.nonneg_iff.mp (po p)).2.symm))
  rw [wallVol_eq] at ae
  have o : 0 < 2*π := by positivity
  have eq : Set.EqOn w 0 wallBox := by
    refine Measure.eqOn_of_ae_eq ae c.continuousOn continuousOn_const ?_
    rw [wallBox, interior_prod_eq, closure_prod_eq, interior_univ, closure_univ,
      closure_interior_Icc o.ne]
  funext ⟨s,u⟩
  have lp : Function.Periodic (fun t => w (t,u)) (2*π) :=
    fun t => congrFun (corner_lp B) (t,u)
  obtain ⟨t, ht, he⟩ := lp.exists_mem_Ico o s 0
  rw [zero_add] at ht
  exact he.trans (eq ⟨⟨ht.1, ht.2.le⟩, trivial⟩)

lemma vac_bg : T .den z volB baseB = 0 := T_base ..

lemma targetL (A : Homogeneous h) : Target (L (tilt h)) :=
  ⟨tiltedL A, fun x d => ((inside d).bianchiS (muVol x)).first
    ((til A).sym _ (zin d)) (by rw [vac_bg])⟩

lemma projects (A : Homogeneous h) :
    ∃ k, Slope k ∧ corner h = corner k ∧
      ∀ {f}, Homogeneous f → flux f h = flux f k := by
  have n := hom_smul (-1) A
  have t := targetL n
  let k := (solve (L (tilt ((-1 : ℂ) • h)))).2
  have b : Homogeneous k := slope t.slope_sol
  have q {f} (c : Homogeneous f) : flux ((-1 : ℂ) • h) f = flux f k := by
    rw [flux_swap n c, (pf c n).unique (t.pays_sol c), neg_neg]
  refine ⟨k, t.slope_sol, ?_, fun {f} c => ?_⟩
  · have e := detected (hom_add n b) (fun {f} c => by
      rw [flux_add n b c, q c, flux_swap b c, add_neg_cancel])
    rwa [corner_add (mild_of_normal n.1) (mild_of_normal b.1),
      corner_smul (mild_of_normal A.1), neg_one_smul, neg_add_eq_zero] at e
  · rw [flux_swap c A, ← q c, flux_smul _ A c, neg_one_mul]

/-! ## Second order -/

lemma on_shell (A : OpenLeg h) (d : 0 < z x) : L h =ᶠ[hood x] 0 :=
  (near_inside d).mono fun _ => A.free _

lemma M_ok (A : OpenLeg h) (B : OpenLeg k) : Target (M h k) := by
  refine ⟨((G A).mix (G B)).mono (by decide), fun x d => ?_⟩
  have i := zin d
  have e : M h k = p2S z volB baseB h k 0 := by
    change M h k = M h k + L 0
    rw [L_zero, add_zero]
  rw [e]
  exact ((inside d).bianchiS (muVol x)).second ((G A).sym _ i) ((G B).sym _ i)
    ⟨niceM.const _, .of_forall fun _ => Matrix.isSymm_zero⟩ (by rw [vac_bg])
    (on_shell A d) (on_shell B d)

abbrev two (h k) := solve (M h k)

lemma exact₂ (A : OpenLeg h) (B : OpenLeg k) : Exact (second h k) :=
  (M_ok A B).exact_sol

lemma U (A : OpenLeg h) (B : OpenLeg k) : Good 3 (second h k) :=
  good (exact_normal (exact₂ A B))

lemma two_swap (h k) : two h k = two k h := by unfold two; rw [M_swap]
lemma second_swap (h k) : second h k = second k h := congrArg Prod.fst (two_swap ..)

lemma second_add (A : OpenLeg h) (B : OpenLeg f) (C : OpenLeg k) :
    second (h+f) k = second h k + second f k :=
  congrArg Prod.fst ((M_ok A C).add_sol (M_ok B C) (M_ok (open_add A B) C)
    (fun x d => (M_slot k x).add (A.nice _ (zin d)) (B.nice _ (zin d))))

lemma slot_weight {D : Type} [AddCommGroup D] [Module ℂ D] {p : TDisk → D}
    (s : Slot x p) (A : OpenLeg h) (B : OpenLeg f) {r : ℂ}
    (e : Set.EqOn f (r • h) tube) (d : 0 < z x) : p f = r • p h :=
  (s.congr (B.nice _ (zin d)) ((near_inside d).mono fun _ hy => e (zin hy))).trans
    (s.smul r (A.nice _ (zin d)))

lemma two_scale (A : OpenLeg h) (B : OpenLeg f) (C : OpenLeg k)
    {r : ℂ} (e : Set.EqOn f (r • h) tube) : two f k = r • two h k :=
  (M_ok A C).smul_sol (M_ok B C) _ (fun x => slot_weight (M_slot k x) A B e)

lemma second_scale (A : OpenLeg h) (B : OpenLeg f) (C : OpenLeg k)
    {r : ℂ} (e : Set.EqOn f (r • h) tube) : second f k = r • second h k :=
  congrArg Prod.fst (two_scale A B C e)

lemma second_dag (A : OpenLeg h) (B : OpenLeg k) :
    second (dag h) (dag k) = dag (second h k) :=
  congrArg Prod.fst ((M_ok A B).dag_sol (M_ok (open_dag A) (open_dag B))
    (fun _ d => M_dag (G A).toWild (G B).toWild (zin d)))

lemma two_shift (s : ℝ) (A : OpenLeg h) (B : OpenLeg k) :
    two (shiftT s h) (shiftT s k) = (shiftT s (two h k).1, shiftT s (two h k).2) :=
  (M_ok A B).shift_sol (M_ok (open_shift s A) (open_shift s B)) s
    (fun x _ => congrFun (M_shift ..) x)

lemma second_shift (s : ℝ) (A : OpenLeg h) (B : OpenLeg k) :
    second (shiftT s h) (shiftT s k) = shiftT s (second h k) :=
  congrArg Prod.fst (two_shift s A B)

lemma two_invert (A : OpenLeg h) (B : OpenLeg k) :
    two (invert h) (invert k) = (invert (two h k).1, invert (two h k).2) :=
  (M_ok A B).invert_sol (M_ok (open_invert A) (open_invert B))
    (fun _ => M_invert (G A).toWild (G B).toWild)

lemma second_invert (A : OpenLeg h) (B : OpenLeg k) :
    second (invert h) (invert k) = invert (second h k) :=
  congrArg Prod.fst (two_invert A B)

lemma open_deck (A : OpenLeg h) : OpenLeg (deck h) :=
  open_invert (open_shift π A)

lemma deck_n (A : OpenLeg h) : Set.EqOn (deck h) ((-1 : ℂ) • h) tube := by
  rw [neg_one_smul]; exact A.odd

lemma even₂ (A : OpenLeg h) (B : OpenLeg k) :
    (deck (two h k).1, deck (two h k).2) = two h k := by
  trans two (deck h) (deck k)
  · unfold deck
    rw [two_invert (open_shift π A) (open_shift π B), two_shift π A B]
  · rw [two_scale A (open_deck A) (open_deck B) (deck_n A), two_swap h,
      two_scale B (open_deck B) A (deck_n B), two_swap k,
      neg_one_smul, neg_one_smul, neg_neg]

variable (Q : Quench)
include Q

lemma pair_second (A : OpenLeg h) (B : OpenLeg k) :
    PairLeg h k (second h k) := by
  refine ⟨exact_normal (exact₂ A B),
    fun x _ => congrFun (congrArg Prod.fst (even₂ A B)) x, fun x d => ?_⟩
  have v := Q _ (M_ok A B).slope_sol
    (fun y _ => congrFun (congrArg Prod.snd (even₂ A B)) y)
  refine Eq.trans (congrArg (· + M h k x)
    (lin_congr (U A B).toWild ?_ d)) ((M_ok A B).sol (zin d))
  intro y hy
  rw [affine, v hy, Pi.zero_apply, smul_zero, add_zero]
  rfl

/-! ## Third order -/

omit Q

lemma shell₂ (A : OpenLeg h) (B : OpenLeg k) (r : PairLeg h k a) (d : 0 < z x) :
    p2S z volB baseB h k a =ᶠ[hood x] 0 :=
  (near_inside d).mono fun _ hy => pair2 A B r (zin hy)

lemma target_obs (A : OpenLeg h) (B : OpenLeg k) (C : OpenLeg g)
    (r : PairLeg h k a) (s : PairLeg h g b) (t : PairLeg k g c) :
    Target (obstruction h k g a b c) := by
  have x := G A
  have y := G B
  have w := G C
  have m := Gp r
  have n := Gp s
  have o := Gp t
  constructor
  · have k0 : Good 6 (N h k g) := (x.cub y w).mono (by decide)
    exact (((k0.add (m.mix w)).add (n.mix y)).add (o.mix x)).mono (by decide)
  · rw [obstruction_eq]
    intro q d
    have i := zin d
    exact ((inside d).bianchiS (muVol q)).third (x.sym _ i) (y.sym _ i) (w.sym _ i)
      (o.sym _ i) (n.sym _ i) (m.sym _ i) (by rw [vac_bg])
      (on_shell A d) (on_shell B d) (on_shell C d)
      (shell₂ A B r d) (shell₂ A C s d) (shell₂ B C t d)

def obs (h k g : TDisk) :=
  obstruction h k g (second h k) (second h g) (second k g)

lemma obs_swap (h k g) : obs h k g = obs k h g := by
  unfold obs obstruction; rw [second_swap h k, N_swap h k]; abel

lemma obs_cycle (h k g) : obs h k g = obs k g h := by
  unfold obs obstruction; rw [second_swap h k, second_swap h g, N_cycle h k g]; abel

lemma third_eq (h k g) : third h k g = solve (obs h k g) := rfl

lemma third_swap (h k g) : third h k g = third k h g :=
  congrArg solve (obs_swap ..)

lemma third_cycle (h k g) : third h k g = third k g h :=
  congrArg solve (obs_cycle ..)

lemma obs_eval (h k g) (x) :
    obs h k g x = N h k g x + M (second h k) g x + M (second h g) k x +
      M h (second k g) x := by
  rw [M_swap h]; rfl

include Q

lemma ok (A : OpenLeg h) (B : OpenLeg k) (C : OpenLeg g) : Target (obs h k g) :=
  target_obs A B C (pair_second Q A B) (pair_second Q A C) (pair_second Q B C)

lemma slope₃ (A : OpenLeg h) (B : OpenLeg k) (C : OpenLeg g) : Slope (third h k g).2 :=
  (ok Q A B C).slope_sol

lemma third_add (A : OpenLeg h) (D : OpenLeg f) (B : OpenLeg k) (C : OpenLeg g) :
    third (h+f) k g = third h k g + third f k g := by
  simp only [third_eq]
  refine (ok Q A B C).add_sol (ok Q D B C) (ok Q (open_add A D) B C) (fun x d => ?_)
  have i := zin d
  simp only [obs_eval]
  rw [second_add A D B, second_add A D C,
    (N_slot ..).add (A.nice _ i) (D.nice _ i),
    (M_slot ..).add (A.nice _ i) (D.nice _ i),
    (M_slot ..).add ((U A B).nice _ i) ((U D B).nice _ i),
    (M_slot ..).add ((U A C).nice _ i) ((U D C).nice _ i)]
  abel

lemma third_scale (A : OpenLeg h) (D : OpenLeg f) (B : OpenLeg k) (C : OpenLeg g)
    {r : ℂ} (e : Set.EqOn f (r • h) tube) : third f k g = r • third h k g := by
  simp only [third_eq]
  refine (ok Q A B C).smul_sol (ok Q D B C) _ (fun x d => ?_)
  have i := zin d
  rw [obs_eval, obs_eval, second_scale A D B e, second_scale A D C e,
    slot_weight (N_slot ..) A D e d, slot_weight (M_slot ..) A D e d,
    (M_slot ..).smul _ ((U A B).nice _ i), (M_slot ..).smul _ ((U A C).nice _ i)]
  simp only [smul_add]

lemma third_dag (A : OpenLeg h) (B : OpenLeg k) (C : OpenLeg g) :
    third (dag h) (dag k) (dag g) = (dag (third h k g).1, dag (third h k g).2) := by
  simp only [third_eq]
  refine (ok Q A B C).dag_sol (ok Q (open_dag A) (open_dag B) (open_dag C))
    (fun x d => ?_)
  have i := zin d
  have m := (G A).toWild
  have n := (G B).toWild
  have o := (G C).toWild
  simp only [obs, obstruction, dag_add, Pi.add_apply]
  rw [N_dag m n o i, second_dag A B, second_dag A C, second_dag B C,
    M_dag (U A B).toWild o i, M_dag (U A C).toWild n i, M_dag (U B C).toWild m i]

lemma third_invert (A : OpenLeg h) (B : OpenLeg k) (C : OpenLeg g) :
    third (invert h) (invert k) (invert g) = (invert (third h k g).1, invert (third h k g).2) := by
  simp only [third_eq]
  refine (ok Q A B C).invert_sol (ok Q (open_invert A) (open_invert B) (open_invert C))
    (fun x d => ?_)
  have i := d
  have m := (G A).toWild
  have n := (G B).toWild
  have o := (G C).toWild
  simp only [obs, obstruction, invert_add, Pi.add_apply]
  rw [N_invert m n o i, second_invert A B, second_invert A C, second_invert B C,
    M_invert (U A B).toWild o i, M_invert (U A C).toWild n i, M_invert (U B C).toWild m i]

lemma third_shift (s : ℝ) (A : OpenLeg h) (B : OpenLeg k) (C : OpenLeg g) :
    third (shiftT s h) (shiftT s k) (shiftT s g) =
      (shiftT s (third h k g).1, shiftT s (third h k g).2) := by
  simp only [third_eq]
  refine (ok Q A B C).shift_sol (ok Q (open_shift s A) (open_shift s B) (open_shift s C))
    s (fun x _ => ?_)
  unfold obs obstruction
  rw [second_shift s A B, second_shift s A C, second_shift s B C, N_shift,
    M_shift, M_shift, M_shift]; rfl

lemma odd_third (A : OpenLeg h) (B : OpenLeg k) (C : OpenLeg g) :
    POdd (third h k g).1 := by
  have e : (deck (third h k g).1, deck (third h k g).2) =
      -third h k g := by
    trans third (deck h) (deck k) (deck g)
    · unfold deck
      rw [third_invert Q (open_shift π A) (open_shift π B) (open_shift π C),
        third_shift Q π A B C]
    · rw [third_scale Q A (open_deck A) (open_deck B) (open_deck C) (deck_n A),
        third_cycle h,
        third_scale Q B (open_deck B) (open_deck C) A (deck_n B),
        third_cycle k,
        third_scale Q C (open_deck C) A B (deck_n C),
        third_cycle g, neg_one_smul, neg_one_smul, neg_one_smul, neg_neg]
  exact fun x _ => congrFun (congrArg Prod.fst e) x

lemma vac_third (A : OpenLeg h) (B : OpenLeg k) (C : OpenLeg g) :
    let u := affine (third h k g).1 (third h k g).2
    ∀ x ∈ tube,
      dN z baseB u x + d3N z baseB h k g x +
      d2N z baseB (second h k) g x + d2N z baseB (second h g) k x +
      d2N z baseB (second k g) h x = 0 := by
  have r := ok Q A B C
  have w := aff_wild (exact_normal r.exact_sol) (slope r.slope_sol).1
  exact fun _ hx => vac3 A B C (pair_second Q A B) (pair_second Q A C)
    (pair_second Q B C) hx (w.sym _ hx).isSymm (r.sol hx)

/-! ## Reading the vertex through cubic secular drift -/

lemma slope_pay (A : OpenLeg h) (B : OpenLeg k) (C : OpenLeg g) :
    Homogeneous (third h k g).2 :=
  slope (slope₃ Q A B C)

variable (A : OpenLeg h) (B : OpenLeg k) (C : OpenLeg g) (D : OpenLeg f)
include A B C D

lemma flux_third : flux f (third h k g).2 = -vertex h k g f :=
  (neg_neg _).symm.trans (congrArg Neg.neg ((ok Q A B C).pays_sol D.homogeneous).2.symm)

lemma read_vertex : vertex h k g f = flux (third h k g).2 f := by
  rw [flux_swap (slope_pay Q A B C) D.homogeneous, flux_third Q A B C D, neg_neg]

lemma vertex_add (E : OpenLeg a) :
    vertex (h+a) k g f = vertex h k g f + vertex a k g f := by
  rw [read_vertex Q (open_add A E) B C D, read_vertex Q A B C D, read_vertex Q E B C D,
    third_add Q A E B C]
  exact flux_add (slope_pay Q A B C) (slope_pay Q E B C) D.homogeneous

lemma vertex_smul (r : ℂ) :
    vertex (r • h) k g f = r • vertex h k g f := by
  rw [read_vertex Q (open_smul r A) B C D, read_vertex Q A B C D,
    third_scale Q A (open_smul r A) B C (r := r) (fun _ _ => rfl)]
  exact flux_smul r (slope_pay Q A B C) D.homogeneous

lemma vertex_swap : vertex h k g f = vertex k h g f := by
  rw [read_vertex Q A B C D, read_vertex Q B A C D, third_swap h k g]

lemma vertex_dag : vertex (dag h) (dag k) (dag g) (dag f) = star (vertex h k g f) := by
  rw [read_vertex Q (open_dag A) (open_dag B) (open_dag C) (open_dag D),
    read_vertex Q A B C D, third_dag Q A B C]
  exact flux_dag D.homogeneous

lemma vertex_shift (s : ℝ) :
    vertex (shiftT s h) (shiftT s k) (shiftT s g) (shiftT s f) = vertex h k g f := by
  rw [read_vertex Q (open_shift s A) (open_shift s B) (open_shift s C) (open_shift s D),
    read_vertex Q A B C D, third_shift Q s A B C]
  exact flux_shift s (slope_pay Q A B C) D.homogeneous

/-! ## Reading the vertex through exchange -/

def boxTerm (h k g f : TDisk) := score f (N h k g)
def exchange (h k g f : TDisk) := score (second h k) (M g f)
def formula (h k g f : TDisk) :=
  boxTerm h k g f + exchange h k g f + exchange h g k f + exchange k g h f

omit Q in
lemma principal_pay : Pays f (N h k g) (boxTerm h k g f) :=
  (G D).pays ((G A).cub (G B) (G C)) (by decide)

omit Q in
lemma exchange_pay : Pays (second h k) (M g f) (exchange h k g f) :=
  (U A B).pays ((G C).mix (G D)) (by decide)

lemma transfer (r : PairLeg h k a) :
    score a (M g f) = exchange g f h k := by
  have e := (Gp r).pays ((G C).mix (G D)) (by decide)
  apply neg_injective
  exact (e.pair (pair_second Q C D).eqn).2.symm.trans
    ((recip (Gp r) (U C D) (by decide)).trans ((exchange_pay C D A B).pair r.eqn).2)

lemma rotate : exchange h k g f = exchange g f h k :=
  transfer Q A B C D (pair_second Q A B)

lemma exchange_other (r : PairLeg h k a) :
    Pays f (M a g) (exchange h k g f) := by
  rw [rotate Q A B C D, ← transfer Q A B C D r, M_swap g f,
    recipM (Gp r) (G D) (G C) (by decide)]
  exact (G D).pays ((Gp r).mix (G C)) (by decide)

lemma formula_pay (r : PairLeg h k a) (s : PairLeg h g b) (t : PairLeg k g c) :
    Pays f (obstruction h k g a b c) (formula h k g f) :=
  (((principal_pay A B C D).add (exchange_other Q A B C D r)).add
    (exchange_other Q A C B D s)).add (exchange_other Q B C A D t)

lemma formula_vertex : vertex h k g f = formula h k g f :=
  (formula_pay Q A B C D (pair_second Q A B) (pair_second Q A C)
    (pair_second Q B C)).2

lemma vertex_tally (r : PairLeg h k a) (s : PairLeg h g b) (t : PairLeg k g c) :
    IntegrableOn (vote f (obstruction h k g a b c)) Dia.slab ∧
      vertex h k g f = tally h k g f a b c :=
  let p := formula_pay Q A B C D r s t
  ⟨p.1, (formula_vertex Q A B C D).trans p.2.symm⟩

omit A B C D Q in
lemma flip_last (h k g f) : exchange h k g f = exchange h k f g := by
  unfold exchange; rw [M_swap]

lemma vertex_cycle : vertex h k g f = vertex k g f h := by
  have b : boxTerm h k g f = boxTerm k g f h :=
    recipN (G A) (G B) (G C) (G D) (by decide)
  rw [formula_vertex Q A B C D, formula_vertex Q B C D A, formula, formula, b,
    rotate Q A B C D, rotate Q A C B D, flip_last g f h, flip_last k f h, flip_last k g h]
  abel

/-! ## Ward identity for the vertex -/

open Act

variable {X : Vu} {ρ : Ru} (mtn : Motion X ρ)
include mtn

omit Q in
lemma box_vary :
    boxTerm (vary X ρ h) k g f + boxTerm h (vary X ρ k) g f +
    boxTerm h k (vary X ρ g) f + boxTerm h k g (vary X ρ f) = 0 := by
  rw [add_comm]
  refine transport mtn (G D) ((G A).cub (G B) (G C)) (by decide)
    (principal_pay A B C (open_vary mtn D)) ?_
  exact (((principal_pay (open_vary mtn A) B C D).add
    (principal_pay A (open_vary mtn B) C D)).add
      (principal_pay A B (open_vary mtn C) D)).congr fun _ hx =>
        (commuteN mtn (G A).toWild (G B).toWild (G C).toWild hx).symm

lemma exchange_half :
    Pays (second h k) (denV X ρ (L (second g f)))
      (-(exchange h k (vary X ρ g) f + exchange h k g (vary X ρ f))) := by
  refine ((exchange_pay A B (open_vary mtn C) D).add
    (exchange_pay A B C (open_vary mtn D))).neg.congr fun x hx => Eq.symm ?_
  have i := zin hx
  have e : L (second g f) =ᶠ[hood x] -(M g f) :=
    (near_inside hx).mono fun _ hy =>
      eq_neg_of_add_eq_zero_left ((pair_second Q C D).eqn _ hy)
  rw [(slotD ..).congr ((U C D).lin.nice _ i) e,
    (slotD ..).neg (((G C).mix (G D)).nice _ i),
    commuteM mtn (G C).toWild (G D).toWild hx]
  rfl

lemma exchange_vary :
    exchange (vary X ρ h) k g f + exchange h (vary X ρ k) g f +
      (exchange h k (vary X ρ g) f + exchange h k g (vary X ρ f)) = 0 := by
  have v := good (normal_vary mtn (pair_second Q A B).toNormal)
  have p := v.pays (U C D).lin (by decide)
  rw [recip v (U C D) (by decide),
    ((exchange_half Q C D A B mtn).congr
      (fun _ => commuteL mtn (U A B).toWild)).2] at p
  rw [rotate Q (open_vary mtn A) B C D, rotate Q A (open_vary mtn B) C D,
    ← neg_eq_zero, neg_add]
  exact transport mtn (U A B) (U C D).lin (by decide) p (exchange_half Q A B C D mtn)

lemma vertex_vary :
    vertex (vary X ρ h) k g f + vertex h (vary X ρ k) g f +
      vertex h k (vary X ρ g) f + vertex h k g (vary X ρ f) = 0 := by
  rw [formula_vertex Q (open_vary mtn A) B C D, formula_vertex Q A (open_vary mtn B) C D,
    formula_vertex Q A B (open_vary mtn C) D, formula_vertex Q A B C (open_vary mtn D)]
  unfold formula
  linear_combination box_vary A B C D mtn + exchange_vary Q A B C D mtn +
    exchange_vary Q A C B D mtn + exchange_vary Q B C A D mtn

end

/-! ## Bounds for the vertices

For a family `f` of fields we control the order-`n` jet at locations
`x` up to a uniform constant times a cost function (`Tame`).
We can insert such a family into a linear slot, once we have tame estimates
for each fixed argument in that slot: we only really need to test on a
finite basis.

Thus for the jets entering `L`, `M`, `N` we lose only the cost of the
input jets (order + 2) on our compact slab. Then for `z⁻⁴` we can
just charge four further derivatives, by the FG strip estimate. This
finishes off the flux estimate and composes with the secular response
bounds to estimate `second` and `third`.
-/

section
open scoped VacuumCollapse.Extensions.Matrix

open RSec hiding Free
open Filter MeasureTheory Ext Cal
open WAction hiding N
open Ext.EE.Spot
open Collar (z)
open FG hiding wall
open scoped Real ContDiff Topology Matrix Matrix.Norms.Elementwise

variable [Collar.Theory] [WAction.Theory] [FG.Theory]

sb_fix_matrix

/-! ### A finite-basis estimate -/

section Peel
open SmoothBranching.Extensions

variable {X V W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {σ : Type} {n : ℕ} {x : σ → X}

def Tame (n : ℕ) (x : σ → X) (A : σ → ℝ) (f : σ → X → W) :=
  (∀ i, 0 ≤ A i) ∧ (∀ i, ContDiffAt ℝ n (f i) (x i)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ i, jnorm n (f i) (x i) ≤ C * A i

variable {A B : σ → ℝ}

lemma Tame.sum {ι : Type} [Fintype ι] {f : ι → σ → X → W}
    (a : ∀ i, 0 ≤ A i) (h : ∀ j, Tame n x A (f j)) :
    Tame n x A (fun i => ∑ j, f j i) := by
  choose C c hc using fun j => (h j).2.2
  refine ⟨a, fun i => ?_, (∑ j, C j) + 1, ?_, fun i => ?_⟩
  · change ContDiffAt ℝ n (∑ j, f j i) _
    simp only [Finset.sum_fn]
    exact .sum fun j _ => (h j).2.1 i
  · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => (c j).le) zero_lt_one
  refine (jnorm_sum fun j _ => (h j).2.1 i).trans
    ((Finset.sum_le_sum fun j _ => hc j i).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (a i)

lemma Tame.format {f : σ → X → ℝ} {g : σ → X → W}
    (hf : Tame n x A f) (hg : Tame n x B g) : Tame n x (A * B) (fun i => f i • g i) := by
  obtain ⟨a, f', C, c, hc⟩ := hf
  obtain ⟨b, g', D, d, hd⟩ := hg
  refine ⟨fun i => mul_nonneg (a i) (b i), fun i => (f' i).smul (g' i),
    2^n*C*D, by positivity, fun i => ?_⟩
  rw [Pi.mul_apply, show 2^n*C*D*(A i*B i) = 2^n*(C*A i)*(D*B i) by ring]
  exact (jnorm_smul (f' i) (g' i)).trans (by
    have := jnorm_nonneg n (g i) (x i)
    have := a i
    gcongr
    exact hc i
    exact hd i)

lemma Tame.clm {f : σ → X → V} (hf : Tame n x A f) (L : V →L[ℝ] W) :
    Tame n x A (fun i y => L (f i y)) := by
  obtain ⟨a, f', C, c, hc⟩ := hf
  refine ⟨a, fun i => L.contDiff.contDiffAt.comp _ (f' i),
    (‖L‖+1)*C, by positivity, fun i => ?_⟩
  rw [mul_assoc]
  exact (jnorm_clm_comp L (f' i)).trans (mul_le_mul (by linarith) (hc i)
    (jnorm_nonneg ..) (by positivity))

lemma Tame.insert [FiniteDimensional ℝ V] {f : σ → X → V}
    (hf : Tame n x A f) (F : σ → X → V → W)
    (lin : ∀ i y, IsLinearMap ℝ (F i y))
    (h : ∀ v, Tame n x B (fun i y => F i y v)) :
    Tame n x (A * B) (fun i y => F i y (f i y)) := by
  let b := Module.finBasis ℝ V
  let c j := (b.coord j).toContinuousLinearMap
  convert Tame.sum (A := A * B) (fun i => mul_nonneg (hf.1 i) ((h 0).1 i))
    (fun j => (hf.clm (c j)).format (h (b j))) using 1
  funext i y
  rw [Finset.sum_apply]
  have E := congrArg (IsLinearMap.mk' _ (lin i y)) (b.sum_repr (f i y))
  simp only [map_sum, map_smul] at E
  exact E.symm

lemma Tame.base {K : Set X} (K' : IsCompact K) (hx : ∀ i, x i ∈ K)
    {f : X → W} (h : ∀ y ∈ K, ContDiffAt ℝ n f y) : Tame n x 1 (fun _ => f) := by
  obtain ⟨C, hc⟩ := K'.bddAbove_image
    (fun y hy => (h y hy).continuousAt_jnorm.continuousWithinAt)
  exact ⟨fun _ => zero_le_one, fun i => h _ (hx i), max C 1, by positivity,
    fun i => by rw [Pi.one_apply, mul_one]; exact (hc ⟨_, hx i, rfl⟩).trans (le_max_left ..)⟩

end Peel

lemma nsm {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : X → W} {x}
    (h : SmoothNear f x) (n : ℕ) : ContDiffAt ℝ n f x :=
  h.contDiffAt.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))

lemma mns {h : TDisk} {x} (a : niceM h x) (n : ℕ) : ContDiffAt ℝ n h x :=
  nsm (niceM_real.mp a) _

lemma dm_est {h : TDisk} {x} (a : niceM h x) (n : ℕ) (i) :
    jnorm n (fun y => dm h y i) x ≤ jnorm (n+1) h x := by
  have e : pd i h =ᶠ[𝓝 x] fun y => dm h y i :=
    a.eventually.mono fun _ ay => Matrix.ext (ay.fderiv_D i)
  rw [← jnorm_congr e]
  exact jnorm_pd (by simpa using mns a (n+1)) i

lemma jet_est {h : TDisk} {x} (a : niceM h x) (n : ℕ) :
    ContDiffAt ℝ n (jet h) x ∧ jnorm n (jet h) x ≤ jnorm (n+2) h x := by
  have d : ContDiffAt ℝ n (dm h) x :=
    contDiffAt_pi.mpr fun i => mns (nice_dm a i) _
  have dd : ContDiffAt ℝ n (ddm h) x :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => mns (nice_dm (nice_dm a j) i) _
  refine ⟨(mns a n).prodMk (d.prodMk dd), ?_⟩
  unfold jet
  rw [jnorm_prodMk (mns a n) (d.prodMk dd), jnorm_prodMk d dd]
  refine max_le (jnorm_mono (by omega)) (max_le ?_ ?_)
  · exact (jnorm_pi_le_iff d (jnorm_nonneg ..)).mpr fun i =>
      (dm_est a n i).trans (jnorm_mono (by omega))
  · exact (jnorm_pi_le_iff dd (jnorm_nonneg ..)).mpr fun i =>
      (jnorm_pi_le_iff (contDiffAt_pi.mp dd i) (jnorm_nonneg ..)).mpr fun j =>
        (dm_est (nice_dm a j) n i).trans (dm_est a (n+1) j)

abbrev MJ := Raw.MJ (Fin 4) ℂ

def wt (y : V 4) : MJ → MJ := Raw.weight (algebraMap ℝ ℂ (defZ y))
  (dz ℂ defZ y) (ddz ℂ defZ y)

lemma real_lin (f : MJ → CM 4) (h : IsLinearMap ℂ f) (y) :
    IsLinearMap ℝ (fun v => f (wt y v)) :=
  (((IsLinearMap.mk' _ h).comp
    (IsLinearMap.mk' (wt y) (Raw.weight_linear ..))).restrictScalars ℝ).isLinear

lemma wt_sm (x) (v) : Raw.NiceJet (fun y => wt y v) x :=
  Raw.nice_weight (h := fun _ => v) (nice_map (zNice x)) (nice_dz (zNice x)) (nice_ddz (zNice x))
    ⟨fun _ _ => nice_const _, fun _ _ _ => nice_const _, fun _ _ _ _ => nice_const _⟩

def seed := data z volB baseB

lemma seed_sm (x) : Raw.NiceState seed x :=
  nice_data (zNice x) (muVol _).nice nice_base det_base_ne

/-! ### On a period -/

abbrev period := boxC disk

variable {σ : Type} {A B C : σ → ℝ} {n : ℕ} {f g h : σ → TDisk}

def Box (n : ℕ) (A : σ → ℝ) (f : σ → TDisk) : Prop :=
  (∀ i, 0 ≤ A i) ∧ (∀ i y, y ∈ tube → niceM (f i) y) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ i y, y ∈ period → jnorm n (f i) y ≤ C * A i

def pt (i : σ × period) : V 4 := i.2

def Cost (A : σ → ℝ) (i : σ × period) : ℝ := A i.1

lemma Box.jet' (hf : Box (n+2) A f) :
    Tame n pt (Cost A) (fun i => jet (f i.1)) := by
  obtain ⟨a, s, D, d, hd⟩ := hf
  exact ⟨fun i => a i.1, fun i => (jet_est (s i.1 _ i.2.property.2) n).1, D, d,
    fun i => (jet_est (s i.1 _ i.2.property.2) n).2.trans (hd _ _ i.2.property)⟩

lemma box_of_tame (p : ∀ i, 0 ≤ A i) (s : ∀ i y, y ∈ tube → niceM (f i) y)
    (t : Tame n pt (Cost A) (fun i => f i.1)) : Box n A f := by
  obtain ⟨D, d, hd⟩ := t.2.2
  exact ⟨p, s, D, d, fun i y e => hd (i, ⟨y, e⟩)⟩

lemma Box.lin (a : Box (n+2) A f) : Box n A (fun i => L (f i)) := by
  apply box_of_tame a.1 (fun i y e =>
    nice_dT _ (zNice _) (muVol _).nice nice_base det_base_ne (a.2.1 i y e))
  rw [← mul_one (Cost A)]
  refine a.jet'.insert (fun _ y v => Raw.dS (seed y) (wt y v))
    (fun _ y => real_lin _ (Raw.dT_linear ..) y) ?_
  exact fun v => Tame.base (box_compact isCompact_disk) (fun i => i.2.property)
    (fun y _ => mns (Raw.nice_dT _ (seed_sm _) (wt_sm _ v)) _)

lemma Box.mix (a : Box (n+2) A f) (b : Box (n+2) B g) :
    Box n (A*B) (fun i => M (f i) (g i)) := by
  refine box_of_tame (fun i => mul_nonneg (a.1 i) (b.1 i)) (fun i y e =>
    nice_d2T _ (zNice _) (muVol _).nice nice_base det_base_ne (a.2.1 i y e) (b.2.1 i y e)) ?_
  rw [show Cost (A*B) = Cost A * (Cost B * 1) by rw [mul_one]; rfl]
  refine a.jet'.insert (fun i y u => Raw.d2S (seed y) (wt y u) (wjet z (g i.1) y))
    (fun _ y => real_lin _ (Raw.d2T_linear1 ..) y) fun u => ?_
  refine b.jet'.insert (fun _ y v => Raw.d2S (seed y) (wt y u) (wt y v))
    (fun _ y => real_lin _ (Raw.d2T_linear2 ..) y) ?_
  exact fun v => Tame.base (box_compact isCompact_disk) (fun i => i.2.property)
    (fun y _ => mns (Raw.nice_d2T _ (seed_sm _) (wt_sm _ u) (wt_sm _ v)) _)

lemma Box.cub (a : Box (n+2) A f) (b : Box (n+2) B g) (c : Box (n+2) C h) :
    Box n (A*B*C) (fun i => N (f i) (g i) (h i)) := by
  refine box_of_tame (fun i => mul_nonneg (mul_nonneg (a.1 i) (b.1 i)) (c.1 i)) (fun i y e =>
    nice_d3T _ (zNice _) (muVol _).nice nice_base det_base_ne
      (a.2.1 i y e) (b.2.1 i y e) (c.2.1 i y e)) ?_
  rw [show Cost (A*B*C) = Cost A * (Cost B * (Cost C * 1)) by rw [mul_one, ← mul_assoc]; rfl]
  refine a.jet'.insert (fun i y u => Raw.d3S (seed y)
    (wt y u) (wjet z (g i.1) y) (wjet z (h i.1) y))
    (fun _ y => real_lin _ (Raw.d3T_linear1 ..) y) fun u => ?_
  refine b.jet'.insert (fun i y v => Raw.d3S (seed y) (wt y u) (wt y v) (wjet z (h i.1) y))
    (fun _ y => real_lin _ (Raw.d3T_linear2 ..) y) fun v => ?_
  refine c.jet'.insert (fun _ y w => Raw.d3S (seed y) (wt y u) (wt y v) (wt y w))
    (fun _ y => real_lin _ (Raw.d3T_linear3 ..) y) ?_
  exact fun w => Tame.base (box_compact isCompact_disk) (fun i => i.2.property)
    (fun y _ => mns (Raw.nice_d3T _ (seed_sm _) (wt_sm _ u) (wt_sm _ v) (wt_sm _ w)) _)

lemma Box.mono (a : Box n A f) {m} (e : m ≤ n) : Box m A f := by
  obtain ⟨D, d, hd⟩ := a.2.2
  exact ⟨a.1, a.2.1, D, d, fun i y h => (jnorm_mono e).trans (hd i y h)⟩

lemma Box.add (a : Box n A f) (b : Box n A g) : Box n A (fun i => f i + g i) := by
  obtain ⟨D, d, hd⟩ := a.2.2
  obtain ⟨E, e, he⟩ := b.2.2
  refine ⟨a.1, fun i y h => (a.2.1 i y h).add (b.2.1 i y h), D+E, by positivity, fun i y h => ?_⟩
  rw [add_mul]
  exact (jnorm_add (mns (a.2.1 i y h.2) n) (mns (b.2.1 i y h.2) n)).trans
    (add_le_add (hd i y h) (he i y h))

lemma Box.strip {p} (a : Box (n+p) A f) (s : ∀ i, Wild p (f i)) :
    Box n A (fun i => stripM p (f i)) := by
  obtain ⟨D, d, hd⟩ := a.2.2
  obtain ⟨E, e, he⟩ := jnorm_stripM p n
  refine ⟨a.1, fun i y h => ((s i).order y h).strip, E*D, by positivity, fun i y h => ?_⟩
  rw [mul_assoc]
  exact he (fun x z => (s i).order x (defZ_nonneg.mp z)) (defZ_nonneg.mpr h.2)
    (fun x z eq => hd i x ⟨eq.symm ▸ h.1, defZ_nonneg.mp z⟩)

-- Period reduction as in RSec.TLocal.jnorm_le_TNorm

lemma slab_to_global {h} (H : TLocal h) {D : ℝ}
    (hb : ∀ y ∈ period, jnorm n h y ≤ D) : ∀ y ∈ tube, jnorm n h y ≤ D := by
  have sm {x} (hx : x ∈ tube) : ContDiffAt ℝ n h x :=
    (H.smooth x hx).of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  have per {v} (hv : v ∈ disk) :
      Function.Periodic (fun t => jnorm n h (tx t v)) (2 * π) := by
    intro t
    dsimp only
    have he : tx (t + 2*π) v = tx t v + tx (2*π) 0 := by rw [← tx_add, add_zero]
    have sp : ContDiffAt ℝ n (fun y => h (y + tx (2*π) 0)) (tx t v) := by
      refine ContDiffAt.comp (f := fun y => y + tx (2*π) 0) _ (sm ?_)
        (contDiffAt_id.add contDiffAt_const)
      rw [← he]
      exact tx_mem_tube.mpr hv
    have hx : tx t v ∈ tube := tx_mem_tube.mpr hv
    rw [he, ← jnorm_comp_add_right, ← jnormWithin_eq_jnorm tube_uniqueDiffOn hx sp,
      ← jnormWithin_eq_jnorm tube_uniqueDiffOn hx (sm hx), ← shiftT_eq]
    exact jnormWithin_congr H.per.eventuallyEq_nhdsWithin hx

  intro y hy
  obtain ⟨s, hs, e⟩ := (per hy).exists_mem_Ico (by positivity) (y 0) 0
  rw [tx_sp] at e
  rw [e]
  apply hb
  simpa [period, boxC, Ic] using And.intro (Set.Ico_subset_Icc_self hs) (show sp y ∈ disk from hy)

lemma box_good {p} (a : ∀ i, Good p (f i)) : Box n (fun i => TNorm n (f i)) f :=
  ⟨fun _ => TNorm_nonneg .., fun i => (a i).nice, 1, zero_lt_one, fun i y e =>
    by rw [one_mul]; exact (a i).local_disk.jnorm_le_TNorm _ _ e.2⟩

lemma Box.tame (a : Box n A f) : Tame n pt (Cost A) (fun i => f i.1) := by
  obtain ⟨D, d, hd⟩ := a.2.2
  exact ⟨fun i => a.1 _, fun i => mns (a.2.1 i.1 _ i.2.property.2) _, D, d,
    fun i => hd i.1 _ i.2.property⟩

lemma box_tilt (a : Box n A f) (s : ∀ i, Homogeneous (f i)) :
    Box n A (fun i => tilt (f i)) := by
  apply box_of_tame a.1 (fun i => (til (s i)).nice)
  let p (x : V 4) := x 0 / (2*π)
  have t : Tame n (pt (σ := σ)) 1 (fun _ => p) :=
    Tame.base (box_compact isCompact_disk) (fun i => i.2.property) (by unfold p; fun_prop)
  rw [← one_mul (Cost A)]
  convert t.format a.tame using 1
  funext i y
  rw [tilt_eq]
  exact Complex.coe_smul _ _

lemma pair_small {a b : CM 4} {D E} (ha : ‖a‖ ≤ D) (hb : ‖b‖ ≤ E) :
    ‖EE.pair a b‖ ≤ 16*D*E := by
  calc
    _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, D*E := by
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [norm_mul]
      exact mul_le_mul ((Matrix.norm_entry_le_entrywise_sup_norm _).trans ha)
        ((Matrix.norm_entry_le_entrywise_sup_norm _).trans hb)
        (norm_nonneg _) ((norm_nonneg _).trans ha)
    _ = _ := by simp; ring

lemma vote_eqn {f h : TDisk} {x} (a : OrderM 4 f x) (e : defZ x ≠ 0) :
    vote h f x = EE.pair (h x) (stripM 4 f x) := by
  unfold vote
  have h : f x = (defZ x)^4 • stripM 4 f x := by have t := hood_self a.eqn; exact t
  rw [h, ← Complex.coe_smul ((defZ x)^4), EE.pair_smul,
    ← Complex.real_smul, inv_smul_smul₀ (pow_ne_zero _ e)]

theorem flux_bound : ∃ C : ℝ, 0 < C ∧
    ∀ {h k}, Homogeneous h → Homogeneous k →
      ‖flux h k‖ ≤ C * TNorm 8 h * TNorm 8 k := by
  let σ := {k // Homogeneous k}
  have b := box_good (n := 8) (f := fun k : σ => k.1) (fun k => H k.property)
  obtain ⟨C, c, hc⟩ := (((box_tilt b (fun k => k.property)).mono
    (show 0+4+2 ≤ 8 by decide)).lin.strip (n := 0)
      (fun k => (tiltedL k.property).toWild)).2.2
  refine ⟨16*C*(volume.real Dia.slab + 1), mul_pos (mul_pos (by norm_num) c)
    (add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one), fun {h k} a b => ?_⟩
  unfold flux
  refine (norm_setIntegral_le_of_norm_le_const (C := 16 * TNorm 8 h * (C * TNorm 8 k))
    finite_slab ?_).trans ?_
  · intro x e
    have hx := box_sub (slab_sub e)
    change ‖vote h (L (tilt k)) x‖ ≤ _
    rw [vote_eqn ((tiltedL b).order _ hx.2) e.2.ne']
    exact pair_small ((norm_le_jnorm ..).trans ((H a).local_disk.jnorm_le_TNorm _ _ hx.2))
      ((norm_le_jnorm ..).trans (hc ⟨k, b⟩ x hx))
  · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg (mul_nonneg (by norm_num) (TNorm_nonneg ..)) (mul_nonneg c.le (TNorm_nonneg ..)))).trans (le_of_eq (by ring))

variable [Echo.RealOps] [Echo.RealTheory] (Q : Quench)

lemma Box.src_bound (a : Box (n+4) A f) (s : ∀ i, Target (f i)) :
    ∃ D : ℝ, 0 < D ∧ ∀ i, TNorm n (src (f i)) ≤ D * A i := by
  obtain ⟨D, d, hd⟩ := (a.strip (fun i => (s i).toWild)).2.2
  refine ⟨D, d, fun i => TNorm_le (mul_nonneg d.le (a.1 _))
    (slab_to_global (s i).compat.toTLocal (fun y e => ?_))⟩
  unfold src
  rw [jnorm_neg]
  exact hd i y e

lemma Box.second_global (a : Box (4*n+1006) A f) (b : Box (4*n+1006) B g)
    (af : ∀ i, OpenLeg (f i)) (ag : ∀ i, OpenLeg (g i)) :
    ∃ D : ℝ, 0 < D ∧ ∀ i x, jnorm n (second (f i) (g i)) x ≤ D * (A*B) i := by
  have m := fun i => M_ok (af i) (ag i)
  obtain ⟨D, d, hd⟩ := (a.mix (n := 4*n+1000+4) b).src_bound m
  obtain ⟨E, e, he⟩ := Echo.RealTheory.sec_bound n
  refine ⟨E*D, by positivity, fun i x => ?_⟩
  rw [mul_assoc]
  exact (he _ (m i).compat x).1.trans (mul_le_mul_of_nonneg_left (hd i) e.le)

lemma Box.two (a : Box (4*n+1006) A f) (b : Box (4*n+1006) B g)
    (af : ∀ i, OpenLeg (f i)) (ag : ∀ i, OpenLeg (g i)) :
    Box n (A*B) (fun i => second (f i) (g i)) := by
  obtain ⟨D, d, hd⟩ := a.second_global b af ag
  exact ⟨fun i => mul_nonneg (a.1 i) (b.1 i), fun i => (U (af i) (ag i)).nice,
    D, d, fun i x _ => hd i x⟩

lemma Box.ob (a : Box (4*(n+2)+1006) A f) (b : Box (4*(n+2)+1006) B g)
    (c : Box (4*(n+2)+1006) C h)
    (af : ∀ i, OpenLeg (f i)) (ag : ∀ i, OpenLeg (g i)) (ah : ∀ i, OpenLeg (h i)) :
    Box n (A*B*C) (fun i => obs (f i) (g i) (h i)) := by
  have e : n+2 ≤ 4*(n+2)+1006 := by omega
  have x := (a.two c af ah).mix (b.mono e)
  have y := (b.two c ag ah).mix (a.mono e)
  rw [mul_right_comm] at x
  rw [mul_comm _ A, ← mul_assoc] at y
  exact ((((a.mono e).cub (b.mono e) (c.mono e)).add
    ((a.two b af ag).mix (c.mono e))).add x).add y

lemma box_of_open (af : ∀ i, OpenLeg (f i)) {m} (e : n ≤ m) :
    Box n (fun i => TNorm m (f i)) f :=
  (box_good (fun i => G (af i))).mono e

abbrev Leg := {h // OpenLeg h}

theorem second_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {h k}, OpenLeg h → OpenLeg k → ∀ x,
      jnorm n (second h k) x ≤ C * TNorm (4*n+2000) h * TNorm (4*n+2000) k := by
  have e : 4*n+1006 ≤ 4*n+2000 := by omega
  have a := fun i : Leg × Leg => i.1.property
  have b := fun i : Leg × Leg => i.2.property
  obtain ⟨D, d, hd⟩ := (box_of_open a e).second_global (box_of_open b e) a b
  refine ⟨D, d, fun {h k} p q x => ?_⟩
  rw [mul_assoc]
  exact hd (⟨h, p⟩, ⟨k, q⟩) x

include Q in
theorem third_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {h k g}, OpenLeg h → OpenLeg k → OpenLeg g →
      ∃ w, RSec.Free w ∧ Echo.realFree w = (third h k g).2 ∧
        ∀ x, jnorm n (third h k g).1 x + eSup n w ESU.half ≤
          let m := 16*n+10000
          C * TNorm m h * TNorm m k * TNorm m g := by
  have e : 4*(4*n+1000+4+2)+1006 ≤ 16*n+10000 := by omega
  have a := fun i : Leg × Leg × Leg => i.1.property
  have b := fun i : Leg × Leg × Leg => i.2.1.property
  have c := fun i : Leg × Leg × Leg => i.2.2.property
  obtain ⟨D, d, hd⟩ := ((box_of_open a e).ob (box_of_open b e) (box_of_open c e)
    a b c).src_bound (fun i => ok Q (a i) (b i) (c i))
  obtain ⟨E, e', he⟩ := Echo.RealTheory.sec_bound n
  obtain ⟨F, f, hf⟩ := Echo.RealTheory.sec_slope_bound
  have : 0 < E + F n := add_pos e' (f n)
  refine ⟨(E+F n)*D, by positivity, fun {h k g} p q r => ?_⟩
  have t := (ok Q p q r).compat
  obtain ⟨w, sw, ew, hw⟩ := hf _ t
  refine ⟨w, sw, ew, fun x => (add_le_add (he _ t x).1 (hw n)).trans ?_⟩
  rw [← add_mul]
  have d' := hd (⟨h, p⟩, ⟨k, q⟩, ⟨g, r⟩)
  simp only [Pi.mul_apply] at d'
  refine (mul_le_mul_of_nonneg_left d' this.le).trans (le_of_eq ?_)
  simp only [mul_assoc]

include Q in
theorem vertexLaws : VertexLaws where
  exact_second := exact₂
  pair_second := pair_second Q
  exact_third a b c := (ok Q a b c).exact_sol
  odd_third := odd_third Q
  slope_third := slope₃ Q
  vac_third := vac_third Q
  second_bound := second_bound
  third_bound := third_bound Q
  second_swap _ _ := second_swap _ _
  second_add := second_add
  second_smul r _ _ a b := second_scale a (open_smul r a) b (fun _ _ => rfl)
  second_dag := second_dag
  second_shift s _ _ a := second_shift s a
  second_invert := second_invert
  third_swap _ _ _ := third_swap _ _ _
  third_cycle _ _ _ := third_cycle _ _ _
  third_add := third_add Q
  third_smul r _ _ _ a b c := third_scale Q a (open_smul r a) b c (fun _ _ => rfl)
  third_dag := third_dag Q
  third_shift s _ _ _ a := third_shift Q s a
  third_invert := third_invert Q
  flux_drive := flux_drive
  flux_projects := projects
  flux_affine a b _ c := flux_affine a b c
  flux_bound := flux_bound
  flux_swap := flux_swap
  flux_add := flux_add
  flux_smul r _ _ a := flux_smul r a
  flux_dag _ := flux_dag
  flux_shift s _ _ a := flux_shift s a
  flux_vary m _ _ a := Act.flux_vary m a
  vertex_tally a b c d _ _ _ e := vertex_tally Q a b c d e
  flux_third := flux_third Q
  vertex_swap := vertex_swap Q
  vertex_cycle := vertex_cycle Q
  vertex_add a e b c d := vertex_add Q a b c d e
  vertex_smul r _ _ _ _ a b c d := vertex_smul Q a b c d r
  vertex_dag := vertex_dag Q
  vertex_shift s _ _ _ _ a b c d := vertex_shift Q a b c d s
  vertex_vary m _ _ _ _ a b c d := vertex_vary Q a b c d m

theorem vertexTheory : VertexTheory where
  laws := vertexLaws
  exact_normal := exact_normal
  open_add := open_add
  open_smul r _ a := open_smul r a
  open_dag := open_dag
  open_vary m _ a := Act.open_vary m a
  open_shift s _ a := open_shift s a
  open_invert := open_invert
  open_dt := Act.open_dt
  hom_add := hom_add
  hom_smul r _ a := hom_smul r a
  hom_dag := hom_dag
  hom_vary m _ a := Act.hom_vary m a
  L_eq_zero := L_eq_zero
  vac1 := vac1
  vac2 a b c _ e := by rw [add_comm]; exact vac2' a b c e
  corner_smul r _ a := corner_smul (mild_of_normal a) r
  corner_dag a := corner_dag (good a).toWild
  corner_congr a b := corner_congr (good a).toWild (good b).toWild
  corner_shift := corner_shift
  corner_invert _ := corner_invert _
  corner_dt := Act.corner_dt
  corner_vary m _ a _ _ d := Act.corner_vary m a d
  corner_vary_dag m _ a := Act.corner_vary_dag m a

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ward.Green.vertexTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Green
