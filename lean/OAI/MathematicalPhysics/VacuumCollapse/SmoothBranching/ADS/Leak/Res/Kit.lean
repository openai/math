module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Res.Tools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.ResPlateau
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsResolver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsArrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralRadial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI

/-!
# Resolvent of a sum of squares

We use the resolvent in place of flow smoothing, for the leakage argument
around ADS ysetup (cf. `Resolver.Tools`). This module works out the
general method; we'll apply it both for a fixed pair of frequency
thresholds and for moving thresholds.

`Kit` is the general sum-of-squares setting. The resolvent and its
properties: `Kit.R`, `Kit.spec`, `Kit.deepR`. Using powers and flat
cutoffs we obtain estimates `Kit.receipt` suited for overspill, with
consequences `Applied.reg`, `Applied.reject`.

Specifically:

* We pass from the L² form bound to one at general Sobolev weights via
  a double commutator (lower order and quadratically small).
  Thus the principal symbol calculus, though it doesn't need to include
  the resolvent itself, will give us global regularity and energy bounds.
* We apply the algebra argument (`Alphabet`). Rescaled letter commutators
  preserve the class of anisotropic first-order operators: by the bracket
  law for the underlying normalized vector fields; remaining discrepancies
  of order 0 are seen via principal symbols again.
* For locality we also estimate tile commutators in that framework.
* We justify a flat cutoff iteration. We'll want to go on iterating
  “infinitely”, so we also check definability (`plateau_receipt`).
  The resulting cutoff estimates include regularity in all words and
  rejection of narrow inputs to all orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Res

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Plateau.Tac

open RM Micro Ultra Years
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

theorem evAll {ι : Type} [Finite ι] {P : Hy (ι → Prop)}
    (h : ∀ i, Ev (P i)) : Ev (∀ i, P i) :=
  Filter.eventually_all.mpr h

variable {ι I : Type}

def wc (w : Wt I) (q : MatOp I I) : MatOp I I :=
  MatOp.weight w ⊚ q - q ⊚ MatOp.weight w

theorem wc_ap (w : Wt I) (q : MatOp I I) (x : Arr I) :
    wc w q x = weightOp w (q x) - q (weightOp w x) := by
  rw [wc, MatOp.sub_ap, ← MatOp.run_weight, MatOp.weight_eq, MatOp.diag_mul_ap, MatOp.mul_diag_ap]

theorem weighted_energy (w : Wt I) (q : MatOp I I) (x : Arr I) (a : ℝ)
    (hx : Fits w x)
    (h : a ≤ (pair (weightOp w x) (q (weightOp w x))).re)
    (hs : pair (q x) (weightOp w (weightOp w x)) =
      pair x (q (weightOp w (weightOp w x))))
    (he : MBd w w⁻¹ (wc w (wc w q)) 1) :
    wnorm w x ^ 2 + 2 * a ≤ 2 * (wpair w x ((1 + q) x)).re := by
  have hc := (he.ap hx.self).pair_le hx.self
  rw [← conj_pair, RCLike.norm_conj] at hc
  have hl := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hc)
  rw [wc_ap, wc_ap, wc_ap, pair_sub_right, pair_weightOp, pair_sub_right, pair_sub_right,
      pair_weightOp _ x, ← hs, ← conj_pair, ← pair_weightOp, Complex.sub_re, Complex.sub_re,
      Complex.sub_re, Complex.conj_re] at hl
  rw [MatOp.add_ap, MatOp.one_ap, wpair, map_add, pair_add_right, ← wpair, hx.wpair_self,
      Complex.add_re, Complex.ofReal_re, pair_weightOp, ← conj_pair, Complex.conj_re]
  linarith only [hl, h]

variable [Request] [Design] [Scene]

/-- Input sum-of-squares data. -/
structure Kit (ι I : Type) [Fintype ι] where
  J : Hy (ι → COp I I)
  G : Hy (ι → ι → COp I I)
  v : Hy (ι → ESU → V 4)
  δ : Hy ℝ
  mom (i : ι) : Ev (momOp (v i) = J i)
  coeff (i : ι) : Coeff faint δ (v i)
  bracket (i j : ι) :
    ∃ a : Hy (ι → ESU → ℝ), (∀ k, Coeff faint δ (a k)) ∧
      Ev (∀ p, vfBracket (v i) (v j) p = ∑ k, a k p • v k p)
  good : Good G
  small : δ ≺[faint] 1
  enough : 1 ≲[coarse] δ

section Weight
variable [Fintype I] [RadialAPI] [SymbolAPI] [DecidableEq I]
local notation "W" s:max => MatOp.weight (full (I := I) s)

theorem weight_principal (s : ℝ) :
    Principal faint 1 s (W s)
      (fun _ p => ((Real.sqrt (p ⬝ᵥ p) ^ s : ℝ) : ℂ) • 1) := by
  have h := principal_lam_profile (I := I) s 0 (f := fun _ => 1) contDiff_const
    ⟨0, by intros; rfl⟩ (by simp) (by simp) (d := 1) (.of_forall one_pos)
  simp only [lamProfile, neg_zero, Real.rpow_zero, add_zero, Complex.real_smul, mul_one] at h
  exact h.mono_budget (Budget.base_le _)

omit [DecidableEq I] in
theorem weight_comm {a : Hy ℝ} {n : ℝ} {T : Hy (COp I I)}
    (h : Smooth faint a n T) (s : ℝ) :
    Smooth faint a (s + n - 1) (W s ⊚ T - T ⊚ W s) := by
  classical
  simpa only [one_mul] using (weight_principal s).scalar_comm_smooth h
    (.of_forall (by intros; rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]))

end Weight

namespace Kit

variable [Fintype ι] (k : Kit ι I)
def r : Hy ℝ := k.good.positive.choose
def L [UIdx] : COp I I := quad k.J k.G
def A [UIdx] : COp I I := 1 + k.L
def R [UIdx] : COp I I := Gal.inverse k.A

def markSq [UIdx] (x : CField I) : ℝ :=
  k.r * ∑ i, wnorm 1 (k.J i x) ^ 2

theorem rpos : Ev (0 < k.r) := k.good.positive.choose_spec.2.1
theorem rscale : k.r ≐[faint] 1 := k.good.positive.choose_spec.1

theorem markSq_nn (x : Hy (CField I)) : Ev (0 ≤ k.markSq x) := by
  filter_upwards [k.rpos] with _ h
  unfold markSq
  positivity

theorem markSq_ge (i : ι) (x : Hy (CField I)) :
    Ev (k.r * wnorm 1 (k.J i x) ^ 2 ≤ k.markSq x) := by
  filter_upwards [k.rpos] with _ h
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun j => wnorm 1 (k.J j x) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) h.le

theorem adjJ (i : ι) : Ev ((k.J i)† = k.J i) := by
  filter_upwards [k.mom i] with _ e
  rw [← e, dag_momOp]

variable [Fintype I] [RoughAPI]

theorem smoothJ (i : ι) : Smooth faint k.δ 1 (k.J i) :=
  (k.coeff i).smooth_momOp.congr (k.mom i)

theorem readyJ (i : ι) : Ready Full Full (k.J i) := (k.smoothJ i).ready

theorem readyG (i j : ι) : Ready Full Full (k.G i j) := (k.good.smooth i j).ready

theorem smoothL : Smooth faint (k.δ * k.δ) 2 k.L := by
  refine .sum fun i _ => .sum fun j _ => ?_
  simpa only [one_mul, zero_add, one_add_one_eq_two] using
    (k.smoothJ i).mul ((k.good.smooth i j).mul (k.smoothJ j))

theorem readyL : Ready Full Full k.L := k.smoothL.ready
theorem readyA : Ready Full Full k.A := (Ready.one Full.testDom).add k.readyL

theorem adjL : Ev (k.L† = k.L) := by
  have h : Ev (∀ i j, (k.J i ⊚ k.G i j ⊚ k.J j)† = k.J j ⊚ k.G j i ⊚ k.J i) := by
    refine evAll fun i => evAll fun j => ?_
    filter_upwards [k.adjJ i, k.adjJ j, k.good.adj i j,
      (k.readyJ j).mul_assoc (k.readyG j i) (k.readyJ i)] with _ a b c d
    rw [MatOp.dag_mul, MatOp.dag_mul, a, b, c, d]
  filter_upwards [h] with _ h
  simp only [L, quad, MatOp.dag_sum, h]
  rw [Finset.sum_comm]

theorem adjA : Ev (k.A† = k.A) := by
  filter_upwards [k.adjL] with _ h
  rw [A, MatOp.dag_add, MatOp.dag_one, h]

theorem lowerL {x : Hy (CField I)} (hx : Full x) :
    Ev (k.markSq x ≤ (pair x (k.L x)).re) := by
  have hf : Ev (∀ i, Fits 1 (k.J i x)) := evAll fun i => ((k.readyJ i).ap hx).l2
  have h : Ev (∀ i j, pair x ((k.J i ⊚ k.G i j ⊚ k.J j) x) =
      pair (k.J i x) (k.G i j (k.J j x))) := by
    refine evAll fun i => evAll fun j => ?_
    have t := (k.readyG i j).mul (k.readyJ j)
    filter_upwards [(k.readyJ i).mul_ap t hx, (k.readyJ i).law' (t.ap hx) hx,
      k.adjJ i, (k.readyG i j).mul_ap (k.readyJ j) hx] with _ e f g r
    rw [e, f, g, r]
  filter_upwards [hf, h, k.good.positive.choose_spec.2.2] with _ hf h g
  simp only [L, quad, MatOp.sum_ap, pair_sum_right, Complex.re_sum, h]
  exact g (fun i => k.J i x) hf

theorem lowerA {x : Hy (CField I)} (hx : Full x) :
    Ev (wnorm 1 x ^ 2 + k.markSq x ≤ (pair x (k.A x)).re) := by
  filter_upwards [k.lowerL hx, hx.l2] with _ h f
  rw [A, MatOp.add_ap, MatOp.one_ap, pair_add_right, f.pair_self, Complex.add_re, Complex.ofReal_re]
  exact add_le_add le_rfl h

/-! ## Weighted coercivity via double commutator -/

variable [SymbolAPI] [RadialAPI]

theorem double_comm (s : ℝ) :
    Ev (MBd (full s) (full s)⁻¹ (wc (full s) (wc (full s) k.L)) 1) := by
  have h : OMB faint (full s) (full (-s)) (wc (full s) (wc (full s) k.L)) (k.δ * k.δ) :=
    (weight_comm (weight_comm k.smoothL s) s).shift.omb (by linarith)
  obtain ⟨c, hc, hb⟩ := h
  have hs : Ev (c ≤ 1) := by price [hb, k.small]
  filter_upwards [hc, hs] with _ hc hs
  rw [← full.neg]
  exact MBd.mono hc hs

omit [Fintype ι] in
theorem readyWt (s : ℝ) : Ready Full Full (MatOp.weight (full (I := I) s)) := by
  classical
  exact (weight_principal s).smooth.ready

omit [Fintype I] [SymbolAPI] [RadialAPI] [RoughAPI] in
theorem fullWt {x : Hy (CField I)} (hx : Full x) (s : ℝ) :
    Full (weightOp (full s) x) := by
  intro t
  simpa only [fits_weightOp_iff, ← SobWt.add] using hx (t + s)

theorem energy {x : Hy (CField I)} (hx : Full x) (s : ℝ) :
    Ev (wnorm (full s) x ^ 2 + 2 * k.markSq (weightOp (full s) x) ≤
      2 * (wpair (full s) x (k.A x)).re) := by
  have hy := fullWt hx s
  filter_upwards [hx s, k.lowerL hy, k.readyL.law hx (fullWt hy s), k.adjL, k.double_comm s]
    with _ f h p e d
  exact weighted_energy _ _ _ _ f h (by rwa [e] at p) d

theorem strong (s : ℝ) : Ev (Gal.Strong k.A (full s)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  filter_upwards [k.energy (Full.testDom.fin hx) s, k.markSq_nn (weightOp (full s) x)] with _ h nn
  exact le_trans (le_add_of_nonneg_right (by positivity)) h

theorem mbdR (s : ℝ) : Ev (MBd (full s) (full s) k.R 2) :=
  (k.strong s).mono fun h => h.inverse_bd

theorem obR (s : ℝ) : OMB faint (full s) (full s) k.R 1 :=
  ⟨_, k.mbdR s, .const _⟩

theorem shiftR : Shift faint 1 0 .F .F k.R :=
  ⟨fun s => by rw [add_zero]; exact k.obR s⟩

theorem readyR : Ready Full Full k.R := k.shiftR.ready

theorem AR : Ev (k.A ⊚ k.R = 1) := by
  have h : Ev (∀ i, Fits 1 (k.A†.col i)) :=
    ev_forall.mpr fun i => (k.readyA.dag.col i).l2
  filter_upwards [k.strong 0, h] with _ ha h
  rw [full.zero] at ha
  exact ha.inverse_cancel h

theorem adjR : Ev (k.R† = k.R) := by
  filter_upwards [k.AR, k.adjA, k.readyR.dag.mul_assoc k.readyA k.readyR] with _ e g w
  have d := congrArg MatOp.dag e
  rw [MatOp.dag_mul, g, MatOp.dag_one] at d
  symm
  rwa [d, e, MatOp.one_mul, MatOp.mul_one] at w

theorem RA : Ev (k.R ⊚ k.A = 1) := by
  filter_upwards [k.AR, k.adjA, k.adjR] with _ e a r
  simpa only [MatOp.dag_mul, r, a, MatOp.dag_one] using congrArg MatOp.dag e

theorem solve {x : Hy (CField I)} (hx : Full x) : Ev (k.A (k.R x) = x) := by
  filter_upwards [k.readyA.mul_ap k.readyR hx, k.AR] with _ e g
  rw [← e, g, MatOp.one_ap]

theorem firm : Ev (Firm k.R) := by
  have h : Ev (∀ x, FinSupp x → wnorm 1 (k.R x) ^ 2 ≤ (pair x (k.R x)).re) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have hx' := Full.testDom.fin hx
    filter_upwards [k.lowerA (k.readyR.ap hx'), k.markSq_nn (k.R x), k.solve hx'] with _ p nn e
    rw [e, ← conj_pair, Complex.conj_re] at p
    exact (le_add_of_nonneg_right nn).trans p
  filter_upwards [h, k.adjR, k.mbdR 0] with _ h e m
  rw [full.zero] at m
  exact Firm.of_test e m.maps h

/-! ## Resolvent bounds with letters attached -/

theorem j_weight_res (i : ι) (s : ℝ) :
    OMB faint (full s) 1 (k.J i ⊚ MatOp.weight (full s) ⊚ k.R) 1 := by
  refine RMB.of_test fun x hf hb => ?_
  have hx := Full.testDom.fin hf
  have hy := k.readyR.ap hx
  let z : Hy (CField I) := weightOp (full s) (k.R x)
  have h : Ev (k.r * wnorm 1 (k.J i z) ^ 2 ≤ 2) := by
    filter_upwards [k.solve hx, k.mbdR s, hb, k.energy hy s, k.markSq_ge i z] with _ e m b w a
    have c := (Complex.re_le_norm _).trans ((m.ap b).wpair_le b)
    rw [e] at w
    exact a.trans (by dsimp only [z]; linarith only [w, c, sq_nonneg (wnorm (full s) (k.R x))])
  have hz : Full z := fullWt hy s
  have b : OBall faint 1 (k.J i z) 1 :=
    RBall.iff.mpr ⟨((k.readyJ i).ap hz).l2, by price [h, k.rscale, k.rpos]⟩
  refine b.congr ?_
  filter_upwards [(k.readyJ i).mul_ap ((readyWt s).mul k.readyR) hx,
    (readyWt s).mul_ap k.readyR hx] with _ e g
  rw [e, g, MatOp.run_weight]

theorem obJR (i : ι) (s : ℝ) :
    OMB faint (full s) (full s) (k.J i ⊚ k.R) 1 := by
  have g := weight_comm ((k.smoothJ i).mono k.small.bound) s
  rw [add_sub_cancel_right] at g
  have c := g.shift.omb_one.mul (k.obR s)
  simp only [one_mul] at c
  have h : OMB faint (full s) 1 (MatOp.weight (full s) ⊚ k.J i ⊚ k.R) 1 := by
    refine (c.add (k.j_weight_res i s)).congr ?_
    filter_upwards [(readyWt s).mul_assoc (k.readyJ i) k.readyR,
      (k.readyJ i).mul_assoc (readyWt s) k.readyR] with _ e g
    rw [MatOp.sub_mul, e, g, sub_add_cancel]
  refine RMB.of_test fun x hf hb => ?_
  obtain ⟨c, hc, hb'⟩ := h.ap (RBall.of_ball hb)
  refine ⟨c, ?_, by simpa only [one_mul] using hb'⟩
  filter_upwards [hc] with _ hc
  change Ball 1 ((MatOp.weight (full s) ⊚ _) x) c at hc
  rwa [MatOp.weight_eq, MatOp.diag_mul_ap, ← MatOp.weight_eq, MatOp.run_weight,
    ball_weightOp_iff, one_mul] at hc

theorem obJRJ (i j : ι) : OMB faint 1 1 (k.J i ⊚ k.R ⊚ k.J j) 1 := by
  refine RMB.of_test fun x hf hb => ?_
  have hx := Full.testDom.fin hf
  have t := k.readyJ j
  have hu := t.ap hx
  let z : Hy (CField I) := k.R (k.J j x)
  have hz : Full z := k.readyR.ap hu
  have h (l : ι) : Ev (k.r * wnorm 1 (k.J l z) ^ 2 ≤ wnorm 1 (k.J j z)) := by
    have solve : Ev (k.A z = k.J j x) := k.solve hu
    filter_upwards [k.lowerA hz, solve, k.markSq_ge l z, t.law' hx hz,
      k.adjJ j, (t.ap hz).l2, hb] with _ p e a w g f b
    rw [e, w, g] at p
    have c := f.self.wpair_le b
    rw [wpair_one, mul_one] at c
    exact a.trans ((le_add_of_nonneg_left (sq_nonneg _)).trans
      (p.trans ((Complex.re_le_norm _).trans c)))
  have b : OBall faint 1 (k.J i z) 1 :=
    RBall.iff.mpr ⟨((k.readyJ i).ap hz).l2, by price [h i, h j, k.rscale, k.rpos]⟩
  refine b.congr ?_
  filter_upwards [(k.readyJ i).mul_ap (k.readyR.mul t) hx, k.readyR.mul_ap t hx] with _ e g
  rw [e, g]

end Kit

/-! ## Substituting in momenta -/

variable [Fintype I] [RoughAPI]
section
variable [Fintype ι] [SymbolAPI]

def pick [Period] (a : ESU → ℝ) : COp I I := scalarOp (fun p => (a p : ℂ))

theorem substitute {d e : Hy ℝ} {a : Hy (ι → ESU → ℝ)} {v : Hy (ι → ESU → V 4)}
    {w : Hy (ESU → V 4)}
    (ha : ∀ i, Coeff faint d (a i)) (hv : ∀ i, Coeff faint e (v i))
    (he : Ev (∀ p, w p = ∑ i, a i p • v i p)) :
    Smooth faint (d * e) 0 (momOp (I := I) w - ∑ i, pick (a i) ⊚ momOp (v i)) := by
  classical
  have hw : Coeff faint (d * e) w := (Coeff.sum fun i _ => (ha i).smul (hv i)).congr
    (he.mono fun h => (funext h).symm)
  have h : Principal faint (d * e) 1 (momOp (I := I) w - ∑ i, pick (a i) ⊚ momOp (v i)) 0 := by
    have hp := Principal.sum (s := Finset.univ) fun i _ =>
      ((ha i).ofReal.principal_scalarOp (I := I)).mul (hv i).principal_momOp
    rw [zero_add] at hp
    refine (hw.principal_momOp.sub hp).congr (.of_forall rfl) ?_
    filter_upwards [he] with _ h q p hp'
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.zero_apply, smul_mul_assoc, one_mul,
      Complex.coe_smul, h, sum_dotProduct, smul_dotProduct, smul_eq_mul, Finset.sum_smul,
      smul_smul, sub_self]
  simpa only [sub_self] using h.lower Principal.zero.symbol

end

/-! ## The alphabet -/

variable (I) in
abbrev room : Venue := ⟨CIdx × I, Full, Full.testDom⟩

variable (I) in
abbrev Board := Arrow (room I) (room I)

def lift {x : Hy (COp I I)} (h : Ready Full Full x) : Board I := Arrow.of _ _ x h
theorem rep {x : Hy (COp I I)} (h : Ready Full Full x) : (lift h).Rep x := ⟨_, rfl⟩

variable (I) in
def mild : Subring (Board I) where
  carrier := { T | ∃ x : Hy (COp I I), T.Rep x ∧ Smooth faint 1 0 x }
  zero_mem' := ⟨_, .zero, .zero⟩
  one_mem' := ⟨_, .one, .one⟩
  add_mem' := by
    rintro _ _ ⟨_, r, h⟩ ⟨_, s, g⟩
    exact ⟨_, r.add s, h.add g⟩
  neg_mem' := by
    rintro _ ⟨_, r, h⟩
    exact ⟨_, r.neg, h.neg⟩
  mul_mem' := by
    rintro _ _ ⟨_, r, h⟩ ⟨_, s, g⟩
    exact ⟨_, r.mul' s, by simpa only [one_mul, zero_add] using h.mul g⟩

variable (I) in
def tame : Subring (Board I) where
  carrier := { T | ∃ x : Hy (COp I I), T.Rep x ∧ OMB faint 1 1 x 1 }
  zero_mem' := ⟨_, .zero, .zero⟩
  one_mem' := ⟨_, .one, .one⟩
  add_mem' := by
    rintro _ _ ⟨_, r, h⟩ ⟨_, s, g⟩
    exact ⟨_, r.add s, h.add g⟩
  neg_mem' := by
    rintro _ ⟨_, r, h⟩
    exact ⟨_, r.neg, h.neg⟩
  mul_mem' := by
    rintro _ _ ⟨_, r, h⟩ ⟨_, s, g⟩
    exact ⟨_, r.mul' s, by simpa only [one_mul] using h.mul g⟩

theorem tame_cost {T : Board I} (ht : T ∈ tame I)
    {x : Hy (COp I I)} (r : T.Rep x) : OMB faint 1 1 x 1 := by
  obtain ⟨_, s, g⟩ := ht
  exact g.congr (s.unique r)

namespace Kit

open Alphabet

variable [Fintype ι] (k : Kit ι I)

def letter (i : ι) : Board I := lift (k.readyJ i)
def color (i j : ι) : Board I := lift (k.readyG i j)
def page : Board I := lift k.readyL
def book : Board I := lift k.readyA

theorem jl (i : ι) : (k.letter i).Rep (k.J i) := rep _
theorem gc (i j : ι) : (k.color i j).Rep (k.G i j) := rep _
theorem lp : k.page.Rep k.L := rep _
theorem ab : k.book.Rep k.A := rep _

theorem cover : k.book = 1 + k.page := rfl

theorem page_eq : k.page = ∑ i, ∑ j, k.letter i * (k.color i j * k.letter j) :=
  (k.lp.eq_iff (.sum fun i _ => .sum fun j _ =>
    (k.jl i).mul' ((k.gc i j).mul' (k.jl j)))).mpr (.of_forall rfl)

end Kit

open Alphabet in
theorem rep_ad {B C : Board I} {a : Hy ℝ} {b c : Hy (COp I I)}
    (hb : B.Rep (a • b)) (hc : C.Rep c) :
    (ad B C).Rep (a • (b ⊚ c - c ⊚ b)) :=
  ((hb.mul' hc).sub (hc.mul' hb)).congr (.of_forall (by
    intros; rw [MatOp.smul_mul, MatOp.mul_smul, smul_sub]))

namespace Kit
open Alphabet
variable [Fintype ι] (k : Kit ι I)

/-- Rescaled ad of a letter preserves mildness. -/
theorem ad_mild (i : ι) {a : Hy ℝ} (ha : a * k.δ ≲[faint] 1)
    {z x : Board I} (hz : z.Rep (a • k.J i)) (hx : x ∈ mild I) :
    ad z x ∈ mild I := by
  obtain ⟨t, rt, h⟩ := hx
  refine ⟨_, rep_ad hz rt, ?_⟩
  have g := h.comm_momOp (k.coeff i)
  simp only [mul_one] at g
  refine ((g.rsmul a).mono ha).congr ?_
  filter_upwards [k.mom i] with _ e
  rw [e]

variable [SymbolAPI] [RadialAPI]

def abc : Alphabet (Board I) where
  L := insert 1 (Set.range k.letter)
  M := mild I
  B := tame I
  R := lift k.readyR
  one_mem_L := Set.mem_insert ..

theorem rr : k.abc.R.Rep k.R := rep k.readyR

theorem letter_mem (i : ι) : k.letter i ∈ k.abc.L := .inr ⟨i, rfl⟩
theorem color_mem (i j : ι) : k.color i j ∈ k.abc.M := ⟨_, k.gc i j, k.good.smooth i j⟩

theorem acts_letter (i : ι) {a : Hy ℝ} (ha : a * k.δ ≲[faint] 1)
    {z : Board I} (hz : z.Rep (a • k.J i)) : k.abc.Acts z where
  adM := k.ad_mild i ha hz
  adL := by
    rintro x (rfl|⟨j, rfl⟩)
    · rw [ad_one]; exact zero_mem _
    obtain ⟨f, hf, e⟩ := k.bracket i j
    let t : Hy (ι → COp I I) := fun n => a • (-Complex.I) • pick (f n)
    have ht (n) : Smooth faint 1 0 (t n) := by
      refine ((((hf n).ofReal.smooth_scalarOp.smul _).rsmul _)).mono ?_
      simpa only [norm_neg, Complex.norm_I, one_mul]
    let b (n) := lift (ht n).ready
    have bp : (∑ n, b n * k.letter n) ∈ k.abc.P :=
      sum_mem fun n _ => k.abc.ML ⟨_, rep (ht n).ready, ht n⟩ (k.letter_mem n)
    rw [← sub_add_cancel (ad z _) (∑ n, b n * k.letter n)]
    refine add_mem (k.abc.of_M ?_) bp
    refine ⟨_, (rep_ad hz (k.jl j)).sub (.sum fun n _ =>
      (rep (ht n).ready).mul' (k.jl n)), ?_⟩
    have g := ((substitute (I := I) hf k.coeff e).smul (-Complex.I)).rsmul a
    refine (g.mono (by price [ha, k.small])).congr ?_
    filter_upwards [(k.coeff i).mom_comm (I := I) (k.coeff j), evAll k.mom] with _ c m
    simp only [← m, c, t, MatOp.smul_mul, smul_sub, Finset.smul_sum]

theorem cancel₁ : k.book * k.abc.R = 1 :=
  ((k.ab.mul' k.rr).eq_iff .one).mpr k.AR

theorem cancel₂ : k.abc.R * k.book = 1 :=
  ((k.rr.mul' k.ab).eq_iff .one).mpr k.RA

theorem ok : k.abc.Good where
  sub := by
    rintro _ ⟨_, r, h⟩
    exact ⟨_, r, h.shift.l2⟩
  energy := by
    have b (i : ι) : OMB faint 1 1 (k.J i ⊚ k.R) 1 := by
      simpa only [SobWt.zero] using k.obJR i 0
    rintro _ _ (rfl|⟨i, rfl⟩) (rfl|⟨j, rfl⟩)
    · rw [one_mul, mul_one]
      exact ⟨_, k.rr, k.shiftR.l2⟩
    · rw [one_mul]
      refine ⟨_, k.rr.mul' (k.jl j), ?_⟩
      have g := (b j).dag
      simp only [inv_one] at g
      refine g.congr ?_
      filter_upwards [k.adjR, k.adjJ j] with _ e f
      rw [MatOp.dag_mul, e, f]
    · rw [mul_one]; exact ⟨_, (k.jl i).mul' k.rr, b i⟩
    · rw [mul_assoc]; exact ⟨_, (k.jl i).mul' (k.rr.mul' (k.jl j)), k.obJRJ i j⟩
  inverse := by
    refine ⟨_, ?_, k.cancel₁, k.cancel₂⟩
    rw [k.cover, k.page_eq]
    refine add_mem ?_ (sum_mem fun i _ => sum_mem fun j _ =>
      k.abc.PP (k.abc.of_L (k.letter_mem i)) (k.abc.ML (k.color_mem i j) (k.letter_mem j)))
    simpa only [one_mul] using k.abc.PP k.abc.one_P k.abc.one_P
  acts := by
    rintro x (rfl|⟨i, rfl⟩)
    · constructor <;> intros <;> rw [ad_def, one_mul, mul_one, sub_self] <;> exact zero_mem _
    · exact k.acts_letter i (a := 1) (by simpa only [one_mul] using k.small.bound)
        ((k.jl i).congr (.of_forall (one_smul ℝ _).symm))

theorem small_of_tame {z : Board I} (hz : z ∈ k.abc.B) {x : Hy (COp I I)}
    (r : z.Rep (k.δ⁻¹ • x)) : OMB faint 1 1 x k.δ := by
  have b := (tame_cost hz r).rsmul (Budget.Bound.refl k.δ)
  simp only [mul_one] at b
  refine b.congr ?_
  filter_upwards [show Ev (k.δ ≠ 0) by price [k.enough]] with _ h
  exact smul_inv_smul₀ h _

theorem spec : Spec k.J k.G k.δ k.R where
  adj := k.adjR
  inverse := k.AR
  ob n := k.obR n
  obJR i n := k.obJR i n
  obJRJ := k.obJRJ
  comm i := by
    have r := rep ((k.readyJ i).rsmul k.δ⁻¹)
    exact k.small_of_tame (k.ok.adR (k.acts_letter i (by price []) r)) (rep_ad r k.rr)

end Kit

/-! ## Locality

The key bound here is that `[tile,A]/δ` lies in the module `P`.
Thus `R[tile,A]` is bounded at cost δ; see `LocalInverse`.
-/

variable [GalaxyAPI]

namespace Kit

open Alphabet
variable [Fintype ι] (k : Kit ι I) [SymbolAPI] [RadialAPI]

theorem ad_tile_book (p : HPane) {z : Board I}
    (r : z.Rep (k.δ⁻¹ • tile p)) : ad z k.book ∈ k.abc.P := by
  have h (i : ι) : ad z (k.letter i) ∈ k.abc.M := by
    refine ⟨_, rep_ad r (k.jl i), ?_⟩
    have c := ((k.smoothJ i).comm_scalarOp (coeff_tileFn faint p)).rsmul k.δ⁻¹
    exact c.adjust (by price []) (by norm_num)
  have g (i j : ι) : ad z (k.color i j) * k.letter j ∈ k.abc.M := by
    refine ⟨_, (rep_ad r (k.gc i j)).mul' (k.jl j), ?_⟩
    have c := (((k.good.smooth i j).comm_scalarOp (coeff_tileFn faint p)).rsmul k.δ⁻¹).mul
      (k.smoothJ j)
    exact c.adjust (by price []) (by norm_num)
  rw [k.cover, k.page_eq, map_add, ad_one, zero_add, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_sum]
  refine sum_mem fun j _ => ?_
  rw [ad_mul, ad_mul]
  exact add_mem (k.abc.MP (h i) (k.abc.ML (k.color_mem i j) (k.letter_mem j)))
    (k.ok.LM (k.letter_mem i) (add_mem (g i j) (mul_mem (k.color_mem i j) (h j))))

theorem tile_error (p : HPane) : OMB faint 1 1 (tileError k.A k.R p) k.δ := by
  let z : Board I := lift ((smooth_tile faint p).ready.rsmul k.δ⁻¹)
  have r : z.Rep (k.δ⁻¹ • tile p) := rep _
  have h : z - k.abc.R * (z * k.book) ∈ k.abc.core := by
    have t := neg_mem (k.abc.RP (k.ad_tile_book p r))
    rwa [ad_def, mul_sub, ← mul_assoc _ k.book z, k.cancel₂, one_mul, neg_sub] at t
  exact k.small_of_tame (k.ok.core_le h) ((r.sub (k.rr.mul' (r.mul' k.ab))).congr
    (.of_forall (by intros; rw [tileError, smul_sub, MatOp.smul_mul, MatOp.mul_smul])))

end Kit

variable [BaseAPI]

/-- The tile commutator with a momentum commutes with every tile. -/
theorem nested {v : Hy (ESU → V 4)} {a : Hy ℝ} (h : Coeff faint a v) (p q : HPane) :
    Ev (tile p ⊚ (momOp (I := I) v ⊚ tile q - tile q ⊚ momOp v) =
      (momOp v ⊚ tile q - tile q ⊚ momOp v) ⊚ tile p) := by
  have hp := coeff_tileFn faint p
  have hq := coeff_tileFn faint q
  have g := h.der hq
  unfold RM.tile
  filter_upwards [h.mom_comm_scalar (I := I) hq, hp.mul_scalarOp (I := I) g,
    g.mul_scalarOp (I := I) hp] with _ e f k
  rw [e, MatOp.mul_smul, MatOp.smul_mul, f, k]
  simp only [mul_comm]

omit [Request] [Design] [Scene] [RoughAPI] [GalaxyAPI] [BaseAPI] in
theorem vanishes {X : Type} [Ring X] (i j k m : X) (e : i * j = 0)
    (d : i * k = 0 ∨ k * j = 0) (h : i * (m * k - k * m) = (m * k - k * m) * i) :
    i * (m * (k * j)) = 0 := by
  rcases d with p|p
  · rw [mul_sub, ← mul_assoc i k m, p, zero_mul, sub_zero] at h
    rw [← mul_assoc m, ← mul_assoc, h, mul_assoc, e, mul_zero]
  · rw [p, mul_zero, mul_zero]

theorem deep_mom {v : Hy (ESU → V 4)} {a : Hy ℝ} (h : Coeff faint a v) :
    Deep (momOp (I := I) v) := by
  let t (p : HPane) : Board I := lift (smooth_tile faint p).ready
  have r (p : HPane) : (t p).Rep (tile p) := rep (smooth_tile faint p).ready
  have zero {p q : HPane} (hpq : Distant p q) : t p * t q = 0 :=
    (((r p).mul' (r q)).eq_iff .zero).mpr (LocalInverse.disjoint hpq)
  refine .range fun i j hij => ?_
  have e : Ev (∀ k, tile i ⊚ momOp (I := I) v ⊚ tile k ⊚ tile j = 0) := by
    refine ev_forall'.mpr fun k => ?_
    have rm := rep (h.smooth_momOp (I := I)).ready
    refine (((r i).mul' (rm.mul' ((r k).mul' (r j)))).eq_iff .zero).mp
      (vanishes _ _ _ _ (zero hij) ((hij.split k).imp zero zero) ?_)
    have c := (rm.mul' (r k)).sub ((r k).mul' rm)
    exact (((r i).mul' c).eq_iff (c.mul' (r i))).mpr (nested h i k)
  filter_upwards [e] with _ e
  conv_lhs => rhs; rhs; rw [← MatOp.one_mul (tile j)]
  rw [ ← sum_tile, MatOp.sum_mul, MatOp.mul_sum, MatOp.mul_sum]
  exact Finset.sum_eq_zero fun k _ => e k

section
omit [Fintype I] [GalaxyAPI] [RoughAPI] [BaseAPI]

theorem widen : faint ≤ coarse := Budget.subpow_le_poly ..

theorem diffuse {x y δ : Hy ℝ} (sm : δ ≺[faint] 1) (bot : 1 ≲[coarse] δ)
    (hy : y ≲[coarse] 1)
    (h : ∀ n : ℕ, x ≲[faint] δ ^ n * y) : x ≺[coarse] 1 := by
  intro hx
  have hg : Huge 0 m⁻¹ := by
    intro t ht
    obtain ⟨r, e⟩ := std_zero_iff.mp ht
    price [e]
  obtain ⟨hq, hep, -⟩ := hg.scale_eq (x := |δ|⁻¹)
    (by price [bot]) (by price [sm, bot]) (by price [bot])
  change _ = coarse at hep
  obtain ⟨d, hd, hl⟩ := hq.bound_poly_iff.mp (hep.symm ▸ hy.trans hx)
  obtain ⟨r, e⟩ := std_zero_iff.mp hd
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hl' : Ev (|y| ≤ (|δ|⁻¹) ^ n * |x|) := by
    filter_upwards [hl, e, hq.one_lt] with _ a b c
    exact a.trans (mul_le_mul_of_nonneg_right
      (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le c.le (b.trans_le hn.le))
      (abs_nonneg _))
  have h' := h (n + 1)
  simp only [pow_succ] at h'
  price [hl', h', sm, hx, bot]
end

namespace Kit
variable [Fintype ι] (k : Kit ι I)

theorem deepJ (i : ι) : Deep (k.J i) :=
  (deep_mom (k.coeff i)).congr (k.mom i)

theorem deepA : Deep k.A := by
  have j (i) := (((k.smoothJ i).mono k.small.bound).mono_budget widen).rough
  have g (i l) := ((k.good.smooth i l).mono_budget widen).rough
  refine Deep.one.add (.sum _ _ fun i _ => .sum _ _ fun l _ => ?_)
  have r := (g i l).mul (j l)
  simp only [one_mul] at r
  exact (k.deepJ i).mul ((k.good.deep i l).mul (k.deepJ l) (g i l) (j l)) (j i) r

variable [Sparse] [RadialAPI] [SymbolAPI]

theorem deepR : Deep k.R := by
  have loc : LocalInverse k.A k.R k.δ := {
    card := by simpa only [Pane, Fintype.card_fin] using paneCount_faint
    speed := k.enough
    a_ready := k.readyA
    r_ready := k.readyR
    tile_ready p := (smooth_tile faint p).ready
    tile_bound p := (smooth_tile faint p).shift.l2
    ar := k.AR
    adeep := k.deepA
    bound := k.shiftR.l2
    error := k.tile_error }
  intro i j hij
  have g (n) := RMB.iff.mp (loc.gains hij n)
  refine RMB.iff.mpr ⟨(g 0).1, .inr (diffuse k.small k.enough (.refl 1) ?_)⟩
  intro n
  simpa only [mul_one] using (g n).2

end Kit

/-! ## Flattening and saturation -/

def Factor (L Q : Hy (COp I I)) (k : ℕ) : Prop :=
  ∃ T : Hy (COp I I), OMB faint 1 1 T 1 ∧
    (∀ j : ℕ, Ev (∀ i, Fits (full j) (T†.col i))) ∧ Ev (Q = T ⊚ L ^ k)

/-- Estimates for high-pass Q and complementary low-pass. With a commuting operator S. -/
def Receipt (J : Hy (ι → COp I I)) (L S Q : Hy (COp I I)) (n : Hy ℕ) : Prop :=
  Ev (Firm Q) ∧ (∀ j : ℕ, OMB faint (full j) (full j) Q 1) ∧ Deep Q ∧
    Ev (S ⊚ Q = Q ⊚ S) ∧
    (∀ l : List ι, Ev (l.length ≤ n) →
      OMB faint 1 1 (wordsOp (l.map J) ⊚ (1 - Q)) 1) ∧
    (∀ j : ℕ, Ev (j ≤ n) → Factor L Q j)

variable [Fintype ι]

open ResPlateau
omit [Fintype I] [GalaxyAPI] [RoughAPI] [BaseAPI] in
theorem plateau_receipt {α : Type} (J : Hy (α → ι → COp I I))
    (L S Q : Hy (α → COp I I)) (n : Hy (α → ℕ)) :
    Plateau (fun x : Hy α => Receipt (J x) (L x) (S x) (Q x) (n x)) := by
  unfold Receipt Factor
  plateau [faint_bound, deep]

structure Stage (S Y : Board I) (X : Hy (COp I I)) : Prop where
  rep : Y.Rep X
  firm : Ev (Firm X)
  shift : Shift faint 1 0 .F .F X
  deep : Deep X
  comm : Commute S Y

omit [BaseAPI] in
theorem Stage.compl {S Y : Board I} {X : Hy (COp I I)}
    (h : Stage S Y X) : Stage S (1 - Y) (1 - X) :=
  ⟨.sub .one h.rep, h.firm.mono fun p => p.complement, .sub .one h.shift,
    .sub .one h.deep, (Commute.one_right S).sub_right h.comm⟩

omit [BaseAPI] in
theorem Stage.cube {S Y : Board I} {X : Hy (COp I I)}
    (h : Stage S Y X) : Stage S (Y ^ 3) (X ⊚ X ⊚ X) := by
  have b := h.shift.l2.mono widen
  refine ⟨?_, h.firm.mono fun p => p.cube, ?_, ?_, h.comm.pow_right 3⟩
  · rw [pow_succ', sq]
    exact h.rep.mul' (h.rep.mul' h.rep)
  · simpa only [one_mul, zero_add] using h.shift.mul (h.shift.mul h.shift)
  · exact h.deep.mul₀ (h.deep.mul₀ h.deep b b) b (by simpa only [one_mul] using b.mul b)

namespace Kit
variable [SymbolAPI] [RadialAPI] (k : Kit ι I)

omit [GalaxyAPI] [BaseAPI] in
theorem one_sub_R : k.abc.R * k.page = 1 - k.abc.R ∧ Commute k.abc.R k.page := by
  have h := k.cancel₁
  have g := k.cancel₂
  rw [k.cover, add_mul, one_mul] at h
  rw [k.cover, mul_add, mul_one] at g
  exact ⟨eq_sub_of_add_eq' g, add_left_cancel (g.trans h.symm)⟩

section Algebra
omit [GalaxyAPI] [BaseAPI]

theorem comm_res {T : Board I} (hl : ∀ i, Commute T (k.letter i))
    (hc : ∀ i j, Commute T (k.color i j)) : Commute T k.abc.R := by
  have h : Commute T k.book := by
    rw [k.cover, k.page_eq]
    refine (Commute.one_right T).add_right (.sum_right _ _ _ fun i _ =>
      .sum_right _ _ _ fun j _ => (hl i).mul_right ((hc i j).mul_right (hl j)))
  have g := congrArg (fun Z => k.abc.R * Z * k.abc.R) h.symm.eq
  rwa [← mul_assoc _ k.book, k.cancel₂, one_mul, mul_assoc k.abc.R, mul_assoc T, k.cancel₁,
    mul_one] at g

omit [SymbolAPI] [RadialAPI] in
theorem rep_words (l : List ι) : (l.map k.letter).prod.Rep (wordsOp (l.map k.J)) := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, wordsOp_nil]; exact .one
  | cons i _ ih =>
    simp only [List.map_cons, List.prod_cons, wordsOp_cons]
    exact (k.jl i).mul' ih

theorem factor {Q : Hy (COp I I)} {j n : ℕ} (hj : j ≤ n + 1)
    (r : (1 - FlatCut.iterate k.abc.R n).Rep Q) :
    Factor k.L Q j := by
  have m := k.ok.core_le k.abc.coreR
  obtain ⟨t, ht, e⟩ := (FlatCut.factor _ m hj).2
  rw [← k.one_sub_R.1, k.one_sub_R.2.mul_pow, ← mul_assoc] at e
  obtain ⟨T, rt⟩ := (t * k.abc.R ^ j).exists_rep
  refine ⟨T, tame_cost (mul_mem ht (pow_mem m j)) rt, ?_,
    (r.eq_iff (rt.mul' (k.lp.pow j))).mp e⟩
  intro s
  exact ev_forall.mpr fun i => rt.ready.dag.col i s

end Algebra

variable [Sparse]

theorem receipt {S : Hy (COp I I)}
    (s : Ready Full Full S)
    (l : ∀ i, Ev (S ⊚ k.J i = k.J i ⊚ S))
    (c : ∀ i j, Ev (S ⊚ k.G i j = k.G i j ⊚ S))
    (n : ℕ) : Receipt k.J k.L S (high n k.R) n := by
  have r := rep s
  have h : Stage (lift s) (FlatCut.iterate k.abc.R n) (step^[n] k.R) := by
    induction n with
    | zero =>
      exact ⟨k.rr, k.firm, k.shiftR, k.deepR, k.comm_res
        (fun i => ((r.mul' (k.jl i)).eq_iff ((k.jl i).mul' r)).mpr (l i))
        (fun i j => ((r.mul' (k.gc i j)).eq_iff ((k.gc i j).mul' r)).mpr (c i j))⟩
    | succ n ih =>
      simp only [FlatCut.iterate, Function.iterate_succ_apply']
      exact ih.cube.compl.cube.compl
  have g := h.compl
  refine ⟨g.firm, fun j => g.shift.omb (by rw [add_zero]), g.deep,
    ((r.mul' g.rep).eq_iff (g.rep.mul' r)).mp g.comm, fun w e => ?_,
    fun j e => k.factor (Nat.le_succ_of_le (ev_const.mp e)) g.rep⟩
  simp only [high, sub_sub_cancel]
  refine tame_cost ?_ ((k.rep_words w).mul' h.rep)
  refine FlatCut.gain k.ok _ ?_ (by rw [List.length_map]; exact Nat.le_succ_of_le (ev_const.mp e))
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact k.letter_mem i

end Kit

/-! ## Unlimited iterations and their consequences -/

omit [BaseAPI] [GalaxyAPI]

/-- The limiting estimates from an unlimited receipt. -/
structure Applied (k : Kit ι I) (S Q : Hy (COp I I)) : Prop where
  firm : Ev (Firm Q)
  ob (n : ℕ) : OMB faint (full n) (full n) Q 1
  deep : Deep Q
  comm : Ev (S ⊚ Q = Q ⊚ S)
  gain (l : List ι) : OMB faint 1 1 (wordsOp (l.map k.J) ⊚ (1 - Q)) 1
  factor (n : ℕ) : Factor k.L Q n

variable {k : Kit ι I} {S Q : Hy (COp I I)} {x : Hy (CField I)}

omit [Fintype I] [RoughAPI] in
theorem applied {n : Hy ℕ} (r : Receipt k.J k.L S Q n)
    (hn : Near Filter.atTop n) : Applied k S Q := by
  obtain ⟨f, b, d, c, g, a⟩ := r
  exact ⟨f, b, d, c, fun l => g l (hn (Filter.eventually_ge_atTop _)),
    fun j => a j (hn (Filter.eventually_ge_atTop _))⟩

omit [Fintype I] [RoughAPI] in
theorem boost (hb : OBall coarse 1 x 1) :
    ∃ a : Hy ℝ, a ≐[coarse] 1 ∧ OBall faint 1 x a := by
  obtain ⟨b, h, le⟩ := hb
  exact ⟨max 1 |b|, by price [le], b, h, by price []⟩

/-- Low-pass is regularizing to every standard order in all letters. -/
theorem Applied.reg (h : Applied k S Q) {a : Hy ℝ} (hb : OBall faint 1 x a) :
    Width faint a k.J (x - Q x) := by
  intro l
  have hl := ready_wordsOp Full.testDom k.readyJ l
  have rows : Ev (∀ i, Fits 1 ((wordsOp (l.map k.J))†.col i)) :=
    ev_forall.mpr fun i => (hl.dag.col i).l2
  have g := (h.gain l).ap hb
  simp only [one_mul] at g
  refine g.congr ?_
  filter_upwards [hb.fits, h.firm, rows] with _ hx f c
  have e := MatOp.mul_ap_of_pair (S := 1 - Q) (T := wordsOp (l.map k.J)) fun i =>
    (f.complement.maps.law' hx (by rw [inv_one]; exact c i)).symm
  rw [e, MatOp.sub_ap, MatOp.one_ap]

omit [Fintype I] [RoughAPI] in
theorem full_nat (h : ∀ n : ℕ, Ev (Fits (full n) x)) : Full x := by
  intro s
  obtain ⟨n, hn⟩ := exists_nat_gt s
  exact (h n).mono fun f => f.wmono (full.mono hn.le)

omit [Fintype I] [RoughAPI] in
theorem Applied.full (h : Applied k S Q) (hx : Full x) : Full (x - Q x) := by
  refine full_nat fun n => ?_
  filter_upwards [hx n, (h.ob n).maps] with _ f m
  exact f.sub (m.ap f)

/-- A class of inputs each letter preserves with an amplitude gain ε. Used
for narrower bandwidths. We don't ask for closure under addition here. -/
structure Pocket (k : Kit ι I) (d : Lane) (P : Hy (CField I) → Prop) (ε : Hy ℝ) : Prop where
  dom {x : Hy (CField I)} : P x → d.dom x
  ready (i : ι) : Ready d.dom d.dom (k.J i)
  stabG (i j : ι) {x : Hy (CField I)} : P x → P (k.G i j x)
  stabJ (i : ι) {x : Hy (CField I)} : P x → P (k.J i x)
  shrink (i : ι) {x : Hy (CField I)} {a : Hy ℝ} (hx : P x)
    (ha : a ≐[coarse] 1) (hb : OBall faint 1 x a) :
    OBall faint 1 (k.J i x) (ε * a)
  sm : ε ≺[faint] 1
  size : ε ≐[coarse] 1

variable {d : Lane} {P : Hy (CField I) → Prop} {ε : Hy ℝ}

theorem Kit.readyG' (k : Kit ι I) (d : Lane) (i j : ι) : Ready d.dom d.dom (k.G i j) := by
  cases d
  · exact k.readyG ..
  · exact ((k.good.smooth ..).tt le_rfl).ready

theorem Pocket.readyL (p : Pocket k d P ε) : Ready d.dom d.dom k.L := by
  have t : TestDom (d.dom (I := I)) := by
    cases d
    · exact Full.testDom
    · exact Conorm.testDom
  exact .sum t t fun i _ => .sum t t fun j _ => (p.ready i).mul ((k.readyG' ..).mul (p.ready j))

theorem Pocket.powers (p : Pocket k d P ε) (hx : P x)
    {a : Hy ℝ} (ha : a ≐[coarse] 1) (hb : OBall faint 1 x a)
    (n : ℕ) : OBall faint 1 ((k.L ^ n) x) (ε ^ n * a) := by
  induction n generalizing x a with
  | zero => simpa only [MatOp.pow_zero, MatOp.one_ap, pow_zero, one_mul]
  | succ n ih =>
    suffices b : OBall faint 1 ((k.L ^ n) (k.L x)) (ε ^ (n + 1) * a) by
      refine b.congr ?_
      filter_upwards [p.readyL.pow_succ' n, (p.readyL.pow n).mul_ap p.readyL (p.dom hx)]
        with _ e g
      rw [e, g]
    simp only [Kit.L, quad, MatOp.sum_ap, map_sum]
    refine RBall.sum fun i _ => RBall.sum fun j _ => ?_
    have s := p.stabG i j (p.stabJ j hx)
    have b := (k.good.smooth i j).shift.l2.ap (p.shrink j hx ha hb)
    simp only [one_mul] at b
    have c := p.shrink i s (by price [ha, p.size]) b
    have g := ih (p.stabJ i s) (by price [ha, p.size]) c
    refine (g.trans (by simp only [pow_succ]; price [p.sm])).congr ?_
    filter_upwards [(p.ready i).mul_ap ((k.readyG' d i j).mul (p.ready j)) (p.dom hx),
      (k.readyG' d i j).mul_ap (p.ready j) (p.dom hx)] with _ e f
    rw [e, f]
    rfl

/-- High-pass kills inputs in a pocket. Use flatness to estimate instead with
powers of L. To respect domains even when the input is in the conormal lane
we imposed column regularity in `Factor`; no need for the resolvent itself
to preserve that lane. -/
theorem Applied.reject (h : Applied k S Q) (p : Pocket k d P ε) (hx : P x)
    (hb : OBall coarse 1 x 1) : Moot (Q x) := by
  obtain ⟨a, ha, hb⟩ := boost hb
  have f (n : ℕ) : OBall faint 1 (Q x) (ε ^ n * a) := by
    obtain ⟨T, b, r, e⟩ := h.factor n
    have g := b.ap (p.powers hx ha hb n)
    simp only [one_mul] at g
    refine g.congr ?_
    have t : Ev (∀ i, pair ((k.L ^ n)† (T†.col i)) x = pair (T†.col i) ((k.L ^ n) x)) := by
      refine ev_forall.mpr fun i => ?_
      have c : Full (T†.col i) := full_nat fun j => ev_forall.mp (r j) i
      have u : d.dom (T†.col i) := by
        cases d
        · exact c
        · exact c.conorm
      exact ((p.readyL.pow n).law' (p.dom hx) u).mono fun e => e.symm
    filter_upwards [e, t] with _ e t
    rw [e, MatOp.mul_ap_of_pair t]
  exact RBall.iff.mpr ⟨(f 0).fits, .inr (diffuse p.sm p.size.2 ha.1
    (fun n => (RBall.iff.mp (f n)).2))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Res
