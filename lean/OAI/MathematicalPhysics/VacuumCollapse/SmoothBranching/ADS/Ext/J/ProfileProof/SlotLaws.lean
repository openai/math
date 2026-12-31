module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof.Foundation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof.Site
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCodec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetAMABlocks

/-!
# Acting on profiles: covariance and the clean slot
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Filter
open scoped ComplexConjugate Matrix

-- Internal lemmas here share assumptions for convenience.

set_option linter.unusedSectionVars false

/-!
## Covariance at a Station

This section contributes to ProfileTheory:
* Covariance of Euler series under coordinate change
  (with unimodular Jacobian), by algebraic jet covariance
  in the power series ring.
* Also Lagrangian covariance. Also conjugation.
* Covariance for Penrose rescaling, by combining unimodular
  covariance with dilation homogeneity.
* Covariance of first and second variations, by extracting
  coefficients.
* Remaining linearity and regularity rules for second variation.
-/

section Covariance

variable [Zoom] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [Cal.ZoomTheory] [EE.Theory] [PlaneTheory] [IntegrationTheory]

variable {G : Rest}

variable {σ : Type} [Finite σ]
local notation "S" => Series σ KC
local notation "M" => M4 KC
local notation "MS" => M4 S

open EE

/-! ### Series calculations -/

def send (T : MF → MF) (g : Series σ MF) : Series σ MF :=
  ⟨fun I => T (g I)⟩

def slice (I : MI σ) (x : MS) : M := Matrix.of fun i j => x i j I

theorem scrap_eq (G : Rest) (lam) (g : Series σ MF) (I X) :
    G.scrap lam g I X = slice I (G.post lam g X).density := rfl

theorem slice_zero (x : MS) : slice 0 x = x.map Series.head := rfl

theorem slice_ext {x y : MS} (h : ∀ I, slice I x = slice I y) : x = y :=
  Matrix.ext fun i j => Series.ext fun I => congrArg (fun a => a i j) (h I)

theorem slice_sym {x : MS} (h : ∀ I, (slice I x).IsSymm) : x.IsSymm :=
  slice_ext h

theorem file_inv {f : Invoice.File σ KC} (h : f.Ready) : f.inv = f.g.v⁻¹ := by
  rewrite [h.inv_eq]
  symm
  apply Matrix.inv_eq_right_inv
  exact Series.mul_invM h

section

variable {g : Series σ MF} (hG : G.Live) (head : g 0 = G.gc)
include hG head

theorem ready (lam X) : (G.post lam g X).Ready := by
  let f := G.post lam g X
  have : Series.head.mapMatrix f.g.v = G.gc X := congrFun head X
  change Series.C (G.gc X).det⁻¹ (0 : MI σ) * Series.head f.g.v.det = 1
  rw [Series.C_zero, RingHom.map_det, this, inv_mul_cancel₀ (det_ne hG X)]

theorem metricJet (reg : ∀ I, Reg (g I)) (sym : ∀ I, SymF (g I)) (lam X) :
    let f := G.post lam g X
    IsMetricJet f.g.v f.g.d f.g.dd := by
  have h I := (symmAt (reg I) (sym I) X).jet
  exact ⟨⟨slice_sym fun I => (h I).isSymm, fun i => slice_sym fun I => (h I).d_symm i,
    fun i j => slice_sym fun I => (h I).dd_symm i j,
    fun i j => slice_ext fun I => (h I).comm i j⟩,
    Matrix.isUnit_det_of_right_inverse (Series.mul_invM (ready hG head lam X))⟩

theorem sym_scrap (reg : ∀ I, Reg (g I)) (sym : ∀ I, SymF (g I)) (lam I) :
    SymF (G.scrap lam g I) := by
  intro X
  have hg := metricJet hG head reg sym lam X
  have : (G.post lam g X).density.IsSymm := by
    rewrite [Invoice.File.density, file_inv (ready hG head lam X)]
    exact hg.density_isSymm hg.isSymm.inv _ _
  exact this.map (fun x => x I)

theorem hit_zero : G.hit g 0 = G.groundDen := by
  funext X
  let f := G.post G.rate g X
  have hf : f.Ready := ready hG head G.rate X
  have hv : f.g.v.map Series.head = G.gc X := congrFun head X
  have hd i : (f.g.d i).map Series.head = Spot.dm G.gc X i :=
    congrArg (Spot.dm · X i) head
  have hdd i j : (f.g.dd i j).map Series.head = Spot.ddm G.gc X i j :=
    congrArg (Spot.ddm · X i j) head
  have hi : f.inv.map Series.head = (G.gc X)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rewrite [← hv, ← Matrix.map_mul, hf.inv_eq, Series.mul_invM hf]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hl : Series.head (f .lam) = (G.lam : KC) := Series.C_zero _
  have hm : Series.head f.mu = G.mu X := by
    change f.mu 0 = G.mu X
    rewrite [hf.mu_eq, Series.volM_zero]
    exact Series.C_zero _
  rewrite [Rest.hit, scrap_eq, slice_zero]
  change f.density.map Series.head = G.groundDen X
  simp only [Invoice.File.density, map_density, hl, hm, hv, hi, hd, hdd]
  rfl

theorem hit_one (a : σ) : G.hit g (MI.basis a) = G.L (g (MI.basis a)) := by
  ext X i j : 2
  exact Invoice.density_basis
    (G.post_head head X) (G.post_pos g X (MI.basis_ne_zero a))
    (inv_mul_cancel₀ (det_ne hG X)) (sym_gc hG X) i j

theorem hit_two {a b : σ} (hab : a ≠ b) (ht : g (MI.basis a + MI.basis b) = 0) :
    G.hit g (MI.basis a + MI.basis b) = G.D2 (g (MI.basis a)) (g (MI.basis b)) := by
  have : G.L (g (MI.basis a + MI.basis b)) = 0 := by rw [ht, L_zero]
  rewrite [← zero_add (G.D2 _ _), ← this]
  funext X
  rewrite [Pi.add_apply, L_eq hG]
  ext i j : 1
  exact Invoice.File.density_pair (G.post G.rate g X) hab _ _ _ _
    (G.post_head head X) (G.post_pos _ _ (MI.basis_ne_zero _))
    (G.post_pos _ _ (MI.basis_ne_zero _)) (G.post_pos _ _ (by simp)) i j

end

/-! ### Coordinate changes -/

def CM (x : M) : MS := x.map Series.C

theorem CM_det (x : M) : (CM (σ := σ) x).det = Series.C x.det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, CM]

theorem jacjet_CM {j dj ddj} (h : IsJacJet j dj ddj) :
    IsJacJet (CM (σ := σ) j) (fun i => CM (dj i)) (fun i k => CM (ddj i k)) where
  isUnit_det := by rw [CM_det]; exact h.isUnit_det.map Series.C
  mixed i k l := congrArg Series.C (h.mixed i k l)
  dd_mixed a i k l := congrArg Series.C (h.dd_mixed a i k l)
  comm i k := congrArg CM (h.comm i k)

section
variable (I : MI σ)

theorem slice_add (a b : MS) : slice I (a + b) = slice I a + slice I b := rfl

theorem slice_left (a : M) (b : MS) : slice I (CM a * b) = a * slice I b := by
  ext i j : 1
  simp only [slice, CM, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply,
    Series.sum_apply, Series.C_mul_apply]

theorem slice_right (a : MS) (b : M) : slice I (a * CM b) = slice I a * b := by
  ext i j : 1
  simp only [slice, CM, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply,
    Series.sum_apply, Series.mul_C_apply]

theorem CM_transpose (a : M) : (CM (σ := σ) a)ᵀ = CM aᵀ := rfl

theorem slice_smul (a : M) (i j) (b : MS) :
    slice I (CM (σ := σ) a i j • b) = a i j • slice I b :=
  Matrix.ext fun _ _ => Series.C_mul_apply _ _ _

theorem slice_sum (b : Fin 4 → MS) :
    slice I (∑ i, b i) = ∑ i, slice I (b i) := by
  ext i j : 1
  simp only [slice, Matrix.of_apply, Matrix.sum_apply, Series.sum_apply]

theorem slice_pull (j : M) (x : MS) :
    slice I (pull (CM j) x) = pull j (slice I x) := by
  rw [pull, slice_right, CM_transpose, slice_left, pull]

theorem slice_pullD (j : M) (dj) (x : MS) (dx) (k) :
    slice I (pullD (CM j) (fun i => CM (dj i)) x dx k) =
      pullD j dj (slice I x) (fun i => slice I (dx i)) k := by
  simp only [pullD, CM_transpose, slice_add, slice_right, slice_left, slice_sum, slice_smul]

theorem slice_pullDD (j : M) (dj ddj) (x : MS) (dx ddx) (k l) :
    slice I (pullDD (CM j) (fun i => CM (dj i)) (fun i b => CM (ddj i b)) x dx ddx k l) =
      pullDD j dj ddj (slice I x) (fun i => slice I (dx i))
        (fun i b => slice I (ddx i b)) k l := by
  simp only [pullDD, CM_transpose, slice_add, slice_right, slice_left, slice_sum, slice_smul]

end

theorem det_pull {R : Type} [CommRing R] {j : M4 R} (hj : j.det ^ 2 = 1) (x) :
    (pull j x).det = x.det := by
  rw [pull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    mul_right_comm, ← sq, hj, one_mul]

theorem file_push {u v : Invoice.File σ KC}
    (hu : u.Ready) (hv : v.Ready) (hg : IsMetricJet u.g.v u.g.d u.g.dd)
    {j : MS} {dj ddj} (hj : IsJacJet j dj ddj) (det : j.det ^ 2 = 1)
    (hpu : v.g.v = pull j u.g.v) (hd : v.g.d = pullD j dj u.g.v u.g.d)
    (hdd : v.g.dd = pullDD j dj ddj u.g.v u.g.d u.g.dd)
    (hl : v .lam = u .lam) (hi : v .di = u .di) (hm : v .vol = u .vol) :
    j * v.density * jᵀ = u.density ∧ v.lagr = u.lagr := by
  have e : v.mu = u.mu := by
    rw [hu.mu_eq, hv.mu_eq, Series.volM, Series.volM, hpu, det_pull det, hi, hm]
  have hp := hj.pullFacts hg
  constructor
  · have h := hp.density_pull (u .lam) u.mu 1
    rewrite [one_mul, one_smul] at h
    rewrite [Invoice.File.density, Invoice.File.density, hl, e, file_inv hu, file_inv hv,
      hpu, hd, hdd]
    exact h
  · have h := hp.lagr_pull (u .lam) u.mu 1
    rewrite [one_mul, one_mul] at h
    rewrite [Invoice.File.lagr, Invoice.File.lagr, hl, e, file_inv hu, file_inv hv,
      hpu, hd, hdd]
    exact h

theorem of_push {j : M4 K} (hj : j.det ≠ 0) {x y : M}
    (h : cM KC j * y * (cM KC j)ᵀ = x) : y = up j x := by
  rw [up, ← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← cM_mul,
    Matrix.nonsing_inv_mul _ hj.isUnit, cM_one, Matrix.one_mul,
    Matrix.mul_assoc, ← Matrix.transpose_mul, ← cM_mul,
    Matrix.nonsing_inv_mul _ hj.isUnit, cM_one, Matrix.transpose_one, Matrix.mul_one]

theorem up_eq_zero {j : M4 K} (hj : j.det ≠ 0) (x : M) : up j x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← up_one x, ← Matrix.mul_nonsing_inv _ hj.isUnit, up_mul, h]
    simp [up]
  · rintro rfl
    simp [up]

set_option genSizeOf false
set_option genInjectivity false

/-- Differentiated transformations follow from covariance at the Euler series. -/
structure Maps (G H : Rest) (T D : MF → MF) : Prop where
  from_live : G.Live
  to_live : H.Live
  zero : T 0 = 0
  gc : T G.gc = H.gc
  hit {σ : Type} [Finite σ] {g : Series σ MF} (head : g 0 = G.gc) (reg : ∀ I, Reg (g I))
    (sym : ∀ I, SymF (g I)) (I) :
    H.hit (send T g) I = D (G.hit g I)

structure Coord (G H : Rest) (f : K4 → K4) (T D : MF → MF) : Prop where
  from_live : G.Live
  to_live : H.Live
  reg : Reg f
  det (X) : (Cal.Jac f X).det ^ 2 = 1
  lam : H.lam = G.lam
  gc : T G.gc = H.gc
  mu (X) : H.mu X = G.mu (f X)
  cov (x X) : T x X = down (Cal.Jac f X) (x (f X))
  den (x X) : D x X = up (Cal.Jac f X) (x (f X))

variable {H : Rest} {f : K4 → K4} {T D : MF → MF}

namespace Coord

variable (h : Coord G H f T D)
include h

theorem pull_eq (x : MF) : T x = Spot.pull f x := funext (h.cov x)

theorem chart (X) : Spot.IsChartAt f X :=
  ⟨h.reg.niceV X, fun hh => by simpa [hh] using h.det X⟩

theorem det_jac (X) : (Spot.jac KC f X).det ^ 2 = 1 := by
  rw [Spot.det_jac, ← map_pow, h.det, map_one]

theorem det_gc (X) : (H.gc X).det = (G.gc (f X)).det := by
  rw [← h.gc, h.cov]
  exact det_pull (h.det_jac X) _

theorem post_push {g : Series σ MF} (head : g 0 = G.gc) (reg : ∀ I, Reg (g I))
    (sym : ∀ I, SymF (g I)) (lam X) :
    let u := G.post lam g (f X)
    let v := H.post lam (send T g) X
    let j := CM (σ := σ) (Spot.jac KC f X)
    j * v.density * jᵀ = u.density ∧ v.lagr = u.lagr := by
  have head' : send T g 0 = H.gc := (congrArg T head).trans h.gc
  refine file_push (ready h.from_live head lam (f X)) (ready h.to_live head' lam X)
    (metricJet h.from_live head reg sym lam (f X)) (jacjet_CM ((h.chart X).jet KC))
    ?_ ?_ ?_ ?_ rfl ?_ ?_
  · rw [CM_det, ← map_pow, h.det_jac, map_one]
  · refine slice_ext fun I => ?_
    rewrite [slice_pull]
    exact h.cov (g I) X
  · funext k
    refine slice_ext fun I => ?_
    rewrite [slice_pullD]
    change Spot.dm (T (g I)) X k = _
    rewrite [h.pull_eq, Spot.dm_pull (h.reg.niceV X) ((reg I).niceM (f X))]
    rfl
  · funext k l
    refine slice_ext fun I => ?_
    rewrite [slice_pullDD]
    change Spot.ddm (T (g I)) X k l = _
    rewrite [h.pull_eq, Spot.ddm_pull (h.reg.niceV X) ((reg I).niceM (f X))]
    rfl
  · rw [Rest.post, Rest.post, h.det_gc]
  · rw [Rest.post, Rest.post, h.mu]

theorem scrap {g : Series σ MF} (head : g 0 = G.gc) (reg : ∀ I, Reg (g I))
    (sym : ∀ I, SymF (g I)) (lam I) :
    H.scrap lam (send T g) I = D (G.scrap lam g I) := by
  funext X
  rewrite [h.den, scrap_eq, scrap_eq]
  apply of_push (h.chart X).det_ne
  have e := congrArg (slice I) (h.post_push head reg sym lam X).1
  rewrite [CM_transpose, slice_right, slice_left] at e
  exact e

theorem paper {g : Series σ MF} (head : g 0 = G.gc) (reg : ∀ I, Reg (g I))
    (sym : ∀ I, SymF (g I)) (lam I) :
    H.paper lam (send T g) I = fun X => G.paper lam g I (f X) := by
  funext X
  exact congrArg (fun x => x I) (h.post_push head reg sym lam X).2

theorem maps : Maps G H T D where
  from_live := h.from_live
  to_live := h.to_live
  zero := funext fun X => by simp [h.cov, down]
  gc := h.gc
  hit head reg sym I := by
    rw [Rest.hit, h.scrap head reg sym, Rest.hit, Rest.rate, Rest.rate, h.lam]

end Coord

/-! ### Two-variation extraction -/

local notation "a₁" => MI.basis true
local notation "a₂" => MI.basis false

open Classical in
def pairTest (G : Rest) (u v : MF) : Series Bool MF :=
  ⟨fun i => if i = 0 then G.gc else if i = a₁ then u else if i = a₂ then v else 0⟩

section
variable (G : Rest) (u v : MF)

theorem pairTest_zero : pairTest G u v 0 = G.gc := by simp [pairTest]

theorem pairTest_first : pairTest G u v a₁ = u := by simp [pairTest]

theorem pairTest_second : pairTest G u v a₂ = v := by simp [pairTest]

theorem pairTest_top : pairTest G u v (a₁+a₂) = 0 := by simp [pairTest]

end

section
variable (hG : G.Live) {u v : MF}
include hG

theorem pairTest_reg (hu : Reg u) (hv : Reg v) (i) : Reg (pairTest G u v i) := by
  simp only [pairTest]; split_ifs
  exacts [reg_gc hG, hu, hv, Reg.zero]

theorem pairTest_sym (su : SymF u) (sv : SymF v) (i) : SymF (pairTest G u v i) := by
  simp only [pairTest]; split_ifs
  exacts [sym_gc hG, su, sv, SymF.zero]

theorem hit_top (u v) : G.hit (pairTest G u v) (a₁+a₂) = G.D2 u v := by
  rw [hit_two hG (pairTest_zero G u v) (by decide) (pairTest_top G u v),
    pairTest_first, pairTest_second]

theorem D2_comm (u v) : G.D2 u v = G.D2 v u := by
  have ht : pairTest G u v (a₂+a₁) = 0 := by rw [add_comm, pairTest_top]
  rw [← hit_top hG u v, add_comm, hit_two hG (pairTest_zero G u v) (by decide) ht,
    pairTest_first, pairTest_second]

theorem sym_D2 (hu : Reg u) (hv : Reg v) (su : SymF u) (sv : SymF v) :
    SymF (G.D2 u v) := by
  rw [← hit_top hG]
  exact sym_scrap hG (pairTest_zero G u v) (pairTest_reg hG hu hv) (pairTest_sym hG su sv) _ _

end

theorem send_apply (T : MF → MF) (g : Series σ MF) (I) :
    send T g I = T (g I) := rfl

namespace Maps

variable (h : Maps G H T D) {u v : MF}
include h

theorem head (u v) : send T (pairTest G u v) 0 = H.gc := by
  rw [send_apply, pairTest_zero, h.gc]

theorem hit_pair (hu : Reg u) (hv : Reg v) (su : SymF u) (sv : SymF v) (I) :
    H.hit (send T (pairTest G u v)) I = D (G.hit (pairTest G u v) I) :=
  h.hit (pairTest_zero G u v) (pairTest_reg h.from_live hu hv) (pairTest_sym h.from_live su sv) I

theorem ground : H.groundDen = D G.groundDen := by
  rw [← hit_zero h.to_live (h.head 0 0), h.hit_pair Reg.zero Reg.zero SymF.zero SymF.zero,
    hit_zero h.from_live (pairTest_zero G 0 0)]

theorem L (hu : Reg u) (su : SymF u) : H.L (T u) = D (G.L u) := by
  have he := h.hit_pair hu hu su su a₁
  rewrite [hit_one h.to_live (h.head u u), hit_one h.from_live (pairTest_zero G u u),
    send_apply, pairTest_first] at he
  exact he

theorem D2 (hu : Reg u) (hv : Reg v) (su : SymF u) (sv : SymF v) :
    H.D2 (T u) (T v) = D (G.D2 u v) := by
  have ht : send T (pairTest G u v) (a₁+a₂) = 0 := by rw [send_apply, pairTest_top, h.zero]
  have he := h.hit_pair hu hv su sv (a₁+a₂)
  rewrite [hit_two h.to_live (h.head u v) (by decide) ht, hit_top h.from_live,
    send_apply, send_apply, pairTest_first, pairTest_second] at he
  exact he

end Maps

/-! ### Hess law -/

section
variable {u v : MF}
open Invoice

theorem D2_zero (G : Rest) (v) : G.D2 0 v = 0 := by
  ext X i j : 2
  simp [G.expand_D2, jet4_zero]

theorem D2_add (G : Rest) (hu : Reg u) (hv : Reg v) (w) :
    G.D2 (u + v) w = G.D2 u w + G.D2 v w := by
  ext X i j : 2
  simp only [Pi.add_apply, Matrix.add_apply, G.expand_D2, jet4_add (hu.holAt X) (hv.holAt X),
    mul_add, add_mul, Finset.sum_add_distrib]

theorem D2_smul (G : Rest) (hu : Reg u) (c : KC) (w) :
    G.D2 (c • u) w = c • G.D2 u w := by
  ext X i j : 2
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, G.expand_D2,
    jet4_smul (hu.holAt X), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem D2_bar (hG : G.Live) (hu : Reg u) (hv : Reg v) :
    G.D2 (bar u) (bar v) = bar (G.D2 u v) := by
  ext X i j : 2
  simp only [bar_apply, G.expand_D2, map_sum, map_mul, jet4_bar (hu.holAt X),
    jet4_bar (hv.holAt X)]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [coeff_conj hG (kernel_B a b i j).recipe]

theorem reg_D2 (hG : G.Live) (hu : Reg u) (hv : Reg v) : Reg (G.D2 u v) := by
  apply Reg.matrix
  intro i j
  simp only [G.expand_D2]
  exact .fun_sum fun a _ => .fun_sum fun b _ =>
    ((coeff_reg hG (kernel_B a b i j).recipe).fun_mul (hu.jet4.apply a)).fun_mul (hv.jet4.apply b)

theorem flo_D2 (hG : G.Valid) {l m} (hu : Reg u) (hv : Reg v) (fu : Flo l u) (fv : Flo m v) :
    Flo (l + m) (G.D2 u v) := by
  intro X y z k hk
  ext i j : 1
  simp only [Matrix.smul_apply, smul_eq_mul, G.expand_D2, still_base hG.still X y z k hk,
    fu.jet4 hu X y z k hk, fv.jet4 hv X y z k hk, Pi.smul_apply, Finset.mul_sum, ph_add]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem short_D2 (G : Rest) (qu : Short u) (v) : Short (G.D2 u v) := by
  refine qu.jet4.mono ?_
  intro X h
  ext i j : 1
  simp [G.expand_D2, h]

end

theorem hessLaw (hG : G.Valid) : G.HessLaw where
  L_zero := L_zero G
  L_add := L_add G
  L_sub := L_sub G
  L_smul := L_smul G
  L_bar := L_bar hG.live
  reg_L := reg_L hG.live
  sym_L := sym_L hG.live
  flo_L := flo_L hG
  short_L _ := short_L hG.live
  profile_L := profile_L hG
  D2_comm := D2_comm hG.live
  D2_zero := D2_zero G
  D2_add := D2_add G
  D2_smul := D2_smul G
  D2_bar := D2_bar hG.live
  reg_D2 := reg_D2 hG.live
  sym_D2 := sym_D2 hG.live
  flo_D2 := flo_D2 hG
  short_D2 _ := short_D2 G

/-! ### Site, reversal and conjugation -/

variable {p : Plane} {w : ℝ}

theorem site_coord (hG : G.Valid) (hp : p.Valid w) (y) :
    Coord G (G.site p y) (p.site y) (p.siteF y) (p.siteDen y) where
  from_live := hG.live
  to_live := (valid_site hp hG y).live
  reg := reg_site hp y
  det X := by rw [hp.geometry.site_det, one_pow]
  lam := rfl
  gc := (site_gc p G y).symm
  mu := site_mu hp G y
  cov _ _ := rfl
  den _ _ := rfl

theorem site_vacuum (hG : G.Valid) (hp : p.Valid w) (y X) :
    (G.site p y).Vacuum X ↔ G.Vacuum (p.site y X) := by
  have h := site_coord hG hp y
  rw [← density_vacuum h.to_live, h.maps.ground, h.den,
    up_eq_zero (h.chart X).det_ne, density_vacuum h.from_live]

theorem rev_coord (hG : G.Live) (hg : G.Reversible) : Coord G G rev revF revF where
  from_live := hG
  to_live := hG
  reg := reg_rev
  det X := by rw [jac_rev, revM_det, neg_sq, one_pow]
  lam := rfl
  gc := rev_gc hg
  mu X := (rev_mu hg X).symm
  cov x X := by rw [revF_down, jac_rev]
  den x X := by rw [revF_up, jac_rev]

theorem rev_density (hG : G.Live) (hg : G.Reversible) : revF G.groundDen = G.groundDen :=
  (rev_coord hG hg).maps.ground.symm

theorem rev_realDen (hG : G.Live) (hg : G.Reversible) : revF G.realDen = G.realDen := by
  funext X
  have e : cM KC (revF G.realDen X) = cM KC (G.realDen X) := by
    have c (X) : cM KC (G.realDen X) = G.groundDen X := density_cast hG _
    rw [revF_down, cM_down, c, ← revF_down, rev_density hG hg, c]
  exact Matrix.ext fun i j => (algebraMap K KC).injective (congrArg (fun a => a i j) e)

section
open Invoice

theorem recipe_conj {u v : File σ KC} (hu : ∀ a i, v a i = conj (u a i))
    {n d c x} (h : Recipe (σ := σ) (R := KC) n d c x) : x v = conj (x u) := by
  induction h with
  | atom => exact hu _ _
  | zero => rw [map_zero]
  | one => rw [map_one]
  | half => simp only [EE.half, map_inv₀, map_ofNat]
  | mono _ _ i => exact i
  | neg _ i => simp only [map_neg, i]
  | add _ _ i j => simp only [map_add, i, j]
  | mul _ _ i j => simp only [map_mul, i, j]

theorem post_conj (G : Rest) {g : Series σ MF} (reg : ∀ i, Reg (g i))
    (lam : S) (X a i) :
    G.post ⟨fun n => conj (lam n)⟩ (send bar g) X a i = conj (G.post lam g X a i) := by
  classical
  cases a with
  | metric => exact jet4_bar ((reg i).holAt X) _
  | lam => rfl
  | aux => exact (map_zero _).symm
  | vol =>
    rw [Rest.post, Rest.post, Series.C_apply]
    split
    · exact (KC.conj_ofK _).symm
    · rw [map_zero]
  | di =>
    rw [Rest.post, Rest.post, Series.C_apply]
    split
    · rw [map_inv₀, det_gc, KC.conj_ofK]
    · rw [map_zero]

end

theorem recordLaw (hG : G.Valid) : G.RecordLaw := by
  constructor
  · intro p w hp y τ inst g head reg sym lam I
    have h := (site_coord hG hp y).scrap head reg sym lam I
    unfold send at h
    exact h
  · intro p w hp y τ inst g head reg sym lam I
    have h := (site_coord hG hp y).paper head reg sym lam I
    unfold send at h
    unfold Plane.centered
    exact h
  · intro hr τ inst g head reg sym lam I
    have h := (rev_coord hG.live hr).scrap head reg sym lam I
    unfold send at h
    exact h
  · intro hr τ inst g head reg sym lam I
    have h := (rev_coord hG.live hr).paper head reg sym lam I
    unfold send at h
    exact h
  · intro τ inst g reg lam I
    ext X i j : 2
    simp only [bar_apply, Rest.scrap, Matrix.of_apply]
    have h := recipe_conj (post_conj G reg lam X) (Invoice.density I i j)
    unfold send at h
    exact h
  · intro τ inst g reg lam I
    funext X
    simp only [Rest.paper]
    have h := recipe_conj (post_conj G reg lam X) (Invoice.lagr I)
    unfold send at h
    exact h

/-! ### Diagonal changes -/

def diag (d : K4) : K4 →ₗ[K] K4 where
  toFun X i := d i * X i
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' a _ := funext fun _ => mul_left_comm _ a _

section
variable (d : K4) {u : K4 → KC} (hu : Reg u)

theorem regDiag : Reg (diag d) := Reg.id.pre_linear (diag d)

include hu

theorem D_diag (i X) :
    Cal.D i (fun Y => u (diag d Y)) X = d i • Cal.D i u (diag d X) := by
  rw [Cal.D_comp (hu.nice _) ((regDiag d).niceV X)]
  change ∑ j, Cal.Jac (diag d) X j i • Cal.D j u (diag d X) = _
  have e : Cal.Jac (diag d) X = Matrix.diagonal d := jac_diag _ _
  simp [e, Matrix.diagonal_apply]

theorem D_scaled_diag (i X) (c : K) :
    Cal.D i (fun Y => c • u (diag d Y)) X = (c * d i) • Cal.D i u (diag d X) := by
  rw [Cal.D_smul ((Reg.const c).nice X) ((hu.pre_linear (diag d)).nice X),
    Cal.D_const, zero_smul, zero_add, D_diag d hu, smul_smul]

theorem D_scaled_rev (i X) (c : K) :
    Cal.D i (fun Y => c • u (rev Y)) X = (c * revWeight i) • Cal.D i u (rev X) := by
  have e : rev = ⇑(diag revWeight) := funext fun X => funext fun i => rev_apply X i
  rw [e, D_scaled_diag _ hu]

end

theorem lie_rev_bridge {u : K4 → Fin 4 → KC} {x : MF} (hu : Reg u) (hx : Reg x) :
    revF (Spot.lieCov u x) =
      Spot.lieCov (fun X i => revWeight i • u (rev X) i) (revF x) := by
  ext X i j : 2
  simp only [revF_apply, Spot.lieCov, lieCov, Matrix.of_apply, Spot.dv, Spot.dm,
    Finset.smul_sum, smul_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [D_scaled_rev (hx.entry i j) a X, D_scaled_rev (hu.apply a) i X, D_scaled_rev (hu.apply a) j X]
  have e₁ : revWeight a * (revWeight i * revWeight j * revWeight a) =
      revWeight i * revWeight j := by
    linear_combination (revWeight i*revWeight j)*revWeight_self a
  have e₂ : revWeight a * revWeight i * (revWeight a * revWeight j) =
      revWeight i * revWeight j := by
    linear_combination (revWeight i*revWeight j)*revWeight_self a
  have e₃ : revWeight a * revWeight j * (revWeight i * revWeight a) =
      revWeight i * revWeight j := by
    linear_combination (revWeight i*revWeight j)*revWeight_self a
  simp only [smul_mul_smul_comm, e₁, e₂, e₃]

theorem lie_rev (hG : G.Live) (hg : G.Reversible) {u : K4 → Fin 4 → KC} (hu : Reg u) :
    revF (Spot.lieCov u G.gc) =
      Spot.lieCov (fun X i => revWeight i • u (rev X) i) G.gc := by
  rw [lie_rev_bridge hu (reg_gc hG), rev_gc hg]

/-! ### Scalar rescaling -/

section
variable (a : K)

abbrev stretch := diag (fun _ => a)

theorem DD_stretch {u : K4 → KC} (hu : Reg u) (k l X) :
    Cal.D k (Cal.D l (fun Y => u (stretch a Y))) X =
      a^2 • Cal.D k (Cal.D l u) (stretch a X) := by
  rw [funext (D_diag _ hu l), D_scaled_diag _ (hu.D l), sq]

def stF (u : MF) : MF := fun X => u (stretch a X)

def stD (u : MF) : MF := fun X => a^2 • u (stretch a X)

theorem reg_stF {u} (hu : Reg u) : Reg (stF a u) := hu.pre_linear (stretch a)

theorem jet_stretch {u : MF} (hu : Reg u) (X) (i) :
    jet4 (stF a u) X i = a ^ i.weight • jet4 u (stretch a X) i := by
  cases i with
  | v =>
    simp only [Invoice.Spot.weight, pow_zero, one_smul]
    rfl
  | d k i j =>
    simp only [Invoice.Spot.weight, pow_one]
    exact D_diag _ (hu.entry i j) k X
  | dd k l i j => exact DD_stretch a (hu.entry i j) k l X

def stretched (G : Rest) : Rest :=
  ⟨a^2 * G.lam, fun X => G.g (stretch a X)⟩

theorem live_stretched (hG : G.Live) : (stretched a G).Live :=
  ⟨hG.reg.pre_linear (stretch a), fun _ => hG.sym _, fun _ => hG.neg _, fun _ => hG.det _⟩

theorem stretched_gc (G : Rest) (X) : (stretched a G).gc X = G.gc (stretch a X) := rfl

theorem stretched_mu (G : Rest) (X) : (stretched a G).mu X = G.mu (stretch a X) := rfl

open Invoice

theorem recipe_stretch {u v : File σ KC} (hu : ∀ b i, v b i = a ^ b.weight • u b i)
    {n d c x} (h : Recipe (σ := σ) (R := KC) n d c x) : x v = a^d • x u := by
  induction h with
  | atom => exact hu _ _
  | zero => rw [smul_zero]
  | one => rw [pow_zero, one_smul]
  | half => rw [pow_zero, one_smul]
  | mono _ _ i => exact i
  | neg _ i => simp only [smul_neg, i]
  | add _ _ i j => simp only [smul_add, i, j]
  | mul _ _ i j => simp only [i, j, smul_mul_smul_comm, pow_add]

theorem post_stretch (G : Rest) {g : Series σ MF} (reg : ∀ i, Reg (g i)) (X b i) :
    (stretched a G).post (stretched a G).rate (send (stF a) g) X b i =
      a ^ b.weight • G.post G.rate g (stretch a X) b i := by
  classical
  have w₁ : Port.lam.weight = 2 := rfl
  have w₂ : Port.vol.weight = 0 := rfl
  have w₃ : Port.di.weight = 0 := rfl
  cases b with
  | metric => exact jet_stretch a (reg i) X _
  | lam =>
    rewrite [Rest.post, Rest.post, Rest.rate, Rest.rate, stretched,
      Series.C_apply, Series.C_apply, w₁]
    split
    · rewrite [Algebra.smul_def]
      exact map_mul (algebraMap K KC) (a^2) G.lam
    · rw [smul_zero]
  | vol => rw [Rest.post, Rest.post, stretched_mu, w₂, pow_zero, one_smul]
  | di => rw [Rest.post, Rest.post, stretched_gc, w₃, pow_zero, one_smul]
  | aux => simp [Rest.post]

theorem hit_stretch (G : Rest) {g : Series σ MF} (reg : ∀ i, Reg (g i)) (I) :
    (stretched a G).hit (send (stF a) g) I = stD a (G.hit g I) := by
  ext X i j : 2
  simp only [Rest.hit, Rest.scrap, Matrix.of_apply, stD, Matrix.smul_apply]
  exact recipe_stretch a (post_stretch a G reg X) (Invoice.density I i j)

end

/-! ### Penrose transformation -/

abbrev squeeze (a : K) := diag (penW a)

def sqF (a : K) (u : MF) : MF := fun X => down (penM a) (u (squeeze a X))

def sqD (a : K) (u : MF) : MF := fun X => up (penM a) (u (squeeze a X))

variable {a : K}

theorem st_sq (ha : a ≠ 0) (X) : stretch a (squeeze a X) = dil a X := by
  funext i
  change a * (penW a i * X i) = dilWeight a i * X i
  rw [penW, ← mul_assoc, mul_div_cancel₀ _ ha]

theorem sqF_st (ha : a ≠ 0) (u) : sqF a (stF a u) = penF a u := by
  funext X
  rw [sqF, stF, st_sq ha, penF_down]

theorem sqD_st (ha : a ≠ 0) (u) : sqD a (stD a u) = penDen a u := by
  funext X
  rw [sqD, stD, st_sq ha, penDen_up ha, up, up, Matrix.mul_smul, Matrix.smul_mul]

theorem jac_sq (a X) : Cal.Jac (squeeze a) X = penM a := jac_diag _ _

theorem sq_coord (hG : G.Live) (ha : a ≠ 0) :
    Coord (stretched a G) (G.pen a) (squeeze a) (sqF a) (sqD a) where
  from_live := live_stretched a hG
  to_live := live_pen hG ha
  reg := regDiag _
  det X := by rw [jac_sq, penM_det ha, one_pow]
  lam := rfl
  gc := by
    have e : (stretched a G).gc = stF a G.gc := rfl
    rw [pen_gc, e, sqF_st ha]
  mu X := by rw [pen_mu G ha, stretched_mu, st_sq ha]
  cov x X := by rw [jac_sq, sqF]
  den x X := by rw [jac_sq, sqD]

theorem pen_maps (hG : G.Live) (ha : a ≠ 0) :
    Maps G (G.pen a) (penF a) (penDen a) where
  from_live := hG
  to_live := live_pen hG ha
  zero := by ext X i j : 2; simp [penF_apply]
  gc := (pen_gc G a).symm
  hit {τ} _ {g} head reg sym I := by
    have head' : send (stF a) g 0 = (stretched a G).gc := congrArg (stF a) head
    have reg' i : Reg (send (stF a) g i) := reg_stF a (reg i)
    have sym' i : SymF (send (stF a) g i) := fun _ => sym i _
    have e : send (penF a) g = send (sqF a) (send (stF a) g) :=
      Series.ext fun i => (sqF_st ha _).symm
    rw [e, (sq_coord hG ha).maps.hit head' reg' sym', hit_stretch a G reg, sqD_st ha]

theorem pen_vacuum (hG : G.Live) (ha : a ≠ 0) (X) :
    (G.pen a).Vacuum X ↔ G.Vacuum (dil a X) := by
  have hdet : (penM a).det ≠ 0 := by rw [penM_det ha]; exact one_ne_zero
  rw [← density_vacuum (live_pen hG ha), (pen_maps hG ha).ground,
    penDen_up ha, smul_eq_zero_iff_right (pow_ne_zero _ ha), up_eq_zero hdet,
    density_vacuum hG]

/-! ### Combined -/

theorem liveLaw [WAction.Theory] (hG : G.Live) : G.LiveLaw where
  reg_gc := reg_gc hG
  sym_gc := sym_gc hG
  reg_mu := reg_mu hG
  mu_ne_zero := mu_ne_zero hG
  reg_mu_inv := reg_mu_inv hG
  reg_inv := reg_inv hG
  reg_base := (reg_base hG).apply
  metricAt := metricAt hG
  metricAt_c := metricAt_c hG
  volumeAt := volumeAt hG
  density_zero := density_zero hG
  div_L := div_L hG
  L_lie := L_lie hG
  sym_lie := sym_lie hG
  L_zero := L_zero G
  L_add := L_add G
  L_sub := L_sub G
  L_smul := L_smul G
  L_bar := L_bar hG
  reg_L := reg_L hG
  sym_L := sym_L hG
  short_L _ := short_L hG
  pen := live_pen hG
  pen_vacuum := pen_vacuum hG
  pen_gc := pen_gc G
  pen_mu := pen_mu G
  L_pen ha := (pen_maps hG ha).L
  rev_gc := rev_gc
  rev_mu := rev_mu
  L_rev hg := (rev_coord hG hg).maps.L
  lie_rev := lie_rev hG
  div_cur := div_cur hG
  density_vacuum := density_vacuum hG
  density_vacuum_real := density_vacuum_real hG
  christ_cast := christ_cast hG
  density_cast := density_cast hG
  L_cast := L_cast hG
  density_pen ha := (pen_maps hG ha).ground
  reg_density := reg_density hG
  sym_density := sym_density hG
  bar_density := bar_density hG
  rev_density := rev_density hG
  still_density := still_density
  reg_realDen := reg_realDen hG
  sym_realDen := sym_realDen hG
  rev_realDen := rev_realDen hG
  still_realDen := still_realDen hG

theorem covarianceLaw (hG : G.Valid) : G.CovarianceLaw where
  pen := valid_pen hG
  pen_vacuum := pen_vacuum hG.live
  pen_gc := pen_gc G
  pen_mu := pen_mu G
  pen_gaussian hg := pen_gaussian hg
  L_pen ha := (pen_maps hG.live ha).L
  D2_pen ha := (pen_maps hG.live ha).D2
  rev_gc := rev_gc
  rev_mu := rev_mu
  L_rev hg := (rev_coord hG.live hg).maps.L
  D2_rev hg := (rev_coord hG.live hg).maps.D2
  lie_rev := lie_rev hG.live
  site hp := valid_site hp hG
  site_reversible hg _ _ hp := site_reversible hp hg
  site_vacuum := site_vacuum hG
  site_gc _ := site_gc _ G
  site_mu hp := site_mu hp G
  L_site hp d := (site_coord hG hp d).maps.L
  D2_site hp d := (site_coord hG hp d).maps.D2

end Covariance

/-!
## Clean Slots

Within ProfileTheory. This section proves:
* uniqueness for clean solutions via green identity,
* slot algebra,
* automatic liftability of answers given a boxed solver.

The liftability argument works also when the background varies.
Solution pairs have a compact coding and we use the fact that
the equations have detectable failure. Nonzero slots are
separated from zero by a uniform bound, by the solver estimate.
-/

section Slot

variable [Zoom] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [Cal.ZoomTheory] [EE.Theory] [PlaneTheory] [IntegrationTheory]
  [GenericTheory] [WAction.Theory]

variable {G : Rest}

open Set

/-! ### Algebra -/

section

variable {l l' : Label} {Y f g u v : MF} {a b s t : KC}

theorem sol_add (h : G.Solution l Y f a u s) (i : G.Solution l Y g b v t) :
    G.Solution l Y (f+g) (a+b) (u+v) (s+t) where
  profile := h.profile.add i.profile
  light := h.light.add i.light
  eqn := by
    rw [L_add G h.profile.reg i.profile.reg, add_add_add_comm, keepOff_add,
      h.eqn, i.eqn, add_smul]
  obs := by rw [listen_add_right, h.obs, i.obs]
  noSlot e := by rw [h.noSlot e, i.noSlot e, add_zero]

theorem sol_smul (h : G.Solution l Y f a u s) (c : KC) :
    G.Solution l Y (c • f) (c*a) (c • u) (c*s) where
  profile := h.profile.const_smul c
  light := h.light.smul fun _ => c
  eqn := by rw [L_smul G h.profile.reg, ← smul_add, keepOff_smul, h.eqn, smul_smul]
  obs := by rw [listen_smul_right, h.obs]
  noSlot e := by rw [h.noSlot e, mul_zero]

theorem sol_pin (h : G.Solution l Y f a u s) {c : KC} (hc : c ≠ 0) :
    G.Solution l (c • Y) f (conj c * a) u (s/c) where
  profile := h.profile
  light := h.light
  eqn := by rw [h.eqn, smul_smul, div_mul_cancel₀ _ hc]
  obs := by rw [listen_smul_left, h.obs]
  noSlot e := by rw [h.noSlot ((smul_eq_zero_iff_right hc).mp e), zero_div]

theorem clean_add (h : G.Clean l Y f a u s) (i : G.Clean l Y g b v t) :
    G.Clean l Y (f+g) (a+b) (u+v) (s+t) where
  toSolution := sol_add h.toSolution i.toSolution
  slot := h.slot
  source := h.source.add i.source
  clean :=
    let ⟨_,_,e⟩ := h.clean
    let ⟨_,_,d⟩ := i.clean
    ⟨_,_,add_zero (0 : KC) ▸ sol_add e d⟩

theorem clean_smul (h : G.Clean l Y f a u s) (c : KC) :
    G.Clean l Y (c • f) (c*a) (c • u) (c*s) where
  toSolution := sol_smul h.toSolution c
  slot := h.slot
  source := h.source.const_smul c
  clean :=
    let ⟨_,_,e⟩ := h.clean
    ⟨_,_,mul_zero c ▸ sol_smul e c⟩

theorem clean_pin (h : G.Clean l Y f a u s) {c : KC} (hc : c ≠ 0) :
    G.Clean l (c • Y) f (conj c * a) u (s/c) where
  toSolution := sol_pin h.toSolution hc
  slot := h.slot.const_smul c
  source := h.source
  clean :=
    let ⟨_,_,e⟩ := h.clean
    ⟨_,_,mul_zero (conj c) ▸ sol_pin e hc⟩

theorem clean_sub (h : G.Clean l Y f a u s) (i : G.Clean l Y g b v t) :
    G.Clean l Y (f-g) (a-b) (u-v) (s-t) := by
  simpa only [sub_eq_add_neg, neg_one_smul, neg_one_mul] using clean_add h (clean_smul i (-1))

theorem sol_syn (h : G.Solution l Y f a u s) (e : l.Syn l') : G.Solution l' Y f a u s :=
  { h with profile := h.profile.syn e }

theorem clean_syn (h : G.Clean l Y f a u s) (e : l.Syn l') : G.Clean l' Y f a u s :=
  ⟨sol_syn h.toSolution e, h.slot.syn e, h.source.syn e,
   let ⟨_,_,p⟩ := h.clean
   ⟨_,_,sol_syn p e⟩⟩

variable (hG : G.Valid)
include hG

theorem sol_bar (h : G.Solution l Y f a u s) :
    G.Solution (-l) (bar Y) (bar f) (conj a) (bar u) (conj s) where
  profile := h.profile.bar
  light := h.light.bar
  eqn := by
    rw [L_bar hG.live h.profile.reg, ← bar_add, ← bar_keepOff, h.eqn, bar_smul]
  obs := by rw [listen_bar_bar, h.obs]
  noSlot e := by rw [h.noSlot (by rw [← bar_bar Y, e, bar_zero]), map_zero]

theorem clean_bar (h : G.Clean l Y f a u s) :
    G.Clean (-l) (bar Y) (bar f) (conj a) (bar u) (conj s) :=
  ⟨sol_bar hG h.toSolution, h.slot.bar, h.source.bar,
   let ⟨_,_,e⟩ := h.clean
   ⟨_,_,map_zero (starRingEnd KC) ▸ sol_bar hG e⟩⟩

theorem sol_rev (hg : G.Reversible) (h : G.Solution l Y f a u s) (hy : Profile l Y) :
    G.Solution (-l) (revF Y) (revF f) a (revF u) s where
  profile := h.profile.revF
  light := h.light.revF
  eqn := by
    rw [(covarianceLaw hG).L_rev hg h.profile.reg h.light.sym,
      ← revF_add, ← revF_keepOff, h.eqn, revF_smul]
  obs := by rw [listen_revF hy h.profile, h.obs]
  noSlot e := h.noSlot (by rw [← revF_revF Y, e, revF_zero])

theorem clean_rev (hg : G.Reversible) (h : G.Clean l Y f a u s) :
    G.Clean (-l) (revF Y) (revF f) a (revF u) s :=
  ⟨sol_rev hG hg h.toSolution h.slot, h.slot.revF, h.source.revF,
   let ⟨_,_,e⟩ := h.clean
   ⟨_,_,sol_rev hG hg e h.slot⟩⟩

theorem clean_zero (h : G.Clean l Y 0 0 u s) : u = 0 ∧ s = 0 := by
  obtain ⟨w,z,e⟩ := h.clean
  have t := listen_solution hG e h.profile h.light
  have d := listen_eqn h.toSolution e.light
  rw [listen_zero_right, add_zero, ← conj_listen Y w, e.obs, map_zero, mul_zero] at d
  rw [← conj_listen, d, map_zero, zero_add, ← conj_listen Y u,
    h.obs, map_zero, mul_zero, h.profile.listen_self_eq_zero] at t
  have q := h.eqn.symm
  rw [t, L_zero, add_zero, keepOff_zero, smul_eq_zero] at q
  exact ⟨t,q.elim id h.noSlot⟩

theorem clean_unique_same (h : G.Clean l Y f a u s) (i : G.Clean l Y f a v t) :
    (u, s) = (v, t) := by
  have d := clean_sub h i
  rw [sub_self, sub_self] at d
  obtain ⟨c,e⟩ := clean_zero hG d
  rw [sub_eq_zero.mp c, sub_eq_zero.mp e]

omit hG in
theorem goal_ok (h : G.Solution l Y f a u s) (e : Y = 0) : a = 0 := by
  rw [← h.obs, e, listen_zero_left]

theorem clean_unique (h : G.Clean l Y f a u s) (i : G.Clean l' Y f a v t) :
    (u, s) = (v, t) := by
  by_cases hy : Y ≠ 0
  · exact clean_unique_same hG (clean_syn h (h.slot.flo.unique i.slot.flo hy)) i
  by_cases hf : f ≠ 0
  · exact clean_unique_same hG (clean_syn h (h.source.flo.unique i.source.flo hf)) i
  rw [not_ne_iff] at hy hf
  have := goal_ok h.toSolution hy
  subst f a
  rw [(clean_zero hG h).1, (clean_zero hG h).2, (clean_zero hG i).1, (clean_zero hG i).2]

theorem answer_of_clean (h : G.Clean l Y f a u s) : G.answer Y f a = (u, s) := by
  let z := G.answer Y f a
  obtain ⟨l',h'⟩ : ∃ l', G.Clean l' Y f a z.1 z.2 :=
    Classical.epsilon_spec (p := fun z : MF × KC => ∃ l, G.Clean l Y f a z.1 z.2)
      ⟨(u,s), l, h⟩
  exact clean_unique hG h' h

variable {S : MF → Prop} {c : ℝ}

theorem answer_solution (P : G.Pass l Y S c) (h : G.Solution l Y f a u s)
    (hu : S u) (hf : Profile l f) : G.answer Y f a = (u, s) :=
  have k := P.solves (a := 0) hu h.light.sym (fun _ => rfl)
  answer_of_clean hG ⟨h,k.slot,hf,_,_,k.toSolution⟩

theorem price_solution (P : G.Pass l Y S c) (h : G.Solution l Y f a u s)
    (hu : S u) (hf : S f) (sf : SymF f)
    {p} (pf : Price p f) (pa : Price p a) :
    Price (p-c) (u,s) := by
  rw [← answer_solution hG P h hu (P.solves hf sf (goal_ok h)).source]
  exact P.price hf sf (goal_ok h) pf pa

theorem col_impedance (h : G.Clean l Y 0 1 u s) : s = (G.impedance Y : KC) := by
  rw [Rest.impedance, answer_of_clean hG h]
  change s = (s.re : KC)
  have e := congrArg KC.im (conj_col h.toSolution hG)
  ext
  · simp
  · simp at e ⊢; linear_combination -e/2

end

variable {A R : Type} [Reps A R] {s : Set A}

/-! ### Joint lifts -/

abbrev Joint {B S : Type} [Reps B S] (s : Set A) (u : A → K4 → B) :=
  LiftsOn (Function.uncurry u) (s ×ˢ univ)

section
variable {B C S T : Type} [Reps B S] [Reps C T] {u : A → K4 → C}

theorem at_joint (hu : Joint s u) {t : Set B} {a : B → A} (ha : LiftsOn a t)
    (h : MapsTo a t s) {X : B → K4} (hx : LiftsOn X t) :
    LiftsOn (fun b => u (a b) (X b)) t :=
  hu.comp (ha.pair hx) (fun _ e => ⟨h e,trivial⟩)

theorem pre_joint (hu : Joint s u) {t : Set B} {a : B → A} (ha : LiftsOn a t)
    (h : MapsTo a t s) : Joint t (fun b => u (a b)) :=
  at_joint hu (ha.comp (.fst .id) (fun _ e => e.1)) (fun _ e => h e.1) (.snd .id)

end

theorem jet_joint {u : A → MF} (hu : Joint s u)
    {w} (wu : ∀ a ∈ s, UniformZ w (u a)) :
    Joint s (fun a => jet4 (u a)) := by
  have h {n} (v : Fin n → K4) (i j) :
      Joint s (fun a X => iterZ n (fun Y => u a Y i j) X v) :=
    LiftsOn.iterZ_family (r := w) (f := fun z X => u z.1 X i j)
      ((hu.entry i j).comp (.pair (.fst (.fst .id)) (.snd .id)) (fun _ e => ⟨e.1.1,trivial⟩))
      (fun _ e => ((wu _ e.1).entry i j).hol _) (.snd .id) (.const _)
  refine LiftsOn.pi fun k => ?_
  cases k with
  | v i j => exact hu.entry i j
  | d k i j => exact h ![Pi.single k 1] i j
  | dd k l i j => exact h ![Pi.single k 1, Pi.single l 1] i j

theorem base_joint {g : A → Rest} (hg : ∀ a ∈ s, (g a).Live) {w}
    (wg : ∀ a ∈ s, UniformZ w (g a).g) (gl : Joint s (fun a => (g a).g))
    (lam : LiftsOn (fun a => (g a).lam) s) :
    Joint s (fun a => (g a).base) := by
  have gc : Joint s (fun a => (g a).gc) := .matrix fun i j => (gl.entry i j).ofK
  refine LiftsOn.pi fun k => ?_
  cases k with
  | metric a =>
    exact (jet_joint gc (w := w) (fun _ e => .matrix fun i j => ((wg _ e).entry i j).ofK)).apply a
  | aux => exact .const _
  | lam => exact lam.ofK.comp (.fst .id) (fun _ e => e.1)
  | vol =>
    refine (gl.post Reg.id.det.lifts).neg.sqrt.ofK.congr ?_
    intro z e
    exact congrArg KC.ofK (vol_eq (hg _ e.1) z.2).symm
  | di => exact (gc.post Reg.id.det.lifts).inv fun _ e => det_ne (hg _ e.1) _

theorem L_joint {g : A → Rest} (hg : ∀ a ∈ s, (g a).Live)
    (gb : Joint s (fun a => (g a).base))
    {u : A → MF} (hu : Joint s u) {w} (wu : ∀ a ∈ s, UniformZ w (u a)) :
    Joint s (fun a => (g a).L (u a)) := by
  refine LiftsOn.matrix fun i j => ?_
  have js := jet_joint hu wu
  have e := LiftsOn.sum (s := Finset.univ) (fun a _ =>
    (gb.post (Invoice.kernel_L a i j).recipe.lifts).mul (js.apply a))
  exact e.congr fun z h => (expand_L (hg _ h.1) _ _ i j).symm

theorem keep_joint {u : A → MF} (hu : Joint s u) (i) :
    Joint s (fun a => keepOff i (u a)) := by
  refine LiftsOn.matrix fun k l => ?_
  simp only [Function.uncurry, keepOff_apply]
  by_cases e : k = i ∨ l = i
  · simp only [ite_eq_left e]; exact .const _
  · simp only [ite_eq_right e]; exact hu.entry k l

/-! ### Relative closedness -/

def Closed (s : Set A) (P : A → Prop) : Prop := DetectOn s (fun a => ¬ P a)

namespace Closed

variable {P Q : A → Prop}

theorem congr (hp : Closed s P) (h : ∀ a ∈ s, P a ↔ Q a) : Closed s Q :=
  DetectOn.congr hp (fun a e => not_congr (h a e))

theorem and (hp : Closed s P) (hq : Closed s Q) : Closed s (fun a => P a ∧ Q a) :=
  (DetectOn.or hp hq).congr fun _ _ => not_and_or.symm

theorem imp (hp : DetectOn s P) (hq : Closed s Q) : Closed s (fun a => P a → Q a) :=
  (hp.and hq).congr fun _ _ => Classical.not_imp.symm

theorem all_count {ι : Type} [Countable ι] {P : A → ι → Prop}
    (hp : ∀ i, Closed s (fun a => P a i)) :
    Closed s (fun a => ∀ i, P a i) :=
  (DetectOn.exists_countable hp).congr fun _ _ => not_forall.symm

section
variable {B S : Type} [Reps B S] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem eq {f g : A → B} (hf : LiftsOn f s) (hg : LiftsOn g s) :
    Closed s (fun a => f a = g a) := DetectOn.ne hf hg

theorem all {P : A → B → Prop} (hp : Closed (s ×ˢ univ) (fun z => P z.1 z.2)) :
    Closed s (fun a => ∀ b, P a b) :=
  (DetectOn.exists_cart hp).congr fun _ _ => not_forall.symm

end

theorem all_int {P : A → K → Prop} (hp : Closed (s ×ˢ univ) (fun z => P z.1 z.2)) :
    Closed s (fun a => ∀ k, IntK k → P a k) := by
  let μ (q : ℚ) := gridBoxZ (-(mon q)) (mon q)
  have h (q : ℚ) : Closed s (fun a => ∀ k ∈ (μ q).set, P a k) :=
    ((DetectOn.mono hp (prod_mono_right (subset_univ _))).exists_compactZ
      (μ q).compact_set).congr fun _ _ => by simp only [not_forall, exists_prop]
  refine (all_count (P := fun a q => ∀ k ∈ (μ q).set, P a k) h).congr fun a _ => ⟨?_,?_⟩
  · intro g k hk
    obtain ⟨p,hp'⟩ := exists_price k
    obtain ⟨q,hq⟩ := exists_rat_lt p
    exact g q k (mem_gridBoxZ_set_k.mpr ⟨hk,abs_le.mp (hp'.high hq).abs_lt_mon.le⟩)
  · exact fun g q k e => g k (mem_gridBoxZ_set_k.mp e).1

end Closed

theorem closed_field_eq {f g : A → MF} (hf : Joint s f) (hg : Joint s g) :
    Closed s (fun a => f a = g a) :=
  (Closed.all (P := fun a X => f a X = g a X) (.eq hf hg)).congr fun _ _ => funext_iff.symm

theorem closed_light {u : A → MF} (hu : Joint s u) :
    Closed s (fun a => Light (u a)) := by
  have h : Closed s (fun a => SymF (u a)) := by
    apply Closed.all
    exact Closed.eq (LiftsOn.matrix fun i j => hu.entry j i) hu
  have g : Closed s (fun a => ∀ X j, u a X 1 j = 0) := by
    apply Closed.all
    apply Closed.all_count
    exact fun j => .eq (hu.entry 1 j) (.const _)
  exact (h.and g).congr fun _ _ => ⟨fun e => ⟨e.1,e.2⟩,fun e => ⟨e.sym,e.row⟩⟩

theorem closed_flo {l : A → Label} {u : A → MF} (hl : LiftsOn l s) (hu : Joint s u) :
    Closed s (fun a => Flo (l a) (u a)) := by
  let t : Set ((((A × K4) × K) × K) × K) :=
    (((s ×ˢ univ) ×ˢ univ) ×ˢ univ) ×ˢ univ
  have ha : LiftsOn (fun z => z.1.1.1.1) t := .fst (.fst (.fst (.fst .id)))
  have m : MapsTo (fun z => z.1.1.1.1) t s := fun _ e => e.1.1.1.1
  have hx : LiftsOn (fun z => z.1.1.1.2) t := .snd (.fst (.fst (.fst .id)))
  have hy : LiftsOn (fun z => z.1.1.2) t := .snd (.fst (.fst .id))
  have hv : LiftsOn (fun z => z.1.2) t := .snd (.fst .id)
  have hk : LiftsOn (fun z => z.2) t := .snd .id
  have hs : LiftsOn (fun z => shift4 z.1.1.2 z.1.2 z.2) t := by
    refine .pi ?_
    intro i
    fin_cases i
    exacts [hy, hv, LiftsOn.const _, (LiftsOn.const _).mul hk]
  apply Closed.all
  apply Closed.all
  apply Closed.all
  apply Closed.all_int
  have h := hl.comp ha m
  exact Closed.eq (at_joint hu ha m (hx.add hs))
    (LiftsOn.smul
      ((((h.fst.fst.mul hy).add (h.fst.snd.mul hv)).add
        ((LiftsOn.const _).mul (h.snd.mul hk))).phase)
      (at_joint hu ha m hx))

def Supp (r : ℝ) (u : MF) : Prop := ∀ X, u X ≠ 0 → Price r (X 2)

theorem closed_supp {u : A → MF} (hu : Joint s u) (r) :
    Closed s (fun a => Supp r (u a)) := by
  apply Closed.all
  exact Closed.imp (.ne hu (.const _)) (DetectOn.not_priceK ((LiftsOn.snd .id).apply 2) r)

/-- A weak test for coded solutions: the solution equations and fixed support.
No uniform price bound here. -/
def Wish (r : ℝ) (G : Rest) (l : Label) (Y f : MF) (b : KC) (u : MF) (z : KC) :=
  G.Solution l Y f b u z ∧ Supp r u

theorem closed_wish {g : A → Rest} (hg : ∀ a ∈ s, (g a).Live)
    (gb : Joint s (fun a => (g a).base))
    {l : A → Label} {Y f u : A → MF} {b z : A → KC}
    (ll : LiftsOn l s)
    (yl : Joint s Y) {r} (ys : ∀ a ∈ s, Supp r (Y a)) (yz : DetectOn s (fun a => Y a = 0))
    (fl : Joint s f) (bl : LiftsOn b s) (ul : Joint s u) (zl : LiftsOn z s)
    {w} (wu : ∀ a ∈ s, UniformZ w (u a)) :
    Closed s (fun a => Wish r (g a) (l a) (Y a) (f a) (b a) (u a) (z a)) := by
  have eqn : Closed s (fun a => keepOff 1 ((g a).L (u a) + f a) = z a • Y a) :=
    closed_field_eq (keep_joint ((L_joint hg gb ul wu).add fl) 1)
      ((zl.comp (.fst .id) (fun _ e => e.1)).smul yl)
  have obs : Closed s (fun a => listen (Y a) (u a) = b a) := by
    apply Closed.eq _ bl
    exact (liftsOn_listen ul yl ys).conj.congr fun a _ => conj_listen _ _
  have ns := Closed.imp yz (Closed.eq zl (.const 0))
  refine ((closed_supp ul r).and ((closed_flo ll ul).and ((closed_light ul).and
    (eqn.and (obs.and ns))))).congr fun a e => ?_
  constructor
  · rintro ⟨hs, hf, ht, he, ho, hn⟩
    exact ⟨⟨⟨⟨w,wu a e⟩,⟨r,hs⟩,hf⟩, ht, he, ho, hn⟩, hs⟩
  · rintro ⟨h,hs⟩
    exact ⟨hs,h.profile.flo,h.light,h.eqn,h.obs,h.noSlot⟩

/-! ### Price tests -/

def tile (r : ℝ) : Set (K × K) :=
  (boxZ (-mon (r-1)) (mon (r-1))).set ×ˢ Icc 0 (2*K.pi)

def DimTest (r p : ℝ) (u : MF) : Prop :=
  ∀ z ∈ tile r, High p (u (section4 z.1 z.2))

theorem dim_of {p} {u : MF} (h : High p u) (r) : DimTest r p u :=
  fun _ _ => h.apply _

theorem of_dim {r p} {l : Label} {u : MF} (hf : Flo l u) (hs : Supp r u)
    (h : DimTest r p u) : Price p u := by
  refine price_pi_iff.mpr fun X => ?_
  by_cases e : u X = 0
  · rw [e]
    exact .zero
  refine hf.price_of_section X fun t ht => (h (X 2,t) ⟨?_,ht⟩).price
  rw [boxZ_set_k, uIcc_of_le (neg_le_self (mon_pos _).le)]
  exact abs_le.mp ((hs X e).high (sub_one_lt r)).abs_lt_mon.le

theorem detect_dim {u : A → MF} (hu : Joint s u) (r p) :
    DetectOn s (fun a => DimTest r p (u a)) := by
  have hc : CompactZ (tile r) := by
    rw [tile, ← uIcc_of_le (mul_pos zero_lt_two K.pi_pos).le, ← boxZ_set_k]
    exact (MeasureZ.compact_set _).prod (MeasureZ.compact_set _)
  exact DetectOn.forall_compactZ (.high (at_joint hu (.fst .id) (fun _ e => e.1)
    (liftsOn_section (.fst (.snd .id)) (.snd (.snd .id)))) p) hc

theorem price_listen {r p q} {l : Label} {u v : MF} (hu : Profile l u) (hv : Profile l v)
    (pu : Price p u) (pv : Price q v) (sv : Supp r v) :
    Price (p+q+r) (listen u v) := by
  unfold listen couple
  exact price_pave (hu.bar.eePair hv).reg.lifts
    (price_pi_iff.mpr fun X => price_pair ((price_bar_iff.mpr pu).apply X) (pv.apply X))
    (fun X e => sv X fun z => e (by rw [z, EE.pair_zero]))

theorem slot_dim {l : Label} {Y S c r w}
    (box : Rest.Boxed r w S) (P : G.Pass l Y S c) :
    DimTest r (c-r+1) Y ↔ Y = 0 := by
  refine ⟨fun hd => ?_, fun e => by rw [e]; exact dim_of .zero _⟩
  by_contra hY
  have ha : Y = 0 → (1 : KC) = 0 := fun e => (hY e).elim
  have k := P.solves box.zero SymF.zero ha
  have h := price_listen k.slot k.profile
    (of_dim k.slot.flo (box.support P.slot) hd)
    (P.price box.zero SymF.zero ha .zero .one).fst
    (box.support (P.maps box.zero SymF.zero ha))
  rw [k.obs] at h
  exact ExactPrice.one.low (h.high (by linarith))

/-! ### Coding and closed graph -/

set_option genSizeOf false
set_option genInjectivity false

structure Input (r w c : ℝ) (G : Rest) (l : Label) (Y f : MF) (a : KC) (S : MF → Prop) :
    Prop where
  valid : G.Valid
  box : Rest.Boxed r w S
  pass : G.Pass l Y S c
  hf : S f
  sf : SymF f
  ha : Y = 0 → a = 0

variable {r w c : ℝ} {C T : Type} [Reps C T]

def level (p c : ℝ) := min (p-c) (p-c-c)

local notation "Pair" => M4 KC × KC
abbrev Code (C : Type) {T : Type} [Reps C T] (w p c : ℝ) :=
  FieldCodec C K4 (Pair × Pair) w (w+1) (level p c) (level p c - 1)

namespace Code

variable {p : ℝ} (z : Code C w p c)

def u (i : C) : MF := fun X => (z.eval i X).1.1

def b (i : C) : KC := (z.eval i 0).1.2

def v (i : C) : MF := fun X => (z.eval i X).2.1

def d (i : C) : KC := (z.eval i 0).2.2

def Good (r : ℝ) (G : Rest) (l : Label) (Y f : MF) (a : KC) (i : C) : Prop :=
  Wish r G l Y f a (z.u i) (z.b i) ∧ Wish r G l Y (z.u i) 0 (z.v i) (z.d i)

theorem uni (i : C) : UniformZ (w+1) (z.eval i) :=
  ⟨(LiftsOn.pair (.const i) .id).post z.lifts,z.hol i⟩

end Code

namespace Input

variable {l : Label} {Y f : MF} {a : KC} {S : MF → Prop} (h : Input r w c G l Y f a S)
include h

theorem clean : G.Clean l Y f a (G.answer Y f a).1 (G.answer Y f a).2 :=
  h.pass.solves h.hf h.sf h.ha

variable {p : ℝ} (z : Code C w p c)

theorem unique (i : C) (hi : z.Good r G l Y f a i) :
    G.answer Y f a = (z.u i, z.b i) :=
  answer_of_clean h.valid ⟨hi.1.1,h.clean.slot,h.clean.source,_,_,hi.2.1⟩

theorem feasible (pf : Price p f) (pa : Price p a) :
    ∃ i, z.Good r G l Y f a i := by
  let u := G.answer Y f a
  let v := G.answer Y u.1 0
  have hu : S u.1 := h.pass.maps h.hf h.sf h.ha
  have su : SymF u.1 := h.clean.light.sym
  have hv : S v.1 := h.pass.maps hu su (fun _ => rfl)
  have pu : Price (p-c) u := h.pass.price h.hf h.sf h.ha pf pa
  have pv : Price (p-c-c) v := h.pass.price hu su (fun _ => rfl) pu.fst .zero
  have hw := ((h.box.width hu).pair (.const u.2)).pair
    ((h.box.width hv).pair (.const v.2))
  obtain ⟨i,hi⟩ := z.encode hw.lifts hw.hol fun X =>
    (((pu.fst.apply X).pair pu.snd).mono (min_le_left _ _)).pair
      (((pv.fst.apply X).pair pv.snd).mono (min_le_right _ _))
  use i
  unfold Code.Good Code.u Code.b Code.v Code.d
  rewrite [hi]
  exact ⟨⟨h.clean.toSolution,h.box.support hu⟩,
    (h.pass.solves hu su (fun _ => rfl)).toSolution,h.box.support hv⟩

end Input

-- For families of inputs, we bundle their lifts. Use a set argument
-- to freely restrict, in particular for the price gluing.

structure Family (r w c : ℝ) (s : Set A)
    (g : A → Rest) (l : A → Label) (Y f : A → MF) (a : A → KC)
    (S : A → MF → Prop) : Prop where
  inp : ∀ t ∈ s, Input r w c (g t) (l t) (Y t) (f t) (a t) (S t)
  gb : Joint s (fun t => (g t).base)
  ll : LiftsOn l s
  yl : Joint s Y
  fl : Joint s f
  al : LiftsOn a s

namespace Family

variable {g : A → Rest} {l : A → Label} {Y f : A → MF} {a : A → KC} {S : A → MF → Prop}
  (h : Family r w c s g l Y f a S)

include h

theorem pre {t : Set C} {φ : C → A} (hl : LiftsOn φ t) (m : MapsTo φ t s) :
    Family r w c t (g ∘ φ) (l ∘ φ) (Y ∘ φ) (f ∘ φ) (a ∘ φ) (S ∘ φ) :=
  ⟨fun _ e => h.inp _ (m e), pre_joint h.gb hl m, h.ll.comp hl m,
    pre_joint h.yl hl m, pre_joint h.fl hl m, h.al.comp hl m⟩

theorem mono {t} (e : t ⊆ s) : Family r w c t g l Y f a S :=
  h.pre .id e

theorem live (t) (e : t ∈ s) : (g t).Live := (h.inp t e).valid.live

theorem ys (t) (e : t ∈ s) : Supp r (Y t) := (h.inp t e).box.support (h.inp t e).pass.slot

theorem yz : DetectOn s (fun t => Y t = 0) :=
  (detect_dim h.yl r (c-r+1)).congr fun t e => slot_dim (h.inp t e).box (h.inp t e).pass

theorem closed {p} (z : Code C w p c) {i : A → C} (hi : LiftsOn i s) :
    Closed s (fun t => z.Good r (g t) (l t) (Y t) (f t) (a t) (i t)) := by
  have e := pre_joint (show Joint univ z.eval from z.lifts.restrict _) hi (mapsTo_univ _ _)
  have e₀ := (hi.pair (.const 0)).post z.lifts
  exact Closed.and
    (closed_wish h.live h.gb h.ll h.yl h.ys h.yz h.fl h.al e.fst.fst e₀.fst.snd
      (fun t _ => (z.uni (i t)).fst.fst))
    (closed_wish h.live h.gb h.ll h.yl h.ys h.yz e.fst.fst (.const 0) e.snd.fst e₀.snd.snd
      (fun t _ => (z.uni (i t)).snd.fst))

theorem at_price {X : A → K4} (hx : LiftsOn X s) {p}
    (pf : ∀ t ∈ s, Price p (f t)) (pa : ∀ t ∈ s, Price p (a t)) :
    LiftsOn (fun t =>
      let u := (g t).answer (Y t) (f t) (a t)
      (u.1 (X t), u.2)) s := by
  obtain ⟨C', T', inst, ⟨z⟩⟩ : ∃ (C' T' : Type) (_ : Reps C' T'), Nonempty (Code C' w p c) :=
    exists_fieldCodec _ _ (lt_add_one _) (sub_one_lt _)
  let P (t : A × C') := z.Good r (g t.1) (l t.1) (Y t.1) (f t.1) (a t.1) t.2
  have hp : Closed (s ×ˢ univ) P :=
    (h.pre (.fst .id) (fun _ e => e.1)).closed z (.snd .id)
  refine LiftsOn.of_compact_closed z.compact hp ?_ ?_
  · intro t ht
    obtain ⟨i,hi⟩ := (h.inp t ht).feasible z (pf t ht) (pa t ht)
    exact ⟨i,trivial,hi⟩
  · have hobs : LiftsOn (fun t => (z.u t.2 (X t.1), z.b t.2))
        {t ∈ s ×ˢ univ | P t} :=
      .pair
        (((LiftsOn.pair (.snd .id) (hx.comp (.fst .id) (fun _ e => e.1.1))).post z.lifts).fst.fst)
        ((LiftsOn.pair (.snd .id) (.const 0)).post z.lifts).fst.snd
    exact hobs.congr fun t e => by rw [(h.inp t.1 e.1.1).unique z t.2 e.2]

theorem at_answer {X : A → K4} (hx : LiftsOn X s) :
    LiftsOn (fun t =>
      let u := (g t).answer (Y t) (f t) (a t)
      (u.1 (X t), u.2)) s := by
  refine LiftsOn.glue (fun (p : ℚ) t => DimTest r p (f t) ∧ High p (a t))
    (fun p => (detect_dim h.fl r p).and (.high h.al p)) ?_ ?_
  · intro t e
    obtain ⟨b,hb⟩ := (h.inp t e).clean.source.exists_price
    obtain ⟨d,hd⟩ := exists_price (a t)
    obtain ⟨p,hp⟩ := exists_rat_lt (min b d)
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hp
    exact ⟨p,dim_of (hb.high h₁) r,hd.high h₂⟩
  · intro p
    refine (h.mono (sep_subset _ _)).at_price (p := p)
      (hx.mono (sep_subset _ _)) ?_ (fun _ e => e.2.2.price)
    intro t e
    have d := h.inp t e.1
    exact of_dim d.clean.source.flo (d.box.support d.hf) e.2.1

theorem answer :
    Joint s (fun t => ((g t).answer (Y t) (f t) (a t)).1) ∧
      LiftsOn (fun t => ((g t).answer (Y t) (f t) (a t)).2) s :=
  ⟨((h.pre (.fst .id) (fun _ e => e.1)).at_answer (.snd .id)).fst, (h.at_answer (.const 0)).snd⟩

end Family

/-! ### Combined -/

theorem liftsOn_answer
    {G : A → Rest}
    {l : A → Label} {Y f : A → MF} {a : A → KC}
    {S : A → MF → Prop} {r w c : ℝ}
    {wG : ℝ} (valid : ∀ t ∈ s, (G t).Valid)
    (uniform : ∀ t ∈ s, UniformZ wG (G t).g)
    (gl : LiftsOn (Function.uncurry fun t => (G t).g) (s ×ˢ Set.univ))
    (lam : LiftsOn (fun t => (G t).lam) s)
    (box : ∀ t ∈ s, Rest.Boxed r w (S t))
    (pass : ∀ t ∈ s, (G t).Pass (l t) (Y t) (S t) c)
    (ll : LiftsOn l s)
    (yl : LiftsOn (Function.uncurry Y) (s ×ˢ Set.univ))
    (fl : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ))
    (al : LiftsOn a s)
    (hf : ∀ t ∈ s, S t (f t)) (sf : ∀ t ∈ s, SymF (f t))
    (ha : ∀ t ∈ s, Y t = 0 → a t = 0) :
    LiftsOn (Function.uncurry fun t => ((G t).answer (Y t) (f t) (a t)).1) (s ×ˢ Set.univ) ∧
      LiftsOn (fun t => ((G t).answer (Y t) (f t) (a t)).2) s := by
  have h : Family r w c s G l Y f a S :=
    ⟨fun t e => ⟨valid t e, box t e, pass t e, hf t e, sf t e, ha t e⟩,
      base_joint (fun t e => (valid t e).live) uniform gl lam, ll, yl, fl, al⟩
  exact h.answer

theorem slotLaw (hG : G.Valid) : G.SlotLaw where
  answer_of_clean := answer_of_clean hG
  clean_add := clean_add
  clean_sub := clean_sub
  clean_smul := clean_smul
  clean_bar := clean_bar hG
  clean_rev hg := fun h => clean_rev hG hg h
  clean_pin_smul := clean_pin
  listen_solution := listen_solution hG
  sec_solution h k := sec_solution k hG h
  col_impedance := col_impedance hG
  answer_solution p _ _ _ _ h := answer_solution hG p h
  price_solution p _ _ _ _ h := price_solution hG p h
  impedance_dif := impedance_dif hG
  liftsOn_answer := by
    obtain ⟨wG,u⟩ := hG.reg
    exact liftsOn_answer (G := fun _ => G) (fun _ _ => hG) (fun _ _ => u)
      ((LiftsOn.snd .id).post u.lifts) (.const _)

theorem fieldLaws (hG : G.Valid) : G.FieldLaws where
  toBackgroundLaw := backgroundLaw hG
  toHessLaw := hessLaw hG
  toCovarianceLaw := covarianceLaw hG
  toCurrentLaw := currentLaw hG
  toSlotLaw := slotLaw hG

end Slot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof
