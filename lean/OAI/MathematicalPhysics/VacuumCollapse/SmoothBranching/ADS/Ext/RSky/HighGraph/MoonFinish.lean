module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HighGraph.MoonImages
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.MoonStone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSupNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Letter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Portal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Tray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Edge

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Realization of the high-inclination graph

## Stability of the characteristic vector

First deal with perturbations of the bare metric. We represent the
polar energy as a composition through the master energy, both at
scale K and for real variables. The master energy is analytic in
moderate discs with a smooth raw representative through derivatives;
we show that a very small metric perturbation just at one point
through one derivative affects the ray velocity by a small price.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HighGraph

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped ZoomCalc.Fast.Table ZoomCalc.Fast
section
attribute [local irreducible] large
open ZoomCalc Set Filter

variable [Zoom]

open Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open Sky.Photon (Pt Field4)

attribute [local irreducible] DrawsAt High Hol

lemma draw_polar (x : KV 4) : DrawsAt AxK.polar (fun [UIdx] => Ax.polar) x := by
  have h := (DrawsAt.id (a := x)).apply
  apply DrawsAt.pi
  intro i; fin_cases i
  exact h 0
  exact (h 2).mul ((h 3).cos.mul (h 1).cos)
  exact (h 2).mul ((h 3).cos.mul (h 1).sin)
  exact (h 2).mul (h 3).sin

lemma draw_jac (x : KV 4) : DrawsAt AxK.polarJac (fun [UIdx] => Ax.polarJac) x := by
  have h := (DrawsAt.id (a := x)).apply
  have z : DrawsAt (fun _ => (0:K)) (fun _ => 0) x := .zero
  have sz := (h 1).sin
  have cz := (h 1).cos
  have sy := (h 3).sin
  have cy := (h 3).cos
  refine .matrix (fun i j => ?_)
  fin_cases i <;> fin_cases j
  exact (DrawsAt.one (B := K) (a := x))
  exact z
  exact z
  exact z
  exact z
  exact ((h 2).neg.mul cy).mul sz
  exact cy.mul cz
  exact ((h 2).neg.mul sy).mul cz
  exact z
  exact ((h 2).mul cy).mul cz
  exact cy.mul sz
  exact ((h 2).neg.mul sy).mul sz
  exact z
  exact z
  exact sy
  exact (h 2).mul cy

abbrev Root.R := Mat 4 4 × V 3

def Root.valueR (x : Root.R) := OpticK.rootR x.1 x.2

lemma Root.Valid.draws {x} (h : Root.Valid x) : DrawsAt Root.value (fun [UIdx] => Root.valueR) x := by
  have i := DrawsAt.id (a := x)
  have c : DrawsAt Root.cov (fun y => tx 0 y.2) x := by
    refine .pi (fun j => ?_)
    cases j using Fin.cases with
    | zero => exact DrawsAt.zero (a := x) (B := K)
    | succ j =>
      simp only [Root.cov,ktx,tx,Fin.cons_succ]
      exact i.snd.apply j
  have m := i.fst.matrix_inv h.nd
  have a := m.entry 0 0
  have s := m.mulVec c
  have b := s.apply 0
  have q : DrawsAt Root.c (fun y => tx 0 y.2 ⬝ᵥ (y.1⁻¹ *ᵥ tx 0 y.2)) x := by
    unfold Root.c dotProduct
    exact .sum (fun j _ => (c.apply j).mul (s.apply j))
  have d := (b.pow 2).sub (a.mul q)
  have e := (b.sub (d.sqrt h.pos)).div a h.ha
  exact e

def polR (G : Field4) (x : Pt × Mat 4 4) : Root.R :=
  let J := Ax.polarJac x.1.1
  (Jᵀ * (G (Ax.polar x.1.1) + x.2) * J, x.1.2)

def masterR (G : Field4) (x : Pt × Mat 4 4) := Root.valueR (polR G x)

lemma draw_master {g : Metric} {G : Hy Field4} {x}
    (hg : DrawsAt g G (AxK.polar x.1.1)) (h : Root.Valid (pol g x)) :
    DrawsAt (master g) (masterR G) x := by
  have i := DrawsAt.id (a := x)
  have j := (draw_jac x.1.1).comp (f := fun x => x.1.1) (a := x) i.fst.fst
  have a := (draw_polar x.1.1).comp (f := fun x => x.1.1) (a := x) i.fst.fst
  have b := hg.comp (f := fun x => AxK.polar x.1.1) (a := x) a
  have t := (j.transpose.matrix_mul (b.add i.snd)).matrix_mul j
  have p : DrawsAt (pol g) (polR G) x := t.pair i.fst.snd
  exact h.draws.comp p

def pullR (x : Pt) := Ax.polar x.1

def vary (G g : Field4) (x : Pt) := (x, (g-G) (pullR x))

omit [Zoom] in
lemma energy_comp (G g : Field4) :
    Sky.Photon.H (Sky.Photon.polar g) = masterR G ∘ vary G g := by
  ext
  simp only [Sky.Photon.H, Sky.Photon.polar, Function.comp_apply, masterR, vary, polR,
    Pi.sub_apply, pullR, add_sub_cancel]
  rfl

section
variable {A B R S : Type}
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R]

lemma draws_diff [AddCommGroup A] [Prices A] [PriceGroup A]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] {f} {g : Hy (R → S)} {a : A} {x : Hy R}
    (h : DrawsAt (B := B) f g a) (hx : Reads a x) :
    Ev (DifferentiableAt ℝ g x) := by
  filter_upwards [(h.jet hx 1).cd] with _ ht
  exact ht.differentiableAt (by norm_num)

lemma read_price [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [RepsCart A R]
    {x : Hy R} {p} (h : ‖x‖ ≲[thin] stepR p) : ∃ a : A, Reads a x ∧ Price p a :=
  let ⟨_,r⟩ := (Moderate.of_thin h).exists_norm_value (A := A)
  ⟨_, r, r.price_norm_iff.mpr h⟩

lemma price_gap [ArcTheory] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {x y v u : B} {w q}
    {F : B → A} (h : Hol F (disc w x)) (hp : ∀ z ∈ disc w x, Price 0 (F z))
    (hw : 0 ≤ w) (hq : w < q)
    (he : Price q (y-x)) (hv : Price 0 v) (hu : Price q (u-v)) :
    Price (q-2*w) (difZ F y u - difZ F x v) := by
  have hy : y ∈ disc w x := mem_disc.mpr (he.high hq)
  have a : HolAt F y := ⟨_, h.center hy⟩
  apply Price.sub_trans (b := difZ F y v)
  · rw [← a.difZ_dir_sub]
    exact (h.price_difZ_disc hp hy hu).mono (by linarith only [hw])
  · have d := h.hol_difZ_const (.disc ..) v
    exact (d.price_sub_disc (fun _ hz => h.price_difZ_disc hp hz hv)
      hy mem_disc_self he).mono (by linarith only)
end

/-- Metric perturbation jet condition at one point. -/
structure Diff (q : ℝ) (G g : Hy Field4) (z : Hy Pt) : Prop where
  diff : Ev (DifferentiableAt ℝ g (pullR z))
  norm : jnorm 1 (g-G) (pullR z) ≲[thin] stepR q

lemma Diff.value {q} {G g : Hy Field4} {z : Hy Pt} (h : Diff q G g z) :
    ∃ M : KMat 4 4, Reads M ((g-G) (pullR z)) ∧ Price q M :=
  read_price ((Budget.Bound.of_le (.of_forall (fun [_] => norm_nonneg _))
    (.of_forall (fun [_] => norm_le_jnorm 1 _ _))).trans h.norm)

lemma Diff.deriv {q} {G g : Hy Field4} {z : Hy Pt} (h : Diff q G g z) {u : Hy (V 4)} (hu : ‖u‖ ≲[thin] stepR 0) :
    ∃ M : KMat 4 4, Reads M (fderiv ℝ (show Field4 from g-G) (pullR z) u) ∧ Price q M := by
  have le : Ev (‖fderiv ℝ (show Field4 from g-G) (pullR z) u‖ ≤ jnorm 1 (g-G) (pullR z) * ‖u‖) :=
    .of_forall (fun [_] => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (fderiv_le_jnorm le_rfl) (norm_nonneg _)))
  apply read_price
  exact (Budget.Bound.of_le (.of_forall (fun [_] => norm_nonneg _)) le).trans
    (by simpa only [stepR_zero, mul_one] using h.norm.mul hu)

omit [Zoom] in
private lemma real_dif {G g : Field4} {z : Pt}
    (hg : DifferentiableAt ℝ g (pullR z)) (hG : DifferentiableAt ℝ G (pullR z))
    (hp : DifferentiableAt ℝ pullR z)
    (hm : DifferentiableAt ℝ (masterR G) (vary G g z)) (v) :
    fderiv ℝ (Sky.Photon.H (Sky.Photon.polar g)) z v =
      fderiv ℝ (masterR G) (vary G g z)
        (v, fderiv ℝ (g-G) (pullR z) (fderiv ℝ pullR z v)) := by
  have d : DifferentiableAt ℝ (g-G) (pullR z) := hg.sub hG
  rw [energy_comp G]
  have j := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (d.hasFDerivAt.comp z hp.hasFDerivAt)
  exact DFunLike.congr_fun (hm.hasFDerivAt.comp z (f := vary G g) j).fderiv v

variable [CartTheory] [ArcTheory] [ElemTheory] [AxK.Theory] [TransferTheory]
variable {x : Phase} {z : Hy Pt}

lemma Mild.pull_price [GenericTheory] (m : Mild x) (r : Reads x z)
    {v : Phase} {u : Hy Pt} (hv : Price 0 v) (ru : Reads v u) :
    ‖fderiv ℝ pullR z u‖ ≲[thin] stepR 0 := by
  let f (z : Phase) := AxK.polar z.1
  have h : DrawsAt f (fun [UIdx] => pullR) x :=
    (draw_polar x.1).comp (f := Prod.fst) DrawsAt.id.fst
  have e : difZ f x v = (difZ Plate.toCart x v).1 :=
    (m.cart_hol.hasDifZ v).fst.difZ
  exact (h.reads_difZ r ru).price_norm_iff.mp (by rw [e]; exact (m.cart_price hv).fst)

structure RawBed (d s : K) (k : Metric) (G : Hy Field4) (w : ℝ) : Prop
    extends LocalBed d s k w where
  draws (x : KV 4) : DrawsAt k G x

omit [CartTheory] [ArcTheory] [ElemTheory] [AxK.Theory] [TransferTheory] in
lemma reads_single {n} (i : Fin n) :
    Reads (Pi.single i 1 : KV n) (Pi.single i 1) := by
  intro j
  by_cases e : j = i
  · subst j; simp only [Pi.single_eq_same]; exact .one
  · simp only [Pi.single_eq_of_ne e]; exact .zero

namespace RawBed

variable [GenericTheory]
variable {d s : K} {k} {G : Hy Field4} {w} (h : RawBed d s k G w)
variable (hx : Spot d s x) (r : Reads x z) {q} (hq : w < q)
variable {g : Hy Field4} (hg : Diff q G g z)
include h hx r hq hg

lemma jet {v : Phase} {u : Hy Pt} (hv : Price 0 v) (ru : Reads v u) :
    ∃ t : K, Reads t (fderiv ℝ (Sky.Photon.H (Sky.Photon.polar g)) z u) ∧
      Price (q-2*w) (t - difZ (energy k) x v) := by
  obtain ⟨M,rM,pM⟩ := hg.value
  obtain ⟨N,rN,pN⟩ := hg.deriv ((h.mild hx).pull_price r hv ru)
  have pm : Price q ((x,M)-(x,0)) := by
    rw [Prod.mk_sub_mk, sub_self, sub_zero]; exact Price.zero.pair pM
  have pn : Price q ((v,N)-(v,0)) := by
    rw [Prod.mk_sub_mk, sub_self, sub_zero]; exact Price.zero.pair pN
  have c := h.center hx
  have cm := c.equations _ (mem_disc.mpr (pm.high hq))
  have m := draw_master (h.draws _) cm
  have rx : Reads (x,M) (vary G g z) := r.pair rM
  refine ⟨_, (m.reads_difZ rx (ru.pair rN)).congr ?_, ?_⟩
  · have p : DrawsAt (fun z => AxK.polar z.1) (fun [UIdx] => pullR) x :=
      (draw_polar x.1).comp (f := Prod.fst) DrawsAt.id.fst
    filter_upwards [hg.diff, draws_diff (h.draws _) (p.reads r), draws_diff p r, draws_diff m rx]
      with _ hd he hp hm
    exact (real_dif hd he hp hm _).symm
  · have jet : difZ (energy k) x v = difZ (master k) (x,0) (v,0) := by
      have a : HolAt (master k) (x,0) := ⟨_, c.hol⟩
      unfold energy
      have e := (((HasDifZ.id (x := x) (v := v)).pair (.const (0 : KMat 4 4))).comp a).difZ
      exact e
    rw [jet]
    exact price_gap c.hol c.price h.width hq pm (hv.pair .zero) pn

theorem flow :
    ∃ v, Reads v (Sky.Photon.flow (Sky.Photon.polar g) z) ∧
      Price (q-2*w) (v - Plate.charVec (energy k) x) := by
  choose P rP pP using fun i : Fin 3 =>
    h.jet hx r hq hg (.pair .zero (unit_price i)) (Reads.zero.pair (reads_single i))
  choose X rX pX using fun i : Fin 3 =>
    h.jet hx r hq hg (.pair (unit_price i.succ) .zero) ((reads_single i.succ).pair Reads.zero)
  let F [UIdx] := fderiv ℝ (Sky.Photon.H (Sky.Photon.polar g)) z
  have P' : Reads P (fun i => F (0, Pi.single i 1)) := rP
  have X' : Reads X (fun i => F (Pi.single i.succ 1, 0)) := rX
  refine ⟨(ktx 1 P, -X), (Reads.one.ktx P').pair X'.neg, ?_⟩
  rw [Plate.charVec, Prod.mk_sub_mk, neg_sub_neg]
  refine Price.pair ?_ (Price.sub_symm pX)
  change Price _ (ktx _ _ - ktx _ _)
  rw [← ktx_sub, sub_self]
  exact Price.zero.ktx pP

end RawBed
end

/-!
## Transfer to robust real windows

Consider a packet obtained from a polar-parametric film, on a
bare metric. Realize the packet smoothly, once. Its geometric
properties are insensitive to perturbations of the metric (they
do not refer to the metric); its characteristic equation
retains a high price even for the class of perturbations allowed
in `robust`.
-/

section
attribute [local irreducible] large
open ZoomCalc Set Filter

variable [Zoom]

open Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open Sky.Photon (Pt Field4 roundGraph HighAt)

attribute [local irreducible] DrawsAt High

structure Slice (L : ℝ) (z : Pt) : Prop where
  dom : z.1 ∈ Ax.polarDom
  radius : z.1 2 = 3
  pr : z.2 1 = 0
  unit : Sky.Photon.J z = 1
  axial : z.2 0 ≤ -0.097
  time : |z.1 0| ≤ L
  angle : |z.1 1| ≤ L

namespace Slice
omit [Zoom]
variable {L z} (h : Slice L z)
include h

lemma axial_cos : |z.2 0| ≤ Real.cos (z.1 3) ∧ |z.2 2| ≤ 1 := by
  have a := congrArg (· ^ 2) h.unit
  dsimp only [Sky.Photon.J] at a
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at a
  refine ⟨?_, abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq a) zero_le_one⟩
  have b := abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq a) zero_le_one
  have hp := Ax.cos_pos h.dom
  rwa [abs_div, abs_of_pos hp, div_le_one hp] at b

lemma cos : 0.097 ≤ Real.cos (z.1 3) := by
  linarith only [h.axial, (neg_le_abs _).trans h.axial_cos.1]

lemma lat : |z.1 3| ≤ 1.5 := by
  have s := Real.sin_le (sub_nonneg.mpr h.dom.2.le)
  rw [Real.sin_pi_div_two_sub, Real.cos_abs] at s
  linarith only [h.cos, s, Real.pi_lt_d2]

lemma mom (i) : |z.2 i| ≤ 1 := by
  fin_cases i
  · exact h.axial_cos.1.trans (Real.cos_le_one _)
  · change |z.2 1| ≤ _
    rw [h.pr]
    norm_num
  · exact h.axial_cos.2

lemma bound : ‖z‖ ≤ L+3 := by
  have hp := (abs_nonneg _).trans h.time
  have a := add_nonneg hp (show (0 : ℝ) ≤ 3 by norm_num)
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg a, pi_norm_le_iff_of_nonneg a]
  simp only [Real.norm_eq_abs]
  refine ⟨fun i => ?_, fun i => (h.mom i).trans (by linarith only [hp])⟩
  have hb : L ≤ L+3 := by linarith only
  fin_cases i
  · exact h.time.trans hb
  · exact h.angle.trans hb
  · change |z.1 2| ≤ _
    rw [h.radius, abs_of_nonneg (by norm_num)]
    exact le_add_of_nonneg_left hp
  · exact h.lat.trans (by linarith only [hp])

end Slice

lemma readsTest {L : Hy ℝ} (hm : Moderate L) {z : Hy Pt} (h : Ev (Slice L z)) :
    ∃ x, Test x ∧ Reads x z := by
  have m : Moderate ‖z‖ := (hm.add (.const 3)).of_bound
    (.of_le (.of_forall (fun [_] => norm_nonneg _)) (h.mono fun t => t.bound))
  obtain ⟨x,r⟩ := m.exists_norm_value (A := Phase)
  have r1 : Reads (0.097 : K) 0.097 := by
    norm_num
    exact (Reads.ofNat _).div (.ofNat _) (by norm_num)
  have r2 : Reads (1.5 : K) 1.5 := by
    norm_num
    exact (Reads.ofNat _).div (.ofNat _) (by norm_num)
  have c := (r.fst.apply 3).cos
  have cos := r1.le c (h.mono fun t => t.cos)
  refine ⟨_, ?_, r⟩
  constructor
  · have a := over_eta x
    rw [(r.fst.apply 2).eq (.ofNat 3) (h.mono fun t => t.radius),
      (r.snd.apply 1).eq .zero (h.mono fun t => t.pr)] at a
    exact a
  · exact (r.fst.apply 3).abs.le r2 (h.mono fun t => t.lat)
  · exact cos
  · have j := ((((r.snd.apply 0).div c (by linarith only [cos])).pow 2).add ((r.snd.apply 2).pow 2)).sqrt
    exact j.eq .one (h.mono fun t => t.unit)
  · exact (r.snd.apply 0).le r1.neg (h.mono fun t => t.axial)
  · exact fun i => (r.snd.apply i).abs.le .one (h.mono fun t => t.mom i)

lemma triple_reads {a b c : K} {x y z : Hy ℝ} (h : Reads a x) (i : Reads b y) (j : Reads c z) :
    Reads (vec3 a b c) (vec3 x y z) := by
  intro k; fin_cases k
  exact h
  exact i
  exact j

lemma over_reads {a b : K} {x y : Hy ℝ} {z : Phase} {t : Hy Pt}
    (h : Reads z t) (i : Reads a x) (j : Reads b y) :
    Reads (over z a b) (Sky.Photon.over t x y) := by
  refine ⟨?_, triple_reads (h.snd.apply 0) j (h.snd.apply 2)⟩
  intro k; fin_cases k
  exact h.fst.apply 0
  exact h.fst.apply 1
  exact i
  exact h.fst.apply 3

lemma Test.draw {x} (h : Test x) : DrawsAt round (fun [UIdx] => roundGraph) x := by
  have a := DrawsAt.id (a := x)
  refine .pi (fun i => ?_)
  fin_cases i
  · exact DrawsAt.const (a := x) (B := K) (.ofNat 3)
  · exact DrawsAt.zero (a := x) (B := K)
  · refine ((((a.snd.apply 0).div (a.fst.apply 3).cos (by linarith only [h.cos])).pow 2).add
      ((a.snd.apply 2).pow 2)).sqrt ?_
    rw [← J_sq, h.action, one_pow]; exact zero_lt_one

/-- Prices of errors, window length, robustness tolerance. -/
structure Fees (d s : K) (p w : ℝ) (ε S L tol : Hy ℝ) where
  e : K
  positive : 0 < e
  small : large*(d/2) < e
  read_e : Reads e ε
  read_s : Reads s S
  f : ℝ
  lt : f < p
  ℓ : K
  length_pos : 0 < ℓ
  read_length : Reads ℓ L
  length : ExactPrice (-f) ℓ
  q : ℝ
  wider : w < q
  pert : f < q-2*w
  tolerance : tol ≲[thin] stepR q

variable {d s : K} {p w : ℝ} {ε S L tol : Hy ℝ}

namespace Fees
variable [GenericTheory] (h : Fees d s p w ε S L tol)
variable {a : KV 3} {x : Hy (V 3)}

include h in
lemma close (r : Reads a x) (ha : Box (large*(d/2)) a) : Ev (‖x‖ ≤ ε) := by
  have b := ha.bound.trans_lt h.small
  exact (r.size.ev_lt h.read_e b).mono fun t => t.le

lemma inverse (r : Reads a x) (ha : High h.f a) : Ev (‖x‖ ≤ L⁻¹) := by
  have bp : Low h.f h.ℓ⁻¹ := by simpa using h.length.inv.low
  have b := (le_abs_self _).trans_lt (littleHigh (Cart.high_size.mpr ha) bp).lt
  rw [abs_of_pos (inv_pos.mpr h.length_pos)] at b
  exact (r.size.ev_lt (h.read_length.inv h.length_pos.ne') b).mono fun t => t.le

end Fees

/-- Raw site at which the metric is evaluated. -/
structure Site (S L : ℝ) (z : Pt) : Prop where
  time : |(pullR z) 0| ≤ L
  pos : (z.1 2 - 3) / S ∈ Icc 0.09 2
  eq : Sky.Photon.R S (pullR z) = (z.1 2 - 3) / S

variable {x : Phase} {z : Hy Pt}

lemma Spot.site (hd : Radius d) (hs : 0 < s) (rs : Reads s S) (hx : Spot d s x) (r : Reads x z)
    (t : Ev (|z.1 0| ≤ L ∧ |z.1 3| < Real.pi / 2)) : Ev (Site S L z) := by
  have a := hx.position hd hs
  have b := ((r.fst.apply 2).sub (.ofNat 3)).div rs hs.ne'
  have lo : Reads (0.09 : K) 0.09 := by norm_num; exact (Reads.ofNat _).div (.ofNat _) (by norm_num)
  filter_upwards [rs.ev_pos hs, t, lo.ev_lt b (lt_of_lt_of_le (by norm_num) a.1),
    b.ev_lt (.ofNat 2) (lt_of_le_of_lt a.2 (by norm_num))] with _ hS t hl hr
  refine ⟨t.1, ⟨hl.le,hr.le⟩, ?_⟩
  rw [lt_div_iff₀ hS] at hl
  have dom : z.1 ∈ Ax.polarDom := ⟨by linarith only [hl,hS], t.2⟩
  change (Ax.srad (Ax.polar z.1) - _) / _ = _
  rw [Ax.srad_polar dom]

def Allowed (S L tol : ℝ) (G g : Field4) : Prop :=
  ∀ x : V 4, 0.089 ≤ Sky.Photon.R S x → Sky.Photon.R S x ≤ 2.01 → |x 0| ≤ L →
    DifferentiableAt ℝ g x ∧ jnorm 1 (g-G) x ≤ tol

variable {k : Metric} {G g : Hy Field4}

lemma Fees.diff (h : Fees d s p w ε S L tol) (hg : Ev (Allowed S L tol G g)) (hz : Ev (Site S L z)) :
    Diff h.q G g z := by
  have t : Ev (DifferentiableAt ℝ g (pullR z) ∧ jnorm 1 (g-G) (pullR z) ≤ tol) := by
    filter_upwards [hg,hz] with _ hg hz
    exact hg _ (by rw [hz.eq]; exact le_trans (by norm_num) hz.pos.1)
      (by rw [hz.eq]; exact le_trans hz.pos.2 (by norm_num)) hz.time
  obtain ⟨a,b⟩ := ev_and.mp t
  exact ⟨a,(Budget.Bound.of_le (.of_forall (fun [_] => jnorm_nonneg ..)) b).trans h.tolerance⟩

def liftPoint (A : Pt → V 3) (z : Pt) := Sky.Photon.over z (A z 0) (A z 1)
def driftVec (A : Pt → V 3) (z v : Pt) :=
  fderiv ℝ A z (Sky.Photon.over v 0 0) - vec3 (v.1 2) (v.2 1) 0

lemma tangent_reads {u : Hy Pt} [GenericTheory] (hu : Ev (‖u‖ = 1)) :
    ∃ v : Phase, Reads v u ∧ Box 1 v := by
  have m : Moderate ‖u‖ := (Moderate.const 1).of_bound (.of_le
    (.of_forall (fun [_] => norm_nonneg _)) (hu.mono fun t => t.le))
  obtain ⟨v,r⟩ := m.exists_norm_value (A := Phase)
  exact ⟨_, r, .of_le (r.size.eq .one hu).le⟩

namespace Packet
variable [TransferTheory] [GenericTheory]
variable {B : Phase → KV 3} {A : Hy (Pt → V 3)}
variable (P : Packet (Plate.charVec (energy k)) (Spot d s) (d/2) p B)
variable (h : Fees d s p w ε S L tol) (hx : Test x)
variable (r : Reads x z) (D : DrawsAt B A x)
include P h hx r D

lemma first_real : Ev (‖fderiv ℝ A z - fderiv ℝ roundGraph z‖ ≤ ε) := by
  have a : Ev (∀ u : Pt, ‖u‖ = 1 → ‖fderiv ℝ A z u - fderiv ℝ roundGraph z u‖ ≤ ε) := by
    refine ev_forall.mpr (fun u => ev_imp.mpr (fun hu => ?_))
    obtain ⟨v,ru,hv⟩ := tangent_reads hu
    exact h.close ((D.reads_difZ r ru).sub (hx.draw.reads_difZ r ru)) (P.first hx _ hv)
  filter_upwards [h.read_e.ev_pos h.positive,a] with _ hp ha
  exact ContinuousLinearMap.opNorm_le_of_unit_norm hp.le ha

lemma euler_real :
    Ev (‖fderiv ℝ A z (0,z.2) - vec3 0 (A z 1) (A z 2)‖ ≤ L⁻¹) := by
  have ra := D.reads r
  have ve : Reads (euler x) (0,z.2) := Reads.zero.pair r.snd
  apply h.inverse ((D.reads_difZ r ve).sub (triple_reads .zero (ra.apply 1) (ra.apply 2)))
  rw [P.euler_eq hx,sub_self]
  exact .zero

variable [ArcTheory]

omit [TransferTheory] r D in
lemma drift_gap {v : Phase}
    (hv : Price (h.q-2*w) (v - Plate.charVec (energy k) (point B x))) :
    High h.f (difZ B x (horiz v) - vec3 (v.1 2) (v.2 1) 0) := by
  let y := Plate.charVec (energy k) (point B x)
  apply High.sub_trans (b := difZ B x (horiz y))
  · rw [← (P.holAt (hx.halo P.room)).difZ_dir_sub]
    refine (P.price (hx.halo P.room) ?_).high h.pert
    change Price _ (replaceLin (v,0,0) - replaceLin (y,0,0))
    rw [← map_sub,Prod.mk_sub_mk,sub_self]
    exact map_price replaceLin (fun _ t => (t.fst.replace t.snd.fst t.snd.snd).cheap) (hv.pair .zero)
  · refine High.sub_trans ((P.drift hx).high h.lt) ?_
    rw [vec3_sub,sub_self]
    apply Price.high _ h.pert
    intro i; fin_cases i
    · exact hv.sub_symm.fst.apply 2
    · exact hv.sub_symm.snd.apply 1
    · exact .zero

lemma drift_real {v : Phase} {u : Hy Pt}
    (ru : Reads v u) (hv : Price (h.q-2*w) (v - Plate.charVec (energy k) (point B x))) :
    Ev (‖driftVec A z u‖ ≤ L⁻¹) := by
  have a : Reads (horiz v) (Sky.Photon.over u 0 0) := over_reads ru .zero .zero
  exact h.inverse ((D.reads_difZ r a).sub (triple_reads (ru.fst.apply 2) (ru.snd.apply 1) .zero))
    (P.drift_gap h hx hv)

variable [ElemTheory] [AxK.Theory] [CartTheory]
variable (b : RawBed d s k G w)
include b

lemma test (hg : Ev (Allowed S L tol G g)) (hz : Ev (Slice L z)) :
    Ev (HighAt ε S L g A z) := by
  have ra := D.reads r
  have pt : Reads (point B x) (liftPoint A z) := over_reads r (ra.apply 0) (ra.apply 1)
  have spot := P.sits hx
  have site := spot.site b.radius b.s_pos h.read_s pt (hz.mono fun t => ⟨t.time,t.dom.2⟩)
  obtain ⟨v,rv,hv⟩ := b.flow spot pt h.wider (h.diff hg site)
  filter_upwards [draws_diff D r, site, h.close (ra.sub (hx.draw.reads r)) (P.close hx),
    P.first_real h hx r D, P.euler_real h hx r D, P.drift_real h hx r D rv hv] with _ d i c f e t
  exact ⟨d,i.pos,c,f,e,t⟩

omit hx r D in
theorem realizes [FilterTheory] : Ev (robust ε S L tol G) := by
  obtain ⟨_,hw⟩ := P.hol
  obtain ⟨A,m,t,_⟩ := P.lifts.exists_smooth hw
  refine ev_forall.mpr (fun g => ev_imp.mpr (fun hg => ?_))
  have a : Ev (∀ z : Pt, Slice L z → HighAt ε S L g A z) := by
    refine ev_forall.mpr (fun z => ev_imp.mpr (fun hz => ?_))
    obtain ⟨x,hx,r⟩ := readsTest h.read_length.moderate hz
    exact P.test h hx r (m.drawsAt t ⟨_, (hw x (hx.halo P.room)).1⟩) b hg hz
  filter_upwards [a] with _ ha
  exact ⟨A, fun z f i c e n g k => ha z ⟨f,i,c,e,n,g,k⟩⟩

end Packet
end

/-!
# Producing a graph at each compact checkpoint

On the main lane, in every positive year. Keep margins for perturbations
of future years.

-/

section
namespace Era
open ZoomCalc Set Filter

attribute [local irreducible] large
open Ultra Silo Stage Desk
open Stage.Scenario hiding point
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

-- Width, price, and the two analysis radii of the graph

local notation "w" => Slip.x y * c 94
local notation "rate" => Slip.f y * Menu.v (Almanac.page (Slip.toAlmanac y)) 213
local notation "δ" => hall.d ^ s 240
local notation "η" => hall.d ^ s 750
local notation "E" => Calendar.visit (d ^ s 190)
local notation "S" => Calendar.visit photonWidth
local notation "L" => here.X ^ here.page.v 219
local notation "tol" => (here.X ^ here.page.v 220)⁻¹

variable [FrontTheory]

section
open scoped KSolve
variable [Zoom] [Desk] [Compact] [Scenario]

lemma margin : hall.Margin (y).X (y).x :=
  FrontTheory.conditions.margin (Calendar.run le_rfl)

lemma hp : 0 < hall.d := FrontTheory.conditions.coins.d.pos

lemma hd : hall.d ≤ 1e-9 :=
  FrontTheory.conditions.d_le_eta.trans margin.eta_tiny

lemma dial : 0 < hall.d ∧ hall.d ≤ 0.5 := ⟨hp,hd.trans (by norm_num)⟩

set_option exponentiation.threshold 4096 in
lemma gain : large * hall.d ^ s 190 ≤ 1 := by
  have c : cap ≤ s 190 :=
    le_trans (by decide) ((Slot.base_step _).le.trans (Block.full.start (by decide)))
  calc
    _ ≤ large * hall.d ^ cap :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le (hd.trans (by norm_num)) c)
        (zero_le_one.trans one_large)
    _ ≤ 1 := by
      rw [large,cost,← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by norm_num) hp.le) (by ksolve [hd])

lemma small : 100*(large*δ) ≤ hall.d ^ s 190 := by
  ksolve (dial := dial) [gain]

lemma smaller : 100*(large*δ) ≤ hall.d :=
  small.trans (pow_le_of_le_one hp.le (hd.trans (by norm_num))
    (s_pos (by decide)).ne')

lemma radius : Radius δ :=
  ⟨pow_pos hp _, by ksolve [smaller,hd]⟩

lemma coneCost : 100*(large*δ) ≤ hall.coneWidth (y).X 0.005 :=
  (smaller.trans FrontTheory.conditions.d_le_eta).trans
    (le_add_of_nonneg_right (div_nonneg (by norm_num) margin.X_pos.le))

lemma pane [Plate.Theory] {P}
    (h : Plate.Ready hall y P) (m : hall.lane = .main) :
    Pane δ η (P 0) := by
  refine ⟨radius, radius.mono (pow_pos hp _) ?_, ⟨_, h.works.valid 0⟩, ?_⟩
  · ksolve (dial := dial) []
  · have n := h.neat 0
    rw [Plate.tight, ite_eq_left m] at n
    exact ⟨_, pow_pos hp _, by ksolve (dial := dial) [], n⟩

lemma pay : large*η ≤ hall.s*δ := by
  have hh : hall.d ^ s 400 = hall.h :=
    (Calendar.scale_read.pow _).uniq ((Calendar.read_power _).1.congr
      (.of_forall (fun [_] => Real.rpow_natCast _ _)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (hh.le.trans FrontTheory.conditions.h_le_s) radius.pos.le)
  ksolve (dial := dial) [gain]

lemma stage [Plate.Theory] {P b}
    (h : Plate.Ready hall y P) (m : hall.lane = .main)
    (g : Memorial Harbor.scenario (P 0) rate b) :
    StageData Harbor.scenario (P 0) b δ η (rate - w) := by
  have e (n : ℕ) : Harbor.scenario.pow n = hall.d ^ n :=
    ((Calendar.read_power _).1.congr (.of_forall (fun [_] => Real.rpow_natCast _ _))).uniq
      (Calendar.scale_read.pow n)
  refine ⟨pane h m, ⟨_, sub_le_self _ (by eprice []), g⟩, by rw [e]; exact pow_pos hp _,
    margin.s_pos, ?_, pay, ?_, ?_⟩
  · ksolve (dial := dial) [gain]
  · rw [e]; ksolve (dial := dial) []
  · rw [e]; ksolve (dial := dial) []

lemma low : Low (y).x δ := by
  have cmp := FrontTheory.conditions.coins.s.price.le margin.s_low
  refine (FrontTheory.conditions.coins.d.pow _).low.mono (le_trans ?_ cmp)
  exact mul_le_mul_of_nonneg_left (by eprice []) Calendar.dw_nonneg

lemma product_low : Low w (hall.s*(8*(large*δ))) := by
  have h : Low w (hall.s*δ) := (margin.s_low.mul low).mono (by eprice [])
  refine h.of_abs_le ?_
  rw [abs_of_pos (mul_pos margin.s_pos radius.pos)]
  refine le_trans ?_ (le_abs_self _)
  exact mul_le_mul_of_nonneg_left (by ksolve [one_large,radius.pos]) margin.s_pos.le

def fees : Fees δ hall.s (rate-w) w E S L tol where
  e := hall.d ^ s 190
  positive := pow_pos hp _
  small := by ksolve [small,pow_pos hp (s 190)]
  read_e := Calendar.scale_read.pow _
  read_s := FrontTheory.link.s
  f := (y).x * (y).page.v 219
  lt := by eprice []
  ℓ := (y).X ^ (y).page.v 219
  length_pos := pow_pos margin.X_pos _
  read_length :=
    (link_here.X.pow _).congr ((link_here.page).mono fun [_] h => by rw [← h];rfl)
  length := by simpa only [neg_mul,mul_comm] using margin.X_exact.pow ((y).page.v 219)
  q := (y).x * (y).page.v 220
  wider := by eprice []
  pert := by eprice []
  tolerance := by eprice []

end

variable [Cast] [NomNow] [TrayBed] [Warden.Home] [Warden.Tray]
local notation "G" => Warden.Home.bed Scenario.point Hand.old

lemma bed [Zoom] [Desk] [Compact] [Scenario] [Hand] (old : (y).age ≠ 0) :
    RawBed δ hall.s (TrayBed.g 0) G w := by
  have h := Warden.Tray.paid
  have m := Warden.Tray.mount old
  refine ⟨⟨radius, fun x => ?_, h.healthy 0, by eprice [], low.mono (by eprice []), margin.s_pos,
    product_low⟩, fun x => ModelsOn.drawsAt m.models m.tame ⟨0,subset_univ _⟩⟩
  refine (h.width.hol (0,x)).comp ((Hol.const 0).pair Hol.id) ?_
  rw [disc_prod]
  exact fun _ ht => ⟨mem_disc_self, disc_anti (by eprice []) ht⟩

variable [TrayPlate] [Letter] [Plate.Gallery] [D.Tail.PBFeeds] [Plate.Portal]
variable [D.Geo.Widget] [Relay.Loom] [Relay.Press] [T.Disk.Engine]
  [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker] [Lamp] [TrayCoat]
  [Bowl.Receipt]
variable [ElemTheory] [CartTheory] [AxK.Theory] [Plate.Theory] [Warden.LowTheory]
variable [GenericTheory] [ArcTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem write [Written] [T.Fill.Edge] : Stone.Write := by
  constructor
  intro _ _ _ _ _
  refine ev_imp.mpr (fun hm => ev_imp.mpr (fun hy => ?_))
  change Ev (robust E S L tol G)
  have m : Scenario.lane = .main := ev_const.mp hm
  change Ev (0 < here.i) at hy
  have old : (y).age ≠ 0 := by
    intro e
    obtain ⟨_,a,b⟩ := (hy.and ((Calendar.run le_rfl).start e)).exists_point
    omega
  have b := bed old
  have h := Plate.Portal.ready
  have g : Bare δ hall.s (TrayBed.g 0) w (TrayPlate.p 0) rate :=
    bare_of_test b.toLocalBed (h.works.valid 0).target coneCost
      (fun x hx => Bowl.Receipt.bare_graph _ x (T.Fill.Edge.scan m x
        ⟨le_trans (by norm_num) hx.1,hx.2⟩))
  obtain ⟨_,lens⟩ := Letter.memorial m old
  obtain ⟨_,pack⟩ := (stage h m lens).packet (g.model le_rfl)
  exact pack.realizes fees b

end Era
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.HighGraph.Era.write

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HighGraph
