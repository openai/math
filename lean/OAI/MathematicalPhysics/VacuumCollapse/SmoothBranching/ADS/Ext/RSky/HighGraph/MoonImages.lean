module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HighGraph.MoonGraph
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArctan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.MoonMemorial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.CartProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Optical map for the high-inclination photon graph

This obtains the `Packet` from a metric and plate.
See `StageData.packet` and `Bare.model`.

* Work between polar and Cartesian, with through-first-order
  estimates. Thus a plate gives a near-identity polar map.
* Compose with a second polar map, the lens. Here
  `Memorial` gives direct control of the normal form defect,
  on top of which we allow a second error in the metric-to-plate
  relation (`Model`).
* The bare test is in Cartesian coordinates and on a cone.
  Pass to `Model`. Set up some additional analyticity for realizing
  this in the real domain (in the next file).

## Polar phase estimates

The phase chart maps through first derivatives on a thin polar
belt with bounded momenta. Includes estimates for comparing points
in the two frames, even with arbitrarily large time and longitude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HighGraph

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KSolve ZoomCalc.KGrow
section
open ZoomCalc Set Filter

variable [Zoom]

attribute [local irreducible] large
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast

open AxK Plate
open scoped Matrix

namespace Probe

variable {A : Type} [Add A] [SMul K A] {p : Probe A}

namespace Fit

variable {n m : ℕ}

lemma atan [ArcTheory] [ElemTheory] {f} (h : p.Fit n f) (le : 2*n+3 ≤ cap) :
    p.Fit (3*n+10) (fun a => (f a).arctan) := by
  obtain ⟨_, _, dx, dy, r⟩ := h.jets
  have g := h.mono (m := 3*n+10) (by omega)
  refine ⟨⟨(K.abs_arctan_sub_arctan_le ..).trans g.change, _, _, dx.arctan, dy.arctan, ?_⟩,
    (K.abs_arctan_le_abs _).trans g.bound⟩
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have s := (((one (n := 0)).add h.square).values.inv
    ((le_trans (by norm_num) (le_add_of_nonneg_right (sq_nonneg (f p.x))) :
      0.01 ≤ 1 + f p.x ^ 2).trans (le_abs_self _)) (by omega)).1
  exact (r.mul s).mono (by omega)

lemma sum {ι : Type} {F : ι → A → K} {s : Finset ι} (h : ∀ i, p.Fit n (F i)) :
    p.Fit ((n+1)*s.card) (fun a => ∑ i ∈ s, F i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,mul_add,mul_one]
    exact ((h i).add ih).mono (by omega)

lemma prod {ι : Type} {F : ι → A → K} {s : Finset ι} (h : ∀ i, p.Fit n (F i)) :
    p.Fit ((n+2)*s.card) (fun a => ∏ i ∈ s, F i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact .one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,mul_add,mul_one]
    exact ((h i).mul ih).mono (by omega)

variable {M : A → KMat 4 4}

/-- Specialized budgets suited to the forward Jacobian. -/
lemma det (h : ∀ i j, p.Fit 11 (fun a => M a i j)) : p.Fit 1400 (fun a => (M a).det) := by
  simp only [Matrix.det_apply']
  refine (sum (fun σ => (const (n := 0) ?_).mul (prod (fun _ => h _ _)))).mono ?_
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e,cost]
  · norm_num [Fintype.card_perm, Nat.factorial]

lemma entry_Inv (h : ∀ i j, p.Fit 11 (fun a => M a i j)) (hd : 0.01 ≤ |(M p.x).det|) (i j) :
    p.Fit 5700 (fun a => (M a)⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine (((det h).inv hd (by decide)).mul (.det (fun k l => ?_))).mono (by decide)
  by_cases he : k = j
  · simp only [he, Matrix.updateRow_self]
    by_cases e : l = i
    · rw [e, Pi.single_eq_same]; exact .one
    · rw [Pi.single_eq_of_ne e]; exact .zero
  · simp only [Matrix.updateRow_ne he]
    exact h k l

lemma four {a b c d} (ha : p.Fit n a) (hb : p.Fit n b) (hc : p.Fit n c) (hd : p.Fit n d) (i) :
    p.Fit n (fun t => vec4 (a t) (b t) (c t) (d t) i) := by
  fin_cases i
  exact ha
  exact hb
  exact hc
  exact hd

lemma jac [ElemTheory] {x : A → KV 4} (hl : p.Twin n (fun a => x a 1))
    (hr : p.Fit n (fun a => x a 2)) (hy : p.Twin n (fun a => x a 3)) (i j) :
    p.Fit (5*n+6) (fun a => polarJac (x a) i j) := by
  obtain ⟨sl, cl⟩ := hl.sin_cos
  obtain ⟨sy, cy⟩ := hy.sin_cos
  fin_cases i
  · exact four .one .zero .zero .zero j
  · exact four .zero (((hr.neg.mul cy).mul sl).mono (by omega)) ((cy.mul cl).mono (by omega))
      (((hr.neg.mul sy).mul cl).mono (by omega)) j
  · exact four .zero (((hr.mul cy).mul cl).mono (by omega)) ((cy.mul sl).mono (by omega))
      (((hr.neg.mul sy).mul sl).mono (by omega)) j
  · exact four .zero .zero (sy.mono (by omega)) ((hr.mul cy).mono (by omega)) j

lemma lift {N : A → KMat 4 4} {v : A → KV 3}
    (h : ∀ i j, p.Fit n (fun a => N a i j))
    (hv : ∀ i, p.Fit m (fun a => v a i)) (i) :
    p.Fit ((n+m+3)*4) (fun a => ksp ((N a)ᵀ *ᵥ ktx 0 (v a)) i) := by
  change p.Fit _ (fun a => ∑ j, N a j i.succ * ktx 0 (v a) j)
  refine (sum (fun j => (h j i.succ).mul (m := m) ?_)).mono (by simp)
  cases j using Fin.cases with
  | zero => exact .zero
  | succ j => simp only [ktx, Fin.cons_succ]; exact hv j

end Fit
end Probe

section
variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A]
  [Arcs A] [Cart A] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

lemma Probe.compare [ArcTheory] {n : ℕ} {p : Probe A} {f : A → B}
    (hh : HolAt f p.x) (hk : HolAt f p.y)
    (h : ∀ i, p.Twin n (fun a => Cart.coord (f a) i)) :
    Box (cost n*p.d) (f p.y - f p.x) ∧ Box (cost n) (difZ f p.x p.v) ∧
      Box (cost n*p.d) (difZ f p.y p.w - difZ f p.x p.v) := by
  have e (i) : p.Pair n (Cart.coord (difZ f p.x p.v) i) (Cart.coord (difZ f p.y p.w) i) := by
    let L := (LinearMap.proj i).comp Cart.coord.toLinearMap
    change p.Pair n (L _) (L _)
    rw [← ((hh.hasDifZ p.v).linear L).difZ, ← ((hk.hasDifZ p.w).linear L).difZ]
    exact (h i).dif
  have nn := mul_nonneg (cost_nn n) p.nonneg
  refine ⟨⟨nn, fun i => ?_⟩, ⟨cost_nn _, fun i => (e i).bound⟩, ⟨nn, fun i => ?_⟩⟩
  · rw [map_sub]; exact (h i).change
  · rw [map_sub]; exact (e i).change

end

/-! ### Phase belt -/

lemma pi_large : (1.55 : K) < K.pi/2 := by
  have k : 314 / 100 < K.pi := by
    have h : 314 / 100 < Real.pi := by linarith only [Real.pi_gt_d2]
    simpa [map_ofNat, K.pi] using K.real_strictMono h
  linarith only [k]

/-- Budget for the forward phase conversion. -/
def forward := cost 30000

lemma one_forward : (1 : K) ≤ forward := one_cost _
lemma forward_cheap : Price 0 forward := cost_cheap _

attribute [local irreducible] forward

namespace Mild
variable {z : Phase} (h : Mild z)
include h

lemma rad : z.1 2 ∈ Icc 2 4 := by constructor <;> kgrow [h.radius]

lemma belt : z ∈ phaseBelt :=
  ⟨Icc_subset_Icc (by norm_num) (by norm_num) h.rad, h.lat.trans (by norm_num)⟩

lemma dom : z.1 ∈ polarDom :=
  ⟨lt_of_lt_of_le (by norm_num) h.rad.1, h.belt.2.trans_lt pi_large⟩

lemma patch : z.1 ∈ polarPatch (z.1 1) :=
  ⟨h.dom, by rw [sub_self, abs_zero]; exact lt_trans (by norm_num) pi_large⟩

lemma cart_hol [CartTheory] : HolAt toCart z := ⟨_, CartTheory.laws.hol z h.belt⟩

variable [AxK.Theory]

lemma sr : srad (toCart z).1 = z.1 2 := AxK.srad_polar h.dom

def front (q : K × Phase) := AxK.rot (-q.1) q.2.1 1

def pair (z : Phase) := (z.1 1, toCart z)
lemma cyl : 0.1 ≤ cylrad (toCart z).1 := by
  change 0.1 ≤ cylrad (polar _)
  rw [AxK.cylrad_polar h.dom]
  exact le_trans (by norm_num) (mul_le_mul h.rad.1 h.cos (by norm_num) h.dom.1.le)

lemma front_large : 0.1 ≤ front (pair z) := by
  have c := h.cyl
  change 0.1 ≤ cylrad (polar _) at c
  rw [AxK.cylrad_polar h.dom] at c
  change 0.1 ≤ AxK.rot _ (polar _) 1
  rw [← AxK.polar_shiftZ, AxK.polar_eq]
  simpa [pair, AxK.shiftZ] using c

variable [CartTheory] [ElemTheory] [ArcTheory]

lemma cart (v) (hv : Box 1 v) :
    Box forward (ksp (toCart z).1) ∧ Box forward (toCart z).2 ∧ Box forward (difZ toCart z v) := by
  let p : Probe Phase := ⟨0, le_rfl, by rw [mul_zero]; norm_num, z,z,v,v⟩
  have eq : Box (cost 1*p.d) (p.y-p.x) := by dsimp [p]; rw [sub_self,mul_zero]; exact .zero le_rfl
  have ev : Box (cost 1*p.d) (p.w-p.v) := by dsimp [p]; rw [sub_self,mul_zero]; exact .zero le_rfl
  have tw := Probe.coord eq (hv.mono (one_cost _)) ev
  have x (i) : p.Twin 1 (fun z => z.1 i) := tw (.inl ⟨i, ()⟩)
  have r0 : |z.1 2| ≤ cost 1 := by rw [cost,pow_one]; ksolve [h.radius]
  have r := (x 2).makeFit r0
  obtain ⟨sl, cl⟩ := (x 1).sin_cos
  obtain ⟨sy, cy⟩ := (x 3).sin_cos
  have a (i : Fin 3) : p.Fit 30000 (fun z => (toCart z).1 i.succ) := by
    fin_cases i
    exact (r.mul (cy.mul cl)).mono (by decide)
    exact (r.mul (cy.mul sl)).mono (by decide)
    exact (r.mul sy).mono (by decide)
  have j := Probe.Fit.jac (x := Prod.fst) (x 1) r (x 3)
  have det : 0.01 ≤ |(polarJac z.1).det| := by
    rw [AxK.det_polarJac]; ksolve [h.rad.1, h.cos]
  have mv (i) : p.Fit 1 (fun z => z.2 i) :=
    ⟨tw (.inr ⟨i, ()⟩), (h.mom i).trans (by norm_num [cost])⟩
  have b (i) : p.Fit 30000 (fun z => (toCart z).2 i) :=
    (Probe.Fit.lift (Probe.Fit.entry_Inv j det) (v := Prod.snd) mv i).mono (by decide)
  unfold forward
  refine ⟨.pi (fun i => .scalar (a i).bound), .pi (fun i => .scalar (b i).bound),
    (Probe.compare (p := p) h.cart_hol h.cart_hol ?_).2.1⟩
  rintro (⟨i, _⟩|⟨i, _⟩)
  · cases i using Fin.cases
    · exact (x _).mono (by decide)
    · exact (a _).toTwin
  · exact (b _).toTwin

abbrev back : K × Phase → Phase := Function.uncurry toPolar

structure Turn (e : K) (z : Phase) (y v w : K × Phase) : Prop where
  side : y ∈ phaseSide
  undo : toCart (back y) = y.2
  close : Box (large*e) (back y - z)
  slope : Box (large*e+large) (difZ back y w)
  jet : Box (large*e) (difZ back y w - difZ back (pair z) v)

lemma turn {e} (he : Radius e) {y v w} (hy : Box e (y - pair z))
    (hv : Box forward v) (hw : Box (forward*e) (w-v)) : Turn e z y v w := by
  let p : Probe (K × Phase) := ⟨e, he.pos.le, he.tiny, pair z, y, v, w⟩
  have hy' := hy.mono (le_mul_of_one_le_left he.pos.le one_forward)
  have m := h.cart 0 (.zero zero_le_one)
  unfold forward at hy' m hv hw
  have tw := Probe.coord (p := p) hy' hv hw
  have a : p.Twin 30000 (·.1) := tw (.inl ())
  have t : p.Twin 30000 (fun y => y.2.1 0) := tw (.inr (.inl ⟨0, ()⟩))
  have x (i : Fin 3) : p.Fit 30000 (fun y => y.2.1 i.succ) :=
    ⟨tw (.inr (.inl ⟨i.succ, ()⟩)), m.1.entry i⟩
  have b (i) : p.Fit 30000 (fun y => y.2.2 i) :=
    ⟨tw (.inr (.inr ⟨i, ()⟩)), m.2.1.entry i⟩

  have r : p.Fit 5000000 (fun y => srad y.2.1) := by
    have sq : p.Fit 200000 (fun y => ksp y.2.1 ⬝ᵥ ksp y.2.1) :=
      (Probe.Fit.sum (s := Finset.univ) (fun i => (x i).mul (x i))).mono (by simp)
    have eq : srad p.x.2.1 ^ 2 = ksp p.x.2.1 ⬝ᵥ ksp p.x.2.1 :=
      K.sq_sqrt (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
    have er : srad p.x.2.1 = z.1 2 := h.sr
    exact (sq.sqrt (by rw [← eq, er]; ksolve [h.rad.1]) (by decide)).mono (by decide)

  obtain ⟨s, c⟩ := a.neg.sin_cos
  have f : p.Fit 200000 front := ((c.mul (x 0)).sub (s.mul (x 1))).mono (by decide)
  have j : 0.1 ≤ front p.x := h.front_large
  have l : p.Twin 5000000 (fun y => longitude y.1 y.2.1) :=
    (a.add ((((s.mul (x 0)).add (c.mul (x 1))).div f (by ksolve [j]) (by decide)).atan
      (by decide)).toTwin).mono (by decide)
  have lat : p.Twin 5000000 (fun y => latitude y.2.1) := by
    have u : 0.1 ≤ cylrad p.x.2.1 := h.cyl
    have cr : p.Fit 300000 (fun y => cylrad y.2.1) := by
      refine (((x 0).square.add (x 1).square).sqrt ?_ (by decide)).mono (by decide)
      change 0.001 ≤ p.x.2.1 1 ^ 2 + p.x.2.1 2 ^ 2
      rw [← AxK.cylrad_sq]; ksolve [u]
    exact (((x 2).div cr (by ksolve [u]) (by decide)).atan (by decide)).toTwin.mono (by decide)

  have r0 : srad p.x.2.1 ≤ 4 := h.sr.trans_le h.rad.2
  have hx : p.x ∈ phaseSide := ⟨r0.trans (by norm_num), le_trans (by norm_num) j⟩
  have side : p.y ∈ phaseSide := by
    constructor
    · ksolve [r0, r.change.trans (p.small (by decide))]
    · change 0.001 ≤ front p.y
      ksolve [j, f.change.trans (p.small (by decide))]

  have backTw (i) : p.Twin cap (fun y => Cart.coord (back y) i) := by
    rcases i with (⟨k,_⟩|⟨k,_⟩)
    · fin_cases k
      exact t.mono (by decide)
      exact l.mono (by decide)
      exact r.toTwin.mono (by decide)
      exact lat.mono (by decide)
    · exact (Probe.Fit.lift (Probe.Fit.jac (x := fun y => (back y).1) l r lat)
        (v := fun y => y.2.2) b k).toTwin.mono (m := cap) (by decide)
  obtain ⟨cl, sl, jet⟩ := Probe.compare
    ⟨_, CartTheory.laws.inv_hol _ hx⟩ ⟨_, CartTheory.laws.inv_hol _ side⟩ backTw
  have ex : Function.uncurry toPolar p.x = z := CartTheory.laws.left _ z h.patch
  rw [ex] at cl
  rw [← large] at cl sl jet
  exact ⟨side, CartTheory.laws.right _ _ (lt_of_lt_of_le (by norm_num) side.2),
    cl, jet.of_sub sl, jet⟩

end Mild

/-! ### Plate on polar phase -/

variable {z : Phase} [GenericTheory]

open ZoomCalc.Cart

lemma momentum_box {v : KV 3} (lo : 0.06 ≤ v ⬝ᵥ v) (hi : v ⬝ᵥ v ≤ 8) :
    size v ∈ Icc (1/8) 8 := by
  constructor
  · by_contra! h
    have a (i) : v i * v i ≤ (1/8)^2 := by
      rw [← sq]
      exact sq_le_sq.mpr ((abs_coord_le_size v (show Cart.Index (KV 3) from ⟨i, ()⟩)).trans (h.le.trans (le_abs_self _)))
    have w : v ⬝ᵥ v ≤ ∑ _ : Fin 3, (1/8)^2 := Finset.sum_le_sum (fun i _ => a i)
    have e := lo.trans w
    norm_num at e
  · refine size_le_iff.mpr ⟨by norm_num, ?_⟩
    rintro ⟨i, _⟩
    change |v i| ≤ 8
    have le : v i * v i ≤ v ⬝ᵥ v :=
      Finset.single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs, sq]; exact le.trans (hi.trans (by norm_num))

variable [CartTheory]

lemma Mild.box (h : Mild z) : size (toCart z).2 ∈ Icc (1/8) 8 := by
  have lo : 0.249 ≤ J z / z.1 2 := by
    rw [le_div_iff₀ h.dom.1]
    ksolve [h.rad.2, (abs_le.mp h.action).1]
  have hi : J z / z.1 2 ≤ 1 := by rw [div_le_iff₀ h.dom.1]; kgrow [h.rad.1, h.action]
  have a : (0.249:K)^2 ≤ (J z / z.1 2)^2 := pow_le_pow_left₀ (by norm_num) lo _
  have b : (J z / z.1 2)^2 ≤ 1^2 := pow_le_pow_left₀ (le_trans (by norm_num) lo) hi _
  have c := sq_le_sq.mpr (h.pr.trans (le_abs_self _))
  have eq : (toCart z).2 ⬝ᵥ (toCart z).2 = z.2 1 ^ 2 + (J z / z.1 2)^2 :=
    CartTheory.laws.norm_sq z h.dom
  apply momentum_box
  · ksolve [eq, a, sq_nonneg (z.2 1)]
  · ksolve [eq, b, c]

lemma Mild.band (h : Mild z) : toCart z ∈ Plate.band :=
  have t : ExactPrice 0 (size (toCart z).2) := by kgrow [h.box.1, h.box.2]
  ⟨price_size.mp t.price, fun e => t.low (high_size.mpr e)⟩

lemma Mild.slit (h : Mild z) : toCart z ∈ Plate.slit := Plate.band_subset_slit h.band

lemma Mild.cart_price [ArcTheory] [ElemTheory] [AxK.Theory] (m : Mild z) {q} {v : Phase}
    (hv : Price q v) : Price q (difZ toCart z v) :=
  map_price m.cart_hol.difZLinear (fun _ ht => ((m.cart _ ht).2.2.price forward_cheap)) hv

structure Pane (d η : K) (p : Plate K) : Prop where
  radius : Radius d
  fine : Radius η
  valid : ∃ w, Valid w p
  neat : ∃ r, 0 < r ∧ 10^6*r ≤ η ∧ Neat Plate.belt r p.S

def replace (p : Plate K) (z : Phase) := (z.1 1, p.pos (toCart z))
def through (p : Plate K) (z : Phase) := Mild.back (replace p z)
def gauge (p : Plate K) (z : Phase) := p.target (p.pos (toCart z)) - p.H (toCart z)

namespace Pane

variable [Plate.Theory] [ElemTheory]
variable {d η : K} {p : Plate K} (h : Pane d η p) (hz : z ∈ halo d)
include h hz

lemma pos_hol : HolAt p.pos (toCart z) :=
  let ⟨_, g⟩ := h.valid
  ⟨_, g.read.pos_map.hol (h.radius.mild hz).band⟩

lemma move : Box η (replace p z - Mild.pair z) := by
  obtain ⟨_, g⟩ := h.valid
  have m := h.radius.mild hz
  obtain ⟨r,rp,le,n⟩ := h.neat
  have e := g.read.pos_move m.slit n
  refine .pair ?_ (.pair ((Box.of_le e.move).mono ?_) ((Box.of_le e.momentum).mono ?_))
  · change Box η (z.1 1 - z.1 1)
    rw [sub_self]; exact .zero h.fine.pos.le
  · ksolve [le,rp]
  · ksolve [le,rp, m.box.2]

lemma pos_jet {v k} (hv : Box k v) : Box (k*η) (difZ p.pos (toCart z) v - v) := by
  obtain ⟨_, g⟩ := h.valid
  have m := h.radius.mild hz
  obtain ⟨r,rp,le,n⟩ := h.neat
  rw [mul_comm]
  exact (Box.of_le (g.read.pos_deriv_move m.slit m.box.1 m.box.2 n v)).mono
    (mul_le_mul le hv.bound (size_nonneg _) h.fine.pos.le)

variable [ArcTheory] [AxK.Theory]

omit hz in
lemma regular : HighGraph.Regular (replace p) (halo d) := by
  obtain ⟨w, g⟩ := h.valid
  have m {x} (hx : x ∈ halo d) := h.radius.mild hx
  have a : HighGraph.Regular (fun z => z.1 1) (halo d) := by
    refine ⟨LiftsOn.id.fst.apply 1, ⟨h.radius.width, fun _ hx => ⟨h.radius.room hx, Hol.id.fst.apply 1⟩⟩, ?_⟩
    intro x _ v hv
    rw [((HasDifZ.id (x := x) (v := v)).fst.apply 1).difZ]
    exact hv.fst.apply 1
  have c : HighGraph.Regular toCart (halo d) :=
    ⟨CartTheory.laws.lifts.mono (fun _ hx => (m hx).belt),
      ⟨h.radius.width, fun x hx => ⟨h.radius.room hx,
        (CartTheory.laws.hol _ (m hx).belt).mono (disc_anti h.radius.nonneg)⟩⟩,
      fun hx _ hv => (m hx).cart_price hv⟩
  have mt : MapsTo toCart (halo d) band := fun _ hx => (m hx).band
  refine a.pair (c.post (g.read.pos_map.lifts.mono mt.image_subset)
    ⟨w, fun x hx => g.read.pos_map.hol (mt hx)⟩
    (fun x hx v hv => ?_))
  refine map_price (h.pos_hol hx).difZLinear (fun u hu => ?_) hv
  exact ((h.pos_jet hx hu).of_sub hu).price (by kgrow [h.fine.pos,h.fine.small])

lemma turn {v} (hv : Box 1 v) : Mild.Turn η z (replace p z) v v :=
  (h.radius.mild hz).turn h.fine (h.move hz)
    (hv.mono one_forward) (by rw [sub_self]; exact .zero (mul_nonneg (zero_le_one.trans one_forward) h.fine.pos.le))

lemma undo : toCart (through p z) = p.pos (toCart z) := (h.turn hz (.zero zero_le_one)).undo

omit hz in
lemma near : Near (large*η) (through p) (halo d) := by
  have mt : MapsTo (replace p) (halo d) phaseSide := fun _ hx => (h.turn hx (.zero zero_le_one)).side
  have slope (x) (hx : x ∈ halo d) (v : K × Phase) (hv : Price 0 v) :
      Price 0 (difZ Mild.back (replace p x) v) := by
    have a : HolAt Mild.back (replace p x) := ⟨_,CartTheory.laws.inv_hol _ (mt hx)⟩
    exact map_price a.difZLinear (fun _ ht => (h.turn hx ht).slope.price
      (by kgrow [large_cheap,h.fine.pos,h.fine.small])) hv
  refine ⟨h.regular.post (CartTheory.laws.inv_lifts.mono mt.image_subset)
    ⟨0, fun _ hx => CartTheory.laws.inv_hol _ (mt hx)⟩ slope,
    fun hx => (h.turn hx (.zero zero_le_one)).close, ?_⟩
  intro x hx v hv
  have m := h.radius.mild hx
  let a := difZ toCart x v
  let b := difZ p.pos (toCart x) a
  have da := m.cart_hol.hasDifZ v
  have dl := (HasDifZ.id (x := x) (v := v)).fst.apply 1
  have a1 := (m.cart _ hv).2.2
  have t : Mild.Turn η x (replace p x) (v.1 1, a) (v.1 1, b) :=
    m.turn h.fine (h.move hx) (((hv.fst.apply 1).mono one_forward).pair a1)
      (by
        have b1 := h.pos_jet hx a1
        rw [Prod.mk_sub_mk, sub_self]
        exact (Box.zero b1.nonneg).pair b1)
  have c : HolAt Mild.back (Mild.pair x) := by
    have s : Mild.pair x ∈ phaseSide := by
      constructor
      · exact (m.sr.trans_le m.rad.2).trans (by norm_num)
      · exact le_trans (by norm_num) m.front_large
    exact ⟨_, CartTheory.laws.inv_hol _ s⟩
  have c' : HolAt Mild.back (replace p x) := ⟨_, CartTheory.laws.inv_hol _ t.side⟩
  have f : difZ (through p) x v = difZ Mild.back (replace p x) (v.1 1, b) :=
    ((dl.pair (da.comp (h.pos_hol hx))).comp c').difZ
  have j : difZ Mild.back (Mild.pair x) (v.1 1, a) = v := by
    have idd : HasDifZ (fun z => Mild.back (Mild.pair z)) x v v :=
      HasDifZ.id.congr ((disc_mem_nhdsZ h.radius.width).mono fun _ hy =>
        (CartTheory.laws.left _ _ (h.radius.mild (h.radius.room hx hy)).patch).symm)
    exact (((dl.pair da).comp c).difZ).symm.trans idd.difZ
  rw [f]
  have g := t.jet
  rwa [j] at g

omit [ArcTheory] [AxK.Theory] in
lemma time : (through p z).1 0 = z.1 0 :=
  let ⟨_, g⟩ := h.valid
  let ⟨_,_,_,n⟩ := h.neat
  (g.read.pos_move (h.radius.mild hz).slit n).time

omit [AxK.Theory] in
lemma gauge_hol : HolAt (gauge p) z := by
  obtain ⟨_, g⟩ := h.valid
  have m := h.radius.mild hz
  have a := (g.target.holAt (g.read.pos_map.band_mem m.band)).comp
    (f := fun z => p.pos (toCart z)) (x := z) ((h.pos_hol hz).comp m.cart_hol)
  have b := (g.graph.holAt m.band).comp m.cart_hol
  unfold gauge
  exact a.sub b

lemma exact_form (n : Mild (through p z)) : Exact (through p) z (gauge p z) := by
  obtain ⟨_, g⟩ := h.valid
  have m := h.radius.mild hz
  have hol := h.near.holAt hz
  refine ⟨hol, fun v => ?_, fun v => ?_⟩
  · have e := (hol.hasDifZ v).fst.apply 0
    exact (e.congr (g := fun u : Phase => u.1 0)
      ((disc_mem_nhdsZ h.radius.width).mono fun _ hy => h.time (h.radius.room hz hy))).difZ.symm.trans
      ((HasDifZ.id (x := z) (v := v)).fst.apply 0).difZ
  · let a := difZ toCart z v
    have c := m.cart_hol.hasDifZ v
    have t : a.1 0 = v.1 0 := (c.fst.apply 0).difZ.symm.trans ((HasDifZ.id (x := z) (v := v)).fst.apply 0).difZ
    have eq : difZ toCart (through p z) (difZ (through p) z v) =
        difZ p.pos (toCart z) a :=
      ((((hol.hasDifZ v).comp n.cart_hol).congr (g := fun u => p.pos (toCart u))
        ((disc_mem_nhdsZ h.radius.width).mono fun _ hy => h.undo (h.radius.room hz hy))).difZ.symm.trans
        (c.comp (h.pos_hol hz)).difZ)
    unfold oneForm
    rw [← CartTheory.laws.contact _ n.belt, ← CartTheory.laws.contact _ m.belt, eq, h.undo hz]
    have k := g.read.pos_action m.slit a
    rw [t] at k
    exact k

end Pane
end

/-!
## Lens composition

In order, compose the legacy lens change with the change from
the optical plate. Here we track regularity, closeness, the
one-form, and the two inputs to the final toric defect.
-/

section
open ZoomCalc Set Filter

variable [Zoom]

open scoped ZoomCalc.Fast.Table ZoomCalc.Fast
open Harbor G Plate ZoomCalc.Cart

attribute [local irreducible] High Low Hol large

/-! ### Interior of the cone -/

/-- A polar point close to a test point, locating the radius
more sharply according to the latter's inclination. -/
def Spot (d s : K) (z : Phase) : Prop :=
  ∃ x, Test x ∧ Soft d (z-x) ∧ Soft (s*(8*(large*d))) (z.2 1) ∧
    Soft (s*(8*(large*d))) (z.1 2 - 3 - s * incl x)

variable {d s : K} {z : Phase}

lemma Spot.halo (h : Spot d s z) : z ∈ halo d :=
  let ⟨x, hx, zx, _⟩ := h
  ⟨x, hx, zx⟩

lemma Spot.position (h : Spot d s z) (hd : Radius d) (hs : 0 < s) :
    (z.1 2 - 3)/s ∈ Icc 0.096 1.01 := by
  obtain ⟨x,hx,_,_,r⟩ := h
  rw [incl_eq, hx.action, div_one] at r
  have le := r.box.k.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd.tiny (by norm_num)) hs.le)
  constructor
  · rw [le_div_iff₀ hs]
    ksolve [le,hx.axial,hs]
  · rw [div_le_iff₀ hs]
    ksolve [le,hx.mom 0,hs]

lemma littleHigh {x y : K} {w} (hx : High w x) (hy : Low w y) : x ≺ₖ y :=
  ((high_iff_kstrict.mp hx).trans_bound (low_iff_kbound.mp hy)).down

lemma plus_sub {x y : K} (hx : x ≺ₖ s) (hy : y-x ≺ₖ s) : y ≺ₖ s :=
  sub_add_cancel y x ▸ hy.add hx

lemma Spot.stays [GenericTheory] (h : Spot d s z) {w} (hd : Low w d) (hs : Low w (s*(8*(large*d))))
    {y} (hy : y ∈ disc w z) : Spot d s y := by
  rw [mem_disc] at hy
  obtain ⟨x,hx,zx,p,r⟩ := h
  refine ⟨x,hx,zx.stays (by simpa only [sub_sub_sub_cancel_right]) hd,
    p.stays (hy.snd.apply 1) hs, r.stays ?_ hs⟩
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  exact hy.fst.apply 2

/-! ### Tuple conversion -/

def pack : TS K →ₗ[K] Phase where
  toFun := TS.pt
  map_add' _ _ := by
    refine Prod.ext ?_ rfl
    funext i; cases i using Fin.cases <;> simp [TS.pt]
  map_smul' _ _ := by
    refine Prod.ext ?_ rfl
    funext i; cases i using Fin.cases <;> simp [TS.pt]

def unpack : Phase →ₗ[K] TS K where
  toFun := toTS
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma packed (z) : pack (unpack z) = z := pt_toTS z

lemma unpacked (u) : unpack (pack u) = u := TS.toTS_pt u

lemma Box.packaged {u} (h : Box d u) : Box d (pack u) := by
  refine .pair (.pi ?_) h.snd.snd
  intro i
  cases i using Fin.cases with
  | zero => exact h.fst
  | succ i =>
    rw [Fin.cons_succ]
    exact h.snd.fst.apply i

lemma Box.unpacked (h : Box d z) : Box d (unpack z) :=
  (h.fst.apply 0).pair ((Box.pi (fun i : Fin 3 => h.fst.apply i.succ)).pair h.snd)

lemma unpack_maps (w) : MapsTo unpack (disc w z) (disc w (unpack z)) := by
  intro y hy
  rw [mem_disc, ← map_sub]
  rw [mem_disc] at hy
  have a : High w (fun i : Fin 3 => (y-z).1 i.succ) := by
    unfold High at hy ⊢
    exact hy.imp (fun _ hi => ⟨hi.1, fun i => hi.2.fst.apply i.succ⟩)
  exact (hy.fst.apply 0).pair (a.pair hy.snd)

/-! ### Composite -/

def iris (b : Lens K) (z : Phase) := pack (lensPoint b (unpack z))
def composite (p : Plate K) (b : Lens K) := through p ∘ iris b
def total (p : Plate K) (b : Lens K) (z : Phase) :=
  b.sigma (unpack z) + gauge p (iris b z)

def tube (d ρ : K) := {z ∈ halo d | z.1 2 - 3 ≺ₖ ρ ∧ z.2 1 ≺ₖ ρ}

lemma tube_wide [GenericTheory] (hd : Radius d) {ρ} (hρ : 0 < ρ) : WideZ (tube d ρ) := by
  obtain ⟨w,l⟩ := exists_low hρ.ne'
  refine ⟨max hd.width w, ?_⟩
  rintro z ⟨hz,rz,pz⟩ y hy
  have t : High w (y-z) := (mem_disc.mp hy).mono (le_max_right ..)
  refine ⟨hd.room hz (disc_anti (le_max_left ..) hy), plus_sub rz ?_,
    plus_sub pz (littleHigh (t.snd.apply 1) l)⟩
  rw [sub_sub_sub_cancel_right]
  exact littleHigh (t.fst.apply 2) l

variable [Request] [Design] [Block]

structure StageData (a : Port) (p : Plate K) (b : Lens K)
    (d η : K) (fee : ℝ) : Prop extends Pane d η p where
  lens : ∃ t ≥ fee, Memorial a p t b
  thick : 0 < a.pow (ADS.s 740)
  pos : 0 < a.s
  small_plate : large*η ≤ d/1000
  smaller : large*η ≤ a.s*d
  small_lens : a.pow (ADS.s 255) ≤ d/1000
  radial : a.pow (ADS.s 254) ≤ d

structure Model (d s : K) (fee : ℝ) (p : Plate K) (H : Fn K) : Prop where
  hol : ∀ z, Spot d s z → HolAt H z
  jet : ∀ z, Spot d s z → ∀ v, Price 0 v →
    Price fee (difZ (fun z => H z - p.target (toCart z)) z v)

namespace StageData

variable {a : Port} {p : Plate K} {b : Lens K} {η fee}
variable [ElemTheory] (h : StageData a p b d η fee)
include h

local notation "V" => tube (d/2) (a.pow (ADS.s 740))
local notation "e" => (d/1000)

omit [ElemTheory] in
lemma half : Radius (d/2) :=
  h.radius.mono (half_pos h.radius.pos) (half_le_self h.radius.pos.le)
lemma inside (hz : z ∈ V) : unpack z ∈ memorialBand a := by
  obtain ⟨z0,r,q⟩ := hz
  have m := h.half.mild z0
  have j : J z ∈ Icc 0.8 1.2 := by constructor <;> kgrow [m.action]
  refine ⟨j,m.lat,le_trans (by norm_num) m.angle.1, ?_⟩
  change |z.1 2 - 3| + |z.2 1| ≤ _
  kgrow [r,q,h.thick]

lemma base (hz : z ∈ V) : HolAt b.base (unpack z) :=
  let ⟨_,_,g⟩ := h.lens
  let ⟨_,gh⟩ := g.hol
  ⟨_,gh _ (h.inside hz)⟩

lemma xy (hz : z ∈ V) : HolAt (lensPoint b) (unpack z) :=
  HolAt.id.fst.pair (h.base hz).snd

variable [ArcTheory]

lemma iris_dif (hz : z ∈ V) (v : Phase) :
    difZ (iris b) z v = pack (difZ (lensPoint b) (unpack z) (unpack v)) :=
  ((((HasDifZ.id (x := z) (v := v)).linear unpack).comp (h.xy hz)).linear pack).difZ

variable [GenericTheory]

omit [ElemTheory] [ArcTheory] in
lemma wide : WideZ V := tube_wide h.half h.thick

lemma iris_near : Near e (iris b) V := by
  obtain ⟨w,wide⟩ := h.wide
  obtain ⟨_,_,g⟩ := h.lens
  obtain ⟨u,base⟩ := g.hol
  have jet {z} (hz : z ∈ V) {v} (hv : Box 1 v) : Box e (difZ (iris b) z v - v) := by
    have r := (Box.of_le (g.close_dif _ (h.inside hz) _ hv.unpacked.bound)).packaged
    rw [map_sub, packed] at r
    rw [h.iris_dif hz]
    exact r.mono h.small_lens
  have mw : MapsTo unpack V (memorialBand a) := fun _ hz => h.inside hz
  refine ⟨⟨?_, ⟨max w u, fun z hz => ⟨(disc_anti (le_max_left ..)).trans (wide z hz), ?_⟩⟩, ?_⟩,
    ?_, fun hz _ hv => jet hz hv⟩
  · have l : LiftsOn (lensPoint b) (memorialBand a) := LiftsOn.id.fst.pair g.lifts.snd
    exact (l.comp (LiftsOn.id.linear unpack) mw).linear pack
  · have hg : Hol (lensPoint b) (disc u (unpack z)) := Hol.id.fst.pair (base _ (mw hz)).snd
    exact (hg.comp (Hol.id.linear unpack)
      (fun _ hy => unpack_maps _ (disc_anti (le_max_right ..) hy))).linear pack
  · intro z hz v hv
    have ha : HolAt (iris b) z := ((h.xy hz).comp (HolAt.id.linear unpack)).linear pack
    refine map_price ha.difZLinear (fun x hx => ?_) hv
    exact ((jet hz hx).of_sub hx).price (by kgrow [h.radius.small, h.radius.pos])
  · intro z hz
    have mv := (Box.of_le (g.close _ (h.inside hz))).packaged
    rw [map_sub, packed] at mv
    exact mv.mono h.small_lens

lemma landed (hz : z ∈ V) : iris b z ∈ halo d :=
  halo_widen hz.1 (h.iris_near.move hz) (by ksolve [h.radius.pos])

lemma iris_exact (hz : z ∈ V) : Exact (iris b) z (b.sigma (unpack z)) := by
  obtain ⟨_,_,g⟩ := h.lens
  have at_dif (v : Phase) :
      unpack (difZ (iris b) z v) =
        (v.1 0, difZ b.x (unpack z) (unpack v), difZ b.mom (unpack z) (unpack v)) := by
    rw [h.iris_dif hz, unpacked]
    have x : HolAt b.x (unpack z) := (h.base hz).snd.fst
    have y : HolAt b.mom (unpack z) := (h.base hz).snd.snd
    have i := HasDifZ.id (x := unpack z) (v := unpack v)
    exact (i.fst.pair ((x.hasDifZ (unpack v)).pair (y.hasDifZ (unpack v)))).difZ
  refine ⟨h.iris_near.holAt hz, fun v => congrArg Prod.fst (at_dif v), fun v => ?_⟩
  change b.mom (unpack z) ⬝ᵥ (unpack _).2.1 = _
  rw [at_dif]
  exact g.contact _ (h.inside hz) (unpack v)

variable [Plate.Theory] [CartTheory] [AxK.Theory]

lemma map_near : Near (d/128) (composite p b) V := by
  have f := h.iris_near
  have g := h.toPane.near
  refine ⟨g.toRegular.comp f.toRegular (fun _ hz => h.landed hz),
    fun hz => ((g.move (h.landed hz)).trans (f.move hz)).mono (by ksolve [h.small_plate,h.radius.pos]), ?_⟩
  intro z hz v hv
  have m := h.landed hz
  change Box _ (difZ (fun z => through p (iris b z)) z v - v)
  rw [(g.holAt m).difZ_comp (f.holAt hz)]
  have j := f.jet hz v hv
  have v2 : Box 2 (difZ (iris b) z v) := (j.of_sub hv).mono (by ksolve [h.radius.small])
  exact ((g.jet_any m v2).trans j).mono (by ksolve [h.small_plate,h.radius.pos])

lemma outer (hz : z ∈ V) : composite p b z ∈ halo d :=
  halo_widen hz.1 (h.map_near.move hz) (by ksolve [h.radius.pos])

lemma contact (hz : z ∈ V) : Contact (composite p b) (total p b) z := by
  have y : HolAt b.sigma (unpack z) := (h.base hz).fst
  have t : HolAt (fun z => b.sigma (unpack z)) z :=
    y.comp (HolAt.id.linear unpack)
  have u := (h.toPane.gauge_hol (h.landed hz)).comp (h.iris_near.holAt hz)
  obtain ⟨w,ww⟩ := h.wide
  exact ⟨t.add u, (disc_mem_nhdsZ w).mono fun _ hx =>
    have m := ww z hz hx
    (h.iris_exact m).comp (h.toPane.exact_form (h.landed m) (h.radius.mild (h.outer m)))⟩

omit [Request] [Design] [Block] h [ElemTheory] [ArcTheory] [GenericTheory] [Plate.Theory] [CartTheory] [AxK.Theory] in
private lemma foot_unpack (hf : foot z = z) : (unpack z).foot = unpack z := by
  conv_rhs => rw [← hf]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  ext i; fin_cases i <;> rfl

lemma spot (hz : z ∈ V) (hf : foot z = z) : Spot d a.s (composite p b z) := by
  obtain ⟨_,_,g⟩ := h.lens
  obtain ⟨x,hx,zx⟩ := hz.1
  let u := iris b z
  have radial : |u.1 2 - 3 - a.s * incl z| + |u.2 1| ≤ a.s * a.pow (ADS.s 254) :=
    g.radial _ (h.inside hz) (foot_unpack hf)
  have rc := (h.half.pair hx zx.box).angle
  let y := composite p b z
  have mv : Box (a.s * d) (y-u) := (h.toPane.near.move (h.landed hz)).mono h.smaller
  have dp := h.radius.pos
  have sp := h.pos
  have thick : 0 < a.s*(8*(large*d)) := by have l : (0:K) < large := zero_lt_one.trans_le one_large; positivity
  refine ⟨x,hx,zx.widen (f := d/128) (by rw [sub_sub_sub_cancel_right]; exact h.map_near.move hz)
      (by ksolve [dp]), Soft.of_box thick (.scalar ?_), Soft.of_box thick (.scalar ?_)⟩
  · have pm : |y.2 1-u.2 1| ≤ a.s*d := mv.snd.entry 1
    change |y.2 1| ≤ _
    ksolve [pm,radial,h.radial,one_large,dp,sp]
  · have rm : |y.1 2-u.1 2| ≤ a.s*d := mv.fst.entry 2
    change |y.1 2 - 3 - a.s*incl x| ≤ _
    ksolve [rm,rc,radial,h.radial,one_large,dp,sp]

lemma defect (hz : z ∈ V) (hf : foot z = z) {H} (m : Model d a.s fee p H)
    (v : Phase) (hv : Price 0 v) :
    Price fee (difZ (fun z => pulled (composite p b) (total p b) H z - tor b.freq z) z v) := by
  let σ (z) := b.sigma (unpack z)
  let H₀ y := p.H (toCart y)
  let blemish (z) := H₀ (iris b z) - σ z - tor b.freq z
  let E z := H z - p.target (toCart z)
  obtain ⟨_,valid⟩ := h.valid
  obtain ⟨t,le,g⟩ := h.lens
  have σh : HolAt σ z :=
    have y : HolAt b.sigma (unpack z) := (h.base hz).fst
    y.comp (HolAt.id.linear unpack)
  have i := h.radius.mild (h.landed hz)
  have Hh : HolAt H₀ (iris b z) := (valid.graph.holAt i.band).comp i.cart_hol
  have ah : HolAt (fun z => (z.1 0, incl z)) z :=
    (HolAt.id.fst.apply 0).pair (h.half.holAt_incl hz.1)
  have fh : HolAt b.freq (z.1 0, incl z) := g.freq_hol _ (h.inside hz)
  have th : HolAt (tor b.freq) z :=
    (h.half.regular.holAt hz.1).mul (fh.comp (f := fun z => (z.1 0, incl z)) (x := z) ah)
  have bh : HolAt blemish z :=
    ((Hh.comp (h.iris_near.holAt hz)).sub σh).sub th
  have bill (w) (hw : size w ≤ 1) : Price t (difZ blemish z (pack w)) := by
    have hp : HolAt blemish (pack (unpack z)) := (packed z).symm ▸ bh
    have jet := ((HasDifZ.id (x := unpack z) (v := w)).linear pack).comp hp
    have eq (x) : blemish (pack x) = lensError p b x :=
      calc
        _ = lensError p b (unpack (pack x)) := rfl
        _ = _ := by rw [unpacked]
    have eqd := (jet.congr (g := lensError p b) (Eventually.of_forall eq)).difZ
    rw [packed] at eqd
    rw [← eqd]
    exact g.jet _ (h.inside hz) (foot_unpack hf) w hw
  have bill' : Price fee (difZ blemish z v) := by
    obtain ⟨w,hw,eq⟩ := by_unit (unpack v)
    rw [← packed v, eq, map_smul, bh.difZ_dir_smul]
    exact ((price_size.mpr (map_price unpack (fun _ t => t.unpacked.cheap) hv)).smul (bill _ hw)).mono (by rwa [zero_add])
  have sp := h.spot hz hf
  have j := h.radius.mild sp.halo
  have eh : HolAt E (composite p b z) :=
    (m.hol _ sp).sub ((valid.target.holAt j.band).comp j.cart_hol)
  have k := h.map_near
  obtain ⟨w,ww⟩ := h.wide
  have eq : (fun z => blemish z + E (composite p b z)) =ᶠ[nhdsZ z]
      fun z => pulled (composite p b) (total p b) H z - tor b.freq z := by
    filter_upwards [disc_mem_nhdsZ w] with x hx
    have u : toCart (composite p b x) = p.pos (toCart (iris b x)) :=
      h.toPane.undo (h.landed (ww z hz hx))
    unfold E
    rw [u]
    unfold blemish H₀ σ pulled total gauge
    ring
  have r := ((k.holAt hz).hasDifZ v).comp eh
  rw [(((bh.hasDifZ v).add r).congr eq).difZ]
  exact bill'.add (m.jet _ sp _ (k.slope hz _ hv))

theorem packet [IntegrationTheory] {H} (m : Model d a.s fee p H) :
    ∃ G, Packet (charVec H) (Spot d a.s) (d/2) fee G := by
  have film : Film (charVec H) (Spot d a.s) (d/2) (d/128) fee (composite p b) V := by
    refine ⟨h.map_near, ?_, fun _ => h.spot, fun z hz _ => (h.contact hz).action h.half hz.1, ?_⟩
    · intro z hz
      refine ⟨halo_foot (d/2) hz, ?_⟩
      change (3-3 ≺ₖ _) ∧ _
      rw [sub_self]
      have r : (0:K) ≺ₖ a.pow (ADS.s 740) := by kgrow [h.thick]
      exact ⟨r,r⟩
    · intro z hz hf
      obtain ⟨_,_,g⟩ := h.lens
      exact (h.contact hz).drift h.half hz.1 (m.hol _ (h.spot hz hf))
        (g.freq_hol _ (h.inside hz)) (h.defect hz hf m)
  exact film.packet h.half (by ksolve [h.radius.pos])

end StageData
end

/-!
## The bare energy

Use a cone graph test for the local metric to deduce the full
first-jet conclusion used by `StageData.packet`. We also include
stability in an additive metric perturbation variable, needed
when applying the packet after further renewals.
-/

open ZoomCalc Set Filter

variable [Zoom]

open Plate ZoomCalc.Cart
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

attribute [local irreducible] Hol High Low large

abbrev Metric := KV 4 → KMat 4 4

namespace Root

abbrev Arg := KMat 4 4 × KV 3

def cov (x : Arg) := ktx 0 x.2
def shift (x : Arg) := x.1⁻¹ *ᵥ cov x
def a (x : Arg) := x.1⁻¹ 0 0
def c (x : Arg) := cov x ⬝ᵥ shift x
def discm (x : Arg) := shift x 0 ^ 2 - a x * c x
def value (x : Arg) := OpticK.root x.1 x.2

structure Valid (x : Arg) : Prop where
  nd : x.1.det ≠ 0
  ha : a x ≠ 0
  pos : 0 < discm x

lemma safe [ArcTheory] [ElemTheory] {x : Arg} (g : Healthy x.1) (p : ExactPrice 0 x.2) :
    FairZ 0 x value ∧ ∀ y ∈ disc 0 x, Valid y := by
  have f : FairZ 0 x (fun y => y) := .id le_rfl (by rw [neg_zero]; exact g.price.pair p.price)
  have i := f.fst.matrix_inv g.det_low
  rw [mul_zero, mul_zero, add_zero] at i
  have A : FairZ 0 x a := i.entry 0 0
  have C : FairZ 0 x cov := by
    refine .pi le_rfl (fun j => ?_)
    cases j using Fin.cases with
    | zero => exact .zero
    | succ j =>
      simp only [cov,ktx,Fin.cons_succ]
      exact f.snd.apply j
  have S : FairZ 0 x shift := (i.mulVec C).mono (by rw [add_zero])
  have Q : FairZ 0 x c := (C.dot S).mono (by rw [add_zero])
  have B := S.apply 0
  have D : FairZ 0 x discm :=
    ((B.pow 2).mono (by rw [mul_zero])).sub ((A.mul Q).mono (by rw [add_zero]))
  have cp : 0 < c x := g.spatial_pos _ p.low.ne_zero
  have lp : Low 0 (-(a x * c x)) :=
    add_zero (0:ℝ) ▸ (g.time_low.mul (g.spatial_low _ p.low)).neg
  have pn : 0 < -(a x * c x) := neg_pos.mpr (mul_neg_of_neg_of_pos g.time_neg cp)
  have le : -(a x * c x) ≤ discm x := by rw [discm, sub_eq_add_neg]; exact le_add_of_nonneg_left (sq_nonneg _)
  have ld := lp.of_abs_le ((abs_of_pos pn).trans_le (le.trans (le_abs_self _)))
  constructor
  · exact ((B.sub ((D.sqrt ld).mono (by simp))).div A g.time_low).mono (by simp)
  · intro y hy
    exact ⟨(f.fst.det.low g.det_low (by simpa using hy)).ne_zero,
      (A.low g.time_low (by simpa using hy)).ne_zero,
      D.pos (pn.le.trans le) ld (by simpa using hy)⟩

end Root

def pol (g : Metric) (x : Phase × KMat 4 4) : Root.Arg :=
  let J := AxK.polarJac x.1.1
  (Jᵀ * (g (AxK.polar x.1.1) + x.2) * J, x.1.2)

/-- Energy in polar variables, with additive Cartesian metric change. -/
def master (g : Metric) (x : Phase × KMat 4 4) := Root.value (pol g x)

def energy (g : Metric) (z : Phase) := master g (z,0)

variable {z : Phase}

def cartesian (g : Metric) (x : Phase × KMat 4 4) : Root.Arg :=
  (g (toCart x.1).1 + x.2, (toCart x.1).2)

lemma pol_valid [AxK.Theory] {g} {x} (hx : Mild x.1) (v : Root.Valid (cartesian g x)) :
    Root.Valid (pol g x) := by
  obtain ⟨d,a,b,c⟩ := CartProof.coefficients hx.dom (cartesian g x).1
  have a' : Root.a (pol g x) = Root.a (cartesian g x) := a
  have b' : Root.shift (pol g x) 0 = Root.shift (cartesian g x) 0 := b
  have c' : Root.c (pol g x) = Root.c (cartesian g x) := c
  exact ⟨d v.nd, by rw [a']; exact v.ha, by rw [Root.discm,b',a',c']; exact v.pos⟩

lemma cartesian0 (g z) : cartesian g (z, 0) = (g (toCart z).1, (toCart z).2) := by
  simp only [cartesian, add_zero]

lemma energy_eq [CartTheory] (g) (m : Mild z) :
    energy g z = OpticK.root (g (toCart z).1) (toCart z).2 :=
  calc
    _ = Root.value (cartesian g (z,0)) := (CartTheory.laws.root z m.dom _).symm
    _ = _ := by rw [cartesian0]; rfl

structure LocalBed (d s : K) (g : Metric) (w : ℝ) : Prop where
  radius : Radius d
  hol (x) : Hol g (disc w x)
  healthy (x) : Healthy (g x)
  width : 0 ≤ w
  d_low : Low w d
  s_pos : 0 < s
  s_low : Low w (s*(8*(large*d)))

namespace LocalBed

variable {d s : K} {g : Metric} {w} (h : LocalBed d s g w) (hz : Spot d s z)
include h hz

variable [GenericTheory]

lemma stays : ∀ y ∈ disc w z, Spot d s y := fun _ => hz.stays h.d_low h.s_low

variable [ElemTheory] [CartTheory]

omit [GenericTheory] [CartTheory] in
lemma mild : Mild z := h.radius.mild hz.halo

omit [GenericTheory] in
lemma frame : Hol toCart (disc w z) :=
  (CartTheory.laws.hol z (h.mild hz).belt).mono (disc_anti h.width)

variable [ArcTheory] [AxK.Theory]

lemma maps : MapsTo toCart (disc w z) (disc w (toCart z)) := by
  intro y hy
  rw [← zero_add w]
  apply (h.frame hz).high_sub_of_difZ _ hy mem_disc_self (mem_disc.mp hy)
  intro x hx v hv
  have m := h.mild (h.stays hz x hx)
  exact m.cart_price hv

structure Center (g : Metric) (w : ℝ) (x : Phase × KMat 4 4) : Prop where
  hol : Hol (master g) (disc w x)
  price : ∀ y ∈ disc w x, Price 0 (master g y)
  equations : ∀ y ∈ disc w x, Root.Valid (pol g y)

lemma center : Center g w (z,0) := by
  let U := disc w (z, (0 : KMat 4 4))
  have hy₁ {y} (hy : y ∈ U) : y.1 ∈ disc w z := (mem_disc.mp hy).fst
  have f : Hol (fun y => toCart y.1) U := (h.frame hz).comp Hol.id.fst (fun _ => hy₁)
  have gg := (h.hol (toCart z).1).comp f.fst (fun _ hy => (mem_disc.mp (h.maps hz (hy₁ hy))).fst)
  have ch : Hol (cartesian g) U := (gg.add Hol.id.snd).pair f.snd
  have my {y} (hy : y ∈ U) := h.mild (h.stays hz _ (hy₁ hy))
  have pr (y) (hy : y ∈ U) : Price 0 (cartesian g y) := by
    have t : High w (y.2-0) := (mem_disc.mp hy).snd
    rw [sub_zero] at t
    have m : ExactPrice 0 (toCart y.1).2 := (my hy).band
    exact ((h.healthy _).price.add (t.mono h.width).price).pair m.price
  have cm : MapsTo (cartesian g) U (disc 0 (cartesian g (z,0))) := by
    intro y hy
    rw [mem_disc]
    have b := ch.high_sub_disc pr hy mem_disc_self (mem_disc.mp hy)
    rwa [zero_add, sub_self] at b
  obtain ⟨fair,valid⟩ := Root.safe (x := cartesian g (z,0))
    (by rw [cartesian0]; exact h.healthy _) (h.mild hz).band
  have eq (y) (hy : y ∈ U) : Root.value (cartesian g y) = master g y :=
    CartTheory.laws.root y.1 (my hy).dom _
  refine ⟨(fair.hol.comp ch cm).congr eq, fun y hy => ?_,
    fun y hy => pol_valid (my hy) (valid _ (cm hy))⟩
  rw [← eq y hy]
  have hp := fair.bound _ (cm hy)
  rwa [neg_zero] at hp

lemma energy_hol : Hol (energy g) (disc w z) :=
  (h.center hz).hol.comp (Hol.id.pair (.const _)) (fun y hy => by
    rw [disc_prod]
    exact ⟨hy,mem_disc_self⟩)

end LocalBed

/-- Bare root error on the spots. -/
structure Bare (d s : K) (g : Metric) (w : ℝ) (p : Plate K) (e : ℝ) : Prop where
  bed : LocalBed d s g w
  target : ∀ z ∈ band, Hol p.target (disc w z)
  price : ∀ z, Spot d s z →
    Price e (OpticK.root (g (toCart z).1) (toCart z).2 - p.target (toCart z))

lemma Bare.model [GenericTheory] [ArcTheory] [ElemTheory] [CartTheory] [AxK.Theory]
    {d s g w p e} (h : Bare d s g w p e) {fee} (he : fee ≤ e-w) :
    Model d s fee p (energy g) := by
  refine ⟨fun _ hz => ⟨_, h.bed.energy_hol hz⟩, fun z hz v hv => ?_⟩
  have ht := (h.target _ (h.bed.mild hz).band).comp (h.bed.frame hz) (h.bed.maps hz)
  have hh := (h.bed.energy_hol hz).sub ht
  have sc (y) (hy : y ∈ disc w z) :=
    h.price y (h.bed.stays hz y hy)
  exact (hh.price_difZ_disc (p := e) (fun y hy => by
    rw [energy_eq g (h.bed.mild (h.bed.stays hz y hy))]
    exact sc y hy) mem_disc_self hv).mono (by rwa [add_zero])

/-! ### From a cone test -/

variable {d s : K}

lemma length_sq (p : KV 3) : Hall.length p ^ 2 = p ⬝ᵥ p :=
  K.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

lemma length_nonneg (p : KV 3) : 0 ≤ Hall.length p := K.sqrt_nonneg _

def mag (z : Phase) := Hall.length (toCart z).2

lemma mag_nonneg : 0 ≤ mag z := length_nonneg _

lemma Mild.tight [CartTheory] (m : Mild z) (t : |z.2 1| ≤ d) :
    |z.1 2 * mag z - J z| ≤ d := by
  have a : (z.1 2 * mag z - J z) * (z.1 2 * mag z + J z) = z.1 2 ^ 2 * z.2 1 ^ 2 := by
    have n : mag z ^ 2 = z.2 1 ^ 2 + (J z / z.1 2)^2 :=
      (length_sq _).trans (CartTheory.laws.norm_sq z m.dom)
    rw [mul_comm, ← sq_sub_sq, mul_pow, n]
    field_simp [m.dom.1.ne']; ring
  have b : 0.9 ≤ z.1 2 * mag z + J z := by
    kgrow [m.action, mul_nonneg m.dom.1.le (mag_nonneg (z := z))]
  rw [show z.1 2 * mag z - J z = _ from (eq_div_iff (ne_of_gt (lt_of_lt_of_le (by norm_num) b))).mpr a]
  have bp := lt_of_lt_of_le (show (0:K) < 0.9 by norm_num) b
  rw [abs_div, abs_of_pos bp, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), div_le_iff₀ bp]
  have y : z.2 1 ^ 2 ≤ d*0.001 := by
    rw [← sq_abs,sq]
    exact mul_le_mul t m.pr (abs_nonneg _) ((abs_nonneg _).trans t)
  have x : z.1 2 ^ 2 ≤ 16 := by ksolve [m.radius]
  refine (mul_le_mul x y (sq_nonneg _) (by norm_num)).trans ?_
  ksolve [b,(abs_nonneg _).trans t]

variable [ElemTheory] [CartTheory]

lemma spot_mag (hd : Radius d) (hz : Spot d s z) :
    |z.1 2 * mag z - 1| ≤ 2*(large*d) := by
  have m := hd.mild hz.halo
  obtain ⟨x,hx,zx,_⟩ := hz
  have t : |z.2 1-x.2 1| ≤ d := zx.box.snd.entry 1
  rw [hx.pr,sub_zero] at t
  have u := (hd.pair hx zx.box).value
  rw [hx.action] at u
  exact (abs_sub_le _ (J z) _).trans ((add_le_add (m.tight t) u).trans
    (by ksolve [hd.pos,one_large]))

variable [AxK.Theory] {a : Hall K}

lemma cone (hd : Radius d) (hz : Spot d a.s z) (hs : 0 < a.s) {μ}
    (ml : 100*(large*d) ≤ μ) :
    ∃ ξ : KV 3, ξ ⬝ᵥ ξ = 1 ∧ a.Cone μ (toCart z).1 ξ ∧
      ∃ n : K, 0 < n ∧ n ≲ₖ 1 ∧ n • ξ = (toCart z).2 := by
  have m := hd.mild hz.halo
  have t := spot_mag hd hz
  have rp := m.dom.1
  have scale : 0.9 ≤ z.1 2 * mag z := by ksolve [t,hd.tiny]
  have up : z.1 2 * mag z ≤ 1.1 := by ksolve [t,hd.tiny]
  have lo : 0.2 ≤ mag z :=
    (mul_le_mul_iff_right₀ rp).mp (le_trans (by ksolve [m.rad.2]) scale)
  have np : 0 < mag z := lt_of_lt_of_le (by norm_num) lo
  have u : mag z ≤ 1 :=
    (mul_le_mul_iff_right₀ rp).mp (up.trans (by ksolve [m.rad.1]))
  let ξ := (mag z)⁻¹ • (toCart z).2
  have sq : ξ ⬝ᵥ ξ = 1 := by
    unfold ξ
    rw [dotProduct_smul, smul_dotProduct, ← length_sq]
    change (mag z)⁻¹ * ((mag z)⁻¹ * mag z ^ 2) = _
    field_simp
  have len : Hall.length ξ = 1 := by
    change K.sqrt (ξ ⬝ᵥ ξ) = _
    rw [sq, K.sqrt_one]
  have ne : ξ ≠ 0 := by intro e; rw [e, zero_dotProduct] at sq; exact zero_ne_one sq
  refine ⟨ξ, sq, ⟨ne, ?_⟩, mag z, np, .of_le np.le u, smul_inv_smul₀ np.ne' _⟩
  have rad : Hall.radius (toCart z).1 = z.1 2 := m.sr
  have v : Hall.radial (toCart z).1 ξ = z.2 1 / mag z := by
    rw [Hall.radial,rad,len]
    change (_ ⬝ᵥ (mag z)⁻¹ • _) / _ = _
    rw [dotProduct_smul]
    change ((mag z)⁻¹ * (ksp _ ⬝ᵥ _)) / _ = _
    rw [CartTheory.laws.radial z m.dom]
    field_simp
  have c : Hall.inclination (toCart z).1 ξ = -z.2 0 / (z.1 2 * mag z) := by
    have phi : Hall.pPhi (toCart z).1 ξ = (mag z)⁻¹ * z.2 0 := by
      simp only [Hall.pPhi, ξ, Pi.smul_apply, smul_eq_mul]
      rw [← CartTheory.laws.angular z m.dom]; ring
    rw [Hall.inclination, rad, len, phi]; ring
  obtain ⟨x,hx,zx,p,r⟩ := hz
  rw [incl_eq, hx.action, div_one] at r
  have le : d ≤ large*d := le_mul_of_one_le_left hd.pos.le one_large
  have n := hd.pos.le.trans le
  unfold Hall.signal
  refine max_le ?_ (le_trans (min_le_left ..) ?_)
  · rw [v]
    rw [abs_div,abs_of_pos np,div_le_iff₀ hs,div_le_iff₀ np]
    apply p.box.k.trans
    rw [mul_comm μ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by ksolve [lo,ml,n]) hs.le
  · rw [c, Hall.R, rad]
    have diff : |z.2 0 - x.2 0| ≤ d := zx.box.snd.entry 0
    let Rerr := (z.1 2 - 3 - a.s * -x.2 0) / a.s
    let Cerr := (z.2 0 - x.2 0 - x.2 0 * (z.1 2 * mag z - 1)) / (z.1 2 * mag z)
    have re : |Rerr| ≤ 8*(large*d) := by
      unfold Rerr
      rw [abs_div,abs_of_pos hs,div_le_iff₀ hs,mul_comm _ a.s]
      exact r.box.k
    have ce : |Cerr| ≤ 10*(large*d) := by
      have bp := mul_pos rp np
      unfold Cerr
      rw [abs_div,abs_of_pos bp,div_le_iff₀ bp]
      apply (abs_sub _ _).trans
      rw [abs_mul]
      refine (add_le_add (diff.trans le) (mul_le_mul (hx.mom 0) t (abs_nonneg _) zero_le_one)).trans ?_
      exact (le_trans (by ksolve [n]) (mul_le_mul_of_nonneg_left scale (by positivity)))
    rw [show (z.1 2 - 3)/a.s - -z.2 0 / (z.1 2 * mag z) = Rerr + Cerr by
      unfold Rerr Cerr; field_simp; ring]
    ksolve [re,ce,ml]

theorem bare_of_test [Silo.Warden.LowTheory] {g w} {p : Plate K} {e}
    (b : LocalBed d a.s g w) (ht : Plate.Regular w p.target)
    {μ} (ml : 100*(large*d) ≤ μ)
    (test : ∀ x, a.R x ∈ Icc 0.096 1.01 → ∀ ξ, ξ ⬝ᵥ ξ = 1 → a.Cone μ x ξ →
      Price e (p.target (x, ξ) - OpticK.root (g x) ξ)) :
    Bare d a.s g w p e := by
  refine ⟨b, ht.hol, fun z hz => ?_⟩
  obtain ⟨ξ, sq, c, n, np, nu, eq⟩ := cone b.radius hz b.s_pos ml
  let x := (toCart z).1
  have pos : a.R x ∈ Icc 0.096 1.01 := by
    rw [Hall.R, show Hall.radius x = _ from (b.mild hz).sr]
    exact hz.position b.radius b.s_pos
  change Price e (OpticK.root (g x) (toCart z).2 - p.target (x, (toCart z).2))
  have hom : p.target (x, n • ξ) = n * p.target (x, ξ) := ht.conic (z := (x, ξ)) c.1 np
  rw [← eq, hom, (b.healthy x).root_smul np.le, ← mul_sub]
  have pn : Price 0 n := by kgrow [nu]
  exact zero_add e ▸ pn.mul (test x pos ξ sq c).sub_symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HighGraph
