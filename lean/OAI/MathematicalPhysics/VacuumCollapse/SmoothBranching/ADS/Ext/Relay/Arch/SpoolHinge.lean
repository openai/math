module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.SpoolStability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZDiff

/-!
# Arch launches: the hinge seed

We set up one "rack", i.e. a strung arch with a copy
and hemisphere selected. We identify its launch root in
the persistent metric and show for every allowed metric
that the root has margin, its phase renormalizes to a
Round seed, and we have quantitative stability against
metric change at the launch point.

The seed hypotheses include radial velocity, with
smallness here coming ultimately from the core meridian
estimates. We compare this quantity in the actual and
persistent configurations, and also compare the
corotating pitch. Note that the ambient time coordinate
is unbounded.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Probe ZoomCalc.KRing ZoomCalc.ZDiff KArith

open Ultra Set ZoomCalc AxK Geod DSL
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

open Geod.Round Tally Lookout Turnover

variable [Request] [Design] [Block] [Zoom]

theorem Forge.Strung.season [GenericTheory] {f : Forge K} {dw C E}
    (h : f.Strung dw C E) : f.Season C E f.g := by
  refine ⟨h.base, ?_, ⟨_, h.width⟩⟩
  intro x _ j _ v _
  rw [sub_self]
  change size (iterZ j (fun _ => 0 : Background K) x v) ≤ _
  rw [iterZ_const_zero, Cart.size_zero]
  exact pow_nonneg h.d_pos.le _

/-- One copy, with all strung data. -/
structure Rack where
  f : Forge K
  dw : ℝ
  C : K
  E : K
  h : f.Strung dw C E
  i : Copy
  σ : Bool

namespace Rack
variable (r : Rack)

abbrev Season (g) := r.f.Season r.C r.E g
abbrev Cycle (G) := r.f.Cycle r.C r.E G
abbrev pendant : Pendant K := r.f.pennant r.i r.σ

/-- Labels in the full core breadth. -/
def here (l : Launch K) := |l 2| ≤ r.f.breadth

section
variable (g : Background K)

/-- Line guide. -/
def line : Guide K := r.pendant.guide g

/-- Hinge socket. -/
def socket (l) := (r.line g).socket l ((r.line g).j l)

/-- Launch phase. -/
def start (l) := (r.line g).start l ((r.line g).j l)

/-- Initial pace: renormalize by dividing momenta by this. -/
def lam (l) := pace g (r.start g l)

def node (l) := rescale (r.lam g l)⁻¹ (r.start g l)

end

/-- Phase on the reference trajectory. -/
abbrev arc := r.f.arc r.i
abbrev reference := r.f.startLine r.i r.σ

/-- Position function of the reference trajectory. -/
def pos (a) := (r.reference a).1

/-- Velocity of the reference trajectory. -/
def tangent (a) := sided r.σ (r.f.tangent r.i a)

/-- Hinge position. -/
abbrev hinge := r.pendant.q

abbrev coreJac := r.f.jac r.i

theorem guide {l} (hl : r.here l) : r.f.Guidepost r.i r.dw l :=
  r.h.guide hl

theorem traj {l t} (hl : r.here l) (ht : t ∈ r.f.span) : r.f.Trajectory r.i l t :=
  r.h.traj hl ht

theorem frame {l t} (hl : r.here l) (ht : t ∈ r.f.span) :
    Frame r.f.S r.f.g (r.arc l t) :=
  (r.traj hl ht).frame

theorem arc_rev {l t} (hl : r.here l) (ht : t ∈ r.f.span) :
    ReversibleAt r.f.g (r.arc l t).1 :=
  r.h.rev _ ((r.frame hl ht).band.trans (by karith))

variable [AxK.Theory]

theorem tangent_vel {l t} (hl : r.here l) (ht : t ∈ r.f.span) :
    Geod.vel r.f.g (r.reference (l,t)) = r.tangent (l,t) :=
  flip_vel _ (r.arc l t) _ (r.arc_rev hl ht)

theorem pos_turn (a) : r.pos a = turn r.σ *ᵥ r.f.chart r.i a := (turn_apply ..).symm

section
variable [ArcTheory]

omit [ArcTheory] in
theorem pos_hol {l t} (hl : r.here l) (ht : t ∈ r.f.span) :
    HolAt r.pos (l,t) := by
  rw [funext r.pos_turn]
  zdiff [(r.traj hl ht).hol]

theorem pos_dif {l t} (hl : r.here l) (ht : t ∈ r.f.span) (v) :
    difZ r.pos (l,t) v = sided r.σ (difZ (r.f.chart r.i) (l,t) v) := by
  rw [funext r.pos_turn, ← turn_apply]
  zdiff [(r.traj hl ht).hol]
  rw [Matrix.zero_mulVec,zero_add]
variable [GenericTheory]

theorem hinge_hol {l} (hl : r.here l) : HolAt r.hinge l := by
  change HolAt (fun p => r.pos (p,r.i.hinge)) l
  zdiff [r.pos_hol hl (r.h.span_hinge r.i)]

theorem hinge_dif {l} (hl : r.here l) (v) :
    difZ r.hinge l v = sided r.σ (difZ (r.f.chart r.i) (l,r.i.hinge) (v,0)) := by
  have ht := r.h.span_hinge r.i
  change difZ (fun p => r.pos (p,r.i.hinge)) l v = _
  zdiff [r.pos_hol hl ht]
  exact r.pos_dif hl ht _

end
end Rack

section
omit [Request] [Design] [Block]

theorem packed_cast (x : Launch K) (t : K) (j : Fin 3) :
    Geod.pack x t j.castSucc = x j := by
  simp [Geod.pack]

theorem packed_last (x : Launch K) (t : K) :
    Geod.pack x t (Fin.last 3) = t := by
  rfl

theorem col_basis_cast (J : Fin 3 → K4) (v : K4) (j : Fin 3) :
    (basis4 J v).col j.castSucc = J j := by
  ext i
  exact packed_cast (fun k => J k i) (v i) j

theorem col_basis_last (J : Fin 3 → K4) (v : K4) :
    (basis4 J v).col (Fin.last 3) = v := by
  rfl

theorem col_mul (M N : Mat4 K) (j) : (M*N).col j = M *ᵥ N.col j := rfl

theorem col_dot (M : Mat4 K) (x : K4) (j) :
    (Mᵀ *ᵥ x) j = x ⬝ᵥ M.col j := dotProduct_comm ..

end

namespace Rack
variable (r : Rack) (g : Background K) {l : Launch K}

theorem socket_E (l) :
    (r.socket g l).E =
      basis4 (fun j => difZ r.hinge l (Pi.single j 1)) (r.tangent (l,r.i.hinge)) :=
  rfl

variable [AxK.Theory] [ArcTheory] [GenericTheory]

theorem frame_eq (hl : r.here l) :
    (r.socket g l).E = Turnover.turn r.σ * r.coreJac (l,r.i.hinge) := by
  apply Matrix.ext_col
  intro j
  rw [socket_E,col_mul,turn_apply]
  unfold coreJac Forge.jac
  cases j using Fin.lastCases with
  | last => rw [col_basis_last,col_basis_last]; rfl
  | cast j => rw [col_basis_cast,col_basis_cast,r.hinge_dif hl]

theorem frame_det (hl : r.here l) :
    r.f.d ^ s 611 ≤ |(r.socket g l).E.det| := by
  rw [r.frame_eq g hl,Matrix.det_mul,abs_mul,turn_det,abs_sign,one_mul]
  exact (r.traj hl (r.h.span_hinge r.i)).jac.trans (le_abs_self _)

theorem nonsing (hl : r.here l) : (r.socket g l).E.det ≠ 0 :=
  abs_pos.mp ((pow_pos r.h.d_pos _).trans_le (r.frame_det g hl))

open ZoomCalc.BigZ ZoomCalc.Cart

omit [Request] [Design] [Block] [AxK.Theory] [ArcTheory] in
theorem size_single_le (j : Fin 3) : size (Pi.single j 1 : Launch K) ≤ 1 := by
  rw [size_single, size_k, abs_one]

omit [ArcTheory] in
theorem tangent_size {t} (hl : r.here l) (ht : t ∈ r.f.span) :
    size (r.tangent (l,t)) ≤ 10 := by
  rw [tangent,sided_size]
  exact (r.frame hl ht).bounds.2

theorem hinge_dif_size (hl : r.here l) {v : Launch K} (hv : size v ≤ 1) :
    size (difZ r.hinge l v) ≤ (r.f.d ^ s 601)⁻¹ := by
  rw [r.hinge_dif hl,sided_size]
  refine (r.traj hl (r.h.span_hinge r.i)).first _ (size_prod_le hv ?_)
  show size (0:K) ≤ 1
  rw [size_zero]; exact zero_le_one

theorem frame_size (hl : r.here l) :
    size (r.socket g l).E ≤ (r.f.d ^ s 601)⁻¹ := by
  apply size_matrix_le_iff.mpr
  intro i j
  refine (size_apply_le ((r.socket g l).E.col j) i).trans ?_
  rw [socket_E]
  cases j using Fin.lastCases with
  | last =>
    rw [col_basis_last]
    exact (r.tangent_size hl (r.h.span_hinge r.i)).trans (by rodprobe r.h.ruler)
  | cast j =>
    rw [col_basis_cast]
    exact r.hinge_dif_size hl (size_single_le j)

omit [ArcTheory] [GenericTheory] in
theorem annihilate {t} (hl : r.here l) (ht : t ∈ r.f.span) :
    (r.reference (l,t)).2 ⬝ᵥ r.tangent (l,t) = 0 := by
  change sided _ (r.arc l t).2 ⬝ᵥ sided _ (Geod.vel r.f.g (r.arc l t)) = 0
  rw [sided_dot]
  have null := (r.frame hl ht).null
  rw [energy] at null
  karith [null]

theorem P_restrict (hl : r.here l) :
    (r.socket g l).Eᵀ *ᵥ (r.reference (l,r.i.hinge)).2 = Geod.pack (r.socket g l).k 0 := by
  have ht := r.h.span_hinge r.i
  ext i
  rw [col_dot,socket_E]
  cases i using Fin.lastCases with
  | last =>
    rw [col_basis_last, packed_last]
    exact r.annihilate hl ht
  | cast j =>
    rw [col_basis_cast,r.hinge_dif hl,packed_cast]
    change sided r.σ (r.f.arc r.i l r.i.hinge).2 ⬝ᵥ _ = _
    rw [sided_dot,(r.traj hl ht).pull]
    let p := r.f.pendant r.i
    change p.gain _ * (_ + p.cost _ * _) =
      p.gain (l 2) * ![1,p.cost (l 2),0] j
    fin_cases j <;> simp

theorem P_eq (hl : r.here l) : (r.socket g l).P = (r.reference (l,r.i.hinge)).2 := by
  rw [Socket.P, ← r.P_restrict g hl,Matrix.mulVec_mulVec,← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (r.nonsing g hl)),
    Matrix.transpose_one,Matrix.one_mulVec]

theorem n_restrict (hl : r.here l) :
    (r.socket g l).Eᵀ *ᵥ (r.socket g l).n = Geod.pack 0 1 := by
  rw [Socket.n,Matrix.mulVec_mulVec,← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (r.nonsing g hl)),
    Matrix.transpose_one,Matrix.one_mulVec]

/-- Null launch extension, branch with `b = +1`. -/
theorem persistent (hl : r.here l) :
    let d := r.socket r.f.g l
    d.b = 1 ∧ d.delta = 1 ∧ r.start r.f.g l = r.reference (l,r.i.hinge) := by
  let d := r.socket r.f.g l
  have ht := r.h.span_hinge r.i
  have pm : d.P = _ := r.P_eq r.f.g hl
  have vel : -(d.g⁻¹ *ᵥ d.P) = r.tangent (l,r.i.hinge) := by
    rw [pm]
    exact r.tangent_vel hl ht
  have c : d.c = 0 := by
    suffices -d.c = 0 from neg_eq_zero.mp this
    rw [Socket.c, Geod.bil, ← dotProduct_neg, vel, pm]
    exact r.annihilate hl ht

  have b : d.b = 1 := by
    rw [Socket.b,Geod.bil, ← dotProduct_neg,vel]
    have w := congrFun (r.n_restrict r.f.g hl) (Fin.last 3)
    rw [col_dot,socket_E,col_basis_last,packed_last] at w
    exact w
  have delta : d.delta = 1 := by rw [Socket.delta,b,c,one_pow,mul_zero,sub_zero]
  refine ⟨b, delta, Prod.ext rfl ?_⟩
  change d.root = _
  rw [Socket.root_def, Socket.rootWith,c,zero_div,zero_smul,add_zero,pm]

theorem frame_inv (hl : r.here l) :
    size (r.socket g l).E⁻¹ ≤ (r.f.d ^ s 611.01)⁻¹ := by
  rodprobe r.h.ruler [r.frame_det g hl,r.frame_size g hl]

theorem n_bound (hl : r.here l) :
    size (r.socket g l).n ≤ (r.f.d ^ s 611.02)⁻¹ := by
  have low : size (Geod.pack 0 1 : K4) ≤ 1 := by
    apply size_pi_le zero_le_one
    intro i; cases i using Fin.lastCases
    · rw [packed_last,size_k,abs_one]
    · rw [packed_cast,Pi.zero_apply,size_zero]
      exact zero_le_one
  rw [Socket.n]
  exact (size_mulVec_le ..).trans (by
    rw [size_transpose,Fintype.card_fin,Nat.cast_ofNat]
    rodprobe +scalar r.h.ruler [r.frame_inv g hl,low,size_nonneg (r.socket g l).E⁻¹,
      size_nonneg (Geod.pack 0 1 : K4)])

theorem P_bound (hl : r.here l) : size (r.socket g l).P ≤ 10 := by
  rw [r.P_eq g hl]
  change size (sided _ (r.arc _ _).2) ≤ 10
  rw [sided_size]
  exact (r.frame hl (r.h.span_hinge r.i)).bounds.1

omit [ArcTheory] in
theorem reference_perch {t} (hl : r.here l) (ht : t ∈ r.f.span) :
    Perch r.f.S r.f.g (r.reference (l,t)) :=
  (perch_frame (r.frame hl ht)).reverse (r.arc_rev hl ht) _

omit [ArcTheory] in
theorem hinge_band (hl : r.here l) : r.hinge l ∈ Round.band :=
  (r.reference_perch hl (r.h.span_hinge r.i)).band.trans (by karith)

omit [AxK.Theory] [ArcTheory] [GenericTheory] in
theorem sinh_bound {t} (ht : t ∈ r.f.span) : |Round.sinh t| ≤ 3 := by
  have a (v : K) (hv : v ≤ 2) : 0 ≤ K.exp v :=
    let e : ExpOK (1:K) := by simpa using ExpOK.real 1
    K.exp_nonneg ((e.add e).of_le (by karith [hv]))
  obtain ⟨lo,hi⟩ := abs_le.mp (r.h.span_bound ht)
  have q : -Round.cosh t ≤ Round.sinh t ∧ Round.sinh t ≤ Round.cosh t := by
    unfold Round.cosh Round.sinh
    constructor <;> karith [a t (by karith [hi]), a (-t) (by karith [lo])]
  have trace := r.h.path t ht
  obtain ⟨rl,rt⟩ := abs_le.mp trace.r
  apply abs_le.mpr
  constructor <;> karith [q.1,q.2,trace.r_range.1,rl,rt]

omit [GenericTheory] in
/-- Radial velocity has plenty of margin at reference.
Read this from the meridian estimate. -/
theorem arc_radial {t} (hl : r.here l) (ht : t ∈ r.f.span) :
    |Round.V r.f.S r.f.g (r.arc l t)| ≤ 1 := by
  have tr := r.traj hl ht
  have u : 0 < srad (r.f.chart r.i (l,t)) := by
    change 0 < srad (r.f.arc _ _ _).1
    karith [(abs_le.mp tr.frame.band).1]
  have srad_hol : HolAt srad (r.f.chart r.i (l,t)) := by
    obtain ⟨_,b⟩ := exists_low u.ne'
    exact ⟨_,hol_srad b⟩
  let turn := r.f.bend r.i (l 2)
  have track : r.f.R turn =
      fun v => (srad (r.f.chart r.i (l,v)) - 3) * r.f.S⁻¹ := by
    ext
    simp only [Forge.chart,Forge.arc,srad_shiftT,srad_rot]
    exact div_eq_mul_inv ..
  have id : r.f.R' turn t = Round.V r.f.S r.f.g (r.arc l t) := by
    unfold Alloy.R'
    rw [track]
    have co : HasDifZ (fun v => srad (r.f.chart r.i (l,v))) t 1
        (dr (r.f.chart r.i (l,t)) ⬝ᵥ r.f.tangent r.i (l,t)) := by
      rw [← difZ_srad u]
      have z : HasDifZ (fun v => r.f.chart r.i (l,v)) t 1 (r.f.tangent r.i (l,t)) := by
        zdiff [tr.hol]
        exact tr.deriv
      exact z.comp srad_hol
    show difZ _ _ _ = _
    zdiff [co]
    rw [sub_zero,mul_zero,add_zero,← div_eq_mul_inv]
    rfl
  rw [← id]
  have trace : r.f.Trace turn t := (r.h.needle (k := r.i) hl ht).toTrace
  obtain ⟨lo,hi⟩ := abs_le.mp (r.sinh_bound ht)
  obtain ⟨vl,vt⟩ := abs_le.mp trace.r'
  apply abs_le.mpr
  constructor <;> karith [lo,hi,vl,vt]

end Rack

/-! ## Comparing nearby metric launches -/

section
omit [Request] [Design] [Block]
variable [GenericTheory]
open ZoomCalc.Cart ZoomCalc.BigZ

namespace Tally.Pair

variable {a : Account}

/-- Difference of metric inverses when both are bounded by 5. -/
theorem metric_inv {M N : Mat4 K}
    (m : M.det ≠ 0) (n : N.det ≠ 0)
    (im : size M⁻¹ ≤ 5) (jn : size N⁻¹ ≤ 5)
    (d : size (M-N) ≤ a.e) (wide : 400 ≤ a.b) :
    Pair a M⁻¹ N⁻¹ 1 := by
  have u : 5 ≤ a.b^1 := by rw [pow_one]; karith [wide]
  refine ⟨im.trans u, jn.trans u, ?_⟩
  have id : M⁻¹ - N⁻¹ = M⁻¹ * (N-M) * N⁻¹ := by
    rw [mul_sub,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr m),sub_mul,mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr n),mul_one,one_mul]
  rw [id,pow_one]
  refine (size_matMul_le_of_le
    (size_matMul_le_of_le im ((size_sub_rev N M).le.trans d)) jn).trans ?_
  rw [Fintype.card_fin,Nat.cast_ofNat]
  exact le_trans (by karith) (mul_le_mul_of_nonneg_left wide a.nn)

end Tally.Pair

/-- Coefficients well inside the positive branch. -/
structure Secure (s : Socket K) : Prop where
  b : s.b ∈ Icc 0.9 1.1
  delta : s.delta ∈ Icc 0.9 1.1

/-- Data used to compare launches (possibly in different metrics). -/
structure Coup (a : Account) (s t : Socket K) : Prop where
  metric : Pair a s.g⁻¹ t.g⁻¹ 1
  conormal : Pair a s.n t.n 1
  extensionPair : Pair a s.P t.P 1

namespace Coup

variable {a : Account} {s t : Socket K} (c : Coup a s t)

include c

theorem b : Pair a s.b t.b 5 := (c.conormal.dot (c.metric.mv c.extensionPair)).neg

theorem c_pair : Pair a s.c t.c 5 := c.extensionPair.dot (c.metric.mv c.extensionPair)

theorem delta : Pair a s.delta t.delta 12 := by
  rw [Socket.delta,Socket.delta,sq,sq]
  have q := c.conormal.dot (c.metric.mv c.conormal)
  exact (c.b.mul c.b).sub (q.mul c.c_pair)

theorem root (p : Secure s) (q : Secure t) :
    Pair a s.root t.root 25 := by
  have lo : a.b⁻¹ ≤ 0.1 := by
    rw [inv_le_comm₀ a.pos (by karith)]
    exact le_trans (by norm_num) a.large
  have d : 0.1 ≤ K.sqrt s.delta := by
    refine le_of_sq_le_sq ?_ (K.sqrt_nonneg _)
    rw [K.sq_sqrt (by karith [p.delta.1])]
    exact le_trans (by norm_num) p.delta.1
  have y := c.delta.sqrt (by karith [p.delta.1]) (by karith [q.delta.1]) (lo.trans d)
  have gap {v : Socket K} (h : Secure v) :
      a.b⁻¹ ≤ |v.b + K.sqrt v.delta| :=
    le_trans (by karith [lo,h.b.1,K.sqrt_nonneg v.delta]) (le_abs_self _)
  have r := (c.b.add y).recip (gap p) (gap q)
  simp only [Socket.root_def,Socket.rootWith,div_eq_mul_inv]
  exact c.extensionPair.add ((c.c_pair.mul r).smul c.conormal)

end Coup
end

namespace Rack
variable (r : Rack)

def account (e : K) (he : 0 ≤ e) : Account where
  b := (r.f.d^s 611.1)⁻¹
  e := e
  large := by rodprobe r.h.ruler
  nn := he

/-- Account to compare with persistent launch. -/
def referenceBudget := r.account (r.f.d^s 649) (pow_nonneg r.h.d_pos.le _)

theorem reference_slack :
    r.referenceBudget.e * r.referenceBudget.b ^ 100 ≤ r.f.d^s 648 := by
  change (r.f.d^s 649) * ((r.f.d^s 611.1)⁻¹)^100 ≤ _
  rodprobe r.h.ruler

theorem slate {g} (hg : r.Season g) {x} (hx : x ∈ Round.band) :
    Slate r.C r.f.m r.f.S g x :=
  hg.medium.2.slate _ hx

theorem metric_ne {g} (hg : r.Season g) {x} (hx : x ∈ Round.band) :
    (g x).det ≠ 0 := by
  have h : (g x).det < 0 := by karith [(abs_le.mp (r.slate hg hx).det).2]
  exact h.ne

variable [AxK.Theory] [GenericTheory] [ArcTheory]
variable {l : Launch K} {g g' : Background K}

theorem compare (hl : r.here l) (hg : r.Season g) (hg' : r.Season g') {e : K}
    (d : size (g (r.hinge l) - g' (r.hinge l)) ≤ e) (he : 0 ≤ e) :
    Coup (r.account e he) (r.socket g l) (r.socket g' l) := by
  have hx := r.hinge_band hl
  have b : (r.account e he).b = (r.f.d^s 611.1)⁻¹ := rfl
  refine ⟨Pair.metric_inv (r.metric_ne hg hx) (r.metric_ne hg' hx)
    (r.slate hg hx).inv (r.slate hg' hx).inv d (by rodprobe r.h.ruler [b]),
    Pair.same ?_,Pair.same ?_⟩
  · exact (r.n_bound g hl).trans (by rodprobe r.h.ruler [b])
  · exact (r.P_bound g hl).trans (by rodprobe r.h.ruler [b])

theorem reference_compare (hl : r.here l) (hg : r.Season g) :
    Coup r.referenceBudget (r.socket r.f.g l) (r.socket g l) := by
  refine r.compare hl r.h.season hg ?_ _
  have b := hg.near _ (r.hinge_band hl) 0 (by decide) 0
    (by rw [Cart.size_zero];exact zero_le_one)
  rwa [iterZ_zero] at b

theorem secure (hl : r.here l) (hg : r.Season g) :
    Secure (r.socket g l) := by
  have c := r.reference_compare hl hg
  obtain ⟨b,d,-⟩ := r.persistent hl
  have w : r.f.d^s 648 ≤ 0.1 := by rodprobe r.h.ruler
  have close {u v : K} {n : ℕ} (h : Pair r.referenceBudget u v n) (hu : u = 1)
      (hn : n ≤ 100) : v ∈ Icc 0.9 1.1 := by
    obtain ⟨lo,hi⟩ := abs_le.mp ((Pair.scalar.mp (h.raise hn)).2.2.trans
      (r.reference_slack.trans w))
    exact ⟨by karith [hi,hu], by karith [lo,hu]⟩
  exact ⟨close c.b b (by decide),close c.delta d (by decide)⟩

theorem velocities (hl : r.here l) (hg : r.Season g) (hg' : r.Season g')
    {a : Account} (c : Coup a (r.socket g l) (r.socket g' l)) :
    Pair a (Geod.vel g (r.start g l)) (Geod.vel g' (r.start g' l)) 27 :=
  (c.metric.mv (c.root (r.secure hl hg) (r.secure hl hg'))).neg

theorem launch_vel (hl : r.here l) (hg : r.Season g) :
    size (Geod.vel r.f.g (r.reference (l,r.i.hinge)) - Geod.vel g (r.start g l)) ≤
      r.f.d^s 648 := by
  rw [← (r.persistent hl).2.2]
  exact ((r.velocities hl r.h.season hg (r.reference_compare hl hg)).raise
    (by decide : 27 ≤ 100)).gap.trans r.reference_slack

theorem lamp (hl : r.here l) (hg : r.Season g) :
    |r.lam g l - sign r.σ| ≤ 0.011 := by
  have w := r.h.span_hinge r.i
  have q := (T_gap ..).trans (r.launch_vel hl hg)
  change |pace r.f.g (onSide _ _) - r.lam g l| ≤ _ at q
  rw [flip_pace _ _ _ (r.arc_rev hl w)] at q
  have p := (r.frame hl w).pace
  generalize pace r.f.g (r.arc l r.i.hinge) = x at p q
  have b : |sign r.σ * x - sign r.σ| ≤ 0.01 := by
    rw [show sign r.σ*x-sign r.σ = sign r.σ*(x-1) by rw [mul_sub,mul_one],
        abs_mul,abs_sign,one_mul]
    exact abs_le.mpr ⟨by karith [p.1],by karith [p.2]⟩
  rw [abs_sub_comm] at q
  exact (abs_sub_le ..).trans ((add_le_add q b).trans (by rodprobe r.h.ruler))

theorem lam_signed (hl : r.here l) (hg : r.Season g) :
    sign r.σ * r.lam g l ∈ Icc 0.989 1.011 := by
  have b : |sign r.σ * r.lam g l - 1| ≤ 0.011 := by
    rw [← sign_mul r.σ,← mul_sub,abs_mul,abs_sign,one_mul]
    exact r.lamp hl hg
  obtain ⟨p,q⟩ := abs_le.mp b
  exact ⟨by karith [p], by karith [q]⟩

theorem orient (hl : r.here l) (hg : r.Season g) :
    |r.lam g l| = sign r.σ * r.lam g l := by
  have h := abs_of_nonneg (le_trans (by karith) (r.lam_signed hl hg).1)
  rwa [abs_mul,abs_sign,one_mul] at h

theorem lamp_abs (hl : r.here l) (hg : r.Season g) :
    |r.lam g l| ∈ Icc 0.989 1.011 := by
  rw [r.orient hl hg]
  exact r.lam_signed hl hg

theorem lam_ne (hl : r.here l) (hg : r.Season g) :
    r.lam g l ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by karith) (r.lamp_abs hl hg).1)

theorem node_scale (hl : r.here l) (hg : r.Season g) :
    rescale (r.lam g l) (r.node g l) = r.start g l := by
  refine Prod.ext rfl ?_
  exact smul_inv_smul₀ (r.lam_ne hl hg) _

theorem valid (hl : r.here l) (hg : r.Season g) : (r.socket g l).Valid where
  section_ne := r.nonsing g hl
  regular := r.metric_ne hg (r.hinge_band hl)
  symm := hg.medium.1.symm _ (r.hinge_band hl)
  pos_b := lt_of_lt_of_le (by karith) (r.secure hl hg).b.1
  pos_delta := lt_of_lt_of_le (by karith) (r.secure hl hg).delta.1

theorem node_null [ShootAPI] (hl : r.here l) (hg : r.Season g) :
    energy g (r.node g l) = 0 := by
  have s : (r.start g l).2 ⬝ᵥ Geod.vel g (r.start g l) = 0 := by
    rw [Geod.vel,dotProduct_neg]
    exact neg_eq_zero.mpr (r.valid hl hg).correct.null
  rw [energy,node,vel_scale]
  simp only [rescale]
  rw [dotProduct_smul,smul_dotProduct,s,smul_zero,smul_zero,zero_div]

theorem launch_view (hl : r.here l) (hg : r.Season g) :
    Readout r.f.S r.f.d r.f.g g (r.reference (l,r.i.hinge)) (r.start g l) := by
  refine r.h.readout (r.reference_perch hl (r.h.span_hinge _)) ?_
    ((r.launch_vel hl hg).trans (by rodprobe r.h.ruler))
  change size (r.hinge l - r.hinge l) ≤ _
  rw [sub_self,Cart.size_zero]
  exact pow_nonneg r.h.d_pos.le _

/-- Node seed for the actual launch. -/
theorem seed [ShootAPI] (hl : r.here l) (hg : r.Season g) :
    Seed r.f.S g (r.node g l) := by
  have p := (r.guide hl).seed
  have w := r.h.span_hinge r.i
  have hx := r.arc_rev hl w
  have radius :
      Round.R r.f.S (r.node g l).1 = Round.R r.f.S (r.arc l r.i.hinge).1 := by
    change Round.R _ (sided r.σ (r.arc _ _).1) = _
    rw [Round.R,sided_srad]; rfl
  have read := r.launch_view hl hg
  refine ⟨?_,r.node_null hl hg,?_,?_,?_,?_⟩
  · rw [node,pace_scale]; exact inv_mul_cancel₀ (r.lam_ne hl hg)
  · rw [radius]; exact p.rad
  · have d := read.radial
    change |Round.V _ _ (onSide _ _) - _| ≤ _ at d
    rw [flip_radial _ _ _ _ hx] at d
    rw [node,radial_scale,abs_mul,abs_inv]
    rodprobe +scalar r.h.ruler [r.lamp_abs hl hg,r.arc_radial hl w,d]
  · have d := read.pitch
    change |Round.pitch _ _ (onSide _ _) - _| ≤ _ at d
    rw [flip_pitch _ _ _ _ hx] at d
    have s : sign r.σ ∈ Icc (-1) 1 := abs_le.mp (abs_sign _).le
    rw [node,pitch_scale,abs_mul,abs_div,abs_abs,div_self,one_mul]
    · rodprobe +scalar r.h.ruler [s,d,(r.traj hl w).corot]
    · exact abs_ne_zero.mpr (inv_ne_zero (r.lam_ne hl hg))

  · have a (b : Bool) (x : K4) : |sided b x 3| = |x 3| := by
      cases b
      · rfl
      · exact abs_neg _
    have t : |(r.node g l).1 3| = |(r.arc l r.i.hinge).1 3| := a _ _
    rw [good,radius,t]
    exact p.good

end Rack

/-! ## Flying through a medium -/

section
omit [Request] [Design] [Block]

theorem piece_mem (x y : K) {q : K} (hq : q ∈ Icc (0:K) 1) :
    x + (y-x)*q ∈ uIcc x y := by
  rw [← segment_eq_uIcc,segment_eq_image]
  refine ⟨q,hq,?_⟩
  simp only [smul_eq_mul]
  kring

theorem piece_exists {t z : K} (hz : z ∈ uIcc 0 t) :
    ∃ q ∈ Icc (0:K) 1, t*q = z := by
  rw [← segment_eq_uIcc,segment_eq_image] at hz
  obtain ⟨q,hq,rfl⟩ := hz
  exact ⟨q,hq,by beta_reduce; rw [smul_zero,zero_add,smul_eq_mul,mul_comm]⟩

end

namespace Rack
variable (r : Rack)

abbrev fly := r.f.fly r.i r.σ
abbrev pass := r.f.pass r.i r.σ

def covers (a : Coord K) : Prop := r.here a.1 ∧ |a.2| ≤ 2

section
variable (g : Background K)

/-- Affine time from the hinge with Round normalization. -/
def tick (a : Coord K) := r.lam g a.1 * (a.2-r.i.hinge)

/-- Input of normalized flow, including end time. -/
def input (a : Coord K) := (r.node g a.1,r.tick g a)

/-- Normalized endpoint phase. -/
def normalized (a : Coord K) := sail g (r.node g a.1) (r.tick g a)

theorem fly_hinge (l) : r.fly g (l,r.i.hinge) = r.start g l := by
  change sail _ (r.start g l) (r.i.hinge-r.i.hinge) = _
  rw [sub_self,sail_zero]
end

variable {g : Background K} {a : Coord K}

theorem prefix_cover (ha : r.covers a) {t} (ht : t ∈ uIcc r.i.hinge a.2) :
    r.covers (a.1,t) := by
  have hh : |(r.i.hinge:K)| ≤ 2 := r.i.hinge_abs.trans (by karith)
  exact ⟨ha.1,abs_le.mpr (uIcc_subset_Icc (abs_le.mp hh) (abs_le.mp ha.2) ht)⟩

theorem tick_piece (g : Background K) (a : Coord K) (q : K) :
    r.tick g (a.1,r.i.hinge + (a.2-r.i.hinge)*q) = r.tick g a * q := by
  dsimp [tick]
  rw [add_sub_cancel_left,mul_assoc]

theorem covers_span {l t} (hl : r.here l) (ht : t ∈ r.f.span) :
    r.covers (l,t) :=
  ⟨hl,(r.h.span_bound ht).trans (by karith)⟩

theorem covers_run (ha : r.f.runs a) : r.covers a :=
  r.covers_span (ha.1.trans
    (le_trans (by karith [r.h.range_pos]) r.h.beyond)) (r.h.runway_span ha.2)

variable [GenericTheory]
variable [AxK.Theory] [ArcTheory] (hg : r.Season g) (ha : r.covers a)
include hg ha

theorem tick_bound : |r.tick g a| ≤ 4 := by
  rw [tick,abs_mul]
  rodprobe +scalar r.h.ruler [ha.2,r.i.hinge_abs,r.lamp_abs ha.1 hg]

variable [ShootAPI]

theorem endpoint_frame : Frame r.f.S g (r.normalized g a) :=
  (hg.medium.2.read (r.seed ha.1 hg) (r.tick_bound hg ha)).frame

theorem fuel : Fuel g (r.node g a.1) (r.tick g a) r.C (1e-5*r.f.S) :=
  (hg.medium.2.fuel (r.seed ha.1 hg) (r.tick_bound hg ha)).1

theorem fly_scale :
    r.fly g a = rescale (r.lam g a.1) (r.normalized g a) := by
  have u := r.lam_ne ha.1 hg
  have t : r.tick g a / r.lam g a.1 = a.2 - r.i.hinge := by unfold tick; kring [u]
  have w := (r.fuel hg ha).scale _ u
  rw [r.node_scale ha.1 hg,t] at w
  exact w

theorem pass_vel :
    (r.pass g a).2 = r.lam g a.1 • Geod.vel g (r.normalized g a) := by
  change Geod.vel g (r.fly g a) = _
  rw [r.fly_scale hg ha, vel_scale]

theorem fly_pos :
    (r.fly g a).1 = (r.normalized g a).1 := by
  rw [r.fly_scale hg ha]; rfl

theorem fly_radius :
    |srad (r.fly g a).1 - 3| ≤ 0.001 := by
  rw [r.fly_pos hg ha]
  exact (r.endpoint_frame hg ha).band

theorem fly_band : (r.fly g a).1 ∈ Round.band :=
  (r.fly_radius hg ha).trans (by karith)

omit [ShootAPI] in
private theorem speed_le {v : K4} (hv : size v ≤ 10) :
    size (r.lam g a.1 • v) ≤ 11 := by
  rw [Cart.size_smul]
  exact (mul_le_mul (r.lamp_abs ha.1 hg).2 hv (Cart.size_nonneg _) (by karith)).trans (by karith)

theorem speed : size (r.pass g a).2 ≤ 11 := by
  rw [r.pass_vel hg ha]
  exact r.speed_le hg ha (r.endpoint_frame hg ha).bounds.2

theorem moment : size (r.fly g a).2 ≤ 11 := by
  rw [r.fly_scale hg ha]
  exact r.speed_le hg ha (r.endpoint_frame hg ha).bounds.1

/-- Positions along the same ray in the two calibrations. -/
theorem through {u} (hu : u ∈ uIcc 0 (r.tick g a)) :
    ∃ t ∈ uIcc r.i.hinge a.2,
      (sail g (r.node g a.1) u).1 = (r.fly g (a.1,t)).1 := by
  obtain ⟨q,hq,rfl⟩ := piece_exists hu
  have t := piece_mem r.i.hinge a.2 hq
  refine ⟨_,t,?_⟩
  rw [r.fly_pos hg (r.prefix_cover ha t), normalized, tick_piece]

end Rack

/-! ## Stability as the metric moves -/

namespace Rack
open ZoomCalc.Cart ZoomCalc.BigZ
variable [AxK.Theory] [ArcTheory] [GenericTheory] (r : Rack)
variable {g g' : Background K} (hg : r.Season g) (hg' : r.Season g')
variable {x : Coord K} (hx : r.covers x)

include hg hg' hx

private theorem entry {a : Account} (c : Coup a (r.socket g x.1) (r.socket g' x.1)) :
    Pair a (r.lam g x.1) (r.lam g' x.1) 27 ∧
    size (r.input g x - r.input g' x) ≤ a.e * a.b^55 := by
  have p : Pair a (r.lam g x.1) (r.lam g' x.1) 27 :=
    (r.velocities hx.1 hg hg' c).time
  have root := c.root (r.secure hx.1 hg) (r.secure hx.1 hg')
  have lo : a.b⁻¹ ≤ 0.989 :=
    (inv_anti₀ (by karith) a.large).trans (by norm_num)
  have i := p.recip (lo.trans (r.lamp_abs hx.1 hg).1) (lo.trans (r.lamp_abs hx.1 hg').1)
  refine ⟨p,size_prod_le (size_prod_le ?_ (i.smul root).gap) ?_⟩
  · change size (r.hinge x.1 - r.hinge x.1) ≤ _
    rw [sub_self,size_zero]
    exact mul_nonneg a.nn (a.power _)
  · have u : size (x.2-r.i.hinge) ≤ a.b^1 := by
      rw [size_k,pow_one]
      exact (abs_sub ..).trans
        ((add_le_add hx.2 r.i.hinge_abs).trans (by karith [a.large]))
    exact ((p.mul (Pair.same u)).raise (by decide)).gap

variable [ShootAPI]

/-- Restore launch scale, endpoint velocity and momentum. -/
private theorem exit {a : Account}
    (p : Pair a (r.lam g x.1) (r.lam g' x.1) 27)
    (h : size (record g (r.input g x) - record g' (r.input g' x)) ≤ a.e * a.b^56) :
    size (r.pass g x - r.pass g' x) ≤ a.e * a.b^84 := by
  let z := r.normalized g x
  let z' := r.normalized g' x
  let B := a.e * a.b^56
  have hz : size ((z - z', Geod.vel g z - Geod.vel g' z')) ≤ B := h
  rw [size_prod] at hz
  have w : size (z-z') ≤ B := (max_le_iff.mp hz).1
  have v : size (Geod.vel g z - Geod.vel g' z') ≤ B := (max_le_iff.mp hz).2
  have hl := (r.endpoint_frame hg hx).bounds
  have hr := (r.endpoint_frame hg' hx).bounds
  have u : 10 ≤ a.b^56 := a.large.trans (le_self_pow₀ a.one (by decide))
  have vpair : Pair a (Geod.vel g z) (Geod.vel g' z') 56 :=
    ⟨hl.2.trans u,hr.2.trans u,v⟩
  have ppair : Pair a z.2 z'.2 56 :=
    ⟨hl.1.trans u,hr.1.trans u,(size_snd_le (z-z')).trans w⟩
  apply size_prod_le
  · change size (r.fly g x - r.fly g' x) ≤ _
    rw [r.fly_scale hg hx,r.fly_scale hg' hx]
    refine size_prod_le ?_ (p.smul ppair).gap
    exact (size_fst_le (z-z')).trans (w.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ a.one (by decide)) a.nn))
  · rw [Prod.snd_sub,r.pass_vel hg hx,r.pass_vel hg' hx]
    exact (p.smul vpair).gap

private theorem move_small {e : K} (ht : r.f.Tracks r.i r.σ g g' x e)
    (he : e ≤ r.f.d^s 648.7) :
    size (r.pass g x - r.pass g' x) ≤ e / (r.f.d ^ s 612) := by
  have hz : size (g (r.hinge x.1) - g' (r.hinge x.1)) ≤ e := by
    have h := ht _ left_mem_uIcc 0 (by decide) 0 (by rw [size_zero]; exact zero_le_one)
    rw [iterZ_zero] at h
    change size ((g-g') (r.fly g (x.1,r.i.hinge)).1) ≤ e at h
    rw [r.fly_hinge] at h
    exact h
  have ep := (size_nonneg _).trans hz
  let a := r.account e ep
  have b : a.b = (r.f.d^s 611.1)⁻¹ := rfl
  have c : Coup a (r.socket g x.1) (r.socket g' x.1) := r.compare hx.1 hg hg' hz ep
  obtain ⟨p,q⟩ := r.entry hg hg' hx c
  let u := e * a.b^55
  have lu : e ≤ u := le_mul_of_one_le_right ep (one_le_pow₀ a.one)
  have hu : u ≤ r.f.m^2000 := by
    unfold u; rodprobe r.h.ruler [ep,he,b]

  have step : size (record g (r.input g x) - record g' (r.input g' x)) ≤ r.C*u := by
    refine hg.medium.2.along hg'.medium.1 hu (r.seed hx.1 hg) (r.tick_bound hg hx) ?_ q
    intro t tw j hj v hv
    obtain ⟨s,hs,hs'⟩ := r.through hg hx tw
    rw [hs']
    exact (ht s hs j hj v hv).trans lu
  have ts : r.C*u ≤ a.e * a.b^56 := calc
    _ ≤ a.b*u := mul_le_mul_of_nonneg_right
      (by rodprobe r.h.ruler [b,r.h.constant]) (ep.trans lu)
    _ = _ := by
      unfold u
      rw [mul_left_comm, ← pow_succ']
      rfl
  refine (r.exit hg hg' hx p (step.trans ts)).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by rodprobe r.h.ruler [b]) ep

omit hg' in
theorem close :
    size (r.pass g x - r.pass r.f.g x) ≤ r.f.d^s 648.9 := by
  have ht : r.f.Tracks r.i r.σ r.f.g g x (r.f.d^s 649) := by
    intro t ht j hj
    exact hg.near _ (r.fly_band r.h.season (r.prefix_cover hx ht)) j (by omega)
  rw [size_sub_rev]
  exact (r.move_small r.h.season hg hx ht (by rodprobe r.h.ruler)).trans
    (by rodprobe r.h.ruler)

theorem move {e} (ht : r.f.Tracks r.i r.σ g g' x e) :
    size (r.pass g x - r.pass g' x) ≤ e / (r.f.d ^ s 612) := by
  rcases le_total e (r.f.d^s 648.7) with he | he
  · exact r.move_small hg hg' hx ht he
  · apply (size_sub_le_size_sub_add_size_sub _ (r.pass r.f.g x) _).trans
    rw [size_sub_rev (r.pass r.f.g x)]
    refine (add_le_add (r.close hg hx) (r.close hg' hx)).trans ?_
    rw [le_div_iff₀ (pow_pos r.h.d_pos _)]
    exact le_trans (by rodprobe r.h.ruler) he

end Rack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
