module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.SpoolColumns
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Coin

/-!
# Arch launches: flight estimates

Here we cruise with first and second derivative bounds. All through
this construction the bounds are on ordinary derivatives at zoom
points, not budgets on analytic widths. This lets us also use a
short interpolation to compare first derivatives without any
enlargement of the medium closeness hypothesis.

The file ends with the `flight` statement of `Forge.Usable`,
proved separately so providers for optics can simply assume
this part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Set ZoomCalc AxK Geod DSL
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

open ZoomCalc.Cart hiding uIcc
open ZoomCalc.BigZ

variable [Zoom]

/-! ## Coin exchange -/

-- Notation for an undifferentiated budget, and for one where
-- we choose not to keep score on the raw value.

local notation "Coin! " f:arg x:arg p:arg => Coin f x p p p
local notation "Coin' " f:arg x:arg p:arg => Coin f x (size (f x)) p p

section
variable {X A B : Type}
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [GenericTheory]
  {a b c p q r : K} {f : X → A} {x : X}

theorem mint (h : Coin f x a b c) (e : a ≤ p ∧ b ≤ p ∧ c ≤ p) :
    Coin! f x p := h.mono e.1 e.2.1 e.2.2

theorem mint' (h : Coin f x a b c) (e : b ≤ p ∧ c ≤ p) :
    Coin' f x p := (h.value le_rfl).mono le_rfl e.1 e.2

variable [ArcTheory]

theorem mint_pair {g : X → B} (h : Coin f x a b c) (k : Coin g x p q r) {s₀ : K}
    (e : b ≤ s₀ ∧ c ≤ s₀ ∧ q ≤ s₀ ∧ r ≤ s₀) :
    Coin' (fun x => (f x, g x)) x s₀ := by
  apply Coin.pair
  · exact (h.value (size_fst_le (f x, g x))).mono le_rfl e.1 e.2.1
  · exact (k.value (size_snd_le (f x, g x))).mono le_rfl e.2.2.1 e.2.2.2

omit [GenericTheory] in
private theorem dd_inv {f : X → Mat4 K} (hf : HolAt f x)
    (hne : (f x).det ≠ 0) (v w) :
    let U := (f x)⁻¹
    let D := -(U * difZ f x v * U)
    ddZ (fun x => (f x)⁻¹) x v w =
      -((D * difZ f x w + U * ddZ f x v w) * U + U * difZ f x w * D) := by
  have d := (hf.hasDifZ v).matrix_invZ hne
  exact ((((d.mul ((hf.holAt_difZ_const w).hasDifZ v)).mul d).neg).congr (by
    obtain ⟨p,hp⟩ := exists_low hne
    filter_upwards [hf.eventually,
      hf.detZ.contAtZ.tendsto.eventually (eventually_high_nhdsZ p)] with y h δ
    have := δ.abs_lt hp
    have m : (f y).det ≠ 0 := fun e => by
      rw [e,zero_sub,abs_neg] at this
      exact lt_irrefl _ this
    exact ((h.hasDifZ w).matrix_invZ m).difZ.symm)).difZ

end

open Geod.Round Tally Lookout Turnover

variable [Request] [Design] [Block]
variable [GenericTheory] [ArcTheory]

-- Example: `fee! r 611` means d^{-s(611)}.

local notation "fee! " r:arg n:arg => (Forge.d (Rack.f r) ^ s n)⁻¹

namespace Rack
open scoped Probe KArith
variable (r : Rack)

-- We use the following two-jet budget for both inverse matrices:
-- it comes just from the usual two differentiations.

theorem inverse {X : Type}
    [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    {f : X → Mat4 K} {x : X} (h : Coin! f x (fee! r 611.02))
    (hd : (f x).det ≠ 0) (hi : size (f x)⁻¹ ≤ fee! r 611.02) :
    Coin! (fun x => (f x)⁻¹) x (fee! r 611.03) := by
  apply Coin.of_unit (h.hol.matrix_invZ hd)
  · rodprobe r.h.ruler [hi]
  · intro v hv
    rw [((h.hol.hasDifZ v).matrix_invZ hd).difZ]
    rodprobe r.h.ruler [hi, h.dif_unit hv]
  intro z hz
  have hv := h.dif_unit ((size_apply_le z 0).trans hz)
  have hw := h.dif_unit ((size_apply_le z 1).trans hz)
  have hs := h.iter_unit hz
  rw [iterZ_two] at hs ⊢
  rw [dd_inv h.hol hd]
  rodprobe r.h.ruler [hi,hv,hw,hs]

/-! ## The hinge

`post` is the hinge guide data of the **north** configuration,
before even applying the optional reflection. Its `Guidepost`
gives us control through order three, away from order zero since
position may be enormous.

The flight and interpolation argument needs through order two on
phase, which needs through order three on hinge position (the frame
uses a derivative). It works because the potentially unbounded
undifferentiated value can be partitioned off as we go; everything
else, like a derivative column of position, is controlled outright.
-/

abbrev post := Forge.goods (r.f.pendant r.i)

variable {l : Launch K}

theorem post_coin (hl : r.here l) : Coin' r.post l (fee! r 601) :=
  let h := r.guide hl
  Coin.of_unit ⟨_,h.hol⟩ le_rfl h.first h.second

variable [AxK.Theory]

def sideMap : K4 →ₗ[K] K4 where
  toFun := sided r.σ
  map_add' := sided_add r.σ
  map_smul' c x := sided_smul r.σ x c

omit [ArcTheory] in
theorem sideMap_le (x) : size (r.sideMap x) ≤ size x := (sided_size r.σ x).le

theorem hinge_coin (hl : r.here l) : Coin' r.hinge l (fee! r 601) :=
  ((r.post_coin hl).snd.fst.linear_one _ r.sideMap_le).value le_rfl

theorem col_coin (hl : r.here l) (j : Fin 3) :
    Coin! (fun l => difZ r.hinge l (Pi.single j 1)) l (fee! r 601) := by
  let k : Launch K := Pi.single j 1
  have h := r.guide hl
  have a := (r.post_coin hl).hol
  have b := Coin.derivative_of_unit a h.first h.second h.third (size_single_le j)
  apply (b.snd.fst.linear_one _ r.sideMap_le).congr
  filter_upwards [a.eventually] with y hy
  exact ((hy.hasDifZ k).snd.fst.linear r.sideMap).difZ.symm

theorem frame_coin (g) (hl : r.here l) :
    Coin! (fun l => (r.socket g l).E) l (fee! r 601) := by
  have col (j : Fin 4) : Coin! (fun l => (r.socket g l).E.col j) l (fee! r 601) := by
    induction j using Fin.lastCases with
    | cast i =>
      apply (r.col_coin hl i).congr
      exact .of_forall fun _ => by beta_reduce; rw [socket_E,col_basis_cast]
    | last =>
      have a : Coin! r.pendant.lead l (fee! r 601) :=
        ((r.post_coin hl).snd.snd.snd.linear_one _ r.sideMap_le).value
          ((r.tangent_size hl (r.h.span_hinge _)).trans (by rodprobe r.h.ruler))
      apply a.congr
      exact .of_forall fun _ => by beta_reduce; rw [socket_E,col_basis_last]; rfl
  exact Coin.pi fun i => Coin.pi fun j => (col j).apply i

theorem back_coin (g) (hl : r.here l) :
    Coin! (fun l => (r.socket g l).E⁻¹ᵀ) l (fee! r 611.03) := by
  have m := r.inverse (mint (r.frame_coin g hl) (by rodprobe r.h.ruler)) (r.nonsing g hl)
    ((r.frame_inv g hl).trans (by rodprobe r.h.ruler))
  exact Coin.pi fun i => Coin.pi fun j => ((Coin.apply m) j).apply i

omit [AxK.Theory] in
theorem j_coin (g) (hl : r.here l) :
    Coin! (fun l => (r.socket g l).k) l (fee! r 602) := by
  have gain : Coin! (fun l : Launch K => r.pendant.gain (l 2)) l (fee! r 601) := by
    refine Coin.value (r.post_coin hl).snd.snd.fst ?_
    rodprobe r.h.ruler [r.gain hl]
  have row : Coin! (fun l : Launch K => ![1,r.pendant.cost (l 2),0]) l (fee! r 601) := by
    apply Coin.pi
    intro i
    fin_cases i
    · exact mint (Coin.const (1:K)) (by rodprobe r.h.ruler)
    · refine Coin.value (r.post_coin hl).fst ?_
      change size (r.pendant.cost (l 2)) ≤ _
      rodprobe r.h.ruler [r.cost hl]
    · exact mint (Coin.const (0:K)) (by rodprobe r.h.ruler)
  exact mint (gain.smul row) (by rodprobe r.h.ruler)

omit [Request] [Design] [Block] [AxK.Theory] in
theorem pack_coin {f : Launch K → Launch K} {b t : K} (h : Coin! f l b) (ht : |t| ≤ b) :
    Coin! (fun l => Geod.pack (f l) t) l b := by
  apply Coin.pi
  intro i
  induction i using Fin.lastCases with
  | cast j => simpa only [packed_cast] using h.apply j
  | last =>
    simp only [packed_last]
    exact (Coin.scalar t ht).mono le_rfl h.nb h.nc

omit [Request] [Design] [Block] [GenericTheory] [ArcTheory] [AxK.Theory] in
private theorem four : (Fintype.card (Fin 4) : K) ≤ 4 := by simp

theorem n_coin (g) (hl : r.here l) :
    Coin! (fun l => (r.socket g l).n) l (fee! r 611.04) := by
  have z : Coin! (fun _ => (0 : Launch K)) l 1 := mint (Coin.const _) (by rodprobe r.h.ruler)
  exact mint ((r.back_coin g hl).mulVec (pack_coin z (abs_one (α := K)).le) four)
    (by rodprobe r.h.ruler)

theorem P_coin (g) (hl : r.here l) :
    Coin! (fun l => (r.socket g l).P) l (fee! r 611.04) :=
  mint ((r.back_coin g hl).mulVec
      (pack_coin (r.j_coin g hl) (t := 0) (by rodprobe r.h.ruler)) four)
    (by rodprobe r.h.ruler)

section
variable {g : Background K} (hg : r.Season g) (hl : r.here l)
include hg hl

theorem metric_coin :
    Coin! (fun l => (r.socket g l).g⁻¹) l (fee! r 611.03) := by
  have s₀ := r.slate hg (r.hinge_band hl)
  obtain ⟨_,w⟩ := hg.width
  have m := Coin.of_unit ⟨_,w.hol _⟩ s₀.norm s₀.diff (s₀.higher 2 le_rfl (by decide))
  exact r.inverse (mint (m.comp (r.hinge_coin hl)) (by rodprobe r.h.ruler [r.h.constant]))
    (r.metric_ne hg (r.hinge_band hl))
    (s₀.inv.trans (by rodprobe r.h.ruler))

private theorem bil_coin {f f' : Launch K → K4}
    (a : Coin! f l (fee! r 611.04)) (b : Coin! f' l (fee! r 611.04)) :
    Coin! (fun l => Geod.bil (r.socket g l).g⁻¹ (f l) (f' l)) l (fee! r 611.05) :=
  mint (a.dot ((r.metric_coin hg hl).mulVec b four) four)
    (by rodprobe r.h.ruler)

theorem b_coin :
    Coin! (fun l => (r.socket g l).b) l (fee! r 611.05) :=
  (r.bil_coin hg hl (r.n_coin g hl) (r.P_coin g hl)).neg

theorem c_coin :
    Coin! (fun l => (r.socket g l).c) l (fee! r 611.05) :=
  r.bil_coin hg hl (r.P_coin g hl) (r.P_coin g hl)

theorem delta_coin :
    Coin! (fun l => (r.socket g l).delta) l (fee! r 611.06) := by
  have a := r.bil_coin hg hl (r.n_coin g hl) (r.n_coin g hl)
  exact mint ((r.b_coin hg hl).sq.sub (a.mul (r.c_coin hg hl))) (by rodprobe r.h.ruler)

variable [ElemTheory]

def correction (d : Socket K) := d.c / (d.b + K.sqrt d.delta)

theorem correction_coin :
    Coin! (fun l => correction (r.socket g l)) l (fee! r 611.09) := by
  have v := r.secure hl hg
  have sq := (r.delta_coin hg hl).sqrt (q := 2) (p := 1)
    (by rodprobe r.h.ruler [v.delta])
    (by rodprobe r.h.ruler [v.delta])
    (by rodprobe r.h.ruler [v.delta])
  have d := mint (p := fee! r 611.07) ((r.b_coin hg hl).add sq) (by rodprobe r.h.ruler)
  have m := mint (p := fee! r 611.08)
    (d.inv (p := 1) (by rodprobe r.h.ruler [v.b]) (by rodprobe r.h.ruler [v.b,v.delta]))
    (by rodprobe r.h.ruler)
  exact mint ((r.c_coin hg hl).mul m).div_mul (by rodprobe r.h.ruler)

theorem root_coin :
    Coin! (fun l => (r.start g l).2) l (fee! r 611.10) := by
  change Coin (fun l => (r.socket g l).root) _ _ _ _
  simp only [Socket.root_def]
  exact mint ((r.P_coin g hl).add ((r.correction_coin hg hl).smul (r.n_coin g hl)))
    (by rodprobe r.h.ruler)

theorem lam_coin :
    Coin! (r.lam g) l (fee! r 611.12) := by
  have m := (r.metric_coin hg hl).mulVec (r.root_coin hg hl) four
  have q := mint (p := fee! r 611.11) (m.neg.apply 0) (by rodprobe r.h.ruler)
  exact mint (q.mul (Coin.const (K.sqrt 27)⁻¹)).div_mul (by rodprobe r.h.ruler)

theorem node_coin :
    Coin' (r.node g) l (fee! r 611.14) := by
  have i := (r.lam_coin hg hl).inv (p := 2) (r.lam_ne hl hg)
    (by rodprobe r.h.ruler [r.lamp_abs hl hg])
  have m := mint (p := fee! r 611.13) i (by rodprobe r.h.ruler)
  exact mint_pair (r.hinge_coin hl) (m.smul (r.root_coin hg hl))
    (by rodprobe r.h.ruler)

end

/-! ## Put the pass together

Everything is linked: the socket root organizes the first leg,
from a hinge input to initial phase. By now this means the
*normalized* phase, `node`; we obtained through-order-two bounds
on the normalizing factor `lam` as well. Using `Halo` we take
another leg, the normalized geodesic flow (including velocity).
Finally renormalize. This last step needs the identity
`fly_scale` also on a germ, so we finish it over the (still
plenty wide) strip.
-/

variable {g : Background K} {a : Coord K}

section
variable [ElemTheory] (hg : r.Season g) (ha : r.covers a)
include hg ha

theorem dial_coin :
    Coin! (fun x : Coord K => r.lam g x.1) a (fee! r 611.13) :=
  mint ((r.lam_coin hg ha.1).comp (Coin.id a).fst)
    (by rodprobe r.h.ruler)

theorem input_coin :
    Coin' (r.input g) a (fee! r 611.15) := by
  have m := (Coin.id a).snd.value (show size a.2 ≤ 2 from by rw [size_k]; exact ha.2)
  exact mint_pair ((r.node_coin hg ha.1).comp (Coin.id a).fst)
    ((r.dial_coin hg ha).mul (m.sub (Coin.scalar _ r.i.hinge_abs))) (by rodprobe r.h.ruler)

variable [ShootAPI]

theorem record_coin :
    Coin' (fun a => record g (r.input g a)) a (fee! r 611.16) := by
  have h : Halo r.C r.f.m g (r.input g a) := by
    apply hg.medium.2.halo (r.seed ha.1 hg) (r.tick_bound hg ha)
    rw [input, sub_self,size_zero]
    exact pow_nonneg r.h.ruler.pos.le _
  have m : Coin' (record g) (r.input g a) (fee! r 600) := by
    apply Coin.of_unit h.hol le_rfl
    · exact fun v hv => (h.diff v).trans (by rodprobe r.h.ruler [hv,r.h.constant])
    · exact fun v hv => (h.hess v hv).trans (by rodprobe r.h.ruler)
  exact mint' (m.comp (r.input_coin hg ha)) (by rodprobe r.h.ruler)

theorem phase_coin :
    Coin' (fun a => rescale (r.lam g a.1) (r.normalized g a)) a (fee! r 611.17) := by
  have h := (r.record_coin hg ha).fst
  exact mint_pair h.fst
    ((r.dial_coin hg ha).smul (h.snd.value (r.endpoint_frame hg ha).bounds.1))
    (by rodprobe r.h.ruler)

end

-- Interpolate in a slightly wider strip. This leaves room on
-- both sides even at the ends of the runway.

def strip : Set (Coord K) := {a | r.thin a.1 ∧ a.2 ∈ r.f.span}

section
omit [AxK.Theory] [GenericTheory] [ArcTheory]

theorem strip_inside (ha : a ∈ r.strip) : r.inside a :=
  ⟨ha.1,(r.h.span_bound ha.2).trans (by karith)⟩

theorem strip_run (ha : r.f.runs a) : a ∈ r.strip :=
  ⟨(r.inside_run ha).1,r.h.runway_span ha.2⟩

theorem ev_cover (ha : a ∈ r.strip) : ∀ᶠ x in nhdsZ a, r.covers x := by
  filter_upwards [eventually_high_nhdsZ r.base] with x hx
  refine ⟨r.here_disc ha.1 le_rfl hx.fst, ?_⟩
  have d : |x.2 - a.2| < |(0.2:K)| :=
    hx.snd.abs_lt (floorPrice r.base0 (by rodprobe r.h.ruler))
  rodprobe r.h.ruler [r.h.span_bound ha.2,id d]

end

variable [ElemTheory] [ShootAPI]

theorem pass_coin (hg : r.Season g) (ha : a ∈ r.strip) :
    Coin' (r.pass g) a (fee! r 611.2) := by
  have ca := r.inside_covers (r.strip_inside ha)
  have m := r.phase_coin hg ca
  have n := (r.dial_coin hg ca).smul
    ((r.record_coin hg ca).snd.value (r.endpoint_frame hg ca).bounds.2)
  have p := mint_pair (s₀ := fee! r 611.2) m n (by rodprobe r.h.ruler)
  refine (p.congr (g := r.pass g) ?_).value le_rfl
  filter_upwards [r.ev_cover ha] with x hx
  exact Prod.ext (r.fly_scale hg hx).symm (r.pass_vel hg hx).symm

/-! ## Derivative interpolation

We have pointwise Hessian estimates and a lift of the pass map.
So we can Taylor estimate on a short segment; importantly this
doesn't require a lift of its derivative on the segment (see the
`Coin` file). Since the change away from persistent flight is
extremely small, we interpolate it to first derivative.
-/

theorem window_coin (hg : r.Season g) (ha : a ∈ r.strip) :
    Coin (fun x => r.pass g x - r.pass r.f.g x) a (r.f.d^s 648.9)
      (fee! r 611.3) (fee! r 611.3) :=
  (mint' ((r.pass_coin hg ha).sub (r.pass_coin r.h.season ha)) (by rodprobe r.h.ruler)).value
    (r.close hg (r.inside_covers (r.strip_inside ha)))

omit [AxK.Theory] [ArcTheory] [ElemTheory] [ShootAPI] in
theorem segment (ha : r.f.runs a) {v : Coord K} (hv : size v ≤ 1) (t) (ht : t ∈ Icc (0:K) 1) :
    a + t • (r.f.d^s 648.5) • v ∈ r.strip := by
  let b := a + t • (r.f.d^s 648.5) • v
  have d : size (b-a) ≤ r.f.range := by
    rw [show b-a = _ from add_sub_cancel_left a _]
    rodprobe (unfold := [Forge.range]) r.h.ruler [hv,ht]
  apply And.intro
  · apply r.thin_of_close ha.1
    rw [← size_k]
    exact (size_apply_le (b-a).1 2).trans ((size_fst_le _).trans d)
  · apply r.span_close ha.2
    rw [← size_k]
    exact ((size_snd_le (b-a)).trans d).trans
      (by rodprobe (unfold := [Forge.range, Forge.toe]) r.h.ruler)

variable [IntegrationTheory]

theorem close_diff (hg : r.Season g) (ha : r.f.runs a) (v : Coord K) (hv : size v ≤ 1) :
    size (difZ (r.pass g) a v - difZ (r.pass r.f.g) a v) ≤ r.f.d^s 648 := by
  have m := r.strip_run ha
  have p : 0 < r.f.d^s 648.5 := pow_pos r.h.d_pos _
  rw [← (r.pass_coin hg m).hol.difZ_sub (r.pass_coin r.h.season m).hol v]
  apply le_of_mul_le_mul_right ?_ p
  rw [mul_comm]
  refine (Coin.interpolate_unit p.le hv ?_ (fun _ => r.window_coin hg) (r.segment ha hv)).trans ?_
  · exact ((r.pass_lifts hg).sub (r.pass_lifts r.h.season)).mono (fun _ => r.strip_inside)
  · rodprobe r.h.ruler

/-! ## Flight -/

variable [MatchAPI]

theorem aloft (hg : r.Season g) : r.Aloft g :=
  ⟨hg, fun ha => r.mkDrift hg ha
    (r.pass_coin hg (r.strip_run ha)).hol
    (r.pass_coin r.h.season (r.strip_run ha)).hol
    (r.close_diff hg ha)⟩

omit [IntegrationTheory] [ElemTheory] in
theorem time_vel (hg : r.Season g) (ha : r.f.runs a) :
    |(r.pass g a).2 0| ∈ Icc 5 5.3 := by
  have x := r.covers_run ha
  have t := r.h.runway_span ha.2
  have z : |(r.pass r.f.g a).2 0| ∈ Icc 5.01 5.29 := by
    change |Geod.vel r.f.g (r.fly r.f.g a) 0| ∈ _
    rw [r.effective (r.inside_run ha).1 t]
    change |Geod.vel _ (sided _ _, sided _ _) 0| ∈ _
    rw [sided_vel _ _ (r.arc_rev x.1 t), sided_time, abs_mul]
    have d := (r.frame x.1 t).pace
    have u : |sign r.σ| = 1 := by cases r.σ <;> simp [sign]
    rw [u,one_mul]
    unfold Round.pace T at d
    change |Geod.vel r.f.g (r.arc a.1 a.2) 0| ∈ _
    rw [← div_mul_cancel₀ (Geod.vel r.f.g (r.arc a.1 a.2) 0) (show K.sqrt 27 ≠ 0 by rodprobe r.h.ruler)]
    rodprobe r.h.ruler [id d]
  have c := (size_apply_le _ 0).trans ((size_snd_le _).trans (r.close hg x))
  rw [size_k, Prod.snd_sub,Pi.sub_apply] at c
  rodprobe r.h.ruler [id z,(abs_abs_sub_abs_le_abs_sub _ _).trans c]

theorem flight (hg : r.Season g) (ha : r.f.runs a) : r.f.Flight r.i r.σ g a :=
  let y := r.pass_coin hg (r.strip_run ha)
  let c := r.covers_run ha
  let b : (fee! r 611.2) ≤ fee! r 612 := by rodprobe r.h.ruler
  { hol := y.hol
    ready := r.prepared hg (r.inside_run ha)
    launches := by rintro rfl; exact r.launches ha
    time := r.time hg (r.inside_run ha)
    det := le_trans (by rodprobe r.h.ruler) ((r.aloft hg).drift ha).det
    first := fun _ hv => (y.dif_unit hv).trans b
    second := fun _ hv => (y.iter_unit hv).trans b
    close := (r.close hg c).trans (by rodprobe r.h.ruler)
    close_diff := r.close_diff hg ha
    radius := (r.fly_radius hg c).trans (by karith)
    time_vel := r.time_vel hg ha
    speed := r.speed hg c
    moment := r.moment hg c }

end Rack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
