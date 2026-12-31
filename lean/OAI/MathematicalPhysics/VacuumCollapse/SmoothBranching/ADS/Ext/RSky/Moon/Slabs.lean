module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Moon.Saddle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Moon.Jet
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Local estimates through the thin slabs

The only large derivative errors are paid by primitive correctors as
in `Saddle`. Crucial that the metric is more regular along the radial
vector itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Moon

set_option autoImplicit false

@[expose] public section
noncomputable section
section
open SmoothBranching.Extensions
open scoped Extensions.Matrix RealArith

open Sky.Photon Ax _root_.Set _root_.Filter
open scoped Topology Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastInstances.Normed
open Ultra

/-! ### Slab correctors

Sample the same scalar corrector `collar` on each of two paths (with
different centers): radial and vertical. Monotone, rate `≥ fee` when
the latter is not 1. This sets up the `Note`s used in `Saddle`.
-/

def slab (F a x : ℝ) :=
  2 * F ^ (-0.1 : ℝ) * Real.arctan (x * F ^ a)

def slabRate (F a x : ℝ) :=
  2 * F ^ (a-0.1) / (1 + (x * F ^ a)^2)

abbrev Centers := Fin 4 → ℝ

def collar (F b : ℝ) (c : Centers) (x : ℝ) :=
  slab F 0.8 (x-b) + ∑ i, slab F 1.4 (x-c i)

def rate (F b : ℝ) (c : Centers) (x : ℝ) :=
  slabRate F 0.8 (x-b) + ∑ i, slabRate F 1.4 (x-c i)

open Classical in
def fee (s F : ℝ) (c : Centers) (x : V 4) : ℝ :=
  if nearby s F x then
    if mite s F c x then F ^ (1.3 : ℝ) else F ^ (0.7 : ℝ)
  else 1

section

variable {F s : ℝ}

lemma slab_deriv (h : 0 < F) (a b x : ℝ) :
    HasDerivAt (fun y => slab F a (y-b)) (slabRate F a (x-b)) x := by
  have e := ((Real.hasDerivAt_arctan _).comp x
    (((hasDerivAt_id' x).sub_const b).mul_const (F ^ a))).const_mul (2 * F^(-0.1:ℝ))
  unfold slab
  convert e using 1 <;> try rfl
  rw [slabRate, sub_eq_add_neg, Real.rpow_add h]
  rarith

lemma slab_abs (h : 0 < F) (a x : ℝ) :
    |slab F a x| ≤ Real.pi * F ^ (-0.1 : ℝ) := by
  have t : |Real.arctan (x*F^a)| ≤ Real.pi/2 :=
    (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le
  have hp := mul_pos zero_lt_two (Real.rpow_pos_of_pos h (-0.1))
  rw [slab, abs_mul, abs_of_pos hp]
  rarith [hp.le * t]

lemma collar_abs (h : 0 < F) (b : ℝ) (c : Centers) (x : ℝ) :
    |collar F b c x| ≤ 5*Real.pi * F ^ (-0.1 : ℝ) := by
  refine (abs_add_le ..).trans
    ((add_le_add (slab_abs h ..)
      ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun _ _ => slab_abs h ..))).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  rarith

lemma collar_deriv (h : 0 < F) (b : ℝ) (c : Centers) (x : ℝ) :
    HasDerivAt (collar F b c) (rate F b c x) x :=
  (slab_deriv h ..).add (HasDerivAt.fun_sum fun _ _ => slab_deriv h ..)

lemma slab_nonneg (h : 0 < F) (a x : ℝ) : 0 ≤ slabRate F a x :=
  div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg h.le _))
    (add_nonneg zero_le_one (sq_nonneg _))

lemma rate_nonneg (h : 0 < F) (b : ℝ) (c : Centers) (x : ℝ) :
    0 ≤ rate F b c x :=
  add_nonneg (slab_nonneg h ..) (Finset.sum_nonneg fun _ _ => slab_nonneg h ..)

lemma slab_ge (h : 0 < F) (a x : ℝ) (hx : |x| ≤ F ^ (-a)) :
    F ^ (a-0.1) ≤ slabRate F a x := by
  have hp := Real.rpow_pos_of_pos h a
  have hn : |x * F ^ a| ≤ 1 := by
    rw [abs_mul, abs_of_pos hp, ← le_div_iff₀ hp, one_div]
    rwa [← Real.rpow_neg h.le]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hn 2
  rw [sq_abs] at hs
  refine (le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).mpr ?_
  rarith [Real.rpow_nonneg h.le (a-0.1) * hs]

lemma wide (h : 0 < F) (b : ℝ) (c : Centers) (x : ℝ) (hx : |x-b| ≤ F ^ (-0.8:ℝ)) :
    F ^ (0.7:ℝ) ≤ rate F b c x := by
  rw [show (0.7:ℝ)=0.8-0.1 by norm_num]
  exact (slab_ge h _ _ hx).trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => slab_nonneg h ..))

lemma narrow (h : 0 < F) (b : ℝ) (c : Centers) (x : ℝ)
    (i : Fin 4) (hx : |x-c i| ≤ F ^ (-1.4:ℝ)) : F ^ (1.3:ℝ) ≤ rate F b c x := by
  rw [show (1.3:ℝ)=1.4-0.1 by norm_num]
  refine (slab_ge h _ _ hx).trans (le_add_of_nonneg_of_le (slab_nonneg h ..) ?_)
  exact Finset.single_le_sum (f := fun j => slabRate F 1.4 (x-c j))
    (fun _ _ => slab_nonneg h ..) (Finset.mem_univ i)

lemma fee_info (h : 1 ≤ F) (hs : s ≤ 1) (c : Centers) (x : V 4) :
    1 ≤ fee s F c x ∧
      (fee s F c x ≠ 1 →
        (|R s x-0.005| ≤ F ^ (-0.8:ℝ) ∧ |x 3| ≤ F ^ (-0.8:ℝ)) ∧
        fee s F c x ≤ rate F 0.005 c (R s x) ∧
        fee s F c x ≤ rate F 0 0 (x 3)) := by
  have hp := zero_lt_one.trans_le h
  unfold fee
  split
  · rename_i near
    have high (r : ℝ) : s * F^r ≤ F^r :=
      mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) hs
    have y := near.2.trans (high _)
    split
    · rename_i m
      obtain ⟨i,hi⟩ := m.1
      refine ⟨Real.one_le_rpow h (by norm_num), fun _ => ⟨⟨near.1, y⟩,
        narrow hp _ _ _ i hi, narrow hp _ _ _ i ?_⟩⟩
      rw [Pi.zero_apply, sub_zero]
      exact m.2.trans (high _)
    · exact ⟨Real.one_le_rpow h (by norm_num), fun _ => ⟨⟨near.1, y⟩,
        wide hp _ _ _ near.1, wide hp _ _ _ (by rwa [sub_zero])⟩⟩
  · exact ⟨le_rfl, fun e => (e rfl).elim⟩

end

lemma via_norm {E : Type*} [SeminormedAddCommGroup E] {x : Hy E}
    {b : Hy ℝ} (hb : Tiny b) (h : Ev (‖x‖ ≤ b)) : Tiny x :=
  squeeze_zero_norm' h hb.tendsto

lemma tiny_rpow {F : Hy ℝ} (h : Near atTop F) {a : ℝ} (ha : 0 < a) :
    Tiny (F ^ (-a)) :=
  h.map (tendsto_rpow_neg_atTop ha)

lemma collar_note {F i t : Hy ℝ} (h : Near atTop F)
    (b : ℝ) (c : Hy Centers) {f g : Curve} (hf : Der t f g)
    (hi : Strong i) (he : Ev (i ≠ 1 → i ≤ rate F b c (f t))) :
    Note t i (g t) (fun t => collar F b c (f t)) := by
  have hp := h.ev (eventually_gt_atTop 0)
  have d : Ev (HasDerivAt (fun t => collar F b c (f t)) (rate F b c (f t)*g t) t) :=
    (hp.and hf).mono fun h => (collar_deriv h.1 ..).comp _ h.2
  refine ⟨d.mono (fun h => h.differentiableAt.hasDerivAt), ?_, fun a ha => pay_of hi ?_ ?_⟩
  · refine via_norm ((Limited.const (5*Real.pi)).mulTiny
      (tiny_rpow h (a := 0.1) (by norm_num))) ?_
    filter_upwards [hp] with j hp
    exact collar_abs hp ..
  · filter_upwards [ha.pos,d,hp] with j ha d hp
    rw [d.deriv, mul_left_comm]
    exact mul_nonneg (rate_nonneg hp ..) ha.le
  · intro hne
    refine ha.mono ?_
    filter_upwards [ev_not.mpr hne,he,ha.pos,d,hi.pos] with j hn he ha d hi
    rw [d.deriv, le_div_iff₀ hi, mul_left_comm a (rate ..), mul_comm _ i]
    exact mul_le_mul_of_nonneg_right (he hn) ha.le

set_option genSizeOf false
set_option genInjectivity false

/-! ### A single instant

`w`: velocity at a point `y` of phase space. Compare after normalizing
momentum: `speed` is the rescaled phase velocity, `ray` is the actual
rescaled characteristic vector field. These are close to one another
by assumption. `err`: rescaled velocity minus the **model** vector field.
-/

structure Sample where
  s : ℝ
  F : ℝ
  c : Centers
  g : Field4
  y : Pt
  w : Pt

structure Test (m : Sample) : Prop where
  pos : 0 < m.s
  le : m.s ≤ 1
  high : 1 ≤ m.F
  band : m.y.1 ∈ Band
  nz : m.y.2 ≠ 0
  cd : ContDiffAt ℝ 2 m.g m.y.1
  bounds : Bounds m.s m.F m.c m.g m.y.1
  x : ‖m.w.1 - (flow m.g m.y).1‖ ≤ m.s ^ 2
  p : ‖m.w.2 - (flow m.g m.y).2‖ ≤ m.s ^ 2 * rad m.y.2

namespace Sample

variable (m : Sample)

def i := fee m.s m.F m.c m.y.1
def tiny := m.F ^ (-0.01:ℝ)
def res := residue m.s m.g
def dr := fderiv ℝ m.res m.y.1
def diff := m.g - Kerr.bl (spin m.s)
def unit := (rad m.y.2)⁻¹
def q := plaque m.unit m.y
def pack := Moon.pack m.s m.unit m.g m.y
def speed := plaque m.unit m.w
def ray := plaque m.unit (flow m.g m.y)
def err := m.speed - model m.s m.q

end Sample

lemma band_info {x : V 4} (h : x ∈ Band) : 2 < srad x ∧ srad x ≤ 4 := by
  change |rad (sp x)-3| ≤ 0.1 at h
  obtain ⟨a,b⟩ := abs_le.mp h
  unfold srad
  constructor <;> linarith only [a,b]

lemma radial_jet {x : V 4} (h : x ∈ Band)
    {L : V 4 →L[ℝ] M} {b : ℝ} (hb : ∀ j, ‖L (Pi.single j 1)‖ ≤ b) :
    ‖L (tx 0 (sp x))‖ ≤ 16*b := by
  let p := tx 0 (sp x)
  have hp : ‖p‖ ≤ 4 := by
    rw [norm_tx, norm_zero]
    exact max_le (by norm_num) ((norm_le_rad _).trans (band_info h).2)
  change ‖L p‖ ≤ _
  rw [← Finset.univ_sum_single p, map_sum]
  refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ (4*b) ?_).trans ?_)
  · intro j _
    have e : Pi.single j (p j) = (p j) • (Pi.single j 1 : V 4) := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [e, map_smul, norm_smul]
    exact mul_le_mul ((norm_le_pi_norm p j).trans hp) (hb j)
      (norm_nonneg _) (by norm_num)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    rarith

namespace Test

variable {m : Sample} (h : Test m)
include h

lemma fp : 0 < m.F := zero_lt_one.trans_le h.high
lemma ip : 1 ≤ m.i := (fee_info h.high h.le ..).1
lemma tp : 0 < m.tiny := Real.rpow_pos_of_pos h.fp _
lemma pp : 0 < rad m.y.2 := rad_pos_iff.mpr h.nz
lemma up : 0 < m.unit := inv_pos.mpr h.pp

lemma qunit : rad m.q.2 = 1 := rad_dir h.nz

lemma good : Good m.q :=
  ⟨(band_info h.band).1,
    rad_pos_iff.mp (by rw [h.qunit]; exact zero_lt_one)⟩

lemma smooth : DifferentiableAt ℝ m.res m.y.1 :=
  ((contDiffAt_const (c := m.s⁻¹)).smul (h.cd.sub
    ((Calc.cd_bl _ (band_info h.band).1 (spin m.s)).comp m.y.1
      (contDiffAt_const.prodMk contDiffAt_id)))).differentiableAt (by decide)

lemma scale : m.s / m.F^(0.01:ℝ) = m.s * m.tiny := by
  rw [Sample.tiny, Real.rpow_neg h.fp.le, div_eq_mul_inv]

lemma res : ‖m.res m.y.1‖ ≤ m.tiny := by
  rw [Sample.res, residue, norm_smul, Real.norm_of_nonneg (inv_pos.mpr h.pos).le,
    inv_mul_le_iff₀ h.pos, ← h.scale]
  exact h.bounds.1

lemma fit {a b : ℝ} (hab : a ≤ b + -0.01) :
    m.F ^ a ≤ m.F ^ b * m.tiny := by
  rw [Sample.tiny, ← Real.rpow_add h.fp]
  exact Real.rpow_le_rpow_of_exponent_le h.high hab

lemma fees :
    let L := fderiv ℝ m.diff m.y.1
    (∀ j, ‖L (Pi.single j 1)‖ ≤ m.i * m.tiny) ∧
    ‖L (tx 0 (sp m.y.1))‖ ≤ 16*(m.s * (m.i * m.tiny)) := by
  intro L
  have easy (i : ℝ) (hi : 0 < i)
      (hL : ∀ j, ‖L (Pi.single j 1)‖ ≤ m.s * (i * m.tiny)) :
      (∀ j, ‖L (Pi.single j 1)‖ ≤ i * m.tiny) ∧
      ‖L (tx 0 (sp m.y.1))‖ ≤ 16*(m.s * (i * m.tiny)) :=
    ⟨fun j => (hL j).trans (mul_le_of_le_one_left (mul_pos hi h.tp).le h.le),
      radial_jet h.band hL⟩
  rw [Sample.i, fee]
  split
  · rename_i n
    split
    · rename_i i
      obtain ⟨a,b⟩ := h.bounds.2.2.2 i
      refine ⟨fun j => (a j).trans (h.fit (by norm_num)), b.trans ?_⟩
      have he := mul_le_mul_of_nonneg_left
        (h.fit (a := 0.6) (b := 1.3) (by norm_num)) h.pos.le
      exact he.trans (le_mul_of_one_le_left
        (mul_pos h.pos (mul_pos (Real.rpow_pos_of_pos h.fp _) h.tp)).le (by norm_num))
    · rename_i i
      exact easy _ (Real.rpow_pos_of_pos h.fp _) fun j =>
        (h.bounds.2.2.1 n i j).trans
          (mul_le_mul_of_nonneg_left (h.fit (by norm_num)) h.pos.le)
  · rename_i n
    apply easy _ zero_lt_one
    rw [one_mul, ← h.scale]
    exact h.bounds.2.1 n

omit h in
lemma dr_apply (m : Sample) (w : V 4) :
    m.dr w = m.s⁻¹ • fderiv ℝ m.diff m.y.1 w := by
  change fderiv ℝ (m.s⁻¹ • m.diff) _ _ = _
  rw [fderiv_const_smul_field]
  rfl

lemma ax_fee (j : Fin 3) :
    ‖m.dr (tx 0 ((m.s/m.i) • Pi.single j 1))‖ ≤ m.tiny := by
  rw [← mul_zero (m.s/m.i), tx_smul, tx_single_succ, dr_apply, map_smul, smul_smul,
    div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ h.pos.ne', one_mul, norm_smul]
  have hi := zero_lt_one.trans_le h.ip
  rw [Real.norm_of_nonneg (inv_pos.mpr hi).le, inv_mul_le_iff₀ hi]
  exact h.fees.1 _

lemma rad_fee :
    ‖m.dr (tx 0 (m.i⁻¹ • m.q.1))‖ ≤ 16 * m.tiny := by
  have hi := zero_lt_one.trans_le h.ip
  rw [← mul_zero m.i⁻¹, tx_smul, map_smul, dr_apply, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr h.pos).le, Real.norm_of_nonneg (inv_pos.mpr hi).le,
    inv_mul_le_iff₀ hi, inv_mul_le_iff₀ h.pos]
  exact h.fees.2.trans (by rarith)

lemma slip : ‖m.speed - m.ray‖ ≤ m.s ^ 2 := by
  rw [Prod.norm_def, max_le_iff]
  constructor
  · exact le_trans (norm_sp_le (m.w.1 - (flow m.g m.y).1)) h.x
  · change ‖m.unit • m.w.2 - m.unit • (flow m.g m.y).2‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg h.up.le, Sample.unit, inv_mul_le_iff₀ h.pp,
      mul_comm]
    exact h.p

end Test

/-! ## Infinitesimal point estimates -/

structure Limit (m : Hy Sample) (q : Pair) : Prop where
  test : Ev (Test m)
  s : Tiny m.s
  fast : Near atTop m.F
  nq : Near (𝓝 q) m.q
  good : Good q
  norm : rad q.2 = 1

lemma exists_limit {m : Hy Sample} (ht : Ev (Test m)) (hs : Tiny m.s)
    (hf : Near atTop m.F) : ∃ q, Limit m q := by
  obtain ⟨q,nq⟩ := exists_near_of_norm_le (show Ev (‖m.q‖ ≤ 4) from
    ht.mono fun h => by
      rw [Prod.norm_def]
      exact max_le ((norm_le_rad _).trans (band_info h.band).2)
        ((norm_le_rad _).trans (by rw [h.qunit]; norm_num)))
  have hr := nq.map_nhds continuous_r.continuousAt
  have hr' := (hr.sub (Near.const 3)).norm.le (.const 0.1) (ht.mono fun h => h.band)
  have hp := (nq.snd.map_nhds continuous_rad.continuousAt).eq_of_const
    (ht.mono fun h => h.qunit)
  exact ⟨q,ht,hs,hf,nq,⟨(by linarith only [(abs_le.mp hr').1]),
    rad_pos_iff.mp (by rw [hp]; exact zero_lt_one)⟩,hp⟩

variable {m : Hy Sample} {q : Pair}

/-- A limited factor applied to an infinitesimal. -/
lemma Limited.smulTiny {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy ℝ} {y : Hy E} (hx : Limited x) (hy : Tiny y) :
    Tiny (x • y) := by
  obtain ⟨_,h⟩ := hx
  have a := h.smul hy
  rwa [smul_zero] at a

lemma near_dot {x y : Hy (V 3)} {a b : V 3} (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y) :
    Near (𝓝 (a ⬝ᵥ b)) (x ⬝ᵥ y) :=
  (hx.prodMk hy).map_nhds
    ((contDiff_fst.dotProduct contDiff_snd).of_le (le_refl 0)).continuous.continuousAt

lemma tiny_dot {x y : Hy (V 3)} {a : V 3} (hx : Near (𝓝 a) x) (hy : Tiny y) :
    Tiny (x ⬝ᵥ y) := by
  have e := near_dot hx hy
  rwa [dotProduct_zero] at e

namespace Limit

variable (h : Limit m q)
include h

lemma cost : Strong m.i := ⟨_,zero_lt_one,h.test.mono fun h => h.ip⟩

lemma tiny : Tiny m.tiny := tiny_rpow h.fast (by norm_num)

lemma pack : Near (𝓝 ((0,q,0) : Data)) m.pack :=
  h.s.prodMk (h.nq.prodMk (via_norm h.tiny (h.test.mono fun h => h.res)))

lemma valid : Ev (Valid m.s m.unit m.g m.y) := by
  have d := h.pack.ev (h.good.cd_tail.eventually (by decide))
  filter_upwards [h.test,d] with i h d
  exact ⟨h.pos.ne',h.up,h.good,h.smooth,d.differentiableAt one_ne_zero⟩

lemma dt_flat {w : Pair} {v : Hy Data} (hv : Near (𝓝 (0,w,0)) v) :
    Tiny (fderiv ℝ tail m.pack v) := by
  have d := h.pack.map_nhds (h.good.cd_tail.continuousAt_fderiv one_ne_zero)
  have e := d.clm_apply hv
  rwa [h.good.tail_flat] at e

lemma slip : Tiny (m.s⁻¹ • (m.speed - m.ray)) := by
  refine via_norm h.s ?_
  filter_upwards [h.test] with i h
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr h.pos).le, inv_mul_le_iff₀ h.pos, ← sq]
  exact h.slip

lemma move : Tiny (m.s⁻¹ • m.err.1) := by
  have v : Tiny (m.s⁻¹ • (m.ray.1 - (model m.s m.q).1)) := by
    apply near_pi.mpr
    intro j
    refine (h.dt_flat (Near.const (0,(0,Pi.single j 1),0))).congr ?_
    filter_upwards [h.valid] with i d
    rw [Pi.smul_apply, smul_eq_mul]
    unfold Sample.pack Sample.ray Sample.q
    rw [d.velocity, inv_mul_cancel_left₀ d.ne]
  have p : Tiny (m.s⁻¹ • (m.speed.1 - m.ray.1)) := h.slip.fst
  refine (p.plus v).congr ?_
  exact .of_forall (by intro; rw [← smul_add, sub_add_sub_cancel]; rfl)

lemma kick {w : Hy (V 3)} {a : V 3} (hw : Near (𝓝 a) w)
    (hd : Tiny (m.dr (tx 0 w))) : Tiny ((w ⬝ᵥ m.err.2) / m.s) := by
  have slip : Tiny (m.s⁻¹ • (m.speed.2-m.ray.2)) := h.slip.snd
  have d := h.dt_flat ((Near.const 0).prodMk ((hw.prodMk (.const 0)).prodMk hd))
  refine ((tiny_dot hw slip).minus d).congr ?_
  filter_upwards [h.valid] with i hv
  have e : m.err.2 = (m.speed.2-m.ray.2) +
      ((plaque m.unit (flow m.g m.y)).2 - (model m.s (plaque m.unit m.y)).2) := by
    unfold Sample.ray
    rw [sub_add_sub_cancel]
    rfl
  rw [e, dotProduct_add, hv.momentum, add_div, neg_div, mul_div_cancel_left₀ _ hv.ne,
    dotProduct_smul, smul_eq_mul, div_eq_inv_mul]
  rfl

lemma kick_small : Tiny (m.i⁻¹ • m.err.2) := by
  apply near_pi.mpr
  intro j
  have c : Tiny (m.s/m.i) :=
    (h.s.mulLimited h.cost.limitedInv).congr (.of_forall (div_eq_mul_inv ..).symm)
  refine (h.kick (c.smul (Near.const (Pi.single j 1)))
    (via_norm h.tiny (h.test.mono fun h => h.ax_fee _))).congr ?_
  filter_upwards [h.test] with i h
  rw [smul_dotProduct, single_dotProduct, one_mul, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, div_eq_mul_inv m.s, mul_assoc,
    mul_div_cancel_left₀ _ h.pos.ne']

lemma kick_radial : Tiny ((m.q.1 ⬝ᵥ (m.i⁻¹ • m.err.2))/m.s) := by
  obtain ⟨_,c⟩ := h.cost.limitedInv
  refine (h.kick (c.smul h.nq.fst)
    (via_norm ((Limited.const 16).mulTiny h.tiny) (h.test.mono fun h => h.rad_fee))).congr ?_
  exact .of_forall (by intro; rw [smul_dotProduct, dotProduct_smul])

lemma move_small : Tiny m.err.1 :=
  (h.s.limited.smulTiny h.move).congr (h.test.mono fun h => smul_inv_smul₀ h.pos.ne' _)

lemma err : Tiny (m.i⁻¹ • m.err) :=
  (h.cost.limitedInv.smulTiny h.move_small).prodMk h.kick_small

/-! ### Compact coefficients -/

lemma obs {w : ℝ → Pair → ℝ}
    (hw : ContDiffAt ℝ 0 (Function.uncurry w) (0,q)) :
    Near (𝓝 (w 0 q)) (w m.s m.q) :=
  (h.s.prodMk h.nq).map_nhds hw.continuousAt

lemma hamN : Near (𝓝 (base q)) (ham m.s m.q) := by
  rw [← ham_zero]
  exact h.obs (h.good.cd_ham 0)

lemma hne : ham 0 q ≠ 0 := by rw [ham_zero]; exact h.good.bp.ne'

lemma ham_ne : Ev (ham m.s m.q ≠ 0) :=
  h.hamN.ev_ne (.const 0) h.good.bp.ne'

lemma incN : Near (𝓝 (inc 0 q)) (inc m.s m.q) := h.obs (h.good.cd_inc h.hne)
lemma vertN : Near (𝓝 (vert 0 q)) (vert m.s m.q) := h.obs (h.good.cd_vert h.hne)

lemma modelN : Near (𝓝 (model 0 q)) (model m.s m.q) :=
  (h.s.prodMk h.nq).map_nhds (h.good.cont_model 0)

lemma radius : Near (𝓝 (r q)) (r m.q) :=
  h.nq.map_nhds continuous_r.continuousAt

lemma facB : Firm (fac m.s m.q) := by
  refine Firm.of (h.obs (h.good.cd_fac h.hne)) ?_
  rw [fac, ham_zero]
  exact div_pos h.good.stretch_pos h.good.bp

lemma shapeN : Near (𝓝 (shape (r q))) (shape (r m.q)) :=
  h.radius.map_nhds ((cd_shape (k := 0) h.good.rp).continuousAt)

lemma shapeD : Near (𝓝 (deriv shape (r q))) (deriv shape (r m.q)) :=
  (h.radius.map_nhds ((cd_shape h.good.rp).continuousAt_fderiv one_ne_zero)).clm_apply
    (.const 1)

lemma factor :
    Near (𝓝 1) (1 + m.s * deriv shape (r m.q) * inc m.s m.q) := by
  have e := (Near.const 1).add ((h.s.mul h.shapeD).mul h.incN)
  rwa [zero_mul, zero_mul, add_zero] at e

lemma viewport : Near (𝓝 (model 0 q).1) m.speed.1 := by
  have e := h.modelN.fst.add h.move_small
  rw [add_zero] at e
  exact e.congr (.of_forall (add_sub_cancel ..))

lemma obs_deriv {w : ℝ → Pair → ℝ}
    (hw : ContDiffAt ℝ 1 (Function.uncurry w) (0,q)) :
    Near (𝓝 (fderiv ℝ (w 0) q)) (fderiv ℝ (w m.s) m.q) := by
  have a : ContDiffAt ℝ 1
      (Function.uncurry (fun p : ℝ × Pair => w p.1)) ((0,q),q) :=
    hw.comp ((0,q),q) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (h.s.prodMk h.nq).map_nhds
    (a.fderiv (m := 0) contDiffAt_snd (by decide)).continuousAt

lemma obs_err {w : ℝ → Pair → ℝ}
    (hw : ContDiffAt ℝ 1 (Function.uncurry w) (0,q)) :
    Tiny (fderiv ℝ (w m.s) m.q (m.i⁻¹ • m.err)) := by
  have e := (h.obs_deriv hw).clm_apply h.err
  rwa [map_zero] at e

lemma fN : Near (𝓝 (f (r q))) (f (r m.q)) :=
  h.nq.map_nhds ((h.good.cd_f (k := 0)).continuousAt)
lemma stretchN : Near (𝓝 (stretch q)) (stretch m.q) :=
  h.nq.map_nhds ((h.good.cd_stretch (k := 0)).continuousAt)

lemma kzB : Firm (kz m.s m.q) := by
  have b := h.nq.map_nhds ((h.good.cd_base (k := 0)).continuousAt)
  have d := mul_pos (mul_pos h.good.rp h.good.bp) h.good.stretch_pos
  exact Firm.of (((h.fN.pow 2).mul h.hamN).div
      ((h.radius.mul b).mul h.stretchN) d.ne')
    (div_pos (mul_pos (pow_pos h.good.fp _) h.good.bp) d)

lemma kuB : Firm (ku m.s m.q) :=
  let a := Firm.of h.factor zero_lt_one
  ⟨a.limited.mul h.kzB.limited, a.high.mul h.kzB.high⟩

lemma kvB : Firm (kv m.q) :=
  Firm.of (h.stretchN.div (h.radius.mul h.fN) (mul_pos h.good.rp h.good.fp).ne')
    (div_pos h.good.stretch_pos (mul_pos h.good.rp h.good.fp))

/-! ### Dynamics -/

omit h in
lemma speed_fee {w : ℝ → Pair → ℝ} {r : Hy ℝ}
    (he : Tiny (fderiv ℝ (w m.s) m.q (m.i⁻¹ • m.err)))
    (hm : Ev (fderiv ℝ (w m.s) m.q (model m.s m.q) = r)) :
    Tiny ((fderiv ℝ (w m.s) m.q m.speed-r)/m.i) :=
  he.congr (hm.mono fun e => by
    rw [Sample.err, map_smul, map_sub, e, smul_eq_mul, div_eq_inv_mul])

lemma z_err : Tiny (fderiv ℝ (z m.s) m.q m.err) := by
  have d := h.radius.inv h.good.rp.ne'
  refine ((tiny_dot h.nq.fst h.move).mulLimited ⟨_,d⟩).congr ?_
  filter_upwards [h.test] with i h
  rw [(h.good.tan_z m.s m.err).eq, dotProduct_smul, smul_eq_mul]
  rarith

lemma z_speed : Tiny (fderiv ℝ (z m.s) m.q m.speed - kz m.s m.q * v m.s m.q) := by
  refine h.z_err.congr ?_
  filter_upwards [h.test,h.ham_ne] with i h he
  rw [Sample.err,map_sub,h.good.model_z he]

lemma u_speed : Tiny ((fderiv ℝ (u m.s) m.q m.speed - ku m.s m.q * v m.s m.q) / m.i) := by
  apply speed_fee
  · have a := (show Limited _ from ⟨_,h.factor⟩).mulTiny (h.cost.limitedInv.mulTiny h.z_err)
    have b := (show Limited _ from ⟨_,h.shapeN⟩).mulTiny (h.obs_err (h.good.cd_inc h.hne))
    refine (a.plus b).congr ?_
    filter_upwards [h.test,h.ham_ne] with i h he
    rw [(h.good.tan_u h.pos.ne' he ..).eq, map_smul (fderiv ℝ (z m.s) m.q), smul_eq_mul]
  · exact (h.test.and h.ham_ne).mono fun h => h.1.good.model_u h.1.pos.ne' h.2

lemma Dscaled :
    Ev (D m.q / m.s = (fac m.s m.q)⁻¹ * v m.s m.q) := by
  filter_upwards [h.facB.high.pos] with i hp
  rw [v_eq, mul_div_assoc, inv_mul_cancel_left₀ hp.ne']

lemma v_speed (hv : Limited (v m.s m.q)) :
    Tiny ((fderiv ℝ (v m.s) m.q m.speed - kv m.q * u m.s m.q) / m.i) := by
  have d := (h.facB.high.limitedInv.mul hv).congr (h.Dscaled.mono fun e => e.symm)
  apply speed_fee
  · have a := (h.obs_err (h.good.cd_fac h.hne)).mulLimited d
    have b := h.cost.limitedInv.mulTiny (tiny_dot h.nq.snd h.move)
    refine (a.plus (h.facB.limited.mulTiny (b.plus h.kick_radial))).congr ?_
    filter_upwards [h.test,h.ham_ne] with i h he
    rw [(h.good.tan_v he ..).eq, add_div, Prod.smul_fst, Prod.smul_snd, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, smul_eq_mul, dotProduct_comm m.q.2]
    rarith
  · exact (h.test.and h.ham_ne).mono fun h => h.1.good.model_v h.1.pos.ne' h.2

lemma vert_speed : Limited (fderiv ℝ (vert m.s) m.q m.speed / m.i) := by
  have cd := h.good.cd_vert (k := 1) h.hne
  have a := (h.obs_deriv cd).clm_apply h.modelN
  refine ((h.cost.limitedInv.mul ⟨_,a⟩).add (h.obs_err cd).limited).congr ?_
  exact .of_forall (by intro; rw [map_smul, smul_eq_mul, ← mul_add, ← map_add,
    Sample.err, add_sub_cancel, div_eq_inv_mul])

lemma Dsmall (hv : Tiny (v m.s m.q)) : Tiny (D m.q / m.s) :=
  (h.facB.high.limitedInv.mulTiny hv).congr (h.Dscaled.mono fun e => e.symm)

lemma tangent (hv : Tiny (v m.s m.q)) : D q = 0 := by
  refine (h.nq.map_nhds ((cd_D (k := 0)).continuous.continuousAt)).unique ?_
  exact ((h.Dsmall hv).mulLimited h.s.limited).congr
    (h.test.mono fun h => div_mul_cancel₀ _ h.pos.ne')

lemma height_speed (hv : Tiny (v m.s m.q)) :
    Tiny (m.speed.1 2 - f (r m.q)*vert m.s m.q) := by
  have e : (model 0 q).1 2 = f (r q)*vert 0 q := by
    have e := h.good.velocity 0 (Pi.single 2 1)
    rw [single_dotProduct, single_dotProduct, h.tangent hv, zero_div, mul_zero, zero_mul,
      sub_zero, frame, mul_zero, zero_div, zero_mul, add_zero, one_mul, one_mul] at e
    rw [vert, ham_zero, e]
    rarith
  have a := (h.viewport.apply 2).sub (h.fN.mul h.vertN)
  rwa [e,sub_self] at a

/-! ### Matching the tests -/

lemma pitchN : Near (𝓝 (-(J q) / r q)) (pitch m.y) := by
  refine (((h.nq.map_nhds ((cd_J (k := 0)).continuous.continuousAt)).neg).div
    h.radius h.good.rp.ne').congr ?_
  refine .of_forall ?_
  intro
  rw [Sample.q, plaque_J, Sample.unit, pitch]
  dsimp only [r,plaque]
  rw [div_eq_mul_inv _ (_ * _), mul_inv]
  rarith

lemma match_u (hv : Tiny (v m.s m.q)) (hu : Tiny (u m.s m.q)) :
    Tiny (z m.s m.q - pitch m.y) := by
  have nz : Near (𝓝 (0 - shape (r q) * inc 0 q)) (z m.s m.q) :=
    (hu.sub (h.shapeN.mul h.incN)).congr (.of_forall (add_sub_cancel_right ..))
  have hr : r q = 3 := by
    have e := (Near.const 3).add (nz.mul h.s)
    rw [mul_zero,add_zero] at e
    exact h.radius.eq_of_eq e (h.test.mono fun h => by
      rw [z, div_mul_cancel₀ _ h.pos.ne', add_sub_cancel])
  have hb : base q = √3 / 3 := by
    apply (sq_eq_sq₀ h.good.bp.le (by positivity)).mp
    rw [h.good.sq, normSq, h.tangent hv, ← rad_sq, h.norm, hr, f,
      div_pow (Real.sqrt ..), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have e : 0 - shape (r q) * inc 0 q = -(J q) / r q := by
    rw [shape, inc, ham_zero, hr, hb]
    field_simp
    ring
  have t := nz.sub h.pitchN
  rwa [e,sub_self] at t

lemma equatorial (hv : Tiny (v m.s m.q)) (hx : Tiny (m.q.1 2))
    (hp : Tiny (vert m.s m.q)) :
    Tiny (1 - |pitch m.y|) := by
  have x0 := (h.nq.fst.apply 2).unique hx
  have p0 : q.2 2 = 0 :=
    (div_eq_zero_iff.mp (h.vertN.unique hp)).resolve_right h.hne
  have e : (J q)^2 + D q^2 = (r q)^2 * rad q.2^2 := by
    rw [J,turn_dot, D, r, rad_sq, rad_sq]
    simp only [dotProduct, Fin.sum_univ_three,x0,p0]
    rarith
  rw [h.tangent hv, h.norm, one_pow, mul_one, pow_two (0:ℝ), mul_zero,add_zero] at e
  have j : |J q| = r q := by
    rw [← sq_eq_sq₀ (abs_nonneg _) h.good.rp.le, sq_abs, e]
  have a := (Near.const 1).sub h.pitchN.norm
  rwa [Real.norm_eq_abs, abs_div, abs_neg, j, abs_of_pos h.good.rp, div_self h.good.rp.ne',
    sub_self] at a

lemma captured (hv : Tiny (v m.s m.q))
    (hx : Tiny (u m.s m.q) ∨
      (Tiny (z m.s m.q - 0.005) ∧ Tiny (m.q.1 2) ∧ Tiny (vert m.s m.q)))
    {η : ℝ} (hη : 0 < η) : Ev (Sky.Photon.Cone m.s η m.y) := by
  have nr : Tiny (radial m.y / m.s) := by
    refine ((h.Dsmall hv).mulLimited ⟨_,h.radius.inv h.good.rp.ne'⟩).congr ?_
    refine .of_forall ?_
    intro
    rw [Sample.q, plaque_D, Sample.unit, radial]
    dsimp only [r,plaque]
    rw [div_eq_mul_inv _ (_ * _), mul_inv]
    rarith
  have small {x : Hy ℝ} (e : Tiny x) : Ev (|x| ≤ η) :=
    (e.norm.ev (gt_mem_nhds (by rwa [norm_zero]))).mono fun h => h.le
  have nr' : Ev (|radial m.y| / m.s ≤ η) := by
    filter_upwards [h.test,small nr] with i h n
    rwa [abs_div,abs_of_pos h.pos] at n
  rcases hx with hu | ⟨hz,x,p⟩
  · filter_upwards [h.test,nr',small (h.match_u hv hu)] with i h r w
    exact ⟨h.nz,max_le r (min_le_of_left_le w)⟩
  · filter_upwards [h.test,nr',small hz,small (h.equatorial hv x p)] with i h r hz e
    rw [show (0.005:ℝ) = 1 / 200 by norm_num] at hz
    exact ⟨h.nz,max_le r (min_le_of_right_le (max_le hz ((abs_le.mp e).2)))⟩

end Limit

/-! ## A full run -/

structure Problem where
  s : ℝ
  F : ℝ
  c : Centers
  g : Field4
  path : ℝ → Pt

namespace Problem

variable (p : Problem)

def T := (p.s^2)⁻¹
def atTime (t : ℝ) : Sample :=
  ⟨p.s,p.F,p.c,p.g,p.path t,deriv p.path t⟩

def Passes (t : ℝ) :=
  Test (p.atTime t) ∧ HasDerivAt p.path (deriv p.path t) t

def read (f : Pair → ℝ) (t : ℝ) := f (p.atTime t).q

variable {p} {t : ℝ}

lemma read_deriv (h : p.Passes t) (f : Pair → ℝ) {r : ℝ}
    (hf : HasTan (p.atTime t).q (p.atTime t).speed f r)
    (hom : ∀ (y : Pt) (c : ℝ), 0 < c → f (plaque c y) = f (plaque 1 y)) :
    HasDerivAt (p.read f) r t := by
  let c := (p.atTime t).unit
  have a := (tan_plaque c (p.path t) (deriv p.path t)).comp hf
  have d := a.diff.hasFDerivAt.comp_hasDerivAt t h.2
  rw [a.eq] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [h.2.continuousAt.snd.eventually_ne (show (p.path t).2 ≠ 0 from h.1.nz)]
    with s hs
  exact (hom _ _ (inv_pos.mpr (rad_pos_iff.mpr hs))).trans (hom _ _ h.1.up).symm

end Problem

def Problem.run (p : Hy Problem) : Run where
  T := p.T
  z := p.read (z p.s)
  u := p.read (u p.s)
  v := p.read (v p.s)
  height := p.read (fun x => x.1 2)
  vert := p.read (vert p.s)
  cost := fun t => (p.atTime t).i
  radial := fun t => collar p.F 0.005 p.c (p.read (z p.s) t)
  vertical := fun t => collar p.F 0 0 (p.read (fun x => x.1 2) t)

variable {p : Hy Problem} {t : Hy ℝ}

open Problem

lemma read_area (hp : Ev (p.Passes t))
    (f : Hy (Pair → ℝ))
    (hf : Ev (DifferentiableAt ℝ f (p.atTime t).q))
    (hom : Ev (∀ (y : Pt) (c : ℝ), 0 < c → f (plaque c y) = f (plaque 1 y))) :
    Der t (p.read f) (deriv (p.read f)) ∧
      Ev (fderiv ℝ f (p.atTime t).q (p.atTime t).speed = deriv (p.read f) t) := by
  rw [Der, ← ev_and]
  filter_upwards [hp,hf,hom] with i hp hf hom
  have d := read_deriv hp f (.of_diff hf) hom
  exact ⟨d.differentiableAt.hasDerivAt,d.deriv.symm⟩

lemma Limit.slab (h : Limit m q) :
    Ev (m.i ≠ 1 →
      (|z m.s m.q - 0.005| ≤ m.F ^ (-0.8:ℝ) ∧ |m.q.1 2| ≤ m.F ^ (-0.8:ℝ)) ∧
      m.i ≤ rate m.F 0.005 m.c (z m.s m.q) ∧
      m.i ≤ rate m.F 0 0 (m.q.1 2)) :=
  h.test.mono fun h => (fee_info h.high h.le ..).2

lemma Limit.near (h : Limit m q) (hn : ¬Ev (m.i = 1)) :
    Tiny (z m.s m.q - 0.005) ∧ Tiny (m.q.1 2) := by
  have e := (ev_imp.mp h.slab (ev_not.mpr hn)).left
  have b := tiny_rpow h.fast (a := 0.8) (by norm_num)
  exact ⟨via_norm b e.left, via_norm b e.right⟩

lemma Limit.band (h : Limit m q) : Tiny (z m.s m.q / (m.s ^ 2)⁻¹) := by
  refine ((show Limited _ from ⟨_,h.radius.sub (.const 3)⟩).mulTiny h.s).congr ?_
  filter_upwards [h.test] with i h
  rw [z, div_inv_eq_mul, sq, ← mul_assoc, div_mul_cancel₀ _ h.pos.ne']

lemma Limit.foot (h : Limit (p.atTime t) q) (hp : Ev (p.Passes t)) : Step (run p) t := by
  have a := h.test.and h.ham_ne
  have Z := read_area hp (z p.s)
    (h.test.mono fun h => (h.good.tan_z _ 0).diff) (.of_forall fun _ _ _ => rfl)
  have U := read_area hp (u p.s)
    (a.mono fun h => (h.1.good.tan_u h.1.pos.ne' h.2 0).diff)
    (.of_forall fun _ _ hc => plaque_u _ _ hc)
  have V := read_area hp (v p.s)
    (a.mono fun h => (h.1.good.tan_v h.2 0).diff)
    (.of_forall fun _ _ hc => plaque_v _ _ hc)
  have P := read_area hp (vert p.s)
    (a.mono fun h => (((HasTan.id _ 0).snd.eval 2).div
      (h.1.good.tan_ham _ 0) h.2).diff)
    (.of_forall fun _ _ hc => plaque_vert _ _ hc)
  have d : Ev (HasDerivAt (run p).height ((p.atTime t).speed.1 2) t) :=
    hp.mono fun hp => read_deriv hp _ ((HasTan.id ..).fst.eval 2) (fun _ _ _ => rfl)
  have hd : Der t (run p).height (run p).dh :=
    d.mono fun d => d.differentiableAt.hasDerivAt
  refine ⟨Z.1,U.1,V.1,hd,P.1,h.band,h.cost, ⟨_,h.kzB,?_⟩, ⟨_,h.kuB,?_⟩,
    fun hv => ⟨_,h.kvB,?_⟩, h.near, ?_, ?_, fun hv =>
      ⟨_, Firm.of h.fN h.good.fp, ?_⟩, ?_, ?_⟩
  · exact h.z_speed.congr (Z.2.mono fun e => congrArg (· - _) e)
  · exact h.u_speed.congr (U.2.mono fun e => congrArg (fun x => (x-_)/_) e)
  · exact (h.v_speed hv).congr (V.2.mono fun e => congrArg (fun x => (x-_)/_) e)
  · exact ⟨_,(h.viewport.apply 2).congr (d.mono fun d => d.deriv.symm)⟩
  · exact h.vert_speed.congr (P.2.mono fun e => congrArg (· / _) e)
  · exact (h.height_speed hv).congr (d.mono fun d => congrArg (· - _) d.deriv.symm)
  · exact collar_note h.fast 0.005 p.c Z.1 h.cost (h.slab.mono fun e n => (e n).2.1)
  · exact collar_note h.fast 0 0 hd h.cost (h.slab.mono fun e n => (e n).2.2)

lemma theorem_hy (hs : Tiny p.s) (hf : Near atTop p.F)
    (hp : Ev (∀ t : ℝ, |t| ≤ 1+p.T → p.Passes t))
    {η : ℝ} (hη : 0 < η) :
    Ev (Sky.Photon.Cone p.s η (p.path 0)) := by
  have p0 := ev_imp.mp (hp.all 0) (show Ev (|0| ≤ 1+p.T) from
    .of_forall (by intro; unfold Problem.T; rw [abs_zero]; positivity))
  have H : Saddle (run p) := by
    constructor
    · exact p0.mono fun h => inv_pos.mpr (sq_pos_of_pos h.1.pos)
    intro t ht
    have e := ev_imp.mp (hp.all t) ht
    obtain ⟨_,h⟩ := exists_limit (e.mono fun h => h.1) hs hf
    exact h.foot e
  obtain ⟨_,h⟩ := exists_limit (p0.mono fun h => h.1) hs hf
  exact h.captured H.capture.1 H.capture.2 hη

def Uniform (δ η : ℝ) :=
  ∀ p : Problem, δ⁻¹ ≤ p.F → 0 < p.s → p.s ≤ δ →
    (∀ t : ℝ, |t| ≤ 1+p.T → p.Passes t) → Sky.Photon.Cone p.s η (p.path 0)

lemma eventually_uniform {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] 0, Uniform δ η := by
  refine eventually_iff_near.mpr fun δ hd => ev_forall.mpr fun p =>
    ev_imp.mpr fun hf => ev_imp.mpr fun hs => ev_imp.mpr fun hs' =>
      ev_imp.mpr fun hh => theorem_hy ?_ ?_ hh hη
  · exact (show Tiny δ from hd.of_within).smaller ((hs.mono fun h => h.le).and hs')
  · exact tendsto_atTop_mono' uf hf (hd.map tendsto_inv_nhdsGT_zero)

lemma Uniform.run {δ a F s : ℝ} (h : Uniform δ (a^3))
    (hd : δ ≤ 1) (hf : δ⁻¹ ≤ F) (hs : 0 < s) (hs' : s ≤ δ) :
    captures F s a := by
  have hf' := (one_le_inv₀ (hs.trans_le hs')).mpr hd
  intro c _ g hg η hη
  refine ⟨1+(s^2)⁻¹, by positivity, s^2, by positivity, fun path hp => ?_⟩
  let p : Problem := ⟨s,F,c,g,path⟩
  have ok (t : ℝ) (ht : |t| ≤ 1+p.T) : p.Passes t := by
    obtain ⟨hb,hne,w,dw,_,hx,hy⟩ := hp t ht
    have k := hg _ hb
    rw [← dw.deriv] at hx hy
    exact ⟨⟨hs,hs'.trans hd,hf'.trans hf,hb,hne,k.1,k.2.2,hx,hy⟩,
      dw.differentiableAt.hasDerivAt⟩
  have e := h p hf hs hs' ok
  exact ⟨e.1,e.2.trans hη⟩

/-- Photon ring localization. -/
theorem moonTheory : MoonTheory where
  capture ε he := by
    have he' := half_pos he
    obtain ⟨M,hM⟩ := eventually_atTop.1
      (((tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).eventually
          (gt_mem_nhds he')).and (eventually_gt_atTop 1))
    have e : ∀ᶠ δ in 𝓝[>] 0,
        0 < δ ∧ δ < 1 ∧ M ≤ δ⁻¹ ∧ Uniform δ ((ε/2)^3) :=
      eventually_and.mpr ⟨self_mem_nhdsWithin, eventually_and.mpr
        ⟨mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one), eventually_and.mpr
          ⟨tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop _),
           eventually_uniform (pow_pos he' _)⟩⟩⟩
    obtain ⟨δ,hδ,hd,m,u⟩ := e.exists
    refine ⟨δ,hδ,fun F s hf hs hs' => ?_⟩
    let A := {a | 0 ≤ a ∧ captures F s a}
    have a : ε/2 ∈ A := ⟨he'.le,u.run hd.le hf hs hs'⟩
    obtain ⟨lo,big⟩ := hM F (m.trans hf)
    have hi : sInf A ≤ ε/2 := csInf_le ⟨0,fun _ h => h.1⟩ a
    have nonneg : 0 ≤ sInf A := le_csInf ⟨_,a⟩ (fun _ h => h.1)
    refine ⟨le_add_of_nonneg_right nonneg, (add_le_add lo.le hi).trans
      (add_halves ε).le, ?_⟩
    have lt : sInf A < slow F s :=
      lt_add_of_pos_left _ (inv_pos.mpr (Real.sqrt_pos.mpr (Real.log_pos big)))
    obtain ⟨b,⟨hb,x⟩,blt⟩ := exists_lt_of_csInf_lt ⟨_,a⟩ lt
    exact fun c hc g hg η hη => x c hc g hg η ((pow_le_pow_left₀ hb blt.le _).trans hη)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.Moon.moonTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Moon
