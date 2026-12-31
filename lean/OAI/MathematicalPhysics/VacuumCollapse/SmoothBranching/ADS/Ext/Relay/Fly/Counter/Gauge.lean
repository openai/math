module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Satin

/-!
# Glider flights: launch gauge

We build the table of spacetime locations and other launch quantities.
The small translations in the Killing variables (built here by a
primitive) simplify working with stationary restrictions of the null
covector. The free integration direction is calibrated at the hinge
by the half-circuit model. Cf. ADS rgeo; tglide.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal throughout; use standing assumptions also for ancillary lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped KArith

open ZoomCalc Ultra Geod DSL T.Glide
open ZoomCalc.Cart hiding uIcc
open scoped Matrix

-- Faster synthesizer paths

attribute [local instance 1001] AddCommGroup.toAddCommMonoid DivisionSemiring.toSemiring

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [Zoom]

def primitive (f : K → K) (x : K) : K :=
  integralZ (boxZ 0 x) f

/-- Inputs used to construct a table. -/
structure Kit where
  h : Hall K
  m : Model

namespace Kit
variable (d : Kit)

abbrev b : Spine K := d.h.ann.toSpine
abbrev p := d.h.ann.pdag
abbrev pivot (e : Bool) := (d.m.leg e).hinge

def gate (x : K) : K :=
  let z := (tip d.h)⁻¹ * x
  K.smoothTransition (32 - z) * K.smoothTransition (32 + z)

def clip := primitive d.gate

def pitch (x : K) := d.h.ann.atDepth (d.clip x)

def hub (p : K) : K4 := ![0, 0, p, d.pivot false]

def u0 (p : K) : K4 :=
  -axis 2 + lower d.b (axis 2) (d.hub p) • d.b.dirU p

def shiftMark : K := if d.m = .long then -2/5 else 0

def wheel : K :=
  d.shiftMark - pair (d.b.g (d.hub d.p)) (d.u0 d.p) (d.b.dirY d.p) *
    (d.b.A d.p (d.pivot false) ^ 2)⁻¹

/-- The variation along the initial section, in label direction 2.
The coefficient on the free Killing field is chosen at the pole. -/
def u (p : K) : K4 :=
  d.u0 p + d.wheel • d.b.dirY p

def tread (i : Fin 4) (x : K) : K :=
  d.gate x * (-d.b.a⁻¹ * d.u (d.pitch x) i)

def shift (i : Fin 4) := primitive (d.tread i)

def start (e : Bool) (l : Launch K) : K4 :=
  let x := level d.h.ann l
  ![Wing.sign e * (l 1 + d.shift 0 x),
    Wing.sign e * (l 0 + d.shift 1 x), d.pitch x, d.pivot e]

def table : Table K where
  q e l := d.b.chart (d.start e l)
  lead e l := (Wing.sign e : K) • difZ d.b.chart (d.start e l) (d.b.vel (d.start e l))
  shiftT := d.shift 0
  shiftZ := d.shift 1
  axial x := -(d.b.len ^ 2 * lower d.b (axis 1) (d.hub (d.pitch x)))
  knob := d.b.ct d.p * d.b.ξ d.p (d.pivot false)

end Kit

open Set Meter

variable [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [ElemTheory]

theorem Meter.Jet.restrict
    {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    {Z : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
    {M : Meter} {ε : K} {n : ℕ} {f g : Y → Z} {x y u v : X} {i j : X → Y}
    (p : HolAt i x) (q : HolAt j y)
    (h : M.Jet ε (i x) (j y) (difZ i x u) (difZ j y v) n f g) :
    M.Jet ε x y u v n (fun z => f (i z)) (fun z => g (j z)) :=
  ⟨h.hl.comp p,h.hr.comp q,h.val, by
    rw [h.hl.difZ_comp p,h.hr.difZ_comp q]
    exact h.der⟩

/-! ## Primitives -/

section
variable {f : K → K} {w : ℝ}

theorem primitive_reg (hf : Adapted w univ f) : Adapted w univ (primitive f) := by
  refine ⟨liftsOn_boxZ (.const 0) .id
    (hf.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)), fun x _ g hg hm => ?_⟩
  refine arc_boxZ (.const 0) hg (fun _ _ => hf.lifts.mono (subset_univ _)) fun z hz => ?_
  have e (y : K) : boxMap (0:K) y z = y * z := by
    have r : boxMap (0:K) y z = 0 + (y - 0)*z := coord_boxMap (0:K) y z ()
    rwa [zero_add,sub_zero] at r
  simp only [e]
  refine hf.hol (x*z) trivial (hg.mul (.const z)) fun t ht => ?_
  rw [unitZ_set_k] at hz
  rw [mem_disc,← sub_mul,← add_zero w]
  exact (mem_disc.mp (hm ht)).mul_price (Price.one.of_le hz.1 hz.2)

theorem primitive_has (hf : Adapted w univ f) (x : K) :
    HasDifZ (primitive f) x 1 (f x) :=
  hasDifZ_primitive hf.lifts (subset_univ _) .univ

theorem primitive_zero (hf : Adapted w univ f) : primitive f 0 = 0 :=
  add_eq_right.mp (boxZ_add_k (c := 0) (hf.lifts.mono (subset_univ _)))

theorem primitive_mvt (hf : Adapted w univ f) (x y : K) :
    ∃ z ∈ uIcc y x, primitive f x - primitive f y = f z * (x-y) := by
  have L {a b} (h : a < b) := mean_valueZ h
    ((primitive_reg hf).lifts.mono (subset_univ _)) (fun _ _ => primitive_has hf _)
  rcases lt_trichotomy y x with h|h|h
  · obtain ⟨z,hz,e⟩ := L h
    rw [uIcc_of_le h.le]
    exact ⟨z,Ioo_subset_Icc_self hz,e⟩
  · subst x; exact ⟨y,left_mem_uIcc,by simp⟩
  · obtain ⟨z,hz,e⟩ := L h
    rw [uIcc_of_ge h.le]
    exact ⟨z,Ioo_subset_Icc_self hz,by karith [e]⟩

theorem primitive_support (hf : Adapted w univ f) {r C : K}
    (hr : 0 ≤ r) (hb : ∀ x, |f x| ≤ C) (hs : ∀ x, r ≤ |x| → f x = 0)
    (x : K) : |primitive f x| ≤ C * r := by
  have core (y) (hy : |y| ≤ r) : |primitive f y| ≤ C * r := by
    obtain ⟨z,-,e⟩ := primitive_mvt hf y 0
    rw [primitive_zero hf,sub_zero,sub_zero] at e
    rw [e,abs_mul]
    exact mul_le_mul (hb _) hy (abs_nonneg _) ((abs_nonneg _).trans (hb z))
  have out (y) (hy : |y| ≤ r) (h : ∀ z ∈ uIcc y x, r ≤ |z|) :
      |primitive f x| ≤ C * r := by
    obtain ⟨z,hz,e⟩ := primitive_mvt hf x y
    rw [hs z (h z hz),zero_mul] at e
    rw [sub_eq_zero.mp e]
    exact core y hy
  rcases le_total x (-r) with h|h
  · exact out (-r) (by simp [abs_of_nonneg hr]) fun z hz => by
      rw [uIcc_of_ge h] at hz
      exact (le_neg.mpr hz.2).trans (neg_le_abs _)
  rcases le_total x r with k|k
  · exact core _ (abs_le.mpr ⟨h,k⟩)
  · exact out r (by simp [abs_of_nonneg hr]) fun z hz => by
      rw [uIcc_of_le k] at hz
      exact hz.1.trans (le_abs_self _)

end

namespace Tower
open scoped KSolve PairLift

variable (c : Tower)

abbrev d : Kit := ⟨c.h,c.m⟩
abbrev tab := c.d.table

-- Leave the weight as the sole hypothesis to the price solver.

local macro "fees" c:term:max : tactic =>
  `(tactic| price [Tower.weight $c])

/-! ## Clipping -/

theorem gate_reg : Adapted (c.fee 612) univ c.d.gate := by
  have t : Adapted 0 univ K.smoothTransition :=
    ⟨LiftsOn.id.smoothTransition, fun x _ => hol_smoothTransition x⟩
  have h := (ShiftRate.id (U := (univ : Set K)) le_rfl).const_smul
    (c.tag_exact 612).inv.price (c.fee_pos _)
  rw [zero_add] at h
  have H := (t.comp_shift ((ShiftRate.const 32).sub h) (mapsTo_univ ..) le_rfl).mul
    (t.comp_shift ((ShiftRate.const 32).add h) (mapsTo_univ ..) le_rfl)
  rw [add_zero] at H
  exact H

theorem gate_bd (x : K) : |c.d.gate x| ≤ 1 :=
  let b (z) : |K.smoothTransition z| ≤ 1 :=
    (abs_of_nonneg (K.smoothTransition.nonneg z)).trans_le (K.smoothTransition.le_one _)
  (abs_mul ..).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (b _)).trans (b _))

theorem gate_zero {x : K} (hx : 32 * tip c.h ≤ |x|) : c.d.gate x = 0 := by
  have h : 32 ≤ |(tip c.d.h)⁻¹ * x| := by
    rw [abs_mul,abs_inv,abs_of_pos (show 0 < tip c.d.h from c.tip_pos)]
    exact (le_inv_mul_iff₀' c.tip_pos).mpr hx
  dsimp only [Kit.gate]
  rcases le_abs.mp h with h|h
  · rw [K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),zero_mul]
  · rw [K.smoothTransition.zero_of_nonpos (show 32 + (tip c.d.h)⁻¹ * x ≤ 0 by karith [h]), mul_zero]

theorem gate_one {x : K} (hx : |x| ≤ 31 * tip c.h) : c.d.gate x = 1 := by
  have h : |(tip c.d.h)⁻¹ * x| ≤ 31 := by
    rw [abs_mul,abs_inv,abs_of_pos (show 0 < tip c.d.h from c.tip_pos)]
    exact (inv_mul_le_iff₀' c.tip_pos).mpr hx
  dsimp only [Kit.gate]
  rw [K.smoothTransition.one_of_one_le, K.smoothTransition.one_of_one_le, one_mul] <;>
    pairlift [h]

theorem clip_reg : Adapted (c.fee 612) univ c.d.clip :=
  primitive_reg c.gate_reg

theorem clip_bd (x : K) : |c.d.clip x| ≤ 32 * tip c.h := by
  simpa only [one_mul] using! primitive_support c.gate_reg
    (mul_nonneg (by norm_num) c.tip_pos.le) c.gate_bd (fun _ => c.gate_zero) x

theorem clip_id {x : K} (hx : |x| ≤ 31 * tip c.h) : c.d.clip x = x := by
  obtain ⟨z,hz,e⟩ := primitive_mvt c.gate_reg x 0
  have hb : |z| ≤ 31 * tip c.h := by
    rcases mem_uIcc.mp hz with ⟨h,k⟩|⟨k,h⟩ <;> pairlift [hx,h,k]
  rw [c.gate_one hb,primitive_zero c.gate_reg,one_mul,sub_zero,sub_zero] at e
  exact e

theorem pitch_local (x) : c.Local (c.d.pitch x) := by
  rw [Local, Kit.pitch,c.d.h.ann.x_atDepth c.a.pos.ne']
  exact (c.clip_bd x).trans (by karith [c.tip_pos])

theorem Local.hub {c : Tower} {p} (h : c.Local p) :
    c.Local (c.d.hub p 2) := h

theorem pitch_rate : Rate (c.fee 612) univ c.d.pitch := by
  refine ⟨?_, fun _ _ x _ => ?_⟩
  · unfold Kit.pitch Ann.atDepth
    simp only [div_eq_mul_inv]
    exact (Adapted.const _).add (c.clip_reg.mul (.const _))
  exact (c.cost (c.pitch_local x).pOK).mono (by fees c)

theorem pitch_shift : ShiftRate (c.fee 612.1) univ c.d.pitch :=
  (c.pitch_rate.shift (c.fee_pos _)).mono (by fees c)

theorem hub_shift : ShiftRate (c.fee 612.1) univ (fun x => c.d.hub (c.d.pitch x)) := by
  refine .pi fun i => ?_
  fin_cases i
  · exact ShiftRate.const (0:K)
  · exact ShiftRate.const (0:K)
  · exact c.pitch_shift
  · exact ShiftRate.const (c.d.pivot false)

/-! ## Adaptation of scalar and vector data at the clipped pitch -/

theorem lower_reg (i) : Adapted (c.fee 612.2) univ
    (fun x => lower c.b (axis i) (c.d.hub (c.d.pitch x))) := by
  have R : Adapted c.w c.b.band (lower c.b (axis i)) := by
    unfold lower pair Matrix.mulVec dotProduct
    refine .sum fun j _ => (c.vel_rate.toAdapted.apply j).mul ?_
    exact Adapted.sum fun k _ => (c.reg.g_reg.toAdapted.entry j k).mul (.const _)
  exact (R.comp_shift c.hub_shift (fun x _ => (c.pitch_local x).hub.band)
    c.width).mono (by price [c.weight,c.wle])

theorem u_reg : Adapted (c.fee 612.3) univ (fun x => c.d.u (c.d.pitch x)) := by
  have E := c.reg.ℓ_reg.comp_shift c.pitch_shift
    (fun x _ => (c.pitch_local x).wide) (c.fee_pos _) c.width
  have B : Adapted (c.fee 612.3) univ (fun x => (c.b.ℓ (c.d.pitch x))⁻¹) :=
    (E.inv (fun x _ => c.low (c.pitch_local x).ell.mag)
      (add_nonneg (c.fee_pos _) c.width) (c.fee_pos _)).toAdapted.mono (by price [c.weight,c.wle])
  have P := c.pitch_rate.toAdapted.mono (show _ ≤ c.fee 612.3 by fees c)
  have F := (c.lower_reg 2).mono (show _ ≤ c.fee 612.3 by fees c)
  simp only [Kit.u, Kit.u0, show c.d.b = c.b from rfl, c.eU, c.eY, Spine.cu, Spine.ct,
    Spine.cz, Spine.E, div_eq_mul_inv]
  have t := (Adapted.const (-c.b.orient)).mul B
  exact ((Adapted.const _).add (F.smul (((Adapted.const _).mul B).smul (.const _)))).add
    ((Adapted.const _).smul (((t.mul (.const _)).smul (.const _)).add
      ((t.mul ((Adapted.const _).add (((Adapted.const _).mul P).mul (.const _)))).smul (.const _))))

theorem tread_reg (i) : Adapted (c.fee 612.3) univ (c.d.tread i) :=
  (c.gate_reg.mono (by fees c)).mul ((Adapted.const _).mul (c.u_reg.apply i))

theorem shift_reg (i) : Adapted (c.fee 612.3) univ (c.d.shift i) :=
  primitive_reg (c.tread_reg i)

/-! ## Quantitative bounds -/

variable {x y ε p p' : K} {n : ℕ}

theorem hub_along (hp : c.Local p) (hp' : c.Local p')
    (he : ε ≤ c.tag 601) (gap : c.M.O ε n (p-p'))
    (hn : n ≤ 20000 := by decide) :
    c.Along ε n (c.d.hub p) (c.d.hub p') := by
  refine ⟨hp.hub,hp'.hub,hn,he,.pi fun i => ?_⟩
  fin_cases i <;> simp [Kit.hub]
  all_goals first | exact gap | exact (c.M.mod_zero gap.nn).up

theorem Along.u0 {c : Tower} (h : c.Along ε n (c.d.hub p) (c.d.hub p')) :
    c.M.Both ε (n+75) (c.d.u0 p) (c.d.u0 p') :=
  (((c.axis_ok 2).neg.refl h.nn).add ((h.lowVal 2).smul h.dirU)).up

abbrev plane := c.b.plane c.d.p

theorem plane_bound : PlaneBound Cap.limit c.plane :=
  c.slim.plane c.pole.quiet

theorem planeA (s) : c.R.Box 0 (c.plane.A s) :=
  c.slimBox (c.plane_bound.A s)

theorem planeξ (s) : c.R.Box 0 (c.plane.ξ s) :=
  c.slimBox (c.plane_bound.ξ s)

theorem mark : c.R.OK 0 c.d.shiftMark :=
  c.R.const _ (by unfold Kit.shiftMark; split <;> norm_num)

theorem knob : c.M.Box 3 c.tab.knob :=
  c.pole.ct.mul ((c.planeξ (c.d.pivot false)).weaker (c.change _))

theorem wheel_ok : c.M.OK 100 c.d.wheel := by
  have A := (c.planeA (c.d.pivot false)).weaker (c.change _)
  have P := c.pole.hub.alone
  exact ((c.mark.weaker (c.change _)).sub
    ((P.u0.lft.dot (P.gVal.lft.mv P.Y.lft)).mul A.sq.inv.ok)).up

theorem Along.u {c : Tower} (h : c.Along ε n (c.d.hub p) (c.d.hub p')) :
    c.M.Both ε (n+110) (c.d.u p) (c.d.u p') :=
  (h.u0.add ((c.wheel_ok.refl h.nn).smul h.Y)).up

theorem tread (i) (x) : c.M.OK 120 (c.d.tread i x) :=
  ((c.M.unit_abs (c.gate_bd x)).mul
    (c.a.inv.ok.neg.mul ((c.pitch_local x).hub.alone.u.lft.eval i))).up

theorem shift_gap (i) (g : c.M.O ε n (x-y)) :
    c.M.O ε (n+125) (c.d.shift i x - c.d.shift i y) := by
  obtain ⟨z,-,e⟩ := primitive_mvt (c.tread_reg i) x y
  rw [Kit.shift,e]
  exact ((c.tread i z).mul g).up

theorem shift (i) (x) : c.M.OK 120 (c.d.shift i x) := by
  have h := primitive_support (c.tread_reg i)
    (show 0 ≤ 32 * tip c.h from mul_nonneg (by norm_num) c.tip_pos.le)
    (fun z => (c.tread i z).ab)
    (fun _ hz => by rw [Kit.tread,c.gate_zero hz,zero_mul]) x
  refine c.M.ok_abs _ (h.trans (mul_le_of_le_one_right (c.M.pos _).le ?_))
  unfold tip
  ksolve (dial := c.dial) []

theorem has_shift (i) (x) :
    difZ (c.d.shift i) x 1 = c.d.tread i x :=
  (primitive_has (c.tread_reg i) x).difZ

theorem shift_rate (i) : Rate (c.fee 612.3) univ (c.d.shift i) :=
  ⟨c.shift_reg i, fun _ _ x _ => (c.cost (c.shift i x)).mono (by fees c)⟩

theorem axial (x) : c.M.Box 3 (-c.tab.axial x) := by
  change c.M.Box _ (- -(c.b.len ^ 2 * lower c.b (axis 1) _))
  rw [neg_neg,(c.pitch_local x).hub.lowerZ]
  exact (c.len.sq.mul (c.pitch_local x).hub.cu.inv).up

theorem axial_rate : Rate (c.fee 612.3) univ c.tab.axial := by
  refine ⟨((Adapted.const _).mul ((c.lower_reg 1).mono (by fees c))).neg,
    fun _ _ x _ => ?_⟩
  rw [← neg_neg (c.tab.axial x)]
  exact ((c.cost (c.axial x).ok).mono (by fees c)).neg

theorem move_rate : Rate (c.fee 612.3) univ c.tab.moves :=
  (c.shift_rate 0).pair ((c.shift_rate 1).pair c.axial_rate)

theorem clip_tiny (x) : |c.d.clip x| ≤ c.tag 601 :=
  (c.clip_bd x).trans (by unfold tip; ksolve (dial := c.dial) [])

theorem hub_dif (x) :
    c.M.OK 2 (difZ (fun z => c.d.hub (c.d.pitch z)) x 1) := by
  have h := c.hub_shift.atZ (mem_univ x)
  refine .pi fun i => ?_
  rw [← h.difZ_apply]
  fin_cases i <;> simp [Kit.hub,difZ_const]
  all_goals try exact c.M.ok_zero.up
  have k := c.clip_reg.atZ (mem_univ x)
  have e : difZ c.d.clip x 1 = c.d.gate x := (primitive_has c.gate_reg x).difZ
  simp only [Kit.pitch,Ann.atDepth,div_eq_mul_inv]
  rw [HolAt.difZ_add (.const _) (k.mul (.const _)), k.difZ_mul (.const _), e]
  simp only [difZ_const,zero_add,mul_zero,add_zero]
  exact ((c.M.unit_abs (c.gate_bd x)).mul c.a.inv.ok).up

theorem axial_jet (x) : c.M.Jet 0 x x 1 1 80 c.tab.axial c.tab.axial := by
  have L := c.pitch_local x
  have P := c.hub_along L L (c.tag_pos _).le ((c.pitch_local x).pOK.self.gap.pad 2)
  have h := c.hub_shift.atZ (mem_univ x)
  have J := (P.lowerJet (c.hub_dif x).self 1).restrict h h
  exact ((Jet.const c.len.sq.ok.self).mul J).neg.up

theorem axial_stable (x) : |c.tab.axial x / c.tab.axial 0 - 1| ≤ 0.001 := by
  have D : c.M.O (c.tag 601) 2 (c.d.pitch x - c.d.pitch 0) := by
    simp only [Kit.pitch,Ann.atDepth,add_sub_add_left_eq_sub,← mul_sub,div_eq_inv_mul]
    exact c.a.inv.ok.mul ((c.M.unit_abs (c.clip_tiny x)).sub (c.M.unit_abs (c.clip_tiny 0)))
  have P := c.hub_along (c.pitch_local x) (c.pitch_local 0) le_rfl D
  have E : c.M.O (c.tag 601) 80 (c.tab.axial x - c.tab.axial 0) :=
    ((c.len.sq.ok.refl P.nn).mul (P.lowVal 1)).neg.gap.up
  have B : c.M.Box 3 |c.tab.axial 0| := by
    rw [← abs_neg]; exact (c.axial 0).mag
  rw [div_sub_one B.ne,div_eq_inv_mul]
  exact (c.into_cost le_rfl (B.ok_inv.mul E)).trans (by ksolve (dial := c.dial) [])

theorem moves_dif (x) : c.M.OK 120 (difZ c.tab.moves x 1) := by
  have h (i) := (c.shift_reg i).atZ (mem_univ x)
  have j := c.axial_rate.atZ (mem_univ x)
  change c.M.OK _ (difZ (fun z => (c.d.shift 0 z,c.d.shift 1 z,c.tab.axial z)) x 1)
  rw [(h 0).difZ_pair ((h 1).pair j),(h 1).difZ_pair j,c.has_shift,c.has_shift]
  exact (c.tread 0 _).pair ((c.tread 1 _).pair (c.axial_jet x).der.lft)

/-! ## Global width of the launch -/

theorem level_shift :
    ShiftRate (c.fee 602) univ (level c.h.ann) := by
  have hi := ShiftRate.id (U := (univ : Set (Launch K))) le_rfl
  have h := ((hi.apply 2).neg.sub (.const c.d.p)).const_smul
    (c.cost c.a.ok) (c.fee_pos _)
  rw [zero_add] at h
  exact h

theorem sign (e) : c.R.Box 0 |(Wing.sign e : K)| := by
  cases e <;> exact c.R.box_const _ (by simp [Wing.sign]; norm_num)

theorem signM (e) : c.M.OK 0 (Wing.sign e : K) :=
  (c.sign e).ok.unmag.weaker (c.change _)

theorem start_shift (e) :
    ShiftRate (c.fee 613) univ (c.d.start e) := by
  have hi := ShiftRate.id (U := (univ : Set (Launch K))) (c.fee_pos 612.5)
  have r i := ((c.shift_rate i).comp_shift c.level_shift (mapsTo_univ ..)
    (c.fee_pos _) (c.fee_pos _)).shift (add_nonneg (c.fee_pos _) (c.fee_pos _))
  have f i j := (((hi.apply j).add ((r i).mono (by fees c))).const_smul
    (c.cost (c.signM e)) (c.fee_pos _)).mono (show _ ≤ c.fee 613 by fees c)
  refine .pi fun i => ?_
  fin_cases i
  · exact f 0 1
  · exact f 1 0
  · exact (c.pitch_shift.comp c.level_shift (mapsTo_univ ..) (c.fee_pos _)).mono (by fees c)
  · exact ShiftRate.const (c.d.pivot e)

theorem start_local (e l) : c.Local (c.d.start e l 2) :=
  c.pitch_local _

theorem q_shift (e) : ShiftRate (c.fee 614) univ (c.tab.q e) :=
  (c.reg.chart_reg.comp (c.start_shift e)
    (fun l _ => (c.start_local e l).band) c.width).mono (by price [c.weight,c.wle])

theorem lead_rate (e) : Rate (c.fee 614) univ (c.tab.lead e) := by
  have f := (c.reg.chart_reg.restrict c.road_band).difZ_along
    (c.vel_rate.restrict c.road_band) c.road_wide c.width c.width
  have v := add_nonneg c.width c.width
  have r := f.comp_shift (c.start_shift e)
    (fun l _ => (c.start_local e l).road) (c.fee_pos _) v
  exact ((Rate.const (c.cost (c.signM e))).smul r (c.fee_pos _)
    (add_nonneg (c.fee_pos _) v)).mono (by price [c.weight,c.wle])

/-! ## Reversal around the hinges -/

open Filter
local notation "op" => T.Glide.flip

def offset : K4 := ![0,0,0,c.d.pivot false + c.d.pivot true]

theorem turn_zero : Turn 0 := by rw [Turn,zero_div]; exact .zero

theorem deck : Deck c.offset := by
  refine ⟨rfl,turn_zero,rfl,?_⟩
  change Turn (c.d.pivot false + c.d.pivot true)
  have full : Turn (2*K.pi) := by
    rw [Turn, div_self (mul_ne_zero (by norm_num) K.pi_pos.ne')]
    exact .one
  dsimp only [Kit.pivot]
  cases c.m <;> simp only [Model.leg,Leg.hinge]
  · rw [zero_add]; exact turn_zero
  · exact (two_mul K.pi) ▸ full
  · change Turn (K.pi / 2 + 3 * K.pi / 2)
    rwa [show K.pi / 2 + 3 * K.pi / 2 = 2 * K.pi by karith]

def mate (q : K4) : K4 := op q + c.offset

theorem start_mate (l) :
    c.d.start true l = c.mate (c.d.start false l) := by
  ext i; fin_cases i <;> simp [mate,offset,T.Glide.flip,Kit.start,Wing.sign]

variable {q : K4}

theorem mate_pair (hq : q ∈ c.b.band) (v w) :
    pair (c.b.g (c.mate q)) (op v) (op w) = pair (c.b.g q) v w := by
  have h : op q ∈ c.b.band := hq
  rw [mate,c.reg.g_deck h c.deck,c.reg.pilot_flip_pair hq]

theorem mate_vel (hq : q ∈ c.b.band) :
    op (c.b.vel q) = -c.b.vel (c.mate q) := by
  have h : op q ∈ c.b.band := hq
  rw [mate,c.reg.vel_deck h c.deck,c.reg.vel_flip hq]

  ext i
  fin_cases i <;> simp [T.Glide.flip,c.reg.vel_p hq]

theorem mate_lower (hq : q ∈ c.b.band) (v) :
    lower c.b (op v) (c.mate q) = -lower c.b v q := by
  rw [lower, lower, ← c.mate_pair hq, c.mate_vel hq]
  simp only [pair,neg_dotProduct,neg_neg]

theorem op2 : op (axis 2) = axis 2 := by
  ext i; fin_cases i <;> simp [axis,T.Glide.flip]

theorem opY (p) : op (c.b.dirY p) = -c.b.dirY p := by
  ext i; fin_cases i <;> simp [Spine.dirY,T.Glide.flip]

section

variable (hs : c.m ≠ .long)
include hs

theorem short_mate (p) : c.mate (c.d.hub p) = c.d.hub p := by
  have e : c.d.pivot true = c.d.pivot false := by
    dsimp only [Kit.pivot]
    cases h : c.m <;> first | rfl | exact (hs h).elim
  ext i; fin_cases i <;> simp [mate,T.Glide.flip,offset,Kit.hub,e]

theorem short_u0 (hp : c.Local p) : c.d.u0 p = -axis 2 := by
  have e := c.mate_lower hp.hub.band (axis 2)
  rw [op2,c.short_mate hs] at e
  have f : lower c.d.b (axis 2) (c.d.hub p) = 0 := by karith [e]
  rw [Kit.u0,f,zero_smul,add_zero]

theorem short_wheel : c.d.wheel = 0 := by
  have e := c.mate_pair c.pole.hub.band (axis 2) (c.b.dirY c.d.p)
  rw [op2,c.opY,c.short_mate hs,pair,pair,Matrix.mulVec_neg,dotProduct_neg] at e
  have z : pair (c.d.b.g (c.d.hub c.d.p)) (-axis 2) (c.d.b.dirY c.d.p) = 0 := by
    rw [pair,neg_dotProduct]; karith [e]
  rw [Kit.wheel, c.short_u0 hs c.pole, z, zero_mul, sub_zero,
      Kit.shiftMark, ite_eq_right hs]

theorem short_shift {i} (hi : i ≠ 2) : c.d.shift i = 0 := by
  funext x
  obtain ⟨z,-,e⟩ := primitive_mvt (c.tread_reg i) x 0
  rw [primitive_zero (c.tread_reg i),sub_zero,Kit.tread,Kit.u,c.short_wheel hs,
      zero_smul,add_zero,c.short_u0 hs (c.pitch_local z),Pi.neg_apply,axis,
      Pi.single_eq_of_ne hi,neg_zero,mul_zero,mul_zero,zero_mul] at e
  exact e

end

/-! ## Periodicity -/

theorem lead_period {q v} (hq : q ∈ c.b.band) (hd : Deck v) :
    c.b.chart (q+v) = c.b.chart q ∧
    difZ c.b.chart (q+v) (c.b.vel (q+v)) =
      difZ c.b.chart q (c.b.vel q) := by
  have mem {z} (hz : z ∈ c.b.band) : z+v ∈ c.b.band := by
    change c.b.Wide ((z+v) 2)
    rw [Pi.add_apply,hd.2.2.1,add_zero]
    exact hz
  have e {z} (hz : z ∈ c.b.band) := (c.reg.chart_eq (mem hz) hz).mpr
    (by rwa [add_sub_cancel_left])
  have E : (fun z => c.b.chart (z+v)) =ᶠ[nhdsZ q] c.b.chart :=
    (Spine.pilot_band hq).mono (fun _ hz => e hz)
  refine ⟨e hq,?_⟩
  rw [c.reg.vel_deck hq hd,← difZ_congr E,
      HolAt.difZ_comp _ (.add .id (.const _)),
      HolAt.difZ_add .id (.const _),difZ_id,difZ_const,add_zero]
  exact c.reg.pilot_chart (mem hq)

theorem periodic (e l) {z} (hz : Turn z) :
    c.tab.q e (l + ![z,0,0]) = c.tab.q e l ∧
    c.tab.lead e (l + ![z,0,0]) = c.tab.lead e l := by
  let v := ![0,Wing.sign e * z,0,0]
  have hd : Deck v := by
    refine ⟨rfl,?_,rfl,turn_zero⟩
    change Turn (Wing.sign e * z)
    cases e
    · simpa [Wing.sign]
    · simpa [Turn,Wing.sign,neg_div] using (IntK.neg hz)
  have h : c.d.start e (l + ![z,0,0]) = c.d.start e l + v := by
    ext i
    fin_cases i <;> simp [Kit.start,v,level,mul_add]
    karith
  obtain ⟨E,F⟩ := c.lead_period (c.start_local e l).band hd
  dsimp only [tab,Kit.table]
  rw [h,E,F]
  exact ⟨rfl,rfl⟩

/-! ## Working zone of labels -/

def Zone (l : Launch K) : Prop := |level c.h.ann l| < 10 * tip c.h

variable {l : Launch K}

theorem zone (h : Base c.h l) : c.Zone l :=
  h.trans_lt (by karith [c.tip_pos])

theorem level_hol (l) : HolAt (level c.h.ann) l :=
  c.level_shift.atZ trivial

theorem start_hol (e l) : HolAt (c.d.start e) l :=
  (c.start_shift e).atZ trivial

namespace Zone
variable {c} (h : c.Zone l)
include h

theorem pitch : c.Local (-l 2) :=
  h.le.trans (by karith [c.tip_pos])

theorem inner : |level c.h.ann l| ≤ 31 * tip c.h :=
  h.le.trans (by karith [c.tip_pos])

theorem actual : c.d.pitch (level c.h.ann l) = -l 2 := by
  rw [Kit.pitch,c.clip_id h.inner,level,c.d.h.ann.atDepth_x c.a.pos.ne']

theorem start_p (e) : c.d.start e l 2 = -l 2 :=
  h.actual

theorem origin (e) :
    c.d.start e l = c.tab.origin c.h.ann e (c.d.pivot e) l := by
  dsimp only [Kit.start]
  rw [h.actual]
  rfl

theorem near : ∀ᶠ k in nhdsZ l, c.Zone k :=
  Spine.pilot_abs_lt (contAtZ_iff_limZ.mp (c.level_hol l).contAtZ) h

end Zone

theorem pay (n) {x} (hx : c.M.Box n x) (hn : n ≤ 100000 := by decide) :
    Between (toll c.h) x :=
  ⟨(one_div_le_one_div_of_le (c.M.pos _) (c.toll_cap n hn)).trans hx.1,
    hx.2.trans (c.toll_cap n hn)⟩

theorem clipped : Clipped c.h c.dw c.m c.tab where
  shifts :=
    let f := c.move_rate.toAdapted.mono (show _ ≤ fare c.dw by unfold fare; fees c)
    ⟨f.lifts, fun x => f.hol x trivial⟩
  axial x := c.pay _ (c.axial x)
  stable := c.axial_stable
  speed x := (c.moves_dif x).sz.trans (c.toll_cap _)
  short h := ⟨c.short_shift h (by decide), c.short_shift h (by decide)⟩
  knob := c.pay _ c.knob
  q e _ h := congrArg c.b.chart ((c.zone h).origin e)
  lead e _ h := congrArg (fun q => (Wing.sign e : K) • difZ c.b.chart q (c.b.vel q))
    ((c.zone h).origin e)

/-! ## Derivative of launch in chart variables -/

theorem label_dif (l v : Launch K) (i) :
    difZ (fun z : Launch K => z i) l v = v i :=
  (HolAt.id.difZ_apply i v).trans (by rw [difZ_id])

theorem level_dif (l v) :
    difZ (level c.h.ann) l v = c.b.a * -v 2 := by
  unfold level Ann.x
  have f := (HolAt.id (x := l)).apply 2
  rw [HolAt.difZ_mul (.const _) (f.neg.sub (.const _)), f.neg.difZ_sub (.const _),
      f.difZ_neg,label_dif,difZ_const,difZ_const,zero_mul,sub_zero,zero_add]

theorem u2 (p) : c.d.u p 2 = -1 := by
  simp [Kit.u,Kit.u0,Spine.dirY,Spine.dirU,axis]
  rfl

theorem u3 (p) : c.d.u p 3 = 0 := by
  simp [Kit.u,Kit.u0,Spine.dirY,Spine.dirU,axis]
  rfl

namespace Zone
variable {c} (h : c.Zone l)
include h

theorem entry_dif (e i j v) :
    difZ (fun z => Wing.sign e * (z j + c.d.shift i (level c.h.ann z))) l v =
      Wing.sign e * (v j + v 2 * c.d.u (-l 2) i) := by
  have k := c.level_hol l
  have r := (c.shift_reg i).atZ (mem_univ (level c.h.ann l))
  have f := (HolAt.id (x := l)).apply j
  rw [HolAt.difZ_mul (.const _) (f.add (r.comp k)),difZ_const,zero_mul,zero_add,
      f.difZ_add (r.comp k), label_dif,r.difZ_comp k,c.level_dif,r.difZ_eq_smul,
      c.has_shift,Kit.tread,c.gate_one h.inner,h.actual,one_mul,smul_eq_mul]
  rw [mul_neg,neg_mul,neg_mul,mul_neg,neg_neg,
      mul_mul_mul_comm, mul_inv_cancel₀ c.a.pos.ne',one_mul]

theorem start_dif (e v) :
    difZ (c.d.start e) l v =
      ![Wing.sign e * (v 1 + v 2 * c.d.u (-l 2) 0),
        Wing.sign e * (v 0 + v 2 * c.d.u (-l 2) 1), -v 2, 0] := by
  ext i
  rw [← (c.start_hol e l).difZ_apply]
  fin_cases i
  · exact h.entry_dif e 0 1 v
  · exact h.entry_dif e 1 0 v
  · have E : (fun z => c.d.start e z 2) =ᶠ[nhdsZ l] (fun z => -z 2) :=
      h.near.mono fun _ k => k.start_p e
    exact (difZ_congr E v).trans (by rw [((HolAt.id (x := l)).apply 2).difZ_neg, label_dif];rfl)
  · exact difZ_const ..

theorem start_z (e) :
    difZ (c.d.start e) l (Pi.single 0 1) = (Wing.sign e : K) • axis 1 := by
  rw [h.start_dif]
  ext i; fin_cases i <;> simp [axis]

theorem start_t (e) :
    difZ (c.d.start e) l (Pi.single 1 1) = (Wing.sign e : K) • axis 0 := by
  rw [h.start_dif]
  ext i; fin_cases i <;> simp [axis]

theorem start_u :
    difZ (c.d.start false) l (Pi.single 2 1) = c.d.u (-l 2) := by
  rw [h.start_dif]
  ext i; fin_cases i <;> simp [Wing.sign,c.u2,c.u3]

theorem start_op :
    difZ (c.d.start true) l (Pi.single 2 1) = op (c.d.u (-l 2)) := by
  rw [h.start_dif]
  ext i; fin_cases i <;> simp [Wing.sign,T.Glide.flip,c.u2,c.u3]

/-- The canonical hinge launch point differs from the hub
only by a Killing translation. -/
theorem hub_pair (v w) :
    pair (c.b.g (c.d.start false l)) v w =
      pair (c.b.g (c.d.hub (-l 2))) v w := by
  let q := c.d.start false l
  have e : slide (q 0) (q 1) (c.d.hub (-l 2)) = c.d.start false l := by
    ext i; fin_cases i <;> simp [slide,Kit.hub,h.start_p,q];rfl
  rw [← e,c.reg.g_slide h.pitch.hub.band]

theorem hub_lower (v) :
    lower c.b v (c.d.start false l) = lower c.b v (c.d.hub (-l 2)) := by
  unfold lower Spine.vel
  rw [h.hub_pair,h.start_p]
  rfl

theorem ker0 : lower c.b (c.d.u (-l 2)) (c.d.start false l) = 0 := by
  have u : lower c.b (c.d.b.dirU (-l 2)) (c.d.hub (-l 2)) = 1 := h.pitch.hub.dirU
  have y : lower c.b (c.d.b.dirY (-l 2)) (c.d.hub (-l 2)) = 0 := h.pitch.hub.dirY
  rw [h.hub_lower,Kit.u,Kit.u0,lower_add,lower_add,lower_neg,lower_smul,lower_smul,
      u,y,mul_one,mul_zero,add_zero,neg_add_cancel]

theorem ker (e) :
    lower c.b (difZ (c.d.start e) l (Pi.single 2 1)) (c.d.start e l) = 0 := by
  cases e
  · rw [h.start_u,h.ker0]
  · rw [h.start_op,c.start_mate,c.mate_lower (c.start_local _ _).band,h.ker0,neg_zero]

theorem axial (e) :
    c.tab.axial (level c.h.ann l) =
      -(c.b.len ^ 2 * lower c.b (axis 1) (c.d.start e l)) := by
  rw [(c.start_local e l).lowerZ,h.start_p]
  change -(c.b.len ^ 2 * lower c.b (axis 1) _) = _
  rw [h.actual,h.pitch.hub.lowerZ]
  rfl

end Zone

/-! ## Paired labels -/

structure Hop (ε : K) (l l' : Launch K) : Prop where
  lft : c.Zone l
  rgt : c.Zone l'
  small : ε ≤ c.tag 602
  gap : c.M.O ε 20 (l-l')

theorem tag2 : c.tag 602 ≤ c.tag 601 := by ksolve (dial := c.dial) []
theorem tag1 : c.tag 601 ≤ c.tag 600.5 := by ksolve (dial := c.dial) []

theorem Zone.self {c : Tower} (h : c.Zone l) : c.Hop 0 l l :=
  ⟨h,h,(c.tag_pos _).le,by rw [sub_self]; exact (c.M.mod_zero le_rfl).up⟩

namespace Hop
variable {c} {l' : Launch K} (h : c.Hop ε l l')
include h

theorem nn : 0 ≤ ε := h.gap.nn
theorem one : ε ≤ 1 := h.small.trans (by ksolve (dial := c.dial) [])
theorem tiny : ε ≤ c.tag 600.5 := h.small.trans (c.tag2.trans c.tag1)

theorem pitch : c.M.O ε 20 (-l 2 - -l' 2) := by
  rw [neg_sub_neg]; exact (h.gap.eval 2).symm

theorem hub : c.Along ε 20 (c.d.hub (-l 2)) (c.d.hub (-l' 2)) :=
  c.hub_along h.lft.pitch h.rgt.pitch (h.small.trans c.tag2) h.pitch

theorem start_gap (e) : c.M.O ε 150 (c.d.start e l - c.d.start e l') := by
  rw [h.lft.origin,h.rgt.origin]
  have f i j := (c.signM e).mul ((h.gap.eval j).add (c.shift_gap i (c.pitch_gap h.pitch)))
  refine .pi fun i => ?_
  fin_cases i <;> simp [Table.origin,← mul_sub,add_sub_add_comm]
  · exact (f 0 1).up
  · exact (f 1 0).up
  · rw [← sub_neg_eq_add]; exact h.pitch.up
  · exact (c.M.mod_zero h.nn).up

theorem along (e) : c.Along ε 150 (c.d.start e l) (c.d.start e l') :=
  ⟨c.start_local _ _,c.start_local _ _, by decide,h.small.trans c.tag2,h.start_gap e⟩

theorem start (e) : c.M.Slope ε 150 l l' (c.d.start e) (c.d.start e) := by
  refine ⟨c.start_hol .., c.start_hol .., h.start_gap e, fun v hv => ?_⟩
  rw [h.lft.start_dif,h.rgt.start_dif]
  have d := (c.M.unit hv).refl h.nn
  have f i j := ((c.signM e).refl h.nn).mul ((d.eval j).add
    ((d.eval 2).mul (h.hub.u.eval i)))
  refine .pi fun i => ?_
  fin_cases i
  · exact (f 0 1).up
  · exact (f 1 0).up
  · exact (d.eval 2).neg.up
  · exact (c.M.ok_zero.refl h.nn).up

theorem launch (e) : c.M.Slope ε 160 l l' (c.tab.q e) (c.tab.q e) :=
  ((h.along e).chart.comp (h.start e)).up

end Hop

end Tower

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter
