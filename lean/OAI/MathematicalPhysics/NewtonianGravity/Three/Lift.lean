module

public import OAI.MathematicalPhysics.NewtonianGravity.CoreNC
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Crossing
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.SpinorCalculus
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Y.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Y.NC
import OAI.MathematicalPhysics.NewtonianGravity.VF.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg

/-!
# Analytic full lifts with clock and yaw

## Clock and yaw

The partial action on the base by a change of clock in triple units and
a yaw angle. Since the flow preserves exterior energy and the spinor yaw
preserves the action, the units of the triple do not change under this action.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.Three.FastCore

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Dim.Inputs

variable {D : Dim} (θ : D.Inputs) (I : D.Idx) (b : D.Base)

@[simp] theorem advance_zero :
    θ.advance I b 0 0 = b := by
  rw [advance, mul_zero, VF.flow_zero, Spinor.yaw_zero]
  rfl

theorem advance_lam_zero (hl : θ.lam = 0) (T y : ℝ) :
    θ.advance I b T y = D.yaw y b := by
  rw [advance, hl, zero_mul, zero_mul, VF.flow_zero]
  rfl

section

open NC

abbrev IntervalArgs (D : Dim) := (D.Inputs × D.Base) × ℝ

def duration (z : IntervalArgs D) := z.2 * z.1.1.time I z.1.2.1

/-- The compact operation on the contracted clock; factor off the yaw. -/
def coast (z : IntervalArgs D) : D.Inputs × D.Base :=
  (z.1.1, (z.1.1.exterior I).flow (duration I z) z.1.2.1, z.1.2.2)

def Ready (z : IntervalArgs D) : Prop :=
  z.1.1.Good I z.1.2 ∧ duration I z ∈ (z.1.1.exterior I).times z.1.2.1

lemma coast_zero (x) : coast I (x, 0) = x := by
  rw [coast, duration, zero_mul, VF.flow_zero]

variable {θ I b}

lemma ready_zero {x : D.Inputs × D.Base} (h : x.1.Good I x.2) : Ready I (x, 0) := by
  rw [Ready, duration, zero_mul, VF.zero_mem_times]
  exact ⟨h, h.dom⟩

lemma ready_iff {T} : Ready I ((θ, b), θ.lam * T) ↔ θ.AdvanceOK I b T := by
  rw [Ready, duration, mul_right_comm]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.good, h.times⟩⟩

lemma advance_eq {T y} :
    θ.advance I b T y = D.yaw y (coast I ((θ, b), θ.lam * T)).2 := by
  rw [coast, duration, mul_right_comm]
  rfl

lemma coast_B (z : IntervalArgs D) :
    z.1.1.B I (coast I z).2.1 = z.1.1.B I z.1.2.1 := by
  unfold B
  congr 1
  exact Y.H_flow _ _ _ _

lemma Ready.good {z} (h : Ready I z) : z.1.1.Good I (coast I z).2 :=
  ⟨h.1.pos, (z.1.1.exterior I).flow_mem h.2, h.1.spin, (coast_B z).symm ▸ h.1.B_pos⟩

lemma Ready.reg {u} (h : Ready I u) :
    (∀ᶠ z in 𝓝 u, Ready I z) ∧ NCAt (coast I) u := by
  let θ := u.1.1
  let t := duration I u
  let y := u.1.2.1
  have hw : θ.w.Pos := h.1.pos
  have ht := h.2
  let X (η : D.Inputs) := η.exterior I
  have hd (r) (hr : r ∈ Set.uIcc 0 t) : (X θ).flow r y ∈ Y.dom D.Ext D.d :=
    (X θ).flow_mem ((X θ).uIcc_subset_times ht hr)
  have hm (r) (hr : r ∈ Set.uIcc 0 t) :
      ∀ᶠ z in 𝓝 (θ, (X θ).flow r y), z.2 ∈ (X z.1).dom :=
    continuousAt_snd.eventually (Y.isOpen_dom.eventually_mem (hd r hr))
  have hv (r) (hr : r ∈ Set.uIcc 0 t) :
      NCAt (fun z => (X z.1).vec z.2) (θ, (X θ).flow r y) := by
    have hz := NCAt.id (x := (θ, (X θ).flow r y))
    have hsite := Function.swap NCAt.comp hz.fst.snd.fst (hw.ncAt_site I)
    exact Y.nc_vec hsite hz.fst.fst.fst hz.snd (hw.site_pos I) (hd r hr)
  obtain ⟨ht, ha⟩ := VF.ncAt_flow_param X ht hm hv
  have p := NCAt.id (x := u)
  have py := p.fst.snd.fst
  have ps := Function.swap NCAt.comp (p.fst.fst.pair py) h.1.ncAt_time
  have q := p.fst.fst.pair ((p.snd.mul ps).pair py)
  exact ⟨(continuousAt_fst.eventually h.1.eventually).and (q.continuousAt.eventually ht),
    p.fst.fst.pair ((Function.swap NCAt.comp q ha).pair p.fst.snd.snd)⟩

lemma AdvanceOK.reg {T : ℝ} (h : θ.AdvanceOK I b T) (y : ℝ) :
    (∀ᶠ z in 𝓝 (θ, b, T, y), z.1.AdvanceOK I z.2.1 z.2.2.1) ∧
      NCAt (fun z : D.Inputs × D.Base × ℝ × ℝ =>
        z.1.advance I z.2.1 z.2.2.1 z.2.2.2) (θ, b, T, y) := by
  obtain ⟨ht, ha⟩ := (ready_iff.mpr h).reg
  have p := NCAt.id (x := (θ, b, T, y))
  have q := (p.fst.pair p.snd.fst).pair (p.fst.fst.fst.mul p.snd.snd.fst)
  simp only [advance_eq]
  exact ⟨(q.continuousAt.eventually ht).mono fun _ h => ready_iff.mp h,
    (Function.swap NCAt.comp p.snd.snd.snd (D.ncAt_yaw y)).clm_apply
      (Function.swap NCAt.comp q ha).snd⟩

end

/-- Combine the generators, at clock speed T and yaw speed y. -/
def advanceVec (T y : ℝ) : D.Base :=
  ((θ.lam * θ.time I b.1 * T) • (θ.exterior I).vec b.1, (y / 2) • Spinor.halfTurnGen b.2)

namespace AdvanceOK

variable {θ I b}

theorem zero (h : θ.Good I b) : θ.AdvanceOK I b 0 := by
  refine ⟨h, ?_⟩
  rw [mul_zero, VF.zero_mem_times]
  exact h.dom

theorem of_lam_zero (h : θ.Good I b) (hl : θ.lam = 0) (T : ℝ) : θ.AdvanceOK I b T := by
  refine ⟨h, ?_⟩
  rw [hl, zero_mul, zero_mul, VF.zero_mem_times]
  exact h.dom

variable {T T' : ℝ} (h : θ.AdvanceOK I b T) (y : ℝ)
include h

-- Stated with domain hypothesis like the rest of this API.
set_option linter.unusedSectionVars false in
theorem B_advance : θ.B I (θ.advance I b T y).1 = θ.B I b.1 := by
  rw [advance_eq]
  exact coast_B (I := I) ((θ, b), θ.lam * T)

theorem c_advance : θ.c I (θ.advance I b T y).1 = θ.c I b.1 := by
  unfold c
  rw [h.B_advance]

theorem time_advance : θ.time I (θ.advance I b T y).1 = θ.time I b.1 := by
  unfold time
  rw [h.c_advance]

theorem sc_advance : θ.sc I (θ.advance I b T y).1 = θ.sc I b.1 := by
  unfold sc
  rw [h.c_advance]

theorem units_advance : θ.units I (θ.advance I b T y).1 = θ.units I b.1 := by
  unfold units
  rw [h.c_advance]

theorem j_advance : θ.j I (θ.advance I b T y) = θ.j I b := by
  unfold j
  rw [h.sc_advance]
  exact congrArg (· / _) (Spinor.I_yaw D.hd y _)

theorem α_advance : θ.α I (θ.advance I b T y) = θ.α I b := by
  unfold α
  rw [h.j_advance]

theorem good_advance : θ.Good I (θ.advance I b T y) := by
  rw [advance_eq]
  exact (ready_iff.mpr h).good.yaw y

theorem J_advance : D.J θ.lam (θ.advance I b T y) = D.J θ.lam b := by
  exact congrArg₂ (· + ·)
    (congrArg (_ • ·) (Y.angular_flow (h.good.pos.site_pos I) _ _ _))
    (Spinor.J_yaw D.hd y _)

theorem add_iff :
    θ.AdvanceOK I b (T + T') ↔ θ.AdvanceOK I (θ.advance I b T y) T' := by
  have hmem := (θ.exterior I).mem_times_flow (s := θ.lam * θ.time I b.1 * T') h.times
  rw [add_comm, ← mul_add] at hmem
  constructor
  · intro h'
    refine ⟨h.good_advance y, ?_⟩
    rw [h.time_advance]
    exact hmem.mpr h'.times
  · intro h'
    refine ⟨h.good, hmem.mp ?_⟩
    have ht := h'.times
    rw [h.time_advance] at ht
    exact ht

theorem neg :
    θ.AdvanceOK I (θ.advance I b T y) (-T) := by
  rw [← h.add_iff, add_neg_cancel]
  exact zero h.good

variable {y}

theorem add (h' : θ.AdvanceOK I (θ.advance I b T y) T') : θ.AdvanceOK I b (T + T') :=
  (h.add_iff y).mpr h'

theorem advance_add (h' : θ.AdvanceOK I (θ.advance I b T y) T') (y' : ℝ) :
    θ.advance I b (T + T') (y + y') = θ.advance I (θ.advance I b T y) T' y' := by
  have ht := h'.times
  rw [h.time_advance] at ht
  apply Prod.ext
  · conv => rhs; rw [advance, h.time_advance]
    rw [advance, mul_add, add_comm]
    exact ((θ.exterior I).flow_add_pair h.times ht).2
  · rw [add_comm y]
    exact Spinor.yaw_add D.hd y' y _

theorem advance_neg (y : ℝ) : θ.advance I (θ.advance I b T y) (-T) (-y) = b := by
  rw [← h.advance_add (h.neg y), add_neg_cancel, add_neg_cancel, advance_zero]

private theorem aux (g : D.Symmetry) :
    (g.inputs θ).AdvanceOK I (g.base b) T ∧
      ∀ y, (g.inputs θ).advance I (g.base b) T y = g.base (θ.advance I b T y) := by
  have hm := h.good.pos.site_pos I
  obtain ⟨hr, er⟩ := Y.flow_act hm g.rot.norm_map h.times
  have hl : g.length * g.speed ^ 2 = 1 := by
    rw [sq, ← mul_assoc, g.length_mul_speed, Symmetry.speed, mul_inv_cancel₀ g.action_pos.ne']
  have ht : g.length / g.speed = g.time := by
    rw [Symmetry.speed, div_inv_eq_mul, Symmetry.length, Symmetry.time, ← pow_succ]
  have ht' : (g.inputs θ).lam * (g.inputs θ).time I (g.base b).1 * T =
      g.time * (θ.lam * θ.time I b.1 * T) := by
    change θ.lam * (g.inputs θ).time I (g.stick b.1) * T = _
    rw [g.time_inputs θ I _ h.good.pos h.good.dom, mul_left_comm, mul_assoc]
  have hs := Y.flow_scale hm g.length_pos g.speed_pos.ne' hr
  rw [hl, one_mul, ht, ← ht', er] at hs
  refine ⟨⟨h.good.symmetry g, hs.1⟩, fun y => Prod.ext hs.2 ?_⟩
  have hb := congrArg Prod.snd (g.base_yaw y b)
  exact hb.symm

theorem symmetry (g : D.Symmetry) : (g.inputs θ).AdvanceOK I (g.base b) T := by
  exact (aux h g).1

theorem advance_symmetry (g : D.Symmetry) (y : ℝ) :
    (g.inputs θ).advance I (g.base b) T y = g.base (θ.advance I b T y) := by
  exact (aux h g).2 y

omit h in
theorem hasDerivAt {t : ℝ} {s a : ℝ → ℝ} {s' a' : ℝ} (h : θ.AdvanceOK I b (s t))
    (hs : HasDerivAt s s' t) (ha : HasDerivAt a a' t) :
    HasDerivAt (fun x => θ.advance I b (s x) (a x))
      (θ.advanceVec I (θ.advance I b (s t) (a t)) s' a') t := by
  have hz := ((θ.exterior I).hasDerivAt_flow h.times).scomp_of_eq t
    (hs.const_mul (θ.lam * θ.time I b.1)) rfl
  have hu := (Spinor.hasDerivAt_yaw b.2 (a t)).scomp t ha
  rw [Spinor.ham_I, smul_smul, ← div_eq_mul_inv] at hu
  rw [advanceVec, h.time_advance]
  have hboth := hz.prodMk hu
  exact hboth

end AdvanceOK

end OAI.MathematicalPhysics.NewtonianGravity.Three.Dim.Inputs

end
end

/-!
## Full lifts: composition, symmetry, analyticity
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open scoped FastCore

open Two Two.Final Filter
open scoped Topology

variable {D : Dim} {I : D.Idx} {A B : Arr D.d} {s t u : Prim D.d} {a : D.Args}

@[simp] theorem fullLift_one (I : D.Idx) (s : Prim D.d) (a : D.Args) :
    fullLift I 1 s a = a.2 := by
  rw [fullLift, Arr.clock_one, Arr.yaw_one, Dim.Inputs.advance_zero]
  exact Prod.ext rfl ((pairsPC _).symm_apply_apply _)

namespace LiftOK

variable (h : LiftOK I A s t a)

theorem one (h : a.1.Good I a.2.1) (hs : s.Good (a.loc I).1) : LiftOK I 1 s s a := by
  refine ⟨Arr.reg_one hs, ?_⟩
  rw [Arr.clock_one]
  exact .zero h

include h

theorem good : a.1.Good I a.2.1 := h.adv.good

theorem good_fullLift : a.1.Good I (fullLift I A t a).1 :=
  h.adv.good_advance _

theorem α_fullLift :
    a.1.α I (fullLift I A t a).1 = a.1.α I a.2.1 := h.adv.α_advance _

theorem J_fullLift :
    D.J a.1.lam (fullLift I A t a).1 = D.J a.1.lam a.2.1 := h.adv.J_advance _

theorem loc_fullLift :
    Dim.Args.loc (a.1, fullLift I A t a) I = A.eval (a.loc I) :=
  Prod.ext h.α_fullLift ((pairsPC _).apply_symm_apply _)

omit h in
theorem mul (hb : LiftOK I B t u (a.1, fullLift I A t a)) (ha : LiftOK I A s t a) :
    LiftOK I (B * A) s u a := by
  have hb' := hb.reg
  rw [ha.loc_fullLift] at hb'
  refine ⟨hb'.mul ha.reg, ?_⟩
  rw [hb'.clock_mul ha.reg, ← ha.loc_fullLift]
  exact ha.adv.add (y := A.yaw t (a.loc I)) hb.adv

omit h in
theorem fullLift_mul (hb : LiftOK I B t u (a.1, fullLift I A t a)) (ha : LiftOK I A s t a) :
    fullLift I (B * A) u a = fullLift I B u (a.1, fullLift I A t a) := by
  have hb' := hb.reg
  rw [ha.loc_fullLift] at hb'
  rw [fullLift, hb'.clock_mul ha.reg, hb'.yaw_mul ha.reg]
  rw [fullLift, ha.loc_fullLift]
  have hu := hb.adv
  rw [ha.loc_fullLift] at hu
  exact Prod.ext (ha.adv.advance_add (y := A.yaw t (a.loc I)) hu _) rfl

theorem inv : LiftOK I (A⁻¹) t s (a.1, fullLift I A t a) := by
  constructor
  · rw [h.loc_fullLift]
    exact h.reg.inv
  · rw [h.loc_fullLift, h.reg.clock_inv]
    exact h.adv.neg (A.yaw t (a.loc I))

theorem fullLift_inv : fullLift I (A⁻¹) s (a.1, fullLift I A t a) = a.2 := by
  rw [← h.inv.fullLift_mul h, inv_mul_cancel, fullLift_one]

theorem symmetry (g : D.Symmetry) : LiftOK I A s t (g.vargs a) := by
  constructor
  · rw [loc_symmetry h.good]
    exact h.reg
  · rw [loc_symmetry h.good]
    exact h.adv.symmetry g

theorem fullLift_symmetry (g : D.Symmetry) :
    fullLift I A t (g.vargs a) = g.vbox (fullLift I A t a) := by
  rw [fullLift, loc_symmetry h.good]
  exact Prod.ext (h.adv.advance_symmetry g _) rfl

private theorem analytic_aux :
    AnalyticAt ℝ (fullLift I A t) a ∧ ∀ᶠ x in 𝓝 a, LiftOK I A s t x := by
  have hx := analytic_loc h.good
  have p := analyticAt_fst.prod ((AnalyticAt.ngFst analyticAt_snd).prod
    ((h.reg.analytic_clock.comp_of_eq hx rfl).prod (h.reg.analytic_yaw.comp_of_eq hx rfl)))
  obtain ⟨ht, ha⟩ := h.adv.reg (A.yaw t (a.loc I))
  have hb := p.continuousAt.eventually ht
  have hz := h.reg.analytic_f.comp_of_eq hx rfl
  let e := (pairsPC D.d).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hF := (ha.analyticAt.comp_of_eq p rfl).prod (AnalyticAt.ngClm hz e)
  exact ⟨hF, ((hx.continuousAt.eventually h.reg.eventually).and hb).mono
    fun _ p => ⟨p.1, p.2⟩⟩

theorem analytic : AnalyticAt ℝ (fullLift I A t) a := by
  exact (analytic_aux h).1

theorem eventually : ∀ᶠ x in 𝓝 a, LiftOK I A s t x := by
  exact (analytic_aux h).2

end LiftOK

end OAI.MathematicalPhysics.NewtonianGravity.Three
