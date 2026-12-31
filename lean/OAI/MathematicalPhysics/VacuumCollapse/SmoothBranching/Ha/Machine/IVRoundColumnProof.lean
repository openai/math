module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.IVRoundColumn
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabAlmanacLabel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVSquareSafety
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ground
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Construction of periodic columns

Proof of `ColumnAPI`.
-/

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Ha Stabilization.Branching.Ha.Machine

open Set SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

open SmoothBranching.Ha.Reactor Stabilization.Branching.Ha.Reactor
open scoped ContDiff

variable {P : ℝ} {u : U}

/-! ## Clock multiplier -/

private theorem rise_zero (P : ℝ) : rise P 0 = 0 := by simp [rise]

private theorem rise_add (hp : 0 < P) (t : ℝ) : rise P (t + P) = rise P t + 1 := by
  rw [rise, rise, add_div, div_self hp.ne', add_mul, one_mul, Real.sin_add_two_pi,
    add_sub_right_comm]

private theorem rise_deriv (P : ℝ) : HasDerivAt (rise P) 0 0 := by
  have h := (hasDerivAt_id' (0 : ℝ)).div_const P
  have interval : (2 * Real.pi) ≠ 0 := by positivity
  simpa only [zero_div, zero_mul, Real.cos_zero, one_mul, mul_div_cancel_right₀ _ interval,
    sub_self] using! h.sub (((h.mul_const (2 * Real.pi)).sin).div_const (2 * Real.pi))

private theorem ramp_class (P : ℝ) {k : ℕ} (h : u.Class k univ) :
    (ramp P u).Class k univ := by
  have cm : ContDiff ℝ k (fun z : V 4 => rise P (z 0)) := by unfold rise; fun_prop
  exact fun t ht x => cm.contDiffAt.smul (h t ht x)

private theorem ramp_per (P : ℝ) (h : u.Per univ) : (ramp P u).Per univ :=
  fun t ht x n => congrArg (rise P t • ·) (h t ht x n)

private theorem ramp_safe (P : ℝ) {c : Shop} (h : ∀ t, c.Safe t (u t)) (t) :
    c.Safe t (ramp P u t) :=
  (h t).smul _

private theorem ramp_start (P : ℝ) (h : u.Class 1 univ) :
    (ramp P u).pair 0 = 0 := by
  refine Prod.ext ?_ (funext fun x => ?_)
  · change rise P 0 • u 0 = 0
    rw [rise_zero, zero_smul]
  · simpa only [rise_zero, zero_smul, add_zero] using!
      ((rise_deriv P).smul (h.hasDerivAt (mem_univ 0) x)).deriv

private theorem advance_ramp (hp : 0 < P) (h : Function.Periodic u P) :
    Ground.advance P (ramp P u) = ramp P u + u := by
  funext t
  change rise P (t + P) • u (t + P) = rise P t • u t + u t
  rw [rise_add hp, h, add_smul, one_smul]

private theorem ramp_end (hp : 0 < P) (h : Function.Periodic u P) (hc : u.Class 1 univ) :
    (ramp P u).pair P = u.pair 0 := by
  have e := pair_advance (u := ramp P u) (r := P) (t := 0)
  rw [advance_ramp hp h, (ramp_class P hc).pair_add hc (mem_univ _),
      ramp_start P hc, zero_add, zero_add] at e
  exact e.symm

private theorem column_periodic [RunAPI] {m : Machine SymIx} {c : Shop}
    (st : m.Stationary c P) (hc : u.Class 2 univ) (hp : Function.Periodic u P)
    (he : m.op u = 0) :
    Function.Periodic (m.column P u) P := by
  have e := st.basic.advance_op st.periodic.aligned (mapsTo_univ ..) st.basic.window_univ
    (ramp_class P hc)
  rw [st.periodic.advance, advance_ramp st.pos hp, map_add, he, add_zero] at e
  exact fun t => (e (mem_univ t)).symm

/-! ## Return identity -/

open SmoothBranching.Micro Stabilization.Branching.Micro Stabilization Filter
open scoped Topology

public theorem providesColumn [Taylor.API] [LabelAPI] [RunAPI] [ClipAPI] [RegAPI] [ParaPhysAPI] :
    ColumnAPI where
  off {γ P r k u} h hc t x ho hz := by
    rw [show (machine γ r).column P u = _ from (h.deval_eq_op (ramp_class P hc)).symm]
    exact (Taylor.API.wave γ).off1 ho _ (Shop.Torus.j2_of_blank
      (hz.mono fun z hz => show rise P (z 0) • u.uncurry z = 0 by rw [hz]; exact smul_zero _))
  pass {γ P r k j u} h lo hi hu he := by
    have st := h.stationary
    let m := machine γ r
    have uc : u.Class 2 univ := hu.cd (by omega)
    have rc := ramp_class P uc
    have rp := ramp_per P hu.per
    have rs := ramp_safe P hu.safe
    have periodic := column_periodic st uc hu.periodic he
    have eq : m.column P u = _ := (h.deval_eq_op rc).symm
    have per : (m.column P u).Per univ := by
      rw [eq]
      exact (Taylor.API.wave γ).per1 h.based h.hub.per rc rp
    have cd : (m.column P u).Class j univ := by
      rw [eq]
      apply (Taylor.API.wave γ).class1 h.based
      · exact h.hub.shape.of_le (by exact_mod_cast show j + 1 ≤ k by omega)
      · exact Iso_class (Iso_of_le h.hub.iso.choose_spec hi) isOpen_univ
      · exact ramp_class _ (hu.cd (by omega))
    have prof : Profile j (m.column P u) := by
      refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_, fun t => per t trivial⟩
      simpa using cd _ (mem_univ (z 0)) (sp z)
    refine ⟨⟨per, h.op_safe rc rs, periodic, prof.iso periodic st.pos⟩, ?_⟩
    let T := Icc 0 P
    have span : Span T := .Icc st.pos
    have wave : (Wave 20 T).mem (ramp P u) :=
      let rc : (ramp P u).Class 21 T :=
        (ramp_class P (hu.cd (by omega))).mono (subset_univ _)
      let rp : (ramp P u).Per T := fun _ _ => rp _ trivial
      Iso_wave_mem (rc.mem_iso_compact rp span isCompact_Icc) span rp (rc.of_le (by decide))
        (by decide) (by norm_num)
    have sol : m.Sol r.shop 20 T (m.column P u) (ramp P u) :=
      ⟨wave, h.torus.fits span wave (fun t _ => rs t),
        rc.mono (subset_univ _), fun _ _ _ _ => rfl⟩
    have e := st.terminal le_rfl sol
    have h1 : u.Class 1 univ := hu.cd (by omega)
    rw [ramp_end st.pos hu.periodic h1, ramp_start P h1, map_zero, zero_add] at e
    exact e.symm

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ha.Machine.providesColumn

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine
