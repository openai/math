module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemBasic
public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemRegularComplex

/-! # Regularity of state operations: linear terms -/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace BlackHoleFormation.Pulse.AP
open scoped Reg

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

open scoped ContDiff

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

ap_rules ap_trip [F, F, F] : trip where n z := by
  unfold trip
  ap_reg

ap_rules ap_quad [F, F, F, F] : quad where n z := by
  unfold quad
  ap_reg

end

ap_rules pt_turn [ℂ, Pt] : Pt.turn where n z := by
  unfold Pt.turn Pt.u
  ap_reg

ap_rules pt_v [Pt] : Pt.v where n z := by
  unfold Pt.v
  ap_reg

ap_rules pt_w [Pt] : Pt.w where n z := by
  unfold Pt.w
  ap_reg

ap_rules pt_u [Pt] : Pt.u where n z := by
  unfold Pt.u
  ap_reg

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {x : E}

/-- Evaluate the derivative componentwise. -/
theorem fderiv_slot {α : Type*} {f : E → α → F} (h : DifferentiableAt ℝ f x) (i v) :
    fderiv ℝ (fun y => f y i) x v = fderiv ℝ f x v i :=
  DFunLike.congr_fun (fderiv_apply h i) v

@[elab_without_expected_type]
theorem fderiv_afterL_of_has {f : E → F} {d : E →L[ℝ] F}
    (h : HasFDerivAt f d x) (L : F →L[ℝ] G) (v) :
    fderiv ℝ (fun y => L (f y)) x v = L (d v) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp x h).fderiv v

@[elab_without_expected_type]
theorem fderiv_afterL {f : E → F} (h : DifferentiableAt ℝ f x)
    (L : F →L[ℝ] G) (v) :
    fderiv ℝ (fun y => L (f y)) x v = L (fderiv ℝ f x v) :=
  fderiv_afterL_of_has h.hasFDerivAt L v

end

open Lean in
local macro "accessor " tag:ident " [" T:term "] " f:term:max " via " L:term : command => do
  let lemmaName := mkIdentFrom tag (tag.getId.appendBefore "fderiv_")
  `(section
      ap_rules with_diff $tag [$T] : $f where n z := ($L).contDiff.contDiffAt

      theorem $lemmaName {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
          {x : E} {s : E → $T} (h : DifferentiableAt ℝ s x) (v) :
          fderiv ℝ (fun y => $f (s y)) x v = $f (fderiv ℝ s x v) :=
        fderiv_afterL h $L v
    end)

accessor ap_rc [Row] rc via rcL
accessor ap_y [ℝ] y via yL
accessor ap_ofTriple [Triple] ofTriple via ofTripleL
accessor ap_toTriple [Row] toTriple via toTripleL

accessor conn_a [Conn] Conn.a via Conn.aL
accessor conn_b [Conn] Conn.b via Conn.bL
accessor conn_c [Conn] Conn.c via Conn.cL
accessor conn_t [Conn] Conn.t via Conn.tL
accessor conn_q [Conn] Conn.q via Conn.qL

accessor state_conn [State] State.conn via State.connL
accessor state_psi [State] State.psi via State.psiL
accessor state_a [State] State.a via State.aL
accessor state_b [State] State.b via State.bL
accessor state_c [State] State.c via State.cL
accessor state_t [State] State.t via State.tL
accessor state_q [State] State.q via State.qL

ap_rules with_diff state_ψ [State] (j : ℕ) : (fun s : State => s.ψ j) where n z :=
  (State.ψL j).contDiff.contDiffAt

ap_rules with_diff conn_mk [Row, Row, Row, Row, Row] : Conn.mk where n z :=
  Conn.mkL.contDiff.contDiffAt
ap_rules state_ofConn [Conn, Fin 5 → ℂ] : State.ofConn where n z :=
  State.ofConnL.contDiff.contDiffAt
ap_rules state_mk [Row, Row, Row, Row, Row, Fin 5 → ℂ] : State.mk where n z :=
  State.mkL.contDiff.contDiffAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {a b c t q : E → Row} {g : E → Fin 5 → ℂ}

theorem fderiv_state_ψ {s : E → State} (h : DifferentiableAt ℝ s x) (j : ℕ) (v) :
    fderiv ℝ (fun y => (s y).ψ j) x v = (fderiv ℝ s x v).ψ j :=
  fderiv_afterL h (State.ψL j) v

theorem fderiv_state_ofConn {d : E → Conn} (hd : DifferentiableAt ℝ d x)
    (hg : DifferentiableAt ℝ g x) (v) :
    fderiv ℝ (fun y => State.ofConn (d y) (g y)) x v =
      State.ofConn (fderiv ℝ d x v) (fderiv ℝ g x v) :=
  fderiv_afterL_of_has (hd.hasFDerivAt.prodMk hg.hasFDerivAt) State.ofConnL v

theorem fderiv_conn_mk (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (ht : DifferentiableAt ℝ t x)
    (hq : DifferentiableAt ℝ q x) (v) :
    fderiv ℝ (fun y => Conn.mk (a y) (b y) (c y) (t y) (q y)) x v =
      Conn.mk (fderiv ℝ a x v) (fderiv ℝ b x v) (fderiv ℝ c x v)
        (fderiv ℝ t x v) (fderiv ℝ q x v) :=
  fderiv_afterL_of_has (ha.hasFDerivAt.prodMk (hb.hasFDerivAt.prodMk
    (hc.hasFDerivAt.prodMk (ht.hasFDerivAt.prodMk hq.hasFDerivAt)))) Conn.mkL v

open AP.Extensions

theorem fderiv_state_mk (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (ht : DifferentiableAt ℝ t x)
    (hq : DifferentiableAt ℝ q x) (hg : DifferentiableAt ℝ g x) (v) :
    fderiv ℝ (fun y => State.mk (a y) (b y) (c y) (t y) (q y) (g y)) x v =
      State.mk (fderiv ℝ a x v) (fderiv ℝ b x v) (fderiv ℝ c x v)
        (fderiv ℝ t x v) (fderiv ℝ q x v) (fderiv ℝ g x v) := by
  unfold State.mk
  rw [fderiv_state_ofConn (ha.conn_mk hb hc ht hq) hg, fderiv_conn_mk ha hb hc ht hq]
end BlackHoleFormation.Pulse.AP

end
end

end OAI.MathematicalPhysics.VacuumCollapse
