module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Arc
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.MatrixHol
public import OAI.AlgebraicGeometry.ZilberPink.Pink.HodgeWeights
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FlagLineBasic
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Forms
import OAI.AlgebraicGeometry.ZilberPink.Pink.HolomorphicGroup

/-!
# Plücker lamp restricted to Jacobi arcs
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
open OAI.NumberTheory.Transcendence Analytic Groups
open Jacobi Pink PurePeriod AG
open Set Filter _root_.Topology Matrix
open scoped Matrix.Norms.Operator Plot PointedDomain

variable {s : System} {J S B : PointedDomain} {KJ : J.Level} {KS : S.Level} {KB : B.Level}
  (c : Table s J S B KJ KS KB)


abbrev rep : J.P →* B.P.Mat := (Units.coeHom _).comp (B.P.std.comp c.I.hom)

lemma reg_rep : Regular c.rep := by
  change Regular (fun g => (c.I g).val.val)
  have := c.I.regular
  fun_prop

lemma unit_rep (g) : IsUnit (c.rep g) := (c.I g).val.isUnit

lemma push_of_align {g} {h h'} (a : Hodge.Align (c.I g) h h') :
    OAI.NumberTheory.Transcendence.MumfordTate.Spec.push (c.rep g) h.F = h'.F := by
  ext i v
  have e : c.rep g *ᵥ c.rep g⁻¹ *ᵥ v = v := by
    rw [mulVec_mulVec, ← map_mul, mul_inv_cancel,map_one,one_mulVec]
  rw [← e, OAI.NumberTheory.Transcendence.MumfordTate.Spec.mulVec_mem_push_iff (c.unit_rep _)]
  exact a _ _

lemma act_align {g} (h : g ∈ J.moves) (x) :
    Hodge.Align g (J.h x) (J.h (J.act g x)) :=
  Hodge.align_of_conj (PointedDomain.h_act h x)

variable [DomainLaws] [PureDomainLaws]
abbrev flag (x : J.dom) : OAI.NumberTheory.Transcendence.MumfordTate.Spec.Filtration c.stage.n := ((J.h x).map c.I).F

lemma arc_flag {x z} (h : (x,z) ∈ c.tube) :
    OAI.NumberTheory.Transcendence.MumfordTate.Spec.push (c.rep (c.n z)) (c.flag x) = c.stage.F (c.arc x z) :=
  c.push_of_align (c.dom.arc_flag h)

lemma color (x) : c.stage.Color (c.flag x) := by
  obtain ⟨z,h⟩ := (c.tube_high x).exists
  have := (c.stage.color (c.arc x z)).move (c.unit_rep (c.n z)⁻¹)
  rwa [← c.arc_flag h,← OAI.NumberTheory.Transcendence.MumfordTate.Spec.push_mul,← map_mul, inv_mul_cancel,
    map_one, OAI.NumberTheory.Transcendence.MumfordTate.Spec.push_one] at this

variable [QForm (B.Base s KB)] (F : Forms c.venue)

/-- The Plücker action matrix. -/
abbrev A : J.P →* Matrix F.L.m F.L.m ℂ := F.L.R.comp c.rep

lemma A_reg : Regular (c.A F) := F.L.regular.comp c.reg_rep
lemma A_hol (g) : HolAt (c.A F) g :=
  regAt_matrix.mpr fun i j => Plot.regAt ((c.A_reg F).matrix_apply i j) g

lemma A_inj (g) : Function.Injective (c.A F g).mulVec :=
  mulVec_injective_of_isUnit (F.L.unit (c.unit_rep g))

lemma A_ne (g) {v} (h : v ≠ 0) : c.A F g *ᵥ v ≠ 0 :=
  (c.A_inj F g).ne h |>.trans_eq (mulVec_zero _)

abbrev line (x) := F.L.flagSpace (c.flag x)

lemma mem_align {x y g v} (a : Hodge.Align g (J.h x) (J.h y)) (hv : v ∈ c.line F x) :
    c.A F g *ᵥ v ∈ c.line F y := by
  have e : OAI.NumberTheory.Transcendence.MumfordTate.Spec.push _ (c.flag x) = c.flag y := c.push_of_align (a.map c.I)
  rw [line, ← e]
  exact (F.L.mem_move_iff (c.color x) (c.unit_rep g)).mpr hv

lemma prop {x v w} (hv : v ∈ c.line F x) (hne : v ≠ 0) (hw : w ∈ c.line F x) :
    ∃ a : ℂ, a • v = w :=
  F.L.bulb_mul (c.color _) hv hne hw

lemma stable {x g v} (h : c.lev g = 1) (a : Hodge.Align g (J.h x) (J.h x))
    (hv : v ∈ c.line F x) : c.A F g *ᵥ v = v := by
  rcases eq_or_ne v 0 with rfl | n
  · exact mulVec_zero _
  obtain ⟨b,hb⟩ := c.prop F hv n (c.mem_align F a hv)
  obtain ⟨f,hf,h0,e⟩ := c.grp.shrink g
  have t : Tendsto (fun z : ℂˣ => ‖c.A F (f z) - 1‖) drip (𝓝 0) := by
    have u := (((c.A_hol F _).comp (Plot.regAt hf 0)).continuousAt.tendsto.comp drip_val)
    simpa [Function.comp_def,h0,h] using (u.sub_const 1).norm
  suffices ‖b-1‖ ≤ 0 by
    rw [← hb, sub_eq_zero.mp (norm_le_zero_iff.mp this),one_smul]
  refine ge_of_tendsto t (.of_forall fun z => ?_)
  have le := linfty_opNorm_mulVec (c.A F (f z) - 1) (c.A F (c.w z) *ᵥ v)
  have fact (w : F.L.m → ℂ) : b • w - w = (b-1) • w := by rw [sub_smul,one_smul]
  conv_lhs at le =>
    rw [sub_mulVec,mulVec_mulVec,← map_mul,e,inv_mul_cancel_right,map_mul,
      ← mulVec_mulVec,← hb,mulVec_smul,one_mulVec,fact,norm_smul]
  exact le_of_mul_le_mul_right le (norm_pos_iff.mpr (c.A_ne F _ n))

lemma compare {x y g h v} (a : Hodge.Align g (J.h x) (J.h y))
    (b : Hodge.Align h (J.h x) (J.h y)) (e : c.lev g = c.lev h)
    (hv : v ∈ c.line F x) :
    c.A F g *ᵥ v = c.A F h *ᵥ v := by
  apply c.A_inj F h⁻¹
  rw [mulVec_mulVec,mulVec_mulVec,← map_mul, ← map_mul,
    inv_mul_cancel,map_one,one_mulVec]
  exact c.stable F (by rw [map_mul,map_inv,e,inv_mul_cancel]) (b.inv.mul a) hv

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
