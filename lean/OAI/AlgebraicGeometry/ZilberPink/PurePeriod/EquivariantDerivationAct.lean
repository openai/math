module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.EquivariantDerivationVec
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FlagLineLie
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsTwist
import OAI.AlgebraicGeometry.ZilberPink.AG.QBasics

/-!
# Action in marking

On vectors and FlagLine vectors.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG
variable {s : PureDomain} {δ : CDer}

lemma δ_zero_vec {n : Type} [Finite n] (δ : CDer) {v : n → ℂ} (h : QPt v) :
    δ ∘ v = 0 :=
  funext fun i => δ.eq_zero_qbar (qpt_complex.mp (qpt_pi_iff.mp h i))

lemma δ_zero_mat {m n : Type} [Finite m] [Finite n] (δ : CDer) {M : Matrix m n ℂ} (h : QPt M) :
    M.map δ = 0 := by
  ext i j
  exact δ.eq_zero_qbar (qpt_complex.mp ((qmorph_matrix_apply _ _).map_qpt h))

lemma PureDomain.qpt_r (s : PureDomain) {g} (hg : g ∈ s.H) : QPt (s.r g) :=
  qpt_iff_isRationalPoint.mpr ((s.r_rat g hg).mono (L := qbar))

lemma FlagLine.qgen (L : FlagLine s) {d} (hd : d ∈ s.cm) :
    ∃ v ∈ L.line d, QPt v ∧ v ≠ 0 := by
  by_contra! h
  obtain ⟨v,hv,n⟩ := L.line_nonzero d
  have e : L.line d ≤ ⊥ := by
    nth_rw 1 [show L.line d = _ from (Groups.definedOver_iff_span_rat.mp (L.cm d hd)).symm]
    exact Submodule.span_le.mpr fun w hw => (Submodule.mem_bot _).mpr
      (h w hw.1 (qpt_iff_isRationalPoint.mpr hw.2))
  exact n ((Submodule.mem_bot _).mp (e hv))

namespace SNCModel.EquivariantDerivation

variable {V : PeriodQuotient s} {C : SNCModel V} (W : C.EquivariantDerivation δ) (L : FlagLine s)

abbrev core (d) := vs δ (W.β d)

abbrev rays (d) := vs δ (L.lie (W.β d))

lemma core_h {g} (hg : g ∈ s.H) (d) :
    (ms δ (W.β (g • d)) (W.β d)).act (s.r g) = 0 := by
  rw [ms_act,δ_zero_mat δ (s.qpt_r hg),zero_add,W.eqvt g hg,sub_self]

lemma rays_h {g} (hg : g ∈ s.H) (d) :
    (ms δ (L.lie (W.β (g • d))) (L.lie (W.β d))).act (L.R (s.r g)) = 0 := by
  rw [L.act_matrix,W.core_h hg,map_zero]

lemma act_core {g} (hg : g ∈ s.H) (d v) :
    (W.core (g • d)).act (s.r g *ᵥ v) = s.r g *ᵥ (W.core d).act v := by
  rw [core, act_mulVec δ _ (W.β d),W.core_h hg,zero_mulVec,zero_add]

lemma act_rays {g} (hg : g ∈ s.H) (d v) :
    (W.rays L (g • d)).act (L.R (s.r g) *ᵥ v) =
      L.R (s.r g) *ᵥ (W.rays L d).act v := by
  rw [rays, act_mulVec δ _ (L.lie (W.β d)),W.rays_h L hg, zero_mulVec,zero_add]

lemma act_line {d} (hd : d ∈ s.cm) {v} (hv : v ∈ L.line d) :
    (W.rays L d).act v ∈ L.line d := by
  obtain ⟨w,hw,q,n⟩ := L.qgen hd
  obtain ⟨c,rfl⟩ := L.line_mul hw n hv
  rw [Slot.rule,rays,vs_act,δ_zero_vec δ q,zero_add]
  refine add_mem (Submodule.smul_mem _ _ (L.lie_line ?_ hw)) (Submodule.smul_mem _ _ hw)
  exact s.cm_centralizer d hd (W.β d) fun g hg e => by
    rw [Commute,SemiconjBy,← W.eqvt g hg,e]

end SNCModel.EquivariantDerivation
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
