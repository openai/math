module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.AlgebraicSNCModel
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Field
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-!
# Algebraicity of ratios
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG _root_.AlgebraicGeometry.PSpace
variable {s : PureDomain} {V : PeriodQuotient s}

lemma fld_local {X Y : Type} [Var X] [QForm X] [Var Y] [QForm Y]
    {f : X → Y} {x} (h : QMorphAt f x) :
    fld (f x) ≤ fld x :=
  fld_le_fld_iff.mpr fun σ e => by rw [h.qconj_apply,e]

namespace SNCModel.EquivariantDerivation

variable {C : SNCModel V} {δ : CDer} (W : C.EquivariantDerivation δ) {L : FlagLine s} {d : s.D}

lemma steady_of_one {v} (hv : v ∈ L.line d) (hn : v ≠ 0)
    (h : (W.rays L d).act v ∈ L.line d) : d ∈ W.steady L := by
  intro w hw
  obtain ⟨a,rfl⟩ := L.line_mul hv hn hw
  rw [Slot.rule]
  exact add_mem (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ hv)

lemma steady_move {g} (hg : g ∈ s.H) (h : d ∈ W.steady L) :
    g • d ∈ W.steady L := by
  obtain ⟨v,hv,n⟩ := L.line_nonzero d
  apply W.steady_of_one ((L.mem_smul_iff g d).mpr hv) (L.r_smul_ne g n)
  rw [W.act_rays L hg,L.mem_smul_iff]
  exact h v hv

lemma steady_field [QForm V.X] [QForm C.T] (G : C.AlgebraicSNCModel)
    (hd : fld (V.p d) ≤ δ.constField) (h : L.Has V.Γ d) : d ∈ W.steady L := by
  obtain ⟨f,hf,n⟩ := h
  apply W.steady_of_one (hf.mem d) n
  obtain ⟨_,_,z,_,hz⟩ := G.snc (C.p d)
  have r : δ ∘ (z ∘ C.p) d = 0 :=
    funext fun i => hd (G.u.fld_le _ (fld_local hz.qmorphAt (coord_mem_fld _ i)))
  have e := W.coefficientDeriv_eq G hz hf
  rw [lineDeriv,coefficientDeriv,r,map_zero,sub_zero] at e
  rw [e]
  exact (W.delta_form hf).mem _

end SNCModel.EquivariantDerivation

lemma FormEmbedding.ratio (P : FormEmbedding V) [QForm V.X] {C : SNCModel V} [QForm C.T] (G : C.AlgebraicSNCModel)
    (g) (hg : g ∈ s.H) (d i j) (hi : P.f i d ≠ 0) :
    ∃ c : ℂ, IsAlgebraic (fld (V.p d)) c ∧
      P.L.R (s.r g⁻¹) *ᵥ P.f j (g • d) = c • P.f i d := by
  have h := (P.L.mem_smul_iff g⁻¹ _).mpr ((P.form j).mem (g • d))
  rw [inv_smul_smul] at h
  obtain ⟨c,hc⟩ := P.L.line_mul ((P.form i).mem d) hi h
  refine ⟨c,FieldDerivation.isAlgebraic_iff_deriv_zero.mpr ?_,hc.symm⟩
  intro D
  let δ : CDer := D.restrictScalars ℚ
  have k : fld (V.p d) ≤ δ.constField := fun x hx => D.map_algebraMap ⟨x,hx⟩
  obtain ⟨W⟩ := C.vane G.bright δ
  obtain ⟨a,r⟩ := P.sync _ _ W
  have hd := W.steady_field G k ⟨_,P.form i,hi⟩
  refine Slot.proportion (c := c) _ hi (r i d hd) ?_
  have t := W.act_rays P.L (s.H.inv_mem hg) (g • d) (P.f j (g • d))
  rw [inv_smul_smul,r j _ (W.steady_move hg hd),mulVec_smul,← hc] at t
  exact t

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
