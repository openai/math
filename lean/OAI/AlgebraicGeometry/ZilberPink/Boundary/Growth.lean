module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Compactification
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineOpen

/-!
# Algebraicity by growth
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.NumberTheory.Transcendence Set
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence.Analytic

namespace Coning

/-- Smooth affine varieties have smooth projective compactifications
(we don't need density or boundary structure). -/
class Compactifications : Prop where
  smooth (X : Type) [Var X] : Smooth (model X).π → IsAffine (model X).X →
    ∃ (M : Type) (_ : Var M) (I : Type) (_ : Finite I) (i : X → M) (k : M → CP I),
      OpenImm i ∧ ClosedImm k ∧ Smooth (model M).π

variable [Compactifications]
variable {X Z : Type} [Var X] [Var Z] {C : Coning Z} {f : Z → ℂ}

lemma morph_comp (hf : ∀ z, HolAt f z) (hw : C.Weighted f)
    {j : X → Z} (hj : Morph j) (hs : Smooth (model X).π) : Morph (f ∘ j) := by
  rw [morph_iff]
  intro x
  obtain ⟨t,_,ho,hx,-,ha⟩ := exists_affine_open (x := x) Filter.univ_mem
  obtain ⟨M,_,I,_,i,k,hi,hk,hm⟩ := Compactifications.smooth t (ho.openImm_val.smooth hs) ha
  exact (ho.openImm_val.morphAt_comp_iff (x := ⟨x,hx⟩) (g := f ∘ j)).mp
    ((clear hi (hj.comp morph_val) hk hm hf hw).morphAt _)

/-- Homogeneous holomorphic functions have Zariski closed graph. -/
lemma zc_graph (hf : ∀ z, HolAt f z) (hw : C.Weighted f) :
    ZC {p : Z × ℂ | f p.1 = p.2} := by
  have cf := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  let g z := (z,f z)
  let t := {z : Z | SmoothPt z}
  have : Fact (ZLC t) := ⟨zo_smoothPt.zlc⟩
  have hk : ZK (g '' t) := by
    have : Morph (g ∘ (Subtype.val : t → Z)) :=
      morph_val.prodMk (morph_comp hf hw morph_val (zo_smoothPt.smooth_iff.mpr fun _ h => h))
    simpa only [range_comp, Subtype.range_val] using this.zk_range
  have he : {p : Z × ℂ | f p.1 = p.2} = closure (g '' t) := by
    apply Subset.antisymm
    · rintro ⟨z,a⟩ h
      exact image_closure_subset_closure_image (continuous_id.prodMk cf)
        ⟨z,dense_smoothPt z,Prod.ext rfl h⟩
    · exact closure_minimal (by rintro _ ⟨z,-,rfl⟩; rfl)
        (isClosed_eq (cf.comp continuous_fst) continuous_snd)
  rw [he,hk.closure_eq]
  exact zc_zcl

end Coning

end OAI.AlgebraicGeometry.ZilberPink.AG
