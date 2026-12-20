module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVFamily
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FiberBC
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pull
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic

/-! # Base change for cohomology of AVs, closing UVBC -/

public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open ModSh Limits

instance : UVBC where
  good {R} _ _ _ {X} f _ _ i n h := by
    have : IsProper f := by apply IsProjective.isProper
    have t := X.𝒪.vb_self
    have fd : X.𝒪.self.FiberDim f i n := by
      intro k _ σ
      obtain ⟨Y,p,q,sq,dim⟩ := h σ
      let g := pullback.snd f (Sp.map σ)
      have := g.noetherian_dom
      have pb : IsPullback sq.isoPullback.hom q g (Sp.map (.id k)) := by
        rw [Sp.map_id]
        exact IsPullback.of_horiz_isIso ⟨by rw [sq.isoPullback_hom_snd, Category.comp_id]⟩
      rw [(pbSelf _).h_eq,
        ← sq.isoPullback.hom.map𝒪.isBC_toMod.h_eq pb
          (pullback f (Sp.map σ)).𝒪.vb_self.fp.qc]
      exact dim
    obtain ⟨pr, bc, _⟩ := fd.baseChange t.fp (t.flatOver f) (.inl inferInstance)
    let := f.osc
    exact {
      finite := t.fp.finite_H f i
      flat := by
        have : Module.Projective R (X.OH i) := pr
        infer_instance
      bc sq := bc.bc sq (Scheme.Hom.map𝒪 _).isBC_toMod
    }

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
