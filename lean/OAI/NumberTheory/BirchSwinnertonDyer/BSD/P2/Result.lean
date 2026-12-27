module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Weave
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.GoodAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.CompatTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Detection.Tune
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeoExists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FitGeo

/-! Assembly after detection. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

lemma provider_good (A : Arith) [Shifts A] (h : Provider A) [walk : ChainComplete A] : Good A :=
  letI := h.frame
  ⟨(goodBase_iff A).mpr ⟨FrameCompat.tensorSlope A,h.deck,h.frame,walk⟩⟩

public theorem tape_reference_aux {ι : Type}
    (u : Factorial) (P : ι → Pencil) [∀ i, (P i).IsArith] (fit : ∀ i, (P i).Fit)
    (a : ι → ℚ) (ha : ∀ i, 0 < a i) :
    ∃ (A : Arith.{0}) (_ : Shifts A) (_ : Provider A) (_ : Good A)
      (T : Tape A) (_ : T.Good) (_ : T.Detection) (J : T.Jets P),
      J.Valid u a ∧ J.Clones := by
  let F := {q : ℚ // 0 < q}
  let R : ι ⊕ F → Pencil := Sum.elim P (fun _ => Pencil.line)
  let b : ι ⊕ F → ℚ := Sum.elim a (·.1)
  have hr : ∀ i, (R i).IsArith
    | .inl i => inferInstanceAs (P i).IsArith
    | .inr _ => inferInstanceAs Pencil.line.IsArith
  have fit' : ∀ i, (R i).Fit
    | .inl i => fit i
    | .inr _ => Pencil.line_isGeom.fit
  have hb : ∀ i, 0 < b i
    | .inl i => ha i
    | .inr q => q.2
  obtain ⟨A,sh,h,walk,T,g,J,p,d,cl⟩ := available_reference u R fit' b hb (.inr ⟨1,one_pos⟩) rfl
  let L (η) (hη : 0 < η) : Detection.Lens T η :=
    let f : Unit ↪ ι ⊕ F := ⟨fun _ => .inr ⟨η,hη⟩,fun _ _ _ => rfl⟩
    ⟨hη,u,_,p f⟩
  let f : ι ↪ ι ⊕ F := ⟨Sum.inl,Sum.inl_injective⟩
  have := provider_good A h
  refine ⟨A,sh,h,this,T,g,Detection.detect T L h.world,J.restrict f,
    fun k => p (k.trans f),d,fun w => (cl w).sub ?_⟩
  intro _ m
  cases m with
  | cut hp => exact .cut hp
  | jet i x t => exact .jet (P := R) (f i) x t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
