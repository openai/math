module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PortableRepairAPI.RepairAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Ordinary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagRetAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI
public import OAI.NumberTheory.Langlands.Base.TransportAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Loss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.Base.Good

/-!
# Portable: repair for P4

P1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability



open Cardinal

theorem valid_room [Base.HaveHome] [PlaceBridgeAPI] (B : Base) [B.Valid] :
    Room (designated B) := by
  obtain ⟨r⟩ := B.nonempty_home UFrame.omega (by simp [aleph0_le_continuum])
  obtain ⟨ι,h,v,q,s,t⟩ := (designated_escapes B).room r.p
  refine ⟨ι,h,v,q,s,?_⟩
  rintro i _ ⟨F,w,rfl⟩
  exact t i _ ⟨_,⟨F,w,rfl⟩,⟨r.place F w⟩⟩

variable [Base.HaveHome] [PlaceBridgeAPI] [Engine] [ECRetAPI] [FormCompleteAPI]

theorem valid (B : Base) [B.Valid] {A : B.R.Bundle} (a : Accessible A) :
    Correctable A A.slope (designated B) := by
  obtain ⟨Λ,h⟩ := B.exists_ec
  have := h.diagRet
  have := FormCompleteAPI.ec h
  exact Engine.correct (ordinary_sizes B.ordinary) (valid_room B) a

theorem repair : PortableRepairAPI := by
  constructor
  intro B _ p X A f hf
  have a : Accessible A := ⟨B.R.unit, B.R.ofN X, NeutralTensor.unit, B.R.rank_unit,
    B.R.neutral_ofN X, A.gen, A.map _ f, (tRUnit _).inv,
    (A.monic_map_iff _ _).mpr hf, (tRUnit _).inv_epic⟩
  obtain ⟨Z,z,u,⟨k⟩⟩ := (valid B a).2 0
  have m : B.prime p ∈ designated B := ⟨_,_,rfl⟩
  exact ⟨k.semistable.neutral.inN,z.inN,u,k.L,k.g,k.f,fun _ _ =>
    ⟨k.hg.window _ m .., k.hf.window _ m ..⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
