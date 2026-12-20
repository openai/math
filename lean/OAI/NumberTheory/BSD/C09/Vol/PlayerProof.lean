module

public import OAI.NumberTheory.BSD.C09.Vol.PlayerAPI
public import OAI.NumberTheory.BSD.C09.Vol.VolumeAPI
public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
public import OAI.NumberTheory.BSD.C09.Width.API
public import OAI.NumberTheory.BSD.C09.Center.Spec
public import OAI.NumberTheory.BSD.C09.Derivative.Spec
public import OAI.NumberTheory.BSD.C09.Spread.Spec
import OAI.NumberTheory.BSD.C09.Vol.Proof
import OAI.NumberTheory.BSD.C09.Vol.ProfileMass
import OAI.NumberTheory.BSD.C09.Rigid.Saturation

/-! # Central multiplicity assembly -/

noncomputable section
namespace OAI.NumberTheory.BSD.C09.Vol.PlayerProof

variable [ArenaAPI] [SectionAPI] [VolumeAPI] [Width.API] [Center.API]
  [Derivative.API] [Spread.API]

private theorem master
    {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup}
    {T : Kernel A G} [T.Sound]
    {N : Numerics} (h : Model T N) (s : Silks T) : N.Master := by
  have := h.basic
  have := Width.API.compare h
  have := Center.API.centered h s
  have := Width.API.tri h s
  obtain ⟨L⟩ := Width.API.layer h
  have := Derivative.API.varies N h.standard T.cost T.cost_good h.regular h.bound L
  have := Rigid.rigid N
  obtain ⟨hpi,hsp⟩ := Spread.API.spread h s
  constructor
  exact N.V_repeat

public theorem playerAPI : PlayerAPI where
  exists_full := by
    intro G hG D T hT M s hcode htr hM a ha C hC hreg hb
    let N : Numerics := {
      a := a
      pos := ha
      C := C
      C_nonneg := hC
      vol := fun P => T.volume (P.profile G)
    }
    have h : Model T N := {
      standard := hG
      regular := hreg
      bound := hb
      vol := fun _ _ => rfl
    }
    refine ⟨N,rfl,{
      sound := hT
      master := master h s
      model := h
      code_K := hcode
      tr_K := htr
      silks := ⟨s⟩
      pressure := hM
      len_sec_mask := ?_
    }⟩
    intro ι _ _ b B i q
    simpa only [B.eff_profile hG] using!
      hM.len_sec_mask b (h.regular_graph B) i q

end OAI.NumberTheory.BSD.C09.Vol.PlayerProof
