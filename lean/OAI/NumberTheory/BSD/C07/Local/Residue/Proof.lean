module

public import OAI.NumberTheory.BSD.C07.Local.Residue.Defs
public import OAI.NumberTheory.BSD.Cat.Cyl.API
import OAI.NumberTheory.BSD.C07.Local.Residue.Pre
import OAI.NumberTheory.BSD.C07.Local.Residue.Specialize
import OAI.NumberTheory.BSD.Cat.Ultra.Exists
import OAI.NumberTheory.BSD.Cat.Ultra.TensorDesc
import OAI.NumberTheory.BSD.Cat.Ultra.Accompanies
import OAI.NumberTheory.BSD.Cat.Ultra.Limit

namespace OAI.NumberTheory.BSD.AC.Place

open ShaFiniteness Stage Filter

public theorem residueProof [Cylinders] [BarePlace.EvalGap] : ResidueGap := by
  constructor
  intro A _ v ω
  obtain ⟨D,t,F,m,hb,hs,hf,hv,hr,h⟩ := Germ.exists_pre ω
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have : UFree u := ⟨_, tendsto_id.mono_left (Ultrafilter.of_le _)⟩
  obtain ⟨E,hb',_,P,he,hu⟩ := Transport.exists_ultra (fun _ => D) u
  have := hu.strict
  have := hu.full
  obtain ⟨t',⟨m'⟩,hv'⟩ := hu.exists_tensor
  have := hu.presents.tensorFlat
  have ha (X) : P.adm (fun _ => F.obj X) :=
    hu.adm ⟨(F.obj X).vol, Eventually.of_forall (fun _ => by rw [Pi.one_apply,one_mul])⟩
  apply Germ.specialize v ω (P.diag (fun _ => F) ha)
  intro X
  change Germ.Has _ (P.obj (ha X)).vol
  have lim := hu.tendsto_vol (P.root (ha X))
  simp only [Pi.one_apply, one_mul] at lim
  rw [tendsto_nhds_unique lim tendsto_const_nhds, h]
  exact Germ.has_dens ω X

end OAI.NumberTheory.BSD.AC.Place
