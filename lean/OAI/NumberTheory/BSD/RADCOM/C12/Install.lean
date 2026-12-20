module
public import OAI.NumberTheory.BSD.RADCOM.C12.Stage
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.CoordTheory
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.DiagHere
import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Linear
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Linear

/-!
# Installing the last extension

The outer filter can be chosen good enough; we use the flattened
filter to get the actual place and coordinate data.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C12
open Sheet Coh Diag

public theorem installer [Limit.Theory.{1}] [Limit.DiagTheory.{1}]
    [Limit.FlattenTheory.{1,1,1}] [CoordTheory] : Installer where
  install {_ ι U} _ {V D₀} _ _ _ L _ _ := by
    obtain ⟨H,hH⟩ := exists_goodUl
    have : FreeUl H := hH.free
    have good : IsGoodUl (fubiniOn H (fun _ => U) Prod.mk) := hH.fubiniUl (fun _ => U)
    have : FreeUl (fubiniOn H (fun _ => U) Prod.mk) := good.free
    obtain ⟨D, _, ⟨M⟩⟩ := Limit.Theory.exists_limit H (fun _ => D₀)
    obtain ⟨N, ⟨ν⟩⟩ := Limit.FlattenTheory.exists_flatten
      fubiniOn.inj_prod (fun _ => V) (fun _ => L) M
    let i := N.const
    obtain ⟨p,hp⟩ := N.exists_here
    let := p.here
    have : N.Here := hp
    obtain ⟨d,hd⟩ := CoordTheory.push_more i.toStrong
    let := d.coords
    have : i.Coords := hd
    have lin : N.Linear KB := i.linear_iff.mp inferInstance
    refine ⟨H, inferInstance, D, d.coords, M, N, i, good,
      ⟨?_⟩, (ν.linear_iff KB).mp lin, ⟨ν⟩, hp, lin, hd⟩
    exact (ν.lines_iff (fun _ => Shifted.lines)).mp (N.place none).toLines

end OAI.NumberTheory.BSD.RADCOM.C12
