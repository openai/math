module

public import OAI.NumberTheory.BSD.Central.Deck.Env
public import OAI.NumberTheory.BSD.C12.Diag.Sum
import OAI.NumberTheory.BSD.Cat.Ultra.Mk

namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness ShaFiniteness.Stage Deck

public theorem exists_shop [ScreenAPI] [ShopBuild] {G : PhaseGroup} {D : Deck G}
    {I : Type} (s : D.Story) (r : ScreenRate I) :
    ∃ E : D.Shop I, E.toScreenRate = r ∧ Nonempty (E.Flashback s) := by
  obtain ⟨f⟩ := ScreenAPI.at_u D r.u
  let t := f.screen r.rate
  obtain ⟨v⟩ := ShopBuild.env t
  let a : D.Env I := ⟨t, v⟩
  obtain ⟨M,h,b,z,flat,vol,k,P,ex,m,u,l⟩ :=
    Transport.exists_ultra_linear (fun _ => s.M) r.u (fun _ => s.kM)
  obtain ⟨o⟩ := ShopBuild.opens a s k P u l
  exact ⟨o.shop, rfl, ⟨o.flashback u l⟩⟩

end OAI.NumberTheory.BSD.C10
