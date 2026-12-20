module
public import OAI.NumberTheory.BSD.C06.Match.ArithAPI
public import OAI.NumberTheory.BSD.C06.Match.CompactAPI
public import OAI.NumberTheory.BSD.C06.Match.MatchAPI
import OAI.NumberTheory.BSD.C06.Match.Descent
public import OAI.NumberTheory.BSD.C06.Split.Gap
public import OAI.NumberTheory.BSD.Central.Arith.Extend
import OAI.NumberTheory.BSD.Cat.SimpleUnit
import OAI.NumberTheory.BSD.C03.Form.Shift

/-!
# Realizing site extensions with arithmetic data
-/

namespace OAI.NumberTheory.BSD.ArithSys
open ShaFiniteness Stage C06.Match AC

private abbrev site (S : ArithSys) [S.A.Dense] [S.A.Trimmed] : Site where
  A := S.A
  shifts s := by
    let B := (S.rat none).tw s S.A.unit
    have rank : B.rank = 1 := Bundle.rank_unit
    have mass : B.mass = s * B.rank := by simp [B]
    refine ⟨B,rank,mass,fun X => ?_⟩
    have : X = ⊥ ∨ X = ⊤ := S.A.G.unit_cut X
    rcases this with rfl|rfl
    · simp
    · rw [B.deg_top, mass]; exact le_rfl

variable [Extend] [Site.CompactAPI] [Api] [C06.Split.Gap]

public theorem matchAPIProof : MatchAPI where
  descends S _ _ := by
    obtain ⟨f,tc,h⟩ := S.site.descent
    let : f.T.A.Ambient := { }
    obtain ⟨d,⟨k⟩⟩ := S.exists_ext_dense f.F
    exact ⟨d.sys,f.T.dense,f.T.trimmed,⟨f.F,k⟩,h⟩
  mapsSplit S _ _ K := by
    intros
    obtain ⟨f,tc,h⟩ := C06.Split.Gap.exists_mapsSplit S.site K
    let : f.T.A.Ambient := { }
    obtain ⟨d,⟨k⟩⟩ := S.exists_ext_dense f.F
    exact ⟨d.sys,f.T.dense,f.T.trimmed,⟨f.F,k⟩,h⟩
  neutralLimit S _ _ u _ := by
    obtain ⟨f,tc,_,⟨l⟩⟩ := Site.CompactAPI.limit u fun _ => Site.Ext.refl S.site
    let : f.T.A.Ambient := { }
    obtain ⟨d,⟨k⟩⟩ := S.exists_ext_dense f.F
    let e : S.Ext d.sys := ⟨f.F,k⟩
    let l' : Syn u (fun _ => AddFun.id S.A.N) e.F.N := l
    refine ⟨d.sys,f.T.dense,f.T.trimmed,e,l',?_⟩
    exact l'.diag.transport_linear e.linear.N (fun _ _ _ => rfl)

end OAI.NumberTheory.BSD.ArithSys
