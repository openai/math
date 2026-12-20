module

public import OAI.NumberTheory.BSD.C06.Match.CompactAPI
public import OAI.NumberTheory.BSD.C03.Transport.LimitGap
public import OAI.NumberTheory.BSD.C03.LimitComplete.Gap
import OAI.NumberTheory.BSD.C03.Strong.Diag
import OAI.NumberTheory.BSD.C03.Trim.Strong
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Cat.Neutral.Coherence

/-!
# Compactness via the untrimmed limit

Diagonal extension in a limit, followed by trimming.
-/

namespace OAI.NumberTheory.BSD.AC.Site

open C06.Match ShaFiniteness Stage

section
variable {ι : Type*} {S : Site} {u : Ultrafilter ι} {f : ι → S.Ext}

private theorem finish {g : S.Ext} (complete : g.T.A.TorsionComplete) (l : BundleLimit u f g) :
    LimitExists u f := by
  refine ⟨g,complete,⟨l⟩,Syn.desc l.inc.N ?_⟩
  let syn : Syn u (fun i => (f i).F.N) (l.inc.comp g.F).N :=
    { P := l.P.N
      limit := l.P.limitN
      adm := l.P.admN
      diag := l.diag.N
      mono := l.diag.monoidalN }
  exact syn.move (a := fun i => .refl (f i).F.N)
    (fun i => AddFun.TCompatible.refl _) (l.inc.monoidal_nComp g.F.toMap)

private theorem of_transport {D : AC} [D.Tensor] [D.Tilted] (tc : D.TorsionComplete)
    (P : Transport u (fun i => (f i).T.A) D) :
    LimitExists u f := by
  let g := Ext.fromStrong (P.diag fun i => (f i).F).narrow
  let l : BundleLimit u f g :=
    { D := D
      inc := D.trimStrong
      P := P
      diag := P.diagAccompanies _ }
  exact finish (inferInstanceAs D.trim.TorsionComplete) l

end

public theorem compactAPIProof [Transport.LimitAPI] [LimitCompleteAPI] : CompactAPI where
  limit u _ f := by
    obtain ⟨D,t,P,l⟩ := Transport.exists_limit u fun i => (f i).T.A
    have := Transport.tilted P
    exact of_transport (LimitCompleteAPI.get P).1 P
  limit_one u _ f := by
    obtain ⟨D,t,P,l⟩ := Transport.exists_limit_one u fun i => (f i).T.A
    have := Transport.tilted_one P
    exact of_transport (LimitCompleteAPI.get_one P).1 P

end OAI.NumberTheory.BSD.AC.Site
