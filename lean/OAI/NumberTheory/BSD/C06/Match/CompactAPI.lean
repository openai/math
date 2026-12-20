module

public import OAI.NumberTheory.BSD.C06.Match.SiteOps
public import OAI.NumberTheory.BSD.Cat.Neutral.Strong
public import OAI.NumberTheory.BSD.C06.Match.Syn
public import OAI.NumberTheory.BSD.C03.Strong.Accompanies

@[expose] public section

namespace OAI.NumberTheory.BSD.AC.Site

section
variable {ι : Type*} {S : Site} (u : Ultrafilter ι) (f : ι → S.Ext) (g : S.Ext)

/-- Diagonal followed by trimming, for general bundles. -/
structure BundleLimit where
  D : AC
  [tensor : D.Tensor]
  [tilted : D.Tilted]
  [ntensor : D.Ntensor]
  inc : Strong g.T.A D
  [full : inc.C.Full]
  [ess : inc.C.EssSurj]
  P : Transport u (fun i => (f i).T.A) D
  diag : P.Accompanies (inc.comp g.F) (fun i => (f i).F)

attribute [instance] BundleLimit.tensor BundleLimit.tilted BundleLimit.ntensor
  BundleLimit.full BundleLimit.ess

abbrev NeutralLimit :=
  BSD.C06.Match.Syn u (fun i => (f i).F.N) g.F.N

def LimitExists (u : Ultrafilter ι) (f : ι → S.Ext) : Prop :=
  ∃ g : S.Ext, g.T.A.TorsionComplete ∧
    Nonempty (BundleLimit u f g) ∧ Nonempty (NeutralLimit u f g)
end

class CompactAPI : Prop where
  limit {S : Site} (u : Ultrafilter ℕ) [UFree u] (f : ℕ → S.Ext) : LimitExists u f
  limit_one {S : Site} {ι : Type 1} (u : Ultrafilter ι) [UFree u] (f : ι → S.Ext) :
    LimitExists u f

open Filter

theorem simultaneous [CompactAPI] {S : Site} {ι : Type 1} (R : ι → S.Ext → Prop)
    (mono : ∀ i f g, R i f → R i (f.trans g))
    (one : ∀ i (f : S.Ext), ∃ g, R i (f.trans g))
    (lim : ∀ {J : Type 1} {u : Ultrafilter J} [UFree u] {f g}
      (_l : NeutralLimit u f g) (i : ι), (∀ᶠ j in (u : Filter J), R i (f j)) → R i g) :
    ∃ g : S.Ext, g.T.A.TorsionComplete ∧ ∀ i, R i g :=
  Ext.simultaneous_of_compact R _ mono one fun u _ f =>
    let ⟨_,c,_,⟨l⟩⟩ := CompactAPI.limit_one u f
    ⟨_,c,lim l⟩

end OAI.NumberTheory.BSD.AC.Site
