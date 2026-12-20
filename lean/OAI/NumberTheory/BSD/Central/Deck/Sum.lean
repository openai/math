module

public import OAI.NumberTheory.BSD.Central.Deck.Env
public import OAI.NumberTheory.BSD.C12.Diag.Sum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Deck

open ShaFiniteness Stage

variable {G : PhaseGroup} {D : Deck G} {I : Type} {J : I → Type}

namespace Env

structure Sum (u : Ultrafilter I) (s : ∀ i, D.Env (J i))
    extends toScreenSum : Screen.Sum u (fun i => (s i).toScreen) where
  over : EnvData toScreenSum.screen
  PN : Transport (fun i => (s i).N) over.N
  [exact_PN : PN.Exact]
  [monoidal_PN : PN.Monoidal]
  ultra_PN : PN.Ultra u
  linear_PN : PN.Linear (fun i => (s i).kN.toScalars) over.kN.toScalars
  sqn : Transport.Square (fun i => i) (fun i => (s i).view)
    (toScreenSum.screen.B.nG.comp over.lift) PN toScreenSum.outer.G
  monoidal_sqn : sqn.IsMonoidal
  clear {X x} (l : PN.Link X x) :
    ∃ d : toScreenSum.outer.Link (fun i => (s i).B.nb ((s i).lift.obj (X i)))
        (toScreenSum.screen.B.nb (over.lift.obj x)),
      sqn.Compat (fun i => (s i).view.root (X i))
        ((toScreenSum.screen.B.nG.comp over.lift).root x) l d.fiber
  flattenN : PN.Composes Sigma.mk (fun i => (s i).PN) over.PN
  monoidal_flattenN : flattenN.IsMonoidal
  flat_sqn {X : (Σ i, J i) → D.A.N.Obj} {Y : ∀ i, (s i).N.Obj} {y}
      {X' : (Σ i, J i) → D.A.G.Obj} {Y' : ∀ i, (s i).B.G.Obj} {y'}
      (a : ∀ k, D.A.nG.Link (X k) (X' k))
      (b : ∀ i, (s i).view.Link (Y i) (Y' i))
      (c : (toScreenSum.screen.B.nG.comp over.lift).Link y y')
      (l : ∀ i, (s i).PN.Link (fun j => X ⟨i, j⟩) (Y i)) (m : PN.Link Y y) :
    over.sqn.bottom a c (flattenN.link l m) =
    toScreenSum.flatten.G.link
      (fun i => (s i).sqn.bottom (fun j => a ⟨i, j⟩) (b i) (l i))
      (sqn.bottom b c m)

attribute [instance] Sum.exact_PN Sum.monoidal_PN

@[implicit_reducible] def Sum.env {u : Ultrafilter I} {s : ∀ i, D.Env (J i)}
    (S : Sum u s) : D.Env (Σ i, J i) :=
  ⟨S.screen, S.over⟩

end Env

namespace Shop

structure Sum (u : Ultrafilter I) (s : ∀ i, D.Shop (J i))
    extends toEnvSum : Env.Sum u (fun i => (s i).toEnv) where
  overM : ShopData toEnvSum.env
  PM : Transport (fun i => (s i).M) overM.M
  [exact_PM : PM.Exact]
  [monoidal_PM : PM.Monoidal]
  ultra_PM : PM.Ultra u
  linear_PM : PM.Linear (fun i => (s i).kM.toScalars) overM.kM.toScalars
  sqm : Transport.Square (fun i => i) (fun i => (s i).old) overM.old PM PN
  monoidal_sqm : sqm.IsMonoidal

attribute [instance] Sum.exact_PM Sum.monoidal_PM

@[implicit_reducible] def Sum.shop {u : Ultrafilter I} {s : ∀ i, D.Shop (J i)}
    (S : Sum u s) : D.Shop (Σ i, J i) :=
  ⟨S.env, S.overM⟩

end Shop

class ShopSumBuild : Prop where
  build {G : PhaseGroup} {D : Deck G} {I : Type} {J : I → Type}
    (u : Ultrafilter I) [UFree u] (s : ∀ i, D.Shop (J i)) (b : D.Story)
    (f : ∀ i, (s i).Flashback b) :
    ∃ S : Shop.Sum u s, Nonempty (S.shop.Flashback b)

end OAI.NumberTheory.BSD.Deck
