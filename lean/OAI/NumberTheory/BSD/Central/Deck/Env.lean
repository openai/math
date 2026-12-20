module

public import OAI.NumberTheory.BSD.Central.Deck.Story
public import OAI.NumberTheory.BSD.C12.Diag.Screen
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Monoidal

/-!
# Environments for outer rank ultraproducts

An environment augments a screen with a rank ultrapower of the neutral stage.
We carry a comparison with the neutral stage of the limit. The square
over generic fibers commutes monoidally, and `clear` asserts also that
the corresponding bundle links exist (allowing us e.g. to decorate
neutral objects).

A shop adds a further neutral stage `M`, with an exact functor into the
environment's rank ultrapower. This functor is not assumed full.
When given as well the compatible description of this further stage as
a rank ultrapower of an old neutral stage (story), we say the shop has
a flashback to that story.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Deck

open ShaFiniteness Stage

variable {G : PhaseGroup} {D : Deck G} {I : Type}

structure EnvData (s : D.Screen I) where
  N : Stage
  [fullN : N.Full]
  [boundedN : N.Bounded]
  [tensorN : N.Tensor]
  [flatN : N.TensorFlat]
  [tensorVolN : N.TensorVol]
  kN : N.KLin Kalg

  lift : AddFun N s.B.N
  [exact_lift : lift.Exact]
  [monoidal_lift : lift.Monoidal]
  [vol_lift : lift.Vol]
  linear_lift : lift.Linear kN.toScalars s.k.N.toScalars

  PN : Transport (fun _ : I => D.A.N) N
  [exact_PN : PN.Exact]
  [monoidal_PN : PN.Monoidal]
  ultra_PN : PN.Ultra s.u
  linear_PN : PN.Linear (fun _ => D.k.N.toScalars) kN.toScalars
  sqn : Transport.Square (fun i => i) (fun _ => D.A.nG) (s.B.nG.comp lift) PN s.tr.G
  monoidal_sqn : sqn.IsMonoidal
  clear {X x} (l : PN.Link X x) :
    ∃ d : s.tr.Link (fun i => D.A.nb (X i)) (s.B.nb (lift.obj x)),
      sqn.Compat (fun i => D.A.nG.root (X i)) ((s.B.nG.comp lift).root x) l d.fiber

namespace EnvData
attribute [instance] fullN boundedN tensorN flatN tensorVolN
  exact_lift monoidal_lift vol_lift exact_PN monoidal_PN

instance {s : D.Screen I} (d : EnvData s) : d.N.Rational :=
  ⟨⟨d.kN.toScalars.restrict (algebraMap ℚ Kalg)⟩⟩

end EnvData

variable (D) in
structure Env (I : Type) extends D.Screen I, EnvData toScreen

abbrev Env.view (s : D.Env I) : AddFun s.N s.B.G := s.B.nG.comp s.lift

structure ShopData (s : D.Env I) where
  M : Stage
  [fullM : M.Full]
  [boundedM : M.Bounded]
  [tensorM : M.Tensor]
  [flatM : M.TensorFlat]
  [tensorVolM : M.TensorVol]
  kM : M.KLin Kalg

  old : AddFun M s.N
  [exact_old : old.Exact]
  [monoidal_old : old.Monoidal]
  [vol_old : old.Vol]
  linear_old : old.Linear kM.toScalars s.kN.toScalars

namespace ShopData
attribute [instance] fullM boundedM tensorM flatM tensorVolM
  exact_old monoidal_old vol_old

instance {s : D.Env I} (d : ShopData s) : d.M.Rational :=
  ⟨⟨d.kM.toScalars.restrict (algebraMap ℚ Kalg)⟩⟩

end ShopData

variable (D) in
structure Shop (I : Type) extends D.Env I, ShopData toEnv

namespace Shop

structure Flashback (s : D.Shop I) (b : D.Story) where
  PM : Transport (fun _ : I => b.M) s.M
  [exact_PM : PM.Exact]
  [monoidal_PM : PM.Monoidal]
  ultra_PM : PM.Ultra s.u
  linear_PM : PM.Linear (fun _ => b.kM.toScalars) s.kM.toScalars
  sqm : Transport.Square (fun i => i) (fun _ => b.old) s.old PM s.PN
  monoidal_sqm : sqm.IsMonoidal

attribute [instance] Flashback.exact_PM Flashback.monoidal_PM

end Shop

namespace Env

variable (s : D.Env I) (b : D.Story)
    {M : Stage} [M.Tensor] (k : M.KLin Kalg)
    (P : Transport (fun _ : I => b.M) M) [P.Monoidal]

/-- Extend the environment to a shop with prescribed rank
ultrapower stage of the old category. -/
structure Opens where
  old : AddFun M s.N
  [exact_old : old.Exact]
  [monoidal_old : old.Monoidal]
  [vol_old : old.Vol]
  linear_old : old.Linear k.toScalars s.kN.toScalars
  sqm : Transport.Square (fun i => i) (fun _ => b.old) old P s.PN
  monoidal_sqm : sqm.IsMonoidal

attribute [instance] Opens.exact_old Opens.monoidal_old Opens.vol_old

variable {s b k P} [M.Full] [M.Bounded] [M.TensorFlat] [M.TensorVol]

@[implicit_reducible] def Opens.shop (o : s.Opens b k P) : D.Shop I :=
  ⟨s, {o with M, kM := k}⟩

@[implicit_reducible] def Opens.flashback [P.Exact] (o : s.Opens b k P)
    (hu : P.Ultra s.u) (hl : P.Linear (fun _ => b.kM.toScalars) k.toScalars) :
    o.shop.Flashback b :=
  {o with PM := P, ultra_PM := hu, linear_PM := hl}

end Env

class ShopBuild : Prop where
  env {G : PhaseGroup} {D : Deck G} {I : Type} (s : D.Screen I) :
    Nonempty (EnvData s)
  opens {G : PhaseGroup} {D : Deck G} {I : Type}
      (s : D.Env I) (b : D.Story)
      {M : Stage} [M.Full] [M.Bounded] [M.Tensor] [M.TensorFlat] [M.TensorVol]
      (k : M.KLin Kalg)
      (P : Transport (fun _ : I => b.M) M) [P.Exact] [P.Monoidal]
      (hu : P.Ultra s.u)
      (hl : P.Linear (fun _ => b.kM.toScalars) k.toScalars) :
    Nonempty (s.Opens b k P)

end OAI.NumberTheory.BSD.Deck
