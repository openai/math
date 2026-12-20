module

public import OAI.NumberTheory.BSD.Central.Deck.Core
public import OAI.NumberTheory.BSD.C12.Diag.Rate
public import OAI.NumberTheory.BSD.Central.Arith.TransportLinear
public import OAI.NumberTheory.BSD.C03.Transport.Place

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Deck

variable {G : PhaseGroup} (D : Deck G) {I : Type}

structure ScreenRate (I : Type) where
  u : Ultrafilter I
  rate : BareRate u

open Transcendence.Schanuel.CAT in
instance ScreenRate.free (s : ScreenRate I) : UL.Free s.u := s.rate.free

/-- The limit system over a *specified* ultrafilter. -/
structure ScreenAt (u : Ultrafilter I) where
  B : AC
  [tensorB : B.Tensor]
  [ambient : B.Ambient]
  [scalable : B.Scalable]
  [ntensor : B.Ntensor]
  k : B.KLin Kalg
  v : B.BarePlace
  v_n : v.n = 1
  [monoidal : v.IsMonoidal]
  tr : AC.Transport u (fun _ => D.A) B
  [isLimit : tr.IsLimit]
  linear : tr.Linear (fun _ => D.k) k
  v_link : tr.BarePlaceLink (fun _ => D.v.toBarePlace) v

namespace ScreenAt

attribute [instance] tensorB ambient scalable ntensor monoidal isLimit
attribute [simp] v_n

variable {D} {u : Ultrafilter I}

instance (s : D.ScreenAt u) : s.B.C.Rational :=
  ⟨⟨(s.k.restrict (Rat.castHom Kalg)).C.toScalars⟩⟩

instance (s : D.ScreenAt u) : s.B.G.Rational :=
  ⟨⟨(s.k.restrict (Rat.castHom Kalg)).G.toScalars⟩⟩

end ScreenAt

/-- A choice of ultrafilter, rate accompanying it, and limit system. -/
structure Screen (I : Type) extends ScreenRate I, D.ScreenAt toScreenRate.u

variable {D} {u : Ultrafilter I}

@[implicit_reducible] def ScreenAt.screen (s : D.ScreenAt u) (rate : BareRate u) :
    D.Screen I :=
  ⟨⟨u, rate⟩, s⟩

end OAI.NumberTheory.BSD.Deck
