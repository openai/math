module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Lift.Reeling
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GallerySwim
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GalleryWash
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Rally
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf

/-!
# Slateway passage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

open LatticeModifications Pair Illum Emission Supply DG Aero _root_.CategoryTheory PIT

variable [Serre.Available.{0}] [Db.Law]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {A : Air g K} {e : A.Spool} {M : Type} {w : Coord g}
    {Y X : Galaxy g K} {q p : Pole g K}
    {b : Spark g} {a : Pilot q p} {s : Droit}

set_option backward.isDefEq.lazyProjDelta false


open Cuisine Tide

abbrev Portrait.ink {m : A.Logs} (P : Portrait A M m w) (i : P.x.Eye) (j : P.y.Eye) :=
  (P.x.star.foot i).pairInk (P.y.star.foot j) P.meal


section
variable {m : A.Logs}

-- Separate wrapper with free faces avoids large defeq via couple projections.
private def Washed (r : A.Portion m M) (G H : Face) (x : Port A m G) (y : Port A m H)
    (i : x.Eye) (j : y.Eye) (ω : M) : Prop :=
  (A.f.see mainU).sub ((x.shot i).kernel (y.shot j) r ω) =
    (x.star.foot i).pairInk (y.star.foot j) r (i.w+j.w) ω

private lemma wash {t : Stereo.Twin} {wide : Qty → Prop} {r : A.Portion m M}
    (re : Tide.Ready mainU A.dial (fun _ => g.clock.totalDim) t m)
    (so : Soak t.face r wide)
    (x : Port A m t.fx) (y : Port A m t.fy)
    (i : x.Eye) (j : y.Eye) (hi : wide (i.w+j.w)) (ω : M) :
    Washed r t.fx t.fy x y i j ω :=
  Soak.bare x.star y.star re so i j i.ok.live j.ok.live hi ω

end

namespace Broker.Clear

variable [GeneralizedBooleanAlgebra M] {br : A.Broker b a M}
    {m : A.Logs} {P : Portrait A M m w} {t : Fare g}
    (c : br.Clear w t.card m P.meal)

include c

lemma lap (i : P.x.Eye) (j : P.y.Eye) {u : Qty} (h : i.w + j.w = u) :
    (P.x.star.foot i).Pulses (P.y.star.foot j) (couple b w).face u := by
  subst u
  exact ⟨_,_,_,P.x.star.focus.mul_wave P.y.star.focus c.ready.estate i j i.ok.live j.ok.live⟩

lemma pool {high} (h : ∀ x, high x → (tier b w t.card).Wide x) :
    Tidepool (couple b w) P.meal high False :=
  ⟨Switch.mono c.wavy h id (fun _ _ => id),False.elim⟩

lemma swash (e : A.Spool) (l : A.f.W.Inert)
    (i : P.x.Eye) (j : P.y.Eye) {u : Qty} (h : i.w + j.w = u)
    (hi : (tier b w t.card).Wide u) (ω : M) :
    P.neg i j ω = P.ink i j u ω := by
  subst u
  have washes : Washed P.meal w.lhs w.rhs P.x P.y i j ω :=
    wash c.ready (soaks e.toEcho l c.good) P.x P.y i j hi ω
  exact washes

end Broker.Clear
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
