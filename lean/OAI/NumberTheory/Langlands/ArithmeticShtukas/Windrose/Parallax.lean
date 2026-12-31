module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Launch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Mixer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Mixer
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Underlap
import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Refund

/-!
# Parallax at mixer stations

We can use *another* pair of scopes to verify a reading of
a cabin. They must contain the cabin shutters. It suffices
to read one color in any such larger bay (with Lit
evidence and kernel validity).

Rigging for a launch:
it suffices to get correct readings at mixer cabins only,
for a mixer lot which already includes another fresh test
at lag zero. Even there the reading need only be correct
for a specially acquired ration (in the course of a
particular profile).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Pair Illum Emission Supply DG Aero

variable [Serre.Available.{0}] [Db.Law]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {A : Air g K} {e : A.Spool} {M : Type} [GeneralizedBooleanAlgebra M]
    {Y X : Galaxy g K}

set_option backward.isDefEq.lazyProjDelta false

namespace Mixer
open Air

variable (m : Mixer g K) {i : A.Pad}
    (o : Outfit e (m.scope A i) m.w)
    (r : A.Ration i M)

/-- Auxiliary bay can vary with every requested color. -/
def Negative (Ω : M) (Yf : A.Feed Y) (Xf : A.Feed X)
    (z : (m.p.orbit X).V) (c : ℂ) : Prop :=
  ∃ (u : (A.obj m.w.x i).Scope) (v : (A.obj m.w.y i).Scope)
    (x : u.Open) (y : v.Open), ∃ rate,
    o.front.scope (m.scope A i).lo ≤ u ∧
    o.back.scope (m.scope A i).lo ≤ v ∧
    let χ := m.claim Xf i o.jx z
    let ψ := m.make Yf i o.jy
    let d := auction r rate o.front.mount o.front.star.lens x
      o.back.mount o.back.star.lens y
    d.Plays A.bank ∧
      Deal.Lit A.bank (o.front.mount.hall o.front.star.lens x) χ ∧
      Deal.Lit A.bank (o.back.mount.hall o.back.star.lens y) ψ ∧
      d.color A.bank Ω χ ψ = c

variable {m o r}
    [Theme.GrowLaw] [ValueAPI.{1,1}] [PlotAPI.{1,1,1}]
    {br : A.Broker m.b m.a M}
    {Yf : A.Feed Y} {Xf : A.Feed X}
    {s : Droit} {Ω : M}

lemma Negative.correct
    (h : br.Launch Yf Xf s Ω e)
    (issued : br.Issued m.w (m.scope A i) r)
    (rack : o.Racket m.b m.a)
    {z c} (photo : m.Negative o r Ω Yf Xf z c) :
    ((br.cabin r o).meet Yf Xf m.a le_rfl le_rfl).score A.bank Ω (m.q.orbit Y).z z = c := by
  let P := m.scope A i
  let d := br.showDeal r o P.lo P.lo
  have book : (br.book e).booked (br.cabin r o) := ⟨_,_,_,issued,rack,rfl⟩
  have f := ((h.heated book).good h.toPreflight le_rfl le_rfl).bright h.valid rack.license.lot
  let χ := m.claim Xf i o.jx z
  let ψ := m.make Yf i o.jy
  have lx : Deal.Lit A.bank (o.front.hall P.lo) χ := f.front z
  have ly : Deal.Lit A.bank (o.back.hall P.lo) ψ := f.back _
  have ds : d.swap.Plays A.bank := by
    rw [show d.swap = (br.cabin r o).deal le_rfl le_rfl from (br.cabin_deal ..).symm]
    exact f.plays
  have hd : d.Plays A.bank := by
    simpa only [Deal.swap_swap] using ds.swap
  change ((br.cabin r o).deal le_rfl le_rfl).color A.bank Ω ψ χ = c
  erw [br.cabin_deal, Deal.color_swap hd lx ly]
  rcases photo with ⟨u,v,x,y,rate,p,q,w,litx,lity,result⟩
  exact (underlap p q w hd litx lity lx ly (fun _ _ _ => rfl) Ω).symm.trans result

/-- Can specially rig on this mixer. -/
def Rigged (m : Mixer g K) (br : A.Broker m.b m.a M)
    (Yf : A.Feed Y) (Xf : A.Feed X) (s : Droit) (Ω : M) (e : A.Spool) : Prop :=
  ∀ ⦃b⦄, YTravel.Stop m.a m.b b m.w →
    ∀ ⦃i⦄ (o : Outfit e (m.scope A i) m.w), m.Stationed A br.pr i → o.Racket m.b m.a →
    ∃ r, br.Issued m.w (m.scope A i) r ∧ ∀ z,
      m.Negative o r Ω Yf Xf z (s.unit m.b * (m.p.orbit X).row z)

private lemma repay (h : br.Launch Yf Xf s Ω e)
    (rig : m.Rigged br Yf Xf s Ω e)
    {b} (stop : YTravel.Stop m.a m.b b m.w) (fit : m.Fit br.pr) (k) :
    ∃ c : Cabin e M m.w, (br.book e).booked c ∧ c.Redeems Yf Xf m.b m.a s Ω k := by
  obtain ⟨_,wind⟩ := h.wind
  obtain ⟨i,mast⟩ := raise_mast wind fit.land
  have st : m.Stationed A br.pr i := ⟨fit,mast⟩
  obtain ⟨o,rack⟩ := h.outfit st.ready
  obtain ⟨r,issued,sight⟩ := rig stop o st rack
  exact ⟨_,⟨_,_,_,issued,rack,rfl⟩,_,le_rfl,(sight _).correct h issued rack⟩

end Mixer

namespace Air.Broker

variable [Theme.GrowLaw] [ValueAPI.{1,1}] [PlotAPI.{1,1,1}]

lemma ready
    {Yf : A.Feed Y} {Xf : A.Feed X}
    {s : Droit} {Ω : M}
    {q p : Pole g K} {a : Pilot q p} {b : Spark g} {br : A.Broker b a M}
    (h : br.Launch Yf Xf s Ω e)
    (rig : ∀ w t, (Mixer.mk q p b a w t).Rigged br Yf Xf s Ω e) :
    (br.book e).Ready Yf Xf b a s Ω := by
  refine ⟨h.toPreflight, h.allows, h.heated, h.clear,
    YTravel.refunds h.toPreflight h.allows h.heated h.clear ?_⟩
  intro _ _ stop
  obtain ⟨c⟩ := stop.pair
  obtain ⟨t,f⟩ := Mixer.possible h.valid stop.wider c br.pr
  exact Mixer.repay h (rig _ t) stop f

end Air.Broker
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
