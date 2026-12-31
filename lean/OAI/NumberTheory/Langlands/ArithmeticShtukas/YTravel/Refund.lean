module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Mixer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Airfield

/-!
# Redemption from one short-origin lot
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel

open LatticeModifications Pair Illum Emission Supply DG Aero Windrose Windrose.Air

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {q p : Pole g K} {b : Spark g} {a : Pilot q p}

open scoped Ac

variable [Serre.Available.{0}] [Db.Law]
    {A : Air g K} {e : A.Spool}
    {M : Type} [GeneralizedBooleanAlgebra M]
    {Y X : Galaxy g K}
    {Yf : A.Feed Y} {Xf : A.Feed X}
    {s : Droit} {Ω : M}
    {B : Fieldbook e M}

set_option backward.isDefEq.lazyProjDelta false

omit [GeneralizedBooleanAlgebra M] in
private lemma joins {w w' : Coord g} {c : Cabin e M w} {d : Cabin e M w'}
    (h : c.Crosses Yf Xf a d) :
    (c.desk Yf Xf a).Joins A.bank (d.desk Yf Xf a) :=
  let ⟨_,cx,dx,k⟩ := h
  ⟨_,_, (c.ticket Yf Xf a cx cx).has, (d.ticket Yf Xf a dx dx).has, k⟩

variable [Theme.GrowLaw] [ValueAPI.{1,1}] [PlotAPI.{1,1,1}]
    (base : Preflight Yf Xf b a)
    (al : B.Allows b a)
    (hot : B.Heated Yf Xf b a s Ω)
    (clear : B.Clearance Yf Xf a)
include base al hot clear

omit [ValueAPI.{1,1}] [PlotAPI.{1,1,1}] in
private lemma movable : (B.stable Yf Xf a).Movable A.bank b a where
  exists_desk := fun _ l => let ⟨_,bk⟩ := al l; ⟨_,_,bk,rfl⟩
  tuned _ t := by
    obtain ⟨_,bk,rfl⟩ := t
    exact (hot bk).tuned base
  compare _ _ le l r := by
    obtain ⟨_,bl,rfl⟩ := l
    obtain ⟨_,br,rfl⟩ := r
    exact ⟨fun e => joins ((clear le bl br).1 e),fun e => joins ((clear le bl br).2 e)⟩

lemma refunds
    (h : ∀ ⦃x w⦄, Stop a b x w →
      ∀ k, ∃ c : Cabin e M w, B.booked c ∧ c.Redeems Yf Xf b a s Ω k) :
    B.Refunds Yf Xf b a s Ω := by
  intro v lot _ k _ _ _ _
  obtain ⟨_,_,mx⟩ := exists_mixer base.valid
  obtain ⟨_,cd,_,lo,r⟩ := h mx k
  obtain ⟨_,cv⟩ := al lot
  have lb := lot_base b a base.valid
  obtain ⟨_,cb⟩ := al lb
  have eb := B.entry Yf Xf a cb le_rfl le_rfl
  refine ⟨_,cv,_,le_rfl,?_⟩
  have sh := (movable base al hot clear).shared (Ω := Ω)
  rw [← sh lb lot lot.extensions eb (B.entry Yf Xf a cv le_rfl le_rfl),
      sh lb mx.wider mx.wider.extensions eb (B.entry Yf Xf a cd lo lo)]
  exact r

end OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
