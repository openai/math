module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.Auxiliary
public import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.Center
import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.SeedBound

/-!
# Fine returns at chosen scale
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace FieldMotion
open Availability IntermediateField

section
variable [M : World]

abbrev returnLevel {X : InternalSystem} {i : Ix} (D : ★(ReturnEstimates.RootModel i.α X.X)) : Hall' :=
  ☆D.Y

end

lemma cup : ∀ᵂ M, ∀ [BandRules M] [AutWorld M], Mail M →
    ∀ {X : InternalSystem}, LimitedSize X → ☆(X.X.Good) →
    ∀ {u e G h i x π j r D y s t v w}, Test X u e G h i x π j r D y s t v w →
    ∀ {F z b}, AuxField u x y s t F z b →
    ∃ (H : Hall') (f : Pass' H X) (P : PRoot X) (k : ★ ℝ),
      u ≤ k ∧ ☆(P = X.X.P j y) ∧ FieldPoint F f k G y P := by
  eventually M =>
  intro _ _ mail X lim good u e G h i x π j r D y s t v w test F z b sap
  obtain ⟨n,ripe⟩ := ‡ripe lim test.scale test.pays sap.seeds
  obtain ⟨k,η,ε,S,big,-,l,val,sharp,fine,reg,close,twin⟩ := test.fine n
  obtain ⟨uk,dew⟩ := ripe k big
  obtain ⟨f,fp⟩ : ∃ f : Pass' (returnLevel D) X, ☆(f = D.f) := by
    transfer; exact ⟨_,rfl⟩
  obtain ⟨cc,cp⟩ : ∃ cc : Chart i (returnLevel D), ☆(cc = D.cc) := by
    transfer; exact ⟨_,rfl⟩
  obtain ⟨R,rp⟩ : ∃ R : Part (returnLevel D), ☆(R = S) := by
    transfer; exact ⟨_,rfl⟩
  obtain ⟨P,pm⟩ : ∃ P : PRoot X, ☆(P = X.X.P j y) := by
    transfer; exact ⟨_,rfl⟩
  have pay : Compensates u G f := by
    intro e se
    obtain ⟨a,p,r⟩ := test.reward e se
    refine ⟨a,p,?_⟩
    transfer [fp,r]
    subst f; exact r
  refine ⟨_,f,P,k,uk,pm, ‡SeedControl.sun
    (show SeedControl F f u k y P x η ε cc R from ?_) mail sap.finite pay⟩
  refine ⟨lim,good,?_,test.scale,uk,⟨l,val⟩,sap.place,sap.form,sap.seeds,dew,?_,?_,sharp,?_,?_⟩
  · transfer [test.complex]; assumption
  · have ys := test.sector
    transfer [ys,pm]; exact ⟨_,ys,pm⟩
  · transfer [cp,rp,fine]
    subst cc R; exact fine
  · intro m hm
    obtain ⟨n,hn,eq⟩ : ∃ n : ★D.Y.Mark, ☆(n ∈ S) ∧ read cc m = ✧(D.place n) := by
      transfer [cp,rp,hm]
      subst cc R; exact ⟨m,hm,rfl⟩
    rw [eq]
    exact twin n hn
  · have align := test.aligned
    transfer [good,fp,cp,rp,pm,reg,close,align,test.projected]
    subst cc R P f y
    intro m hm
    exact ⟨D.here good (reg hm), ⟨π,rfl,align.place_lift m⟩,
      (close m hm).1,(close m hm).2⟩

end FieldMotion
end OAI.AlgebraicGeometry.ZilberPink.Jet
