module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Ride
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Resite

/-! Convenience predicate: the class in proper cohomology matches the other-site class. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory Coeff

variable {S : Site} {X Y : Spc} {A B A' B' : Coeff X} {i : ℕ}

def Matches (f : A.Hom B) (x : A.HH properSite i) (y : B.HH S i) : Prop :=
  ((B.unit S).comp f).HH properSite i x = (B.derived S).enter properSite i y

variable {f : A.Hom B} {x : A.HH properSite i} {y : B.HH S i}

lemma Matches.pull (h : Matches f x y) (u : Y ⟶ X) :
    Matches (f.pull u) (A.pullH properSite u i x) (B.pullH S u i y) := by
  unfold Matches
  exact (((B.unit S).comp f).pullH properSite u i x).symm.trans
    ((congrArg _ h).trans ((B.derived S).pullH_enter properSite u i y))

lemma Matches.pre (g : A'.Hom A) {x} :
    Matches (f.comp g) x y ↔ Matches f (g.HH properSite i x) y := by
  unfold Matches
  rw [← AddMonoidHom.comp_apply _ (g.HH properSite i), ← Hom.comp_HH]
  rfl

private lemma after (g : B.Hom B') :
    Matches (g.comp f) x (g.HH S i y) ↔
    (g.derived S).HH properSite i (((B.unit S).comp f).HH properSite i x) =
      (g.derived S).HH properSite i ((B.derived S).enter properSite i y) := by
  rw [Hom.HH_enter, Hom.comp_HH, AddMonoidHom.comp_apply,
    ← AddMonoidHom.comp_apply, ← Hom.comp_HH, Hom.derived_unit,
    ← AddMonoidHom.comp_apply, ← Hom.comp_HH]
  rfl

lemma Matches.post (h : Matches f x y) (g : B.Hom B') :
    Matches (g.comp f) x (g.HH S i y) :=
  (after g).mpr (congrArg _ h)

lemma matches_post (g : B.Hom B')
    (ok : ∀ ⦃U⦄ (u : U ⟶ X), properSite.Chart u → (g.pull u).Local S) :
    Matches (g.comp f) x (g.HH S i y) ↔ Matches f x y := by
  have h : (g.derived S).Local properSite := Hom.local_of (fun _ u hu => (ok u hu).qi)
  rw [after g]
  exact (h.qi i).1.eq_iff

lemma Matches.resite (h : Matches f x y) {T : Site} (j : S.Inclusion T) :
    Matches f x (B.resite j i y) := by
  have ok : ((B.derived T).unit S).Local properSite :=
    Hom.local_of (fun _ u _ _ => (((B.pull u).descent_derived T).mono j).enter _)
  unfold Matches
  suffices ((B.derived T).unit S).HH properSite i (((B.unit T).comp f).HH properSite i x) =
        ((B.derived T).unit S).HH properSite i
          ((B.derived T).enter properSite i (B.resite j i y)) from
    (ok.qi i).1 this
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_HH, Hom.HH_enter]
  change _ = ((B.derived T).derived S).enter properSite i ((B.derived T).enter S i _)
  rw [enter_resite]
  exact h.post (B.unit T)

variable {M : Ab} {x : Tickets X i M} {y : Hc etale X i M}

lemma of_ride (h : Matches (fieldTrip X M).one x y) (s : Stop X M) :
    ride s i x = y :=
  ride_of s h.symm

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
