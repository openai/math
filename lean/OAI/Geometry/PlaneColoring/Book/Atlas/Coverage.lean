module

public import OAI.Geometry.PlaneColoring.Book.Atlas
public import OAI.Geometry.PlaneColoring.Book.BarMatch

/-!
# Atlas coverage guarantees

Assume both `Correct A` for finite correctness (ray injectivity, bar
tabulation) and `Good A s` for coverage at a specific score `s`.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Book.Atlas
open Pipes

def Selected (A : Atlas) (sq : Square) : Prop :=
  ∃ i : SqId, i.ult A.ns ∧ A.square i = sq

variable (A : Atlas) {H : Cover}

class Good (s : Score H) : Prop where
  coverage : Coverage s A.Selected
  pair (v : View s) (a b : Ang) : A.pairOk (v.pair a b)

variable {s : Score H}

export Good (pair)

lemma read_pair [A.Good s] (v : View s) (a b : Ang) :
    A.pairOk ⟨v.read a, gapI (Pipes.gap a b), v.read b⟩ := by
  rw [← v.pair_local]
  exact pair ..

variable [Sound] [Census s] [Correct A]

lemma match_ray {t : BarId} (ht : t.ult A.nb)
    {z : Place} {m : Match s z (A.square (A.bar t).sq)} {e : Edge s}
    (h : BarMatch m e (A.bar t).i (A.bar t).j (A.bar t).o) :
    A.ray (A.bar t).y = e.ray (z.dir (A.bar t).i (!(A.bar t).j)) :=
  (Correct.bar_spec ht).ray.trans h.ray

lemma match_bar {t : BarId} (ht : t.ult A.nb)
    {z : Place} (m : Match s z (A.square (A.bar t).sq)) :
    ∃ e, BarMatch m e (A.bar t).i (A.bar t).j (A.bar t).o := by
  have spec := Correct.bar_spec ht
  exact m.bar spec.reached spec.fits

variable [A.Good s]

/-- There is a bar reporting this particular ray. Its square comes with
an actual matching placement, the bar coincides with our desired edge,
and the angle for the ray is exactly `a`. -/
lemma ray_bar (e : Edge s) (r : Bool) (a : Ang) :
    ∃ t : BarId, t.ult A.nb ∧ (A.bar t).o.r = r ∧ A.ray (A.bar t).y = e.ray a ∧
      ∃ z, ∃ m : Match s z (A.square (A.bar t).sq),
        BarMatch m e (A.bar t).i (A.bar t).j (A.bar t).o ∧
        z.dir (A.bar t).i (!(A.bar t).j) = a := by
  have cov : Coverage s A.Selected := Good.coverage
  obtain ⟨sq, ⟨sqId,hsq,rfl⟩, z,m,i,j,o,hr,h,ha⟩ := cov.bar e r a
  obtain ⟨t,ht,rfl,rfl,rfl,rfl⟩ := Correct.has_bar hsq h.reached h.fits
  exact ⟨t,ht,hr, by rw [match_ray A ht h, ha], z,m,h,ha⟩

lemma has_ray (e : Edge s) (a : Ang) :
    ∃ y : RayId, y.ult A.nr ∧ A.ray y = e.ray a := by
  obtain ⟨_,ht,_,hr,_⟩ := A.ray_bar e false a
  exact ⟨_,(Correct.bar_spec ht).y,hr⟩

/-- Index of the ray reporting this angle. -/
def rid (e : Edge s) (a : Ang) : RayId :=
  Classical.epsilon fun y => y.ult A.nr ∧ A.ray y = e.ray a

lemma rid_ult (e : Edge s) (a : Ang) :
    (A.rid e a).ult A.nr :=
  (Classical.epsilon_spec (A.has_ray e a)).1

lemma ray_rid (e : Edge s) (a : Ang) :
    A.ray (A.rid e a) = e.ray a :=
  (Classical.epsilon_spec (A.has_ray e a)).2

lemma rid_eq (e : Edge s) (a : Ang) (y : RayId) :
    A.rid e a = y ↔ y.ult A.nr ∧ A.ray y = e.ray a := by
  constructor
  · rintro rfl
    exact ⟨rid_ult .., ray_rid ..⟩
  · rintro ⟨hy,hr⟩
    exact Correct.ray_inj (rid_ult ..) hy ((ray_rid ..).trans hr.symm)

end OAI.Geometry.PlaneColoring.Book.Atlas
