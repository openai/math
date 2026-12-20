module
public import OAI.NumberTheory.BSD.AG.Curve.Over
public import OAI.NumberTheory.BSD.AG.VB.Line

/-!
# Theta line

We frame the theta line compatibly with the normalization of weighted
coordinates. Thus coordinates themselves are sections. We have **strict**
triviality of the line at the origin and on field points; `θ_pull_zero`,
`θ_pull_field`.

This file also states the cube identity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)

variable {E : Geo} {S T : Space}

/-- Trivial on pullback where all values of z are units (respectively
non-units), and regularity of coordinates in the given frames. -/
structure ThetaSpec (L : Line S) (z x y : Val S) : Prop where
  of_unit {T : Space} (p : Hom T S) (h : ∀ ⦃R : LR⦄ (t : T R), IsUnit (z (p t))) :
    L.pull p = 0
  of_nonunit {T : Space} (p : Hom T S) (h : ∀ ⦃R : LR⦄ (t : T R), ¬IsUnit (z (p t))) :
    L.pull p = 0
  section_z : L.Section z
  section_x : ((2 : ℕ) • L).Section x
  section_y : ((3 : ℕ) • L).Section y

open scoped Classical in
/-- A theta line with the above specification. To make this definition
and rigid properties independent of the proofs for build separation,
use the zero line if either the coordinate API fails or there is no such line.
See `ThetaAPI` for the obligation. -/
@[irreducible]
def θ (E : Geo) : Line (Curve E) :=
  if h : CoordAPI ∧ ∃ L, ThetaSpec L (Z E) (X E) (Y E)
  then h.2.choose else 0

theorem θ_cases (E : Geo) :
    (CoordAPI ∧ ThetaSpec (θ E) (Z E) (X E) (Y E)) ∨ θ E = 0 := by
  unfold θ
  split
  · rename_i h
    exact .inl ⟨h.1, h.2.choose_spec⟩
  · exact .inr rfl

theorem θ_pull_of_unit (p : Hom S (Curve E))
    (h : ∀ ⦃R : LR⦄ (s : S R), IsUnit (Z E (p s))) : (θ E).pull p = 0 := by
  rcases θ_cases E with ⟨-,ht⟩|e
  · exact ht.of_unit p h
  · simp [e]

theorem θ_pull_of_nonunit (p : Hom S (Curve E))
    (h : ∀ ⦃R : LR⦄ (s : S R), ¬IsUnit (Z E (p s))) : (θ E).pull p = 0 := by
  rcases θ_cases E with ⟨-,ht⟩|e
  · exact ht.of_nonunit p h
  · simp [e]

@[simp] theorem θ_pull_zero (E : Geo) (S : Space) :
    (θ E).pull (0 : Hom S (Curve E)) = 0 := by
  rcases θ_cases E with ⟨h,ht⟩|e
  · exact ht.of_nonunit _ (by intro R s; simp)
  · simp [e]

theorem θ_pull_field {K : Type} [Field K] (p : Hom (Spec K) (Curve E)) :
    (θ E).pull p = 0 := by
  rcases θ_cases E with ⟨h,ht⟩|e
  · let x : Curve E (LR.of K) := p (RingHom.id K)
    by_cases hx : x = 0
    · have hp : p = 0 := test_ext (R := LR.of K) _ _ hx
      rw [hp, θ_pull_zero]
    · apply ht.of_unit
      intro R i
      have hx' : test x = p := test_ext _ _ (test_id x)
      have rep := hasRep_map x i
      have u : IsUnit (i (Z E x)) := by rw [Z_one hx, map_one]; exact isUnit_one
      rw [← hx']
      exact (Rescale.isUnit_z rep).mp u
  · simp [e]

/-- The theta line on a relative curve. -/
@[implicit_reducible] def θOver (E : Geo) (S : Space) : Line (Curve.over E S) :=
  (θ E).pull (Hom.snd _ _)

@[simp] theorem θOver_bc (E : Geo) (g : Hom S T) :
    (θOver E T).pull (bc E g) = θOver E S := rfl

@[simp] theorem θOver_graph (p : Hom S (Curve E)) :
    (θOver E S).pull (graph p) = (θ E).pull p := rfl

@[simp] theorem θOver_origin (E : Geo) (S : Space) :
    (θOver E S).pull (origin E S) = 0 := θ_pull_zero E S

class ThetaAPI : Prop where
  spec (E : Geo) : ThetaSpec (θ E) (Z E) (X E) (Y E)

theorem thetaAPI_of_exists [CoordAPI]
    (h : ∀ E, ∃ L, ThetaSpec L (Z E) (X E) (Y E)) : ThetaAPI := by
  refine ⟨fun E => ?_⟩
  have h' : CoordAPI ∧ ∃ L, ThetaSpec L (Z E) (X E) (Y E) := ⟨‹_›, h E⟩
  unfold θ
  rw [dite_eq_left h']
  exact h'.2.choose_spec

section

variable [ThetaAPI]

theorem section_Z (E : Geo) : (θ E).Section (Z E) :=
  (ThetaAPI.spec E).section_z

theorem section_X (E : Geo) : ((2 : ℕ) • θ E).Section (X E) :=
  (ThetaAPI.spec E).section_x

theorem section_Y (E : Geo) : ((3 : ℕ) • θ E).Section (Y E) :=
  (ThetaAPI.spec E).section_y

theorem section_pull_Z (p : Hom S (Curve E)) :
    ((θ E).pull p).Section (p.val (Z E)) :=
  (section_Z E).pull p

theorem section_pull_X (p : Hom S (Curve E)) :
    ((2 : ℕ) • (θ E).pull p).Section (p.val (X E)) := by
  rw [← Line.nsmul_pull]
  exact (section_X E).pull p

theorem section_pull_Y (p : Hom S (Curve E)) :
    ((3 : ℕ) • (θ E).pull p).Section (p.val (Y E)) := by
  rw [← Line.nsmul_pull]
  exact (section_Y E).pull p

end

class CubeAPI : Prop where
  even {E : Geo} {S : Space} (p : Hom S (Curve E)) :
    Nonempty (Line.Iso ((θ E).pull (-p)) ((θ E).pull p))
  cube {E : Geo} {S : Space} (p q r : Hom S (Curve E)) :
    Nonempty (Line.Iso
      ((θ E).pull (p+q+r) + (θ E).pull p + (θ E).pull q + (θ E).pull r)
      ((θ E).pull (p+q) + (θ E).pull (p+r) + (θ E).pull (q+r)))

end OAI.NumberTheory.BSD.AG.Curve
