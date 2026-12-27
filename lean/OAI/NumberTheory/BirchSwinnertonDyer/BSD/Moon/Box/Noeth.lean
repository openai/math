module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Generic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Const
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Invariant

/-!
# Raw noetherianity and generic lissity
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function CategoryTheory AlgebraicGeometry

namespace BSD.Moon.Box

variable {X : Land} {A : Box X}

/-- Étale descent of `Lives` onto any test over the image. -/
theorem lives_pull_of_range {Y Z : Land} {f : Y ⟶ X}
    (hf : Et f) (a : (pull f A).Lives)
    (i : Z ⟶ X) (m : Set.range i ⊆ Set.range f) : (pull i A).Lives := by
  intro z z' t
  rw [← fly_map]
  suffices ∀ x ∈ Set.range f, ∀ y (u : Jet x y), Bijective (A.fly u) from
    this _ (m ⟨_, rfl⟩) _ _
  rintro _ ⟨p, rfl⟩
  apply hf.jet_ind p
  intros
  rw [fly_map]
  exact a _

theorem Noeth.generic_lives (a : Noeth A) (h : AlgebraicGeometry.IsIntegral X.scm) :
    ∃ (Y : Land) (f : Y ⟶ X), Op f ∧ AlgebraicGeometry.IsIntegral Y.scm ∧
      (Box.pull f A).Lives := by
  obtain ⟨x, g⟩ := generic_exists X
  obtain ⟨Y, f, y, rfl, hf, u, -, b, -⟩ := a.generic g
  obtain ⟨U, e⟩ := hf.locus
  have : Nonempty U := ⟨⟨_, (Set.ext_iff.mp e _).mp ⟨y, rfl⟩⟩⟩
  refine ⟨_, _, X.op_ι U, inferInstanceAs (AlgebraicGeometry.IsIntegral U.toScheme), ?_⟩
  exact lives_pull_of_range hf (b.lives_iff.mp (lives_const ..)) _
    (by rw [Land.range_ι, e])

theorem Lives.bijective_open {B : Box X} (a : A.Lives) (b : B.Lives) (u : A.raw B) :
    ∃ U : X.scm.Opens, ∀ x, Bijective (u x) ↔ x.top ∈ U :=
  jet_open _ fun x y t => by
    rw [← (b t).of_comp_iff', ← (a t).of_comp_iff (u y)]
    exact iff_of_eq (congrArg Bijective (funext (u.fly t)))

/-- With invertible transport and one finitely generated stalk, the box
is constant étale locally at that point. -/
theorem Lives.loc_const (a : A.Lives) (x : X.Pt) [Module.Finite ℤ (A.stalk x)] :
    ∃ (Y : Land) (f : Y ⟶ X) (y : Y.Pt) (e : f y = x), Et f ∧
      ∃ u : (const Y (A.stalk x) (A.bdd_stalk x)).raw (Box.pull f A),
        u.Closed 0 ∧ u.Bij ∧ ∀ t, A.castStalk e (u y t) = t := by
  obtain ⟨Y, f, y, rfl, hf, u, c, h⟩ := spread (A.bdd_stalk x) (A.stalk x).id
  obtain ⟨U, e⟩ := (lives_const ..).bijective_open (a.pull f) u
  have er z : Bijective (u z) ↔ z ∈ Set.range (Y.ι U) := by rw [e, Land.range_ι]; rfl
  have b : Bijective (u y) :=
    (congrArg Bijective (funext h)).mpr bijective_id
  obtain ⟨z, rfl⟩ := (er y).mp b
  exact ⟨_, _, z, rfl, (Y.op_ι U).et.comp hf, _, c.rp _, fun _ => (er _).mpr ⟨_, rfl⟩, h⟩

theorem Lives.noeth (a : A.Lives) (fg : ∀ x, Module.Finite ℤ (A.stalk x)) : Noeth A := by
  apply Noeth.of_probe
  intro x
  have := fg x
  obtain ⟨Y, f, y, e, hf, _, -, b, -⟩ := a.loc_const x
  exact ⟨Y, f, hf.ft, ⟨_, e⟩, (Noeth.const ..).of_epic b.epic⟩

theorem noeth_iff :
    Noeth A ↔ (∀ x, Module.Finite ℤ (A.stalk x)) ∧
      ∀ ⦃Y : Land⦄ (f : Y ⟶ X), AlgebraicGeometry.IsIntegral Y.scm →
        ∃ (Z : Land) (i : Z ⟶ Y), Op i ∧ AlgebraicGeometry.IsIntegral Z.scm ∧
          (pull (i ≫ f) A).Lives := by
  refine ⟨fun a => ⟨a.fg, fun _ f => (a.pull f).generic_lives⟩, ?_⟩
  rintro ⟨fg, s⟩
  apply Noeth.of_test
  intro Y f _ hY
  obtain ⟨Z, i, hi, hZ, a⟩ := s f hY
  exact ⟨Z, i, hi.et, ⟨(generic_exists Z).choose⟩, a.noeth (fun _ => fg _)⟩

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
