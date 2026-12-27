module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Flight

/-!
# Stalk transport; living on paths

* `Et.jet_ind`: lift paths through an étale map, given a starting point.
* `Box.jet_ind`: path and germ induction.
* `Box.fly`: transport on stalks.
* `Box.Lives`: raw transport bijective (i.e. on complexes).
* `Box.Lisse`: transport quasi-isomorphisms (derived).

Neither imposes a finiteness condition.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

variable {X Y Z : Land}

/-- Any path starting under `y` lifts to a path starting at `y`. -/
theorem Et.jet_ind {f : Y ⟶ X} (hf : Et f) (y : Y.Pt)
    (P : ∀ x, Jet (f y) x → Prop)
    (k : ∀ z (t : Jet y z), P (f z) (t.map f)) :
    ∀ x t, P x t := by
  exact Box.jet_ind_aux hf y P k

theorem Loc.jet_ind {Q : ∀ ⦃Y⦄, (Y ⟶ X) → Prop} (h : Loc X Q)
    (P : ∀ x y : X.Pt, Jet x y → Prop)
    (k : ∀ ⦃Y⦄ (f : Y ⟶ X), Et f → Q f →
      ∀ a b (t : Jet a b), P (f a) (f b) (t.map f)) :
    ∀ x y t, P x y t :=
  h.here (fun x => ∀ y t, P x y t) fun _ f hf hQ a =>
    hf.jet_ind a (P _) (k f hf hQ a)

namespace Box

/-- Induction on a path and initial germ, by étale-local realization.
For germs and paths on a probe `f`, use this on `pull f A`. -/
theorem jet_ind (A : Box X) (P : ∀ x y, Jet x y → A.stalk x → Prop)
    (k : ∀ ⦃Y⦄ (f : Y ⟶ X), Et f → ∀ s, A.Gl f s →
      ∀ a b (t : Jet a b), P (f a) (f b) (t.map f) (s a))
    (x y t α) : P x y t α :=
  A.germ_ind (fun x α => ∀ y t, P x y t α)
    (fun _ f hf s hs a => hf.jet_ind a _ (k f hf s hs a)) x α y t

private theorem flight (A : Box X) :
    ∃ φ : ∀ ⦃x y⦄, Jet x y → (A.stalk x).Hom (A.stalk y),
      ∀ ⦃Y⦄ (f : Y ⟶ X) s, A.Gl f s →
        ∀ a b (t : Jet a b), φ (t.map f) (s a) = s b := by
  exact flight_aux A

variable {x y : X.Pt} {a b : Y.Pt} {f : Y ⟶ X}

/-- Stalk transport. Characterized by `Gl.fly` using `jet_ind`. -/
def fly (A : Box X) (t : Jet x y) : (A.stalk x).Hom (A.stalk y) :=
  (flight A).choose t

variable {A : Box X}

theorem Gl.fly {s} (hs : A.Gl f s) (t : Jet a b) :
    A.fly (t.map f) (s a) = s b :=
  (flight A).choose_spec f s hs a b t

theorem fly_gl {s} (hs : A.Gl (𝟙 X) s) (t : Jet x y) :
    A.fly t (s x) = s y := by
  rw [← t.map_id]
  exact hs.fly t

theorem fly_map (A : Box X) (t : Jet a b) (f : Y ⟶ X) :
    A.fly (t.map f) = (pull f A).fly t := by
  ext α
  refine (pull f A).jet_ind
    (fun _ _ t α => A.fly (t.map f) α = (pull f A).fly t α) ?_ a b t α
  intro Z g _ s hs u v t
  rw [hs.fly, ← t.map_comp]
  exact Gl.fly (A := A) (f := g ≫ f) hs t

/-- Stalk transport is bijective (the entire complex). This is raw,
not invariant under quasi-isomorphism. -/
@[expose]
def Lives (A : Box X) : Prop :=
  ∀ ⦃x y⦄ (t : Jet x y), Function.Bijective (A.fly t)

/-- Stalk transports are quasi-isomorphisms. -/
@[expose]
def Lisse (A : Box X) : Prop :=
  ∀ ⦃x y⦄ (t : Jet x y), (A.fly t).QI

theorem Lives.pull (h : A.Lives) (f : Y ⟶ X) : (pull f A).Lives := by
  intro a b t
  rw [← A.fly_map]
  exact h _

theorem Lisse.pull (h : A.Lisse) (f : Y ⟶ X) : (pull f A).Lisse := by
  intro a b t
  rw [← A.fly_map]
  exact h _

theorem Lives.lisse (h : A.Lives) : A.Lisse :=
  fun _ _ t => (A.fly t).qi_of_bijective (h t)

theorem Lisse.lives (h : A.Lisse) (h₀ : A.RawZeroD) : A.Lives :=
  fun _ _ t => ((A.fly t).qi_iff_bijective (h₀ _) (h₀ _)).mp (h t)

theorem lives_of_loc (h : Loc X (fun _ f => (pull f A).Lives)) : A.Lives :=
  h.jet_ind (fun _ _ t => Function.Bijective (A.fly t)) fun _ f _ k _ _ t => by
    rw [A.fly_map]
    exact k t

theorem lisse_of_loc (h : Loc X (fun _ f => (pull f A).Lisse)) : A.Lisse :=
  h.jet_ind (fun _ _ t => (A.fly t).QI) fun _ f _ k _ _ t => by
    rw [A.fly_map]
    exact k t

/-! ## Composition under compatible tests -/

open AlgebraicGeometry

variable {z : X.Pt}

theorem fly_refl (A : Box X) (x : X.Pt) :
    A.fly (.refl x) = (A.stalk x).id := by
  ext α
  refine A.germ_ind (fun x α => A.fly (.refl x) α = α) ?_ x α
  intro _ f _ s hs a
  rw [← Jet.map_refl, hs.fly]

/-- A path u through a pair of consecutive paths s and t. The two
test rings receive maps from its test ring so that the outer legs
agree with u and the middle two legs agree. Then transport composes. -/
theorem fly_comp_apply (A : Box X) (s : Jet x y) (t : Jet y z) (u : Jet x z)
    (i : u.R →+* s.R) (j : u.R →+* t.R)
    (hi : Spec.map (CommRingCat.ofHom i) ≫ u.scm = s.scm)
    (hj : Spec.map (CommRingCat.ofHom j) ≫ u.scm = t.scm)
    (hx : s.left.comp i = u.left)
    (hy : s.right.comp i = t.left.comp j)
    (hz : t.right.comp j = u.right)
    (α : A.stalk x) :
    A.fly t (A.fly s α) = A.fly u α := by
  -- Lift u to the neighborhood carrying our germ; then s and t also
  -- lift by composing, so the assertion follows at once on this germ.
  revert s t i j
  induction x, z, u, α using jet_ind with
  | @k Y f _ S hS a b u =>
    cases y with | mk c r =>
    intro s t i j hi hj hx hy hz
    let g := Spec.map (CommRingCat.ofHom i) ≫ u.scm
    let h := Spec.map (CommRingCat.ofHom j) ≫ u.scm
    have eg : g ≫ f.scm = s.scm := (Category.assoc ..).trans hi
    have eh : h ≫ f.scm = t.scm := (Category.assoc ..).trans hj
    obtain ⟨w, ew⟩ : ∃ w : spec (Ω c) ⟶ Y,
        w.scm = Spec.map (CommRingCat.ofHom s.right) ≫ g :=
      Land.exists_arrow _
    have e : w ≫ f = r := by
      apply Land.arrow_ext
      rw [Land.comp_scm, ew, Category.assoc, eg, s.right_eq]
      rfl
    subst r
    let d : Y.Pt := ⟨c, w⟩
    obtain ⟨s', es⟩ : ∃ s' : Jet a d, s'.map f = s := by
      refine Jet.over (f := f) (a := a) (b := d) s g eg ?_ ew.symm
      unfold g
      rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hx]
      exact u.left_eq
    obtain ⟨t', et⟩ : ∃ t' : Jet d b, t'.map f = t := by
      refine Jet.over (f := f) (a := d) (b := b) t h eh ?_ ?_
      · refine Eq.trans ?_ ew.symm
        unfold g h
        rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
            ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hy]
      · unfold h
        rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hz]
        exact u.right_eq
    rw [← es, ← et, hS.fly u]
    exact (congrArg (A.fly (t'.map f)) (hS.fly s')).trans (hS.fly t')

theorem fly_comp (A : Box X) (s : Jet x y) (t : Jet y z) (u : Jet x z)
    (i : u.R →+* s.R) (j : u.R →+* t.R)
    (hi : Spec.map (CommRingCat.ofHom i) ≫ u.scm = s.scm)
    (hj : Spec.map (CommRingCat.ofHom j) ≫ u.scm = t.scm)
    (hx : s.left.comp i = u.left)
    (hy : s.right.comp i = t.left.comp j)
    (hz : t.right.comp j = u.right) :
    (A.fly t).comp (A.fly s) = A.fly u := by
  ext α
  exact A.fly_comp_apply s t u i j hi hj hx hy hz α

theorem fly_refine (A : Box X) (s t : Jet x y) (i : t.R →+* s.R)
    (hi : Spec.map (CommRingCat.ofHom i) ≫ t.scm = s.scm)
    (hx : s.left.comp i = t.left)
    (hy : s.right.comp i = t.right) :
    A.fly s = A.fly t := by
  have := A.fly_comp s (.refl y) t i t.right hi t.right_eq hx hy rfl
  rw [A.fly_refl] at this
  exact this

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
