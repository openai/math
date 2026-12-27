module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

/-!
# Semilinear symmetry of a scheme

`Step X σ` moves points of `X` **forward** over base endomorphism `σ`.
Equivalently (`Step.iso`, `Step.ofIso`) it is an isomorphism
from the base change by σ back to X.

We build in movement over more general ring maps `Step.go` to get
**strict** base change, even when the base automorphism only forms a
commutative square up to propositional equality.

For Weight this is useful with arithmetic Frobenius.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry BSD.Common Function

namespace BSD.Weight

variable {R S T A B C : Type}
  [CommRing R] [CommRing S] [CommRing T]
  [CommRing A] [CommRing B] [CommRing C]

/-- Semilinear symmetry over an endomorphism of the base.
See also `Step.iso`, `Step.ofIso`. -/
structure Step (X : Sch R) (σ : R →+* R) where
  go {A B : Type} [CommRing A] [CommRing B] {a : R →+* A} {b : R →+* B}
    (i : A →+* B) (hi : i.comp a = b.comp σ) : X.pt a → X.pt b
  go_map {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {a : R →+* A} {b : R →+* B} {c : R →+* C}
    (i : A →+* B) (hi : i.comp a = b) (j : B →+* C) (hj : j.comp b = c.comp σ) (x : X.pt a) :
    go j hj (X.map i hi x) = go (j.comp i) (ringHom_triangle hi hj) x
  map_go {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {a : R →+* A} {b : R →+* B} {c : R →+* C}
    (i : A →+* B) (hi : i.comp a = b.comp σ) (j : B →+* C) (hj : j.comp b = c) (x : X.pt a) :
    X.map j hj (go i hi x) = go (j.comp i) (ringHom_triangle hi (right_whisker σ hj)) x
  go_bijective {A B : Type} [CommRing A] [CommRing B] {a : R →+* A} {b : R →+* B}
    {i : A →+* B} (hi : i.comp a = b.comp σ) : Bijective i → Bijective (go i hi)

namespace Step

variable {X Y Z W : Sch R} {σ : R →+* R}


variable {a : R →+* A} {b : R →+* B}

lemma go_congr (s : Step X σ) {i j : A →+* B}
    (hi : i.comp a = b.comp σ) (hj : j.comp a = b.comp σ)
    (e : i = j) : s.go i hi = s.go j hj := by
  subst j; rfl

/-- Forward on R-points. -/
def run (s : Step X σ) : X.pt (.id R) → X.pt (.id R) :=
  s.go σ rfl

lemma run_bijective (s : Step X σ) (hσ : Bijective σ) : Bijective s.run :=
  s.go_bijective (a := .id _) (b := .id _) rfl hσ

lemma map_bijective (X : Sch R) {i : A →+* B} (hi : i.comp a = b)
    (h : Bijective i) : Bijective (X.map i hi) := by
  let e := RingEquiv.ofBijective i h
  let j := e.symm.toRingHom
  have hji : j.comp i = .id _ := RingHom.ext e.symm_apply_apply
  have hij : i.comp j = .id _ := RingHom.ext e.apply_symm_apply
  subst b
  refine bijective_iff_has_inverse.mpr ⟨X.map j (right_whisker a hji), ?_, ?_⟩
  · intro x; rw [X.map_map, X.map_congr (hj := rfl) hji, X.map_id]
  · intro x; rw [X.map_map, X.map_congr (hj := rfl) hij, X.map_id]

/-- Identity. -/
def refl (X : Sch R) : Step X (.id R) where
  go i hi := X.map i hi
  go_map := X.map_map
  map_go := X.map_map
  go_bijective := map_bijective X

/-- Step as a morphism on a twist. -/
@[instance_reducible]
def hom (s : Step X σ) : X.bc σ ⟶ X where
  app _ := s.go (.id _) rfl
  naturality {A B} _ _ {a b} i hi x := by
    change s.go (.id B) (b := b) rfl (X.map i (right_whisker σ hi) x) = _
    rw [s.go_map, s.map_go]
    rfl

/-- Step as an isomorphism on a twist. -/
@[instance_reducible]
def iso (s : Step X σ) : X.bc σ ≅ X :=
  Sch.isoOfBijective s.hom (fun a => s.go_bijective
    (a := a.comp σ) (b := a) (i := .id _) rfl bijective_id)

/-- From an isomorphism on a twist. -/
def ofIso (e : X.bc σ ≅ X) : Step X σ where
  go i hi x := e.hom.app _ (X.map i hi x)
  go_map i hi j hj x := by rw [X.map_map]
  map_go {A B C} _ _ _ {a b c} i hi j hj x := by
    rw [← e.hom.naturality]
    change e.hom.app _ (X.map j (right_whisker σ hj) (X.map i hi x)) = _
    rw [X.map_map]
  go_bijective hi h := (Sch.isoPt e _).bijective.comp (map_bijective X hi h)

@[simp] lemma hom_ofIso (e : X.bc σ ≅ X) : (ofIso e).hom = e.hom := by
  refine Sch.hom_ext fun a x => ?_
  change e.hom.app a (X.map (.id _) rfl x) = _
  rw [X.map_id]

@[simp] lemma iso_ofIso (e : X.bc σ ≅ X) : (ofIso e).iso = e :=
  Iso.ext (hom_ofIso e)

lemma via_hom (s : Step X σ) (i : A →+* B) (hi : i.comp a = b.comp σ)
    (x : X.pt a) : s.hom.app b (X.map i hi x) = s.go i hi x :=
  s.go_map i hi (.id _) (by rfl) x

lemma via_run (s : Step X σ) (x : X.pt (.id R)) :
    s.hom.app (.id R) (X.map σ rfl x) = s.run x :=
  s.via_hom _ _ _

lemma ext {s t : Step X σ} (h : s.hom = t.hom) : s = t := by
  have : @Step.go _ _ _ _ s = @Step.go _ _ _ _ t := by
    funext A B _ _ a b i hi x
    rw [← via_hom, ← t.via_hom, h]
  cases s; cases t
  cases this; rfl

@[simp] lemma ofIso_iso (s : Step X σ) : ofIso s.iso = s :=
  ext (hom_ofIso s.iso)

/-! ## Compatible steps -/

/-- Square with maps `u,v`, where `v` goes *after* step. -/
structure Square (s : Step X σ) (t : Step Y σ) (u v : X ⟶ Y) : Prop where
  go : ∀ {A B : Type} [CommRing A] [CommRing B] {a : R →+* A} {b : R →+* B}
    (i : A →+* B) (hi : i.comp a = b.comp σ) (x : X.pt a),
    v.app b (s.go i hi x) = t.go i hi (u.app a x)

abbrev Over (s : Step X σ) (t : Step Y σ) (u : X ⟶ Y) : Prop :=
  s.Square t u u

variable {s : Step X σ} {t : Step Y σ} {u v : X ⟶ Y}

lemma Square.run (h : s.Square t u v) (x : X.pt (.id R)) :
    v.app _ (s.run x) = t.run (u.app _ x) :=
  h.go (b := .id R) σ rfl x

lemma Square.comm (h : s.Square t u v) : s.hom ≫ v = u.bc σ ≫ t.hom :=
  Sch.hom_ext fun a x => h.go (a := a.comp σ) (b := a) (.id _) rfl x

lemma square_iff :
    s.Square t u v ↔ s.hom ≫ v = u.bc σ ≫ t.hom := by
  refine ⟨Square.comm, fun h => ⟨?_⟩⟩
  intro _ _ _ _ a b i hi x
  rw [← s.via_hom, ← t.via_hom, ← u.naturality]
  exact congr($(h).app b (X.map i hi x))

lemma over_id (s : Step X σ) : s.Over s (𝟙 X) :=
  ⟨fun _ _ _ => rfl⟩

lemma Square.comp (h : s.Square t u v) {t' : Step Z σ} {u' v' : Y ⟶ Z}
    (h' : t.Square t' u' v') : s.Square t' (u ≫ u') (v ≫ v') := by
  constructor
  intro _ _ _ _ _ _ _ _ _
  rw [Sch.comp_app, Sch.comp_app, h.go, h'.go]

lemma Square.inv {e e' : X ≅ Y} (h : s.Square t e.hom e'.hom) :
    t.Square s e.inv e'.inv := by
  constructor
  intro A B _ _ a b i hi x
  apply (Sch.isoPt e' b).injective
  change e'.hom.app b _ = e'.hom.app b _
  rw [h.go, ← Sch.comp_app, Iso.inv_hom_id, ← Sch.comp_app, Iso.inv_hom_id]
  rfl

lemma Square.eq {s' : Step X σ} (h : s.Over s' (𝟙 _)) : s = s' :=
  ext (Sch.hom_ext fun a x => h.go (a := a.comp σ) (b := a) (.id _) rfl x)

lemma refl_over (u : X ⟶ Y) : (refl X).Over (refl Y) u :=
  ⟨fun i hi x => u.naturality i hi x⟩

/-! ## Base change -/

lemma whisker (d : R →+* S) {τ : S →+* S}
    (hd : d.comp σ = τ.comp d) {a : S →+* A} {b : S →+* B}
    {i : A →+* B} (hi : i.comp a = b.comp τ) :
    i.comp (a.comp d) = (b.comp d).comp σ :=
  (right_whisker d hi).trans (congrArg b.comp hd.symm)

/-- Base change of a step along a commuting square. The `go` maps
are definitionally unchanged. Strict composition even though the
commutative square need not hold by `rfl`. -/
def bc (s : Step X σ) (d : R →+* S) (τ : S →+* S) (hd : d.comp σ = τ.comp d) :
    Step (X.bc d) τ where
  go i hi := s.go i (whisker d hd hi)
  go_map i hi j hj := s.go_map i (right_whisker d hi) j (whisker d hd hj)
  map_go i hi j hj := s.map_go i (whisker d hd hi) j (right_whisker d hj)
  go_bijective hi := s.go_bijective (whisker d hd hi)

lemma run_bc (s : Step X σ) (d : R →+* S) (τ : S →+* S) (hd : d.comp σ = τ.comp d)
    (x : X.pt d) :
    (s.bc d τ hd).run x = s.go τ hd.symm x := rfl

lemma run_bc_map (s : Step X σ) (d : R →+* S) (τ : S →+* S) (hd : d.comp σ = τ.comp d)
    (x : X.pt (.id R)) :
    (s.bc d τ hd).run (X.map d rfl x) = X.map d rfl (s.run x) := by
  change s.go τ hd.symm (X.map d rfl x) = X.map d rfl (s.go (a := .id _) (b := .id _) σ rfl x)
  rw [s.go_map, s.map_go]
  exact congrFun (s.go_congr _ _ hd.symm) x

lemma Square.bc (h : s.Square t u v) (d : R →+* S) (τ : S →+* S)
    (hd : d.comp σ = τ.comp d) :
    (s.bc d τ hd).Square (t.bc d τ hd) (u.bc d) (v.bc d) :=
  ⟨fun i hi => h.go i (whisker d hd hi)⟩

/-- Step for a model defined over a fixed subring.
`go` defeq original `X.map`. -/
def fixed (X : Sch R) (d : R →+* S) (τ : S →+* S) (hd : τ.comp d = d) :
    Step (X.bc d) τ :=
  (refl X).bc d τ hd.symm

lemma fixed_over (u : X ⟶ Y) (d : R →+* S) (τ : S →+* S) (hd : τ.comp d = d) :
    (fixed X d τ hd).Over (fixed Y d τ hd) (u.bc d) :=
  (refl_over u).bc d τ hd.symm

lemma run_fixed (d : R →+* S) (τ : S →+* S) (hd : τ.comp d = d) (x : X.pt d) :
    (fixed X d τ hd).run x = X.map τ hd x := rfl

/-! ## Pullback -/

section PB

variable {z : Step Z σ} {p : W ⟶ X} {q : W ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}

lemma exists_pb (h : Sch.PtPullback p q i j) (hi : s.Over z i) (hj : t.Over z j) :
    ∃ r : Step W σ, r.Over s p ∧ r.Over t q := by
  have e : IsPullback (p.bc σ ≫ s.hom) (q.bc σ ≫ t.hom) i j :=
    (h.bc σ).pb.of_iso (Iso.refl _) s.iso t.iso z.iso
      (Category.id_comp _).symm (Category.id_comp _).symm hi.comm.symm hj.comm.symm
  refine ⟨ofIso (e.isoIsPullback X Y h.pb), square_iff.mpr ?_, square_iff.mpr ?_⟩
  · simp
  · simp

lemma square_pb
    (h : Sch.PtPullback p q i j) {r : Step W σ} (hp : r.Over s p) (hq : r.Over t q)
    {V : Sch R} {m : Step V σ} {α β : V ⟶ W}
    (hx : m.Square s (α ≫ p) (β ≫ p)) (hy : m.Square t (α ≫ q) (β ≫ q)) :
    m.Square r α β := by
  constructor
  intro _ _ _ _ a b i hi x
  apply h.ext
  · rw [hp.go]
    exact hx.go i hi x
  · rw [hq.go]
    exact hy.go i hi x

end PB

/-! ## Criterion on geometric points -/

section AC

variable {L : Type} [Field L] [IsAlgClosed L]
  {X Y : Sch L} {σ : L →+* L}
  [Smooth X.scheme.hom] [LocallyOfFiniteType Y.scheme.hom] [IsSeparated Y.scheme.hom]

lemma square_of_run (hσ : Bijective σ)
    {s : Step X σ} {t : Step Y σ} {u v : X ⟶ Y}
    (h : ∀ x, v.app (.id L) (s.run x) = t.run (u.app _ x)) : s.Square t u v := by
  rw [square_iff]
  have : Smooth (X.bc σ).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc σ) inferInstance
  have := SmoothIntegral.reduced (X.bc σ).scheme.hom
  apply Sch.hom_ext_ac
  intro x
  obtain ⟨x,rfl⟩ := (map_bijective X (a := .id L) (b := σ) rfl hσ).2 x
  change v.app _ (s.hom.app (.id L) (X.map σ rfl x)) =
    t.hom.app (.id L) (u.app σ (X.map σ rfl x))
  rw [via_run, u.naturality, via_run, h]

lemma eq_of_run [IsSeparated X.scheme.hom] (hσ : Bijective σ)
    {s t : Step X σ} (h : ∀ x, s.run x = t.run x) : s = t :=
  Square.eq (square_of_run hσ h)

end AC

end Step

end BSD.Weight

end OAI.NumberTheory.BirchSwinnertonDyer
