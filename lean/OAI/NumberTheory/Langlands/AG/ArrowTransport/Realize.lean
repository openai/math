module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.NumberTheory.Langlands.AG.SheafBasic
/-!
# Realizing descent data for a single arrow

We don't require the arrow to cover. In absence of lifts we'll get singleton fibers,
in a universal sense.
-/
@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {U X Y : Space k}

/-- Transport relation for a single arrow. -/
structure ArrowTransport (f : U ⟶ X) (p : Y ⟶ U) where
  rel : ∀ {A : _}, Y A → Y A → Prop
  map {A B : _} (φ : A ⟶ B) {y y' : Y A} : rel y y' → rel (Y.map φ y) (Y.map φ y')
  refl {A : _} (y : Y A) : rel y y
  swizzle {A : _} {y y₁ y₂ : Y A} : rel y y₁ → rel y y₂ → rel y₁ y₂
  move {A : _} (y : Y A) (u : U A) :
    f.app (p.app y) = f.app u → ∃! z, rel y z ∧ p.app z = u


namespace ArrowTransport

variable {f : U ⟶ X} {p : Y ⟶ U} (T : ArrowTransport f p)

lemma eq {y y' : Y A} (h : T.rel y y') (e : p.app y = p.app y') : y = y' :=
  (T.move y _ rfl).unique ⟨T.refl y, rfl⟩ ⟨h, e.symm⟩

structure Fam (A : CommAlgCat.{0} k) where
  x : X A
  ev : ∀ {B}, (φ : A ⟶ B) → (u : U B) → X.map φ x = f.app u → Y B
  proj {B : _} (φ : A ⟶ B) u e : p.app (ev φ u e) = u
  coherent {B C : _} (φ : A ⟶ B) (ψ : B ⟶ C) (χ : A ⟶ C)
    (h : φ ≫ ψ = χ) u e v d : T.rel (Y.map ψ (ev φ u e)) (ev χ v d)

variable {T}

lemma Fam.ext {a b : T.Fam A} (e : a.x = b.x)
    (h : ∀ {B} (φ : A ⟶ B) u i j, a.ev φ u i = b.ev φ u j) : a = b := by
  cases a; cases b; cases e
  congr; funext; exact h _ _ _ _

lemma Fam.nat (a : T.Fam A) {C} (φ : A ⟶ B) (ψ : B ⟶ C) (χ : A ⟶ C)
    (h : φ ≫ ψ = χ) (u : U B) (v : U C) (d : U.map ψ u = v) (i j) :
    Y.map ψ (a.ev φ u i) = a.ev χ v j :=
  T.eq (a.coherent φ ψ χ h u i v j) (by rw [p.naturality, a.proj, a.proj, d])

lemma Fam.congr {a b : T.Fam A} (h : a = b) {φ ψ : A ⟶ B} (e : φ = ψ)
    (u : U B) (i j) : a.ev φ u i = b.ev ψ u j := by cases h; cases e; rfl

def Fam.base (a : T.Fam A) (φ : A ⟶ B) : T.Fam B where
  x := X.map φ a.x
  ev ψ u e := a.ev (φ ≫ ψ) u (by rw [map_comp]; exact e)
  proj _ _ _ := a.proj _ _ _
  coherent _ _ _ h _ _ _ _ := a.coherent _ _ _ (by rw [Category.assoc, h]) _ _ _ _

variable (T)

set_option backward.isDefEq.respectTransparency.types false in
lemma small (hf : Affine f) (A) : Small.{0} (T.Fam A) := by
  suffices ∀ x, Small.{0} {a : T.Fam A // a.x = x} by
    exact (small_congr (Equiv.sigmaFiberEquiv (fun a : T.Fam A => a.x))).mp inferInstance
  intro x
  obtain ⟨B, ⟨s⟩⟩ := hf (pb.isPullback f (ofPoint x))
  let w := s.hom.app (𝟙 B)
  let u := w.1.1
  let φ := w.1.2
  let eval (a : {a : T.Fam A // a.x = x}) := a.1.ev φ u (by rw [a.2]; exact w.2.symm)
  refine small_of_injective (f := eval) fun a b e => Subtype.ext
    (Fam.ext (a.2.trans b.2.symm) fun {C} χ v i j => ?_)
  let z : pb f (ofPoint x) C := ⟨⟨v, χ⟩, by change _ = X.map χ x; rw [← a.2]; exact i.symm⟩
  let ψ := s.inv.app z
  have h : (pb f (ofPoint x)).map ψ w = z := by
    rw [← s.hom.naturality]
    simp [ψ]
  have d := congrArg (·.1.1) h
  have l := congrArg (·.1.2) h
  exact (a.1.nat φ ψ χ l u v d _ i).symm.trans
    ((congrArg (Y.map ψ) e).trans (b.1.nat φ ψ χ l u v d _ j))

structure Realization where
  Z : Space k
  read : ∀ {A}, Z A ≃ T.Fam A
  natural {A B : _} (φ : A ⟶ B) (z : Z A) : read (Z.map φ z) = (read z).base φ

lemma exists_realization (hf : Affine f) : Nonempty T.Realization := by
  have := T.small hf
  let e (A) := equivShrink.{0} (T.Fam A)
  refine ⟨⟨⟨_, fun {A B} φ z => e B (((e A).symm z).base φ), ?_, ?_⟩,
    fun {A} => (e A).symm, fun _ _ => (e _).symm_apply_apply _⟩⟩
  · intro A z
    apply (e A).symm.injective
    rw [Equiv.symm_apply_apply]
    refine Fam.ext (X.map_id _) ?_
    simp only [Fam.base]
    exact fun _ _ _ _ => Fam.congr rfl (Category.id_comp _) _ _ _
  · intro A B C φ ψ z
    rw [Equiv.symm_apply_apply]
    apply congrArg
    exact Fam.ext (X.map_comp _ _ _) fun _ _ _ _ =>
      Fam.congr rfl (Category.assoc _ _ _) _ _ _

namespace Realization

variable {T} (R : T.Realization)

def proj : R.Z ⟶ X where
  app z := (R.read z).x
  naturality φ z := congrArg Fam.x (R.natural φ z)

def Rep (y : Y A) (z : R.Z A) : Prop :=
  R.proj.app z = f.app (p.app y) ∧
  ∀ {B} (φ : A ⟶ B) u i, T.rel (Y.map φ y) ((R.read z).ev φ u i)

lemma reps (y : Y A) : ∃! z, R.Rep y z := by
  let x := f.app (p.app y)
  have h {B} (φ : A ⟶ B) u (_i : X.map φ x = f.app u) :=
    (T.move (Y.map φ y) u (by rw [p.naturality, f.naturality]; exact _i)).exists
  choose ev h using @h
  let a : T.Fam A := {
    x := x
    ev := ev
    proj := fun _ _ _ => (h _ _ _).2
    coherent := by
      intro B C φ ψ χ e u i v j
      refine T.swizzle ?_ (h _ _ _).1
      rw [← e, map_comp]
      exact T.map ψ (h φ u i).1 }
  obtain ⟨z, hz⟩ := R.read.surjective a
  refine ⟨z, ⟨congrArg Fam.x hz, ?_⟩, fun w hw =>
    R.read.injective ((Fam.ext hw.1 ?_).trans hz.symm)⟩
  · rw [hz]
    exact fun _ _ _ => (h _ _ _).1
  · exact fun _ _ _ _ => T.eq (T.swizzle (hw.2 _ _ _) (h _ _ _).1)
      (by rw [Fam.proj, Fam.proj])

def inMap : Y ⟶ R.Z where
  app y := (R.reps y).exists.choose
  naturality φ y := by
    let z := (R.reps y).exists.choose
    have h : R.Rep y z := (R.reps y).exists.choose_spec
    refine (R.reps _).unique (R.reps _).exists.choose_spec ⟨?_, ?_⟩
    · change R.proj.app (R.Z.map φ z) = _
      rw [R.proj.naturality, h.1, p.naturality, f.naturality]
    · rw [R.natural]
      intro _ ψ _ _
      rw [← map_comp]
      exact h.2 _ _ _

lemma inRep (y : Y A) : R.Rep y (R.inMap.app y) := (R.reps y).exists.choose_spec

lemma ofRep {y : Y A} {z : R.Z A} (h : R.Rep y z) (u) (e : p.app y = u) (i) :
    y = (R.read z).ev (𝟙 A) u i := by
  have d := h.2 (𝟙 A) u i
  rw [map_id] at d
  exact T.eq d (e.trans (Fam.proj ..).symm)

lemma cartesian : IsPullback R.inMap p R.proj f := by
  apply isPullback_of_app
  · ext A y
    exact (R.inRep y).1
  · intro A y y' d e
    have h := R.inRep y'
    rw [← d] at h
    have i : X.map (𝟙 A) _ = _ := (X.map_id _).trans h.1
    exact (R.ofRep (R.inRep y) _ e i).trans (R.ofRep h _ rfl i).symm
  · intro A z u e
    let a := R.read z
    let y := a.ev (𝟙 A) u ((X.map_id _).trans e)
    have d : p.app y = u := a.proj ..
    refine ⟨y, (R.reps y).unique (R.inRep y) ⟨by rw [d, e], fun φ _ _ =>
      a.coherent _ φ _ (Category.id_comp _) _ _ _ _⟩, d⟩

lemma singleton (x : X A)
    (h : ∀ {B} (φ : A ⟶ B) u, X.map φ x = f.app u → ∃! y, p.app y = u) :
    ∃! z, R.proj.app z = x := by
  let a : T.Fam A := {
    x := x
    ev := fun φ u i => (h φ u i).exists.choose
    proj := fun φ u i => (h φ u i).exists.choose_spec
    coherent := by
      intro B C φ ψ χ d u i v j
      have e := (h φ u i).exists.choose_spec
      obtain ⟨y, r, s⟩ := (T.move (Y.map ψ (h φ u i).exists.choose) v (by
        rw [p.naturality, e, f.naturality, ← i, ← map_comp, d, j])).exists
      rwa [← (h χ v j).unique s (h χ v j).exists.choose_spec] }
  obtain ⟨z, e⟩ := R.read.surjective a
  refine ⟨z, congrArg Fam.x e, fun w d =>
    R.read.injective ((Fam.ext d ?_).trans e.symm)⟩
  intro B φ u i j
  exact (h φ u j).unique (Fam.proj ..) (Fam.proj ..)

lemma rel {y y' : Y A} (d : R.inMap.app y = R.inMap.app y') : T.rel y y' := by
  have h := R.inRep y'
  rw [← d] at h
  have i : X.map (𝟙 A) _ = _ := (X.map_id _).trans h.1
  have g := (R.inRep y).2 (𝟙 A) _ i
  rwa [map_id, ← R.ofRep h _ rfl i] at g

lemma sep [FpqcSheaf X] [FpqcSheaf Y] {a b : R.Z A}
    (h : FLocal A fun φ => R.Z.map φ a = R.Z.map φ b) : a = b := by
  have e : R.proj.app a = R.proj.app b :=
    FpqcSheaf.eq (h.mono fun _ g => by rw [← R.proj.naturality, ← R.proj.naturality, g])
  refine R.read.injective (Fam.ext e fun {B} φ u i j => FpqcSheaf.eq
    ((h.base φ).mono fun {C} ψ g => ?_))
  have d := congrArg R.read g
  rw [R.natural, R.natural] at d
  let χ := (φ ≫ ψ) ≫ 𝟙 C
  have m {z : R.Z A} (l : X.map φ (R.read z).x = f.app u) :
      X.map (𝟙 C) ((R.read z).base (φ ≫ ψ)).x = f.app (U.map ψ u) := by
    simp [Fam.base, l, f.naturality]
  exact ((R.read a).nat φ ψ χ (Category.comp_id _).symm u _ rfl i _).trans
    ((Fam.congr d rfl _ (m i) (m j)).trans
     ((R.read b).nat φ ψ χ (Category.comp_id _).symm u _ rfl j _).symm)

lemma _root_.OAI.NumberTheory.Langlands.AG.ArrowTransport.rel_local [FpqcSheaf Y] {y y' : Y A}
    (e : f.app (p.app y) = f.app (p.app y'))
    (h : FLocal A fun φ => T.rel (Y.map φ y) (Y.map φ y')) : T.rel y y' := by
  obtain ⟨z, r, d⟩ := (T.move _ _ e).exists
  have : z = y' := FpqcSheaf.eq (h.mono fun φ g => T.eq (T.swizzle (T.map φ r) g)
    (by rw [p.naturality, p.naturality, d]))
  exact this ▸ r

variable [FpqcSheaf U] [FpqcSheaf Y]

private lemma lift {S : Subsp (Spec A)} (hs : FLocal A S.mem) (g : S.space ⟶ R.Z)
    (x : X A) (hx : ∀ ⦃B⦄ (φ : A ⟶ B) h, X.map φ x = R.proj.app (g.app ⟨φ, h⟩))
    (φ : A ⟶ B) (u : U B) (i : X.map φ x = f.app u) :
    ∃ y, p.app y = u ∧ ∀ ⦃C⦄ (ψ : B ⟶ C) h,
      R.inMap.app (Y.map ψ y) = g.app ⟨φ ≫ ψ, h⟩ := by
  let V := S.preimage (Spec.map φ)
  let v : V.space ⟶ S.space := S.preimageMap (Spec.map φ)
  have w : (v ≫ g) ≫ R.proj = (V.ι ≫ ofPoint u) ≫ f := by
    ext C a
    change R.proj.app (g.app ⟨φ ≫ a.1, _⟩) = f.app (U.map a.1 u)
    erw [← hx, map_comp, i, f.naturality]
  obtain ⟨g', g1, g2⟩ := R.cartesian.exists_lift _ _ w
  obtain ⟨y, e⟩ := (FpqcSheaf.existsUnique_glue V (hs.base φ) g').exists
  refine ⟨y, FpqcSheaf.eq ((hs.base φ).mono fun ψ h => ?_), fun _ ψ h => ?_⟩
  · rw [← p.naturality, e ψ h]
    exact congrArg (fun (u : V.space ⟶ _) => Hom.app u ⟨ψ, h⟩) g2
  · rw [e ψ h]
    exact congrArg (fun (u : V.space ⟶ _) => Hom.app u ⟨ψ, h⟩) g1

lemma fpqcSheaf [FpqcSheaf X] : FpqcSheaf R.Z := by
  constructor
  intro A S hs g
  obtain ⟨x, hx⟩ := (FpqcSheaf.existsUnique_glue S hs (g ≫ R.proj)).exists
  choose ev proj compat using fun {B} => R.lift (B := B) hs g x hx
  have compat' {B C} (φ : A ⟶ B) u i (ψ : B ⟶ C) (χ) (e : φ ≫ ψ = χ) (h) :
      R.inMap.app (Y.map ψ (ev φ u i)) = g.app ⟨χ, h⟩ := by
    subst χ
    exact compat φ _ _ ψ h
  let a : T.Fam A := {
    x := x
    ev := ev
    proj := proj
    coherent := by
      intro B C φ ψ χ d u i v j
      apply ArrowTransport.rel_local
      · rw [p.naturality, proj, proj, f.naturality, ← i, ← map_comp, d, j]
      · refine (hs.base χ).mono fun ρ h => R.rel ?_
        rw [compat χ _ _ ρ h, ← map_comp]
        exact compat' _ _ _ _ _ (by rw [← d, Category.assoc]) _ }
  obtain ⟨z, e⟩ := R.read.surjective a
  suffices hz : ∀ ⦃B⦄ (φ : A ⟶ B) h, R.Z.map φ z = g.app ⟨φ, h⟩ from
    ⟨z, hz, fun w hw => R.sep (hs.mono fun φ h => (hw φ h).trans (hz φ h).symm)⟩
  intro B φ h
  apply R.read.injective
  rw [R.natural, e]
  refine Fam.ext (hx φ h) ?_
  intro C ψ u i j
  have j' : X.map (𝟙 C) (((R.read (g.app ⟨φ, h⟩)).base ψ).x) = f.app u :=
    (X.map_id _).trans j
  have k := S.map ψ h
  have i' : X.map (φ ≫ ψ) x = f.app u := by rw [map_comp]; exact i
  let y := ev (φ ≫ ψ) u i'
  have eq : R.inMap.app y = R.Z.map ψ (g.app ⟨φ, h⟩) := by
    erw [← g.naturality, ← Y.map_id y]
    exact compat' _ _ _ _ _ (Category.comp_id _) k
  have r := R.inRep y
  rw [eq] at r
  have j'' : X.map (𝟙 C) (R.read (R.Z.map ψ (g.app ⟨φ, h⟩))).x = f.app u := by
    rw [R.natural]; exact j'
  refine (R.ofRep r u (proj _ _ _) j'').trans ?_
  exact (Fam.congr (R.natural ψ _) rfl _ j'' j').trans
    (Fam.congr rfl (Category.comp_id _) _ _ _)

end Realization

end ArrowTransport
end OAI.NumberTheory.Langlands.AG
