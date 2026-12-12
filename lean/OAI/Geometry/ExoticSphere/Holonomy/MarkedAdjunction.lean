import Mathlib.Algebra.Group.Pi.Basic
import OAI.CategoryTheory.DG.RelativeCategory

/-!
Object labels and their comparison isomorphisms lift an adjunction to diagrams with markings.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category
open Function (Bijective)
set_option backward.isDefEq.respectTransparency false

/-!
## Lifting a derived adjoint calculation past markings

We work with markings with comparison isos.
-/

universe u v u' v'

variable {A : Type u} [Category.{v} A]
  {B : Type u'} [Category.{v'} B]

section
variable [Relative A] [Relative B]

structure DerivedAdjunction (F : B ⥤ A) where
  extend : A ⥤ B
  Q : A ⥤ A
  R : B ⥤ B
  q : Q ⟶ 𝟭 A
  r : 𝟭 B ⟶ R
  unit : Q ⟶ extend ⋙ F
  counit : F ⋙ extend ⟶ R
  natural (x : B) :
    unit.app (F.obj x) ≫ F.map (counit.app x) =
      q.app (F.obj x) ≫ F.map (r.app x)
  restriction_derives : Homotopical F
  extension_derives : Homotopical extend
  Q_derives : Homotopical Q
  R_derives : Homotopical R
  q_weakEquivalence (a : A) : WeakEq (q.app a)

namespace DerivedAdjunction
variable {F : B ⥤ A}
  (z : DerivedAdjunction F) {x y : B}

lemma pass_nat (b : DerivedHom x y) :
    z.extension_derives.map (z.restriction_derives.map b) ≫ ho (z.counit.app y) =
      ho (z.counit.app x) ≫ z.R_derives.map b :=
  Ho.naturality (z.restriction_derives.lift ⋙ z.extension_derives.lift) z.R_derives.lift
    (fun x => ho (z.counit.app x))
    (fun h => by simpa only [Homotopical.lift_map,Homotopical.map_ho,Functor.comp_map,ho_comp]
      using! congrArg ho (z.counit.naturality h))
    b

lemma r_nat (b : DerivedHom x y) :
    b ≫ ho (z.r.app y) = ho (z.r.app x) ≫ z.R_derives.map b :=
  Ho.naturality (𝟭 _) z.R_derives.lift (fun x => ho (z.r.app x))
    (fun h => by simpa only [Homotopical.lift_map,Homotopical.map_ho,Functor.comp_map,ho_comp]
      using! congrArg ho (z.r.naturality h)) b

lemma q_nat {c d} (a : DerivedHom c d) :
    z.Q_derives.map a ≫ ho (z.q.app d) =
      ho (z.q.app c) ≫ a :=
  Ho.naturality z.Q_derives.lift (𝟭 _) (fun x => ho (z.q.app x))
    (fun h => by simpa only [Homotopical.lift_map,Homotopical.map_ho,Functor.comp_map,ho_comp]
      using! congrArg ho (z.q.naturality h)) a

lemma unit_nat {c d} (a : DerivedHom c d) :
    z.Q_derives.map a ≫ ho (z.unit.app d) =
      ho (z.unit.app c) ≫ z.restriction_derives.map (z.extension_derives.map a) :=
  Ho.naturality z.Q_derives.lift (z.extension_derives.lift ⋙ z.restriction_derives.lift)
    (fun x => ho (z.unit.app x))
    (fun h => by simpa only [Homotopical.lift_map,Homotopical.map_ho,Functor.comp_map,ho_comp]
      using! congrArg ho (z.unit.naturality h))
    a

lemma square (x : B) :
    ho (z.unit.app _) ≫ z.restriction_derives.map (ho (z.counit.app x)) =
      ho (z.q.app _) ≫ z.restriction_derives.map (ho (z.r.app x)) := by
  simpa only [Homotopical.lift_map, Homotopical.map_ho, Functor.comp_map, ho_comp]
      using! congrArg ho (z.natural x)

/-- Restriction is bijective for maps from an extended object into a local one. -/
theorem bijective (hx : WeakEq (z.counit.app x)) (hy : WeakEq (z.r.app y)) :
    Bijective (z.restriction_derives.map (x := x) (y := y)) := by
  have := hx.isIso
  have := hy.isIso
  constructor
  · intro b c e
    rw [← cancel_mono (ho (z.r.app y)), z.r_nat, z.r_nat]
    congr 1
    rw [← cancel_epi (ho (z.counit.app x)),
      ← z.pass_nat, ← z.pass_nat, e]
  · intro a
    let c : DerivedHom (z.R.obj x) (z.R.obj y) :=
      hx.isoHo.inv ≫ z.extension_derives.map a ≫ ho (z.counit.app y)
    let b : DerivedHom x y := ho (z.r.app x) ≫ c ≫ hy.isoHo.inv
    have cb : b ≫ ho (z.r.app y) = ho (z.r.app x) ≫ c := by
      unfold b; erw [assoc, assoc, ← hy.isoHo_hom, Iso.inv_hom_id, comp_id]
    have pc : ho (z.counit.app x) ≫ c = z.extension_derives.map a ≫ ho (z.counit.app y) := by
      unfold c; erw [← assoc, ← hx.isoHo_hom, Iso.hom_inv_id, id_comp]
    refine ⟨b, ?_⟩
    have tail : IsIso (z.restriction_derives.map (ho (z.r.app y))) := by
      rw [z.restriction_derives.map_ho]; exact (z.restriction_derives hy).isIso
    have := (z.q_weakEquivalence (F.obj x)).isIso
    rw [← cancel_mono (z.restriction_derives.map (ho (z.r.app y))),
      ← z.restriction_derives.map_comp, cb, z.restriction_derives.map_comp,
      ← cancel_epi (ho (z.q.app (F.obj x)))]
    erw [← assoc, ← z.square x, assoc,
      ← z.restriction_derives.map_comp, pc, z.restriction_derives.map_comp, ← assoc, ← z.unit_nat,
      assoc, z.square, ← assoc, z.q_nat, assoc]

end DerivedAdjunction

end

structure LabelTransport (A : Type u) [Category.{v} A] where
  Label : A → Type
  Witness : A → Type
  [group (x : A) : Group (Witness x)]
  Relates {x} : Label x → Label x → Witness x → Prop
  relates_one {x} (i : Label x) : Relates i i 1
  relates_mul {x} {i j k : Label x} {s t} :
    Relates i j s → Relates j k t → Relates i k (s*t)
  relates_inv {x} {i j : Label x} {s} : Relates i j s → Relates j i s⁻¹
  mapLabel {x y} : (x ⟶ y) → Label x → Label y
  mapWitness {x y} : (x ⟶ y) → (Witness x →* Witness y)
  mapLabel_id {x} (i : Label x) : mapLabel (𝟙 x) i = i
  mapWitness_id {x} (s : Witness x) : mapWitness (𝟙 x) s = s
  mapLabel_comp {x y z} (f : x ⟶ y) (g : y ⟶ z) i :
    mapLabel (f ≫ g) i = mapLabel g (mapLabel f i)
  mapWitness_comp {x y z} (f : x ⟶ y) (g : y ⟶ z) s :
    mapWitness (f ≫ g) s = mapWitness g (mapWitness f s)
  lift {x y} (f : x ⟶ y) {i j} {s} :
    Relates i j s → Relates (mapLabel f i) (mapLabel f j) (mapWitness f s)

attribute [instance] LabelTransport.group

namespace LabelTransport
variable (O : LabelTransport A)

structure LabeledObj where
  base : A
  label : O.Label base

variable {O}

structure LabeledHom (x y : O.LabeledObj) where
  base : x.base ⟶ y.base
  witness : O.Witness y.base
  relates : O.Relates (O.mapLabel base x.label) y.label witness

lemma LabeledHom.ext {x y : O.LabeledObj} {f g : LabeledHom x y}
    (e : f.base = g.base) (k : f.witness = g.witness) : f = g := by
  cases f; cases g; cases e; cases k; rfl

attribute [local simp] mapWitness_id mapWitness_comp

instance : Category.{v} O.LabeledObj where
  Hom := LabeledHom
  id x := ⟨𝟙 _, 1, by rw [O.mapLabel_id]; exact O.relates_one _⟩
  comp f g := ⟨f.base ≫ g.base, O.mapWitness g.base f.witness * g.witness,
    by rw [O.mapLabel_comp]; exact O.relates_mul (O.lift _ f.relates) g.relates⟩
  id_comp f := LabeledHom.ext (id_comp _) (by simp)
  comp_id f := LabeledHom.ext (comp_id _) (by simp)
  assoc f g h := LabeledHom.ext (assoc ..) (by simp [mul_assoc])

def strict {x y : O.LabeledObj} (f : x.base ⟶ y.base)
    (e : O.mapLabel f x.label = y.label) : x ⟶ y :=
  ⟨f, 1, by rw [e]; exact O.relates_one _⟩

variable (O)

def forget : O.LabeledObj ⥤ A where
  obj := LabeledObj.base
  map f := f.base

instance [Relative A] : Relative O.LabeledObj :=
  Relative.via O.forget

lemma forget_derives [Relative A] : Homotopical O.forget :=
  fun _ _ _ => id

/-- Marking lifted along a functor. -/
def pull (F : B ⥤ A) : LabelTransport B where
  Label b := O.Label (F.obj b)
  Witness b := O.Witness (F.obj b)
  Relates := O.Relates
  relates_one := O.relates_one
  relates_mul := O.relates_mul
  relates_inv := O.relates_inv
  mapLabel f := O.mapLabel (F.map f)
  mapWitness f := O.mapWitness (F.map f)
  mapLabel_id i := by rw [F.map_id, O.mapLabel_id]
  mapWitness_id i := by rw [F.map_id,O.mapWitness_id]
  mapLabel_comp f g i := by rw [F.map_comp,O.mapLabel_comp]
  mapWitness_comp f g t := by rw [F.map_comp,O.mapWitness_comp]
  lift f := O.lift _

def restrict (F : B ⥤ A) : (O.pull F).LabeledObj ⥤ O.LabeledObj where
  obj b := ⟨F.obj b.base, b.label⟩
  map f := ⟨F.map f.base, f.witness, f.relates⟩
  map_id _ := LabeledHom.ext (F.map_id _) rfl
  map_comp _ _ := LabeledHom.ext (F.map_comp ..) rfl

lemma restrict_derives [Relative A] [Relative B]
    {F : B ⥤ A} (h : Homotopical F) :
    Homotopical (O.restrict F) :=
  fun _ _ f p => h (f := f.base) p

structure CoherentSection where
  atObj (x : A) : O.Label x
  witness {x y : A} : (x ⟶ y) → O.Witness y
  relates {x y : A} (f : x ⟶ y) : O.Relates (O.mapLabel f (atObj x)) (atObj y) (witness f)
  witness_id (x : A) : witness (𝟙 x) = 1
  witness_comp {x y z} (f : x ⟶ y) (g : y ⟶ z) :
    witness (f ≫ g) = O.mapWitness g (witness f) * witness g

abbrev CoherentSectionOn (F : B ⥤ A) := (O.pull F).CoherentSection

def label : O.CoherentSectionOn O.forget where
  atObj x := x.label
  witness f := f.witness
  relates f := f.relates
  witness_id _ := rfl
  witness_comp _ _ := rfl

variable {O}

def CoherentSection.sec (p : O.CoherentSection) : A ⥤ O.LabeledObj where
  obj x := ⟨x, p.atObj x⟩
  map f := ⟨f, p.witness f, p.relates f⟩
  map_id _ := LabeledHom.ext rfl (p.witness_id _)
  map_comp _ _ := LabeledHom.ext rfl (p.witness_comp ..)

def CoherentSection.lift {F : B ⥤ A} (p : O.CoherentSectionOn F) : B ⥤ O.LabeledObj :=
  p.sec ⋙ O.restrict F

def CoherentSection.change (p : O.CoherentSection) (F : B ⥤ A) : O.CoherentSectionOn F where
  atObj x := p.atObj (F.obj x)
  witness f := p.witness (F.map f)
  relates f := p.relates _
  witness_id x := by rw [F.map_id]; exact p.witness_id _
  witness_comp f g := by rw [F.map_comp]; exact p.witness_comp ..

variable (O)

structure EquivalenceOnLabels {x y : A} (f : x ⟶ y) : Prop where
  essentiallySurjective (j : O.Label y) : ∃ i t, O.Relates (O.mapLabel f i) j t
  inj {i j s t} : O.Relates i j s → O.Relates i j t → O.mapWitness f s = O.mapWitness f t → s = t
  surj {i j t} : O.Relates (O.mapLabel f i) (O.mapLabel f j) t →
    ∃ s, O.Relates i j s ∧ O.mapWitness f s = t

def RespectsWeakEquivalences [Relative A] : Prop :=
  ∀ {x y : A} {f : x ⟶ y}, WeakEq f → O.EquivalenceOnLabels f

variable {O}

variable (O) {M N : B ⥤ A} (α : M ⟶ N)

lemma mapLabel_nat {x y} (f : x ⟶ y) (i) :
    O.mapLabel (α.app y) (O.mapLabel (M.map f) i)
      = O.mapLabel (N.map f) (O.mapLabel (α.app x) i) := by
  rw [← O.mapLabel_comp, α.naturality, O.mapLabel_comp]

lemma mapWitness_nat {x y} (f : x ⟶ y) (s) :
    O.mapWitness (α.app y) (O.mapWitness (M.map f) s)
      = O.mapWitness (N.map f) (O.mapWitness (α.app x) s) := by
  rw [← O.mapWitness_comp, α.naturality, O.mapWitness_comp]

variable {O}

abbrev CoherentSectionOn.tag (p : O.CoherentSectionOn M) {x y} (f : x ⟶ y) :
    O.Witness (M.obj y) := p.witness f

lemma CoherentSectionOn.mark (p : O.CoherentSectionOn M) {x y} (f : x ⟶ y) :
    O.Relates (O.mapLabel (M.map f) (p.atObj x)) (p.atObj y) (p.tag f) :=
  p.relates f

lemma CoherentSectionOn.tag_id (p : O.CoherentSectionOn M) (x) : p.tag (𝟙 x) = 1 := p.witness_id x

lemma CoherentSectionOn.tag_comp (p : O.CoherentSectionOn M) {x y z} (f : x ⟶ y) (g : y ⟶ z) :
    p.tag (f ≫ g) = O.mapWitness (M.map g) (p.tag f) * p.tag g := p.witness_comp f g

/-- Forward transport. -/
def CoherentSectionOn.next (p : O.CoherentSectionOn M) : O.CoherentSectionOn N where
  atObj x := O.mapLabel (α.app x) (p.atObj x)
  witness {_ y} f := O.mapWitness (α.app y) (p.tag f)
  relates {x y} f := by
    change O.Relates (O.mapLabel (N.map f) _) _ _
    rw [← O.mapLabel_nat α]
    exact O.lift _ (p.mark f)
  witness_id x := by rw [p.tag_id,map_one]
  witness_comp f g := by rw [p.tag_comp,map_mul,O.mapWitness_nat α]; rfl

/-- Comparison between coherent labels across a transformation. -/
structure SectionComparison (p : O.CoherentSectionOn M) (q : O.CoherentSectionOn N) where
  related (x) : O.Witness (N.obj x)
  witness (x) : O.Relates (O.mapLabel (α.app x) (p.atObj x)) (q.atObj x) (related x)
  natural {x y} (f : x ⟶ y) : O.mapWitness (α.app y) (p.tag f) * related y =
    O.mapWitness (N.map f) (related x) * q.tag f

def SectionComparison.lift {α : M ⟶ N} {p : O.CoherentSectionOn M} {q : O.CoherentSectionOn N}
    (c : SectionComparison α p q) :
    p.lift ⟶ q.lift where
  app x := ⟨α.app x, c.related x, c.witness x⟩
  naturality _ _ f := LabeledHom.ext (α.naturality f) (c.natural f)

def SectionComparison.next (p : O.CoherentSectionOn M) : SectionComparison α p (p.next α) where
  related _ := 1
  witness x := O.relates_one _
  natural _ := by rw [map_one,one_mul,mul_one]; rfl

lemma sectionComparison_lift
    (q : O.CoherentSectionOn N) (loud : ∀ x, O.EquivalenceOnLabels (α.app x))
    (i : ∀ x, O.Label (M.obj x)) (u : ∀ x, O.Witness (N.obj x))
    (r : ∀ x, O.Relates (O.mapLabel (α.app x) (i x)) (q.atObj x) (u x)) :
    ∃ p : O.CoherentSectionOn M, ∃ c : SectionComparison α p q, p.atObj = i ∧ c.related = u := by

  have t {x y} (f : x ⟶ y) : ∃ a,
      O.Relates (O.mapLabel (M.map f) (i x)) (i y) a ∧
      O.mapWitness (α.app y) a * u y = O.mapWitness (N.map f) (u x) * q.tag f := by
    obtain ⟨a, h, e⟩ := (loud y).surj
      (i := O.mapLabel (M.map f) (i x)) (j := i y)
      (t := O.mapWitness (N.map f) (u x) * q.tag f * (u y)⁻¹)
      (by
        rw [O.mapLabel_nat α]
        exact O.relates_mul (O.relates_mul (O.lift _ (r x)) (q.mark f)) (O.relates_inv (r y)))
    exact ⟨a, h, by rw [e, mul_assoc, inv_mul_cancel, mul_one]⟩
  let a {x y} (f : x ⟶ y) := (t f).choose
  have h {x y} (f : x ⟶ y) : O.Relates _ _ (a f) := (t f).choose_spec.1
  have e {x y} (f : x ⟶ y) : O.mapWitness (α.app y) (a f) * u y = _ := (t f).choose_spec.2
  have hi (x) : a (𝟙 x) = 1 := by
    refine (loud x).inj (h _) ?_ ?_
    · rw [M.map_id, O.mapLabel_id]
      exact O.relates_one _
    · apply mul_right_cancel (b := u x)
      rw [e, q.tag_id, N.map_id, O.mapWitness_id, map_one, one_mul, mul_one]

  have hc {x y z} (f : x ⟶ y) (g : y ⟶ z) :
      a (f ≫ g) = O.mapWitness (M.map g) (a f) * a g := by
    refine (loud z).inj (h _) ?_ ?_
    · rw [M.map_comp, O.mapLabel_comp]
      exact O.relates_mul (O.lift _ (h f)) (h g)
    · apply mul_right_cancel (b := u z)
      rw [e, map_mul, O.mapWitness_nat α, mul_assoc, e, ← mul_assoc _ _ (q.tag g),
        ← map_mul, e, N.map_comp, O.mapWitness_comp, map_mul, q.tag_comp, mul_assoc]
  let p : O.CoherentSectionOn M := ⟨i, a, h, hi, hc⟩
  exact ⟨p, ⟨u, r, e⟩, rfl, rfl⟩

lemma sectionComparison_back
    (q : O.CoherentSectionOn N) (loud : ∀ x, O.EquivalenceOnLabels (α.app x)) :
    ∃ p, Nonempty (SectionComparison α p q) := by
  obtain ⟨p, c, _⟩ := sectionComparison_lift α q loud
    (fun x => ((loud x).essentiallySurjective (q.atObj x)).choose)
    (fun x => ((loud x).essentiallySurjective (q.atObj x)).choose_spec.choose)
    (fun x => ((loud x).essentiallySurjective (q.atObj x)).choose_spec.choose_spec)
  exact ⟨p, ⟨c⟩⟩

end LabelTransport

namespace LabelTransport
variable {O : LabelTransport A}

variable {M N S T : B ⥤ A}
  {q : M ⟶ N} (u : M ⟶ S) (r : N ⟶ T) (a : S ⟶ T)

/-- Transport a comparison coherently around a commuting square. -/
def SectionComparison.around {p : O.CoherentSectionOn M} {n : O.CoherentSectionOn N}
    (c : SectionComparison q p n)
    (sq : ∀ x, u.app x ≫ a.app x = q.app x ≫ r.app x) :
    SectionComparison a (p.next u) (n.next r) where
  related x := O.mapWitness (r.app x) (c.related x)
  witness x := by
    change O.Relates (O.mapLabel (a.app x) (O.mapLabel (u.app x) _)) _ _
    rw [← O.mapLabel_comp, sq, O.mapLabel_comp]
    exact O.lift _ (c.witness x)
  natural {x y} f := by
    change O.mapWitness (a.app y) (O.mapWitness (u.app y) (p.tag f)) * _
       = _ * O.mapWitness (r.app y) (n.tag f)
    rw [← O.mapWitness_comp, sq, O.mapWitness_comp, ← map_mul, c.natural f, map_mul,
        O.mapWitness_nat r]

end LabelTransport

namespace DerivedAdjunction
open LabelTransport _root_.CategoryTheory.Functor
variable [Relative A] [Relative B] {F : B ⥤ A} (z : DerivedAdjunction F)
  {O : LabelTransport A} (h : O.RespectsWeakEquivalences)

private abbrev markedSourceMap (O : LabelTransport A) : O.forget ⋙ z.Q ⟶ O.forget :=
  whiskerLeft O.forget z.q

private abbrev markedUnit (O : LabelTransport A) : O.forget ⋙ z.Q ⟶ O.forget ⋙ z.extend ⋙ F :=
  whiskerLeft O.forget z.unit

include h in
private lemma exists_sectionComparison :
    ∃ p, Nonempty (SectionComparison (z.markedSourceMap O) p O.label) :=
  sectionComparison_back _ _ fun x => h (z.q_weakEquivalence x.base)

private abbrev sourceReplacement : O.CoherentSectionOn (O.forget ⋙ z.Q) :=
  (z.exists_sectionComparison h).choose

private def replacementComparison :
    SectionComparison (z.markedSourceMap O) (z.sourceReplacement h) O.label :=
  (z.exists_sectionComparison h).choose_spec.some

private abbrev extendedMark : (O.pull F).CoherentSectionOn (O.forget ⋙ z.extend) :=
  (show O.CoherentSectionOn (O.forget ⋙ z.extend ⋙ F) from CoherentSectionOn.next (z.markedUnit O)
      (z.sourceReplacement h))

private abbrev markedTargetMap (O : LabelTransport A) :
    (O.pull F).forget ⟶ (O.pull F).forget ⋙ z.R :=
  whiskerLeft (O.pull F).forget z.r

private abbrev targetReplacement (O : LabelTransport A) :
    (O.pull F).CoherentSectionOn ((O.pull F).forget ⋙ z.R) :=
  CoherentSectionOn.next (z.markedTargetMap O) (O.pull F).label

private abbrev markedCounit (O : LabelTransport A) :
    (O.pull F).forget ⋙ F ⋙ z.extend ⟶ (O.pull F).forget ⋙ z.R :=
  whiskerLeft _ z.counit

private def q' :
    SectionComparison (whiskerLeft (O.restrict F) (z.markedSourceMap O))
      ((z.sourceReplacement h).change (O.restrict F))
      (O.label.change (O.restrict F)) where
  related _ := (z.replacementComparison h).related _
  witness _ := (z.replacementComparison h).witness _
  natural f := (z.replacementComparison h).natural ((O.restrict F).map f)

private def counitComparison :
    SectionComparison (z.markedCounit O)
      ((z.extendedMark h).change (O.restrict F))
      (z.targetReplacement O) :=
  let c := SectionComparison.around
    (whiskerLeft (O.restrict F) (z.markedUnit O))
    (whiskerRight (z.markedTargetMap O) F)
    (whiskerRight (z.markedCounit O) F)
    (z.q' h) (fun x => z.natural x.base)
  { related := c.related, witness := c.witness, natural := c.natural }

def labelTransport : DerivedAdjunction (O.restrict F) where
  extend := (z.extendedMark h).lift
  Q := (z.sourceReplacement h).lift
  R := (z.targetReplacement O).lift
  q := (z.replacementComparison h).lift
  r := (SectionComparison.next (z.markedTargetMap O) (O.pull F).label).lift
  unit := (SectionComparison.next (z.markedUnit O) (z.sourceReplacement h)).lift
  counit := (z.counitComparison h).lift
  natural x := by
    refine LabelTransport.LabeledHom.ext ?_ ?_
    · exact z.natural x.base
    let s : O.Witness (F.obj (z.R.obj x.base)) := O.mapWitness (F.map (z.r.app x.base))
      ((z.replacementComparison h).related ((O.restrict F).obj x))
    change O.mapWitness (F.map (z.counit.app x.base)) 1 * s = s * 1
    rw [map_one, one_mul, mul_one]
  restriction_derives := O.restrict_derives z.restriction_derives
  extension_derives := fun _ _ f w => z.extension_derives (f := f.base) w
  Q_derives := fun _ _ f w => z.Q_derives (f := f.base) w
  R_derives := fun _ _ f w => z.R_derives (f := f.base) w
  q_weakEquivalence x := z.q_weakEquivalence x.base

include h in
theorem marked {x y : (O.pull F).LabeledObj}
    (hx : WeakEq (z.counit.app x.base)) (hy : WeakEq (z.r.app y.base)) :
    Bijective ((O.restrict_derives z.restriction_derives).map (x := x) (y := y)) :=
  (z.labelTransport h).bijective hx hy

end DerivedAdjunction

namespace LabelTransport

variable {I : Type} (P : I → LabelTransport A)

/-- Family of markings. -/
def pi : LabelTransport A where
  Label x := ∀ i, (P i).Label x
  Witness x := ∀ i, (P i).Witness x
  Relates a b t := ∀ i, (P i).Relates (a i) (b i) (t i)
  relates_one a i := (P i).relates_one (a i)
  relates_mul f g i := (P i).relates_mul (f i) (g i)
  relates_inv f i := (P i).relates_inv (f i)
  mapLabel f a i := (P i).mapLabel f (a i)
  mapWitness f := {
    toFun := fun s i => (P i).mapWitness f (s i)
    map_one' := funext fun _ => map_one _
    map_mul' := fun s t => funext fun i => map_mul _ (s i) (t i)
  }
  mapLabel_id _ := funext fun i => (P i).mapLabel_id _
  mapWitness_id _ := funext fun i => (P i).mapWitness_id _
  mapLabel_comp _ _ _ := funext fun i => (P i).mapLabel_comp ..
  mapWitness_comp _ _ _ := funext fun i => (P i).mapWitness_comp ..
  lift {_ _} _ {_ _ _} h i := (P i).lift _ (h i)

theorem pi_calm [Relative A] (h : ∀ i, (P i).RespectsWeakEquivalences) :
    (pi P).RespectsWeakEquivalences := by
  intro x y f w
  constructor
  · intro b
    have k := fun i => (h i w).essentiallySurjective (b i)
    exact ⟨_, _, fun i => (k i).choose_spec.choose_spec⟩
  · intro _ _ s t u v e
    exact funext fun i => (h i w).inj (u i) (v i) (congrFun e i)
  · intro a b t u
    have k := fun i => (h i w).surj (u i)
    exact ⟨_, fun i => (k i).choose_spec.1, funext fun i => (k i).choose_spec.2⟩

def project (i : I) : (P i).CoherentSectionOn (pi P).forget where
  atObj x := x.label i
  witness f := f.witness i
  relates f := f.relates i
  witness_id _ := rfl
  witness_comp _ _ := rfl

def reindex {K : Type} (r : K → I) :
    (pi P).LabeledObj ⥤ (pi (P ∘ r)).LabeledObj where
  obj x := ⟨x.base, fun i => x.label (r i)⟩
  map f := ⟨f.base, fun i => f.witness (r i), fun i => f.relates (r i)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma reindex_derives [Relative A] {K : Type} (r : K → I) :
    Homotopical (reindex P r) := fun _ _ _ => id

end LabelTransport

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Category* A] [Relative A]
  {B : Type*} [Category* B] [Relative B]

inductive GeneratedBy (P : MorphismProperty A) : {x y : A} → DerivedHom x y → Prop where
 | we {x y} {f : x ⟶ y} (w : WeakEq f) : GeneratedBy P (ho f)
 | back {x y} {f : x ⟶ y} (w : WeakEq f) : GeneratedBy P w.isoHo.inv
 | arrow {x y} {f : x ⟶ y} (h : P f) : GeneratedBy P (ho f)
 | comp {x y z} {f : DerivedHom x y} {g : DerivedHom y z} (hf : GeneratedBy P f) (hg : GeneratedBy P g) :
    GeneratedBy P (f ≫ g)

namespace GeneratedBy
variable {P : MorphismProperty A} {Q : MorphismProperty B}

lemma map {x y} {a : DerivedHom x y} (h : GeneratedBy P a) {F : A ⥤ B} (d : Homotopical F)
    (r : ∀ ⦃x y⦄ (f : x ⟶ y), P f → Q (F.map f)) :
    GeneratedBy Q (d.map a) := by
  induction h with
  | we w => rw [d.map_ho]; exact .we (d w)
  | arrow h => rw [d.map_ho]; exact .arrow (r _ h)
  | comp _ _ x y => rw [d.map_comp]; exact .comp x y
  | back w =>
    have e : d.map w.isoHo.inv = (d w).isoHo.inv := by
      rw [← cancel_mono (d w).isoHo.hom, Iso.inv_hom_id, WeakEq.isoHo_hom,
          ← d.map_ho, ← d.map_comp, ← w.isoHo_hom, Iso.inv_hom_id, d.map_id]
    rw [e]
    exact .back (d w)

end GeneratedBy

lemma DerivedAdjunction.generatedBy_source {F : B ⥤ A} (z : DerivedAdjunction F)
    {P : MorphismProperty A} {Q : MorphismProperty B} {x y : B} (b : DerivedHom x y)
    (r : ∀ ⦃i j⦄ (f : i ⟶ j), P f → Q (z.extend.map f))
    (wx : WeakEq (z.r.app x)) (wy : WeakEq (z.r.app y))
    (sx : WeakEq (z.counit.app x)) (sy : WeakEq (z.counit.app y))
    (h : GeneratedBy P (z.restriction_derives.map b)) :
    GeneratedBy Q b := by
  have e : ho (z.r.app x) ≫ sx.isoHo.inv ≫ z.extension_derives.map (z.restriction_derives.map b) ≫
      ho (z.counit.app y) ≫ wy.isoHo.inv = b := by
    erw [← assoc (z.extension_derives.map _) _ _, z.pass_nat, assoc, ← sx.isoHo_hom,
      Iso.inv_hom_id_assoc, ← assoc, ← z.r_nat, assoc, ← wy.isoHo_hom,
      Iso.hom_inv_id, comp_id]
  rw [← e]
  exact .comp (.we wx) (.comp (.back sx) (.comp (h.map z.extension_derives r)
    (.comp (.we sy) (.back wy))))

end Holonomy

end

end OAI.Geometry.ExoticSphere
