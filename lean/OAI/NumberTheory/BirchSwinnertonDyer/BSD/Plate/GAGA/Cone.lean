module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.SES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CountableRank

/-!
# The defect of a comparison

For GAGA induction we study the cohomology of the cone of a comparison.
Here we bundle the comparison, in particular its linearity witnesses.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate


namespace GAGA

open Function

variable (R : Type) [CommRing R]

structure Comparison where
  a : DG
  b : DG
  [modA : Module R a]
  [modB : Module R b]
  [linA : a.Linear R]
  [linB : b.Linear R]
  f : a.Hom b
  linear : f.Linear R

variable {R}

namespace Comparison

attribute [instance] modA modB linA linB

variable {A B C : Comparison R} {i : ℤ}

def defect (A : Comparison R) : Type := A.f.Cone.H

instance : A.f.Cone.Linear R := A.linear.cone

instance : AddCommGroup A.defect := (inferInstance : AddCommGroup A.f.Cone.H)

instance : Module R A.defect := (inferInstance : Module R A.f.Cone.H)


/-- Strict commutative square. -/
structure Sq (A B : Comparison R) where
  l : A.a.Hom B.a
  r : A.b.Hom B.b
  linL : l.Linear R
  linR : r.Linear R
  comm x : B.f (l x) = r (A.f x)

namespace Sq

abbrev cone (u : A.Sq B) := A.f.coneMap B.f u.l u.r u.comm

lemma linear_cone (u : A.Sq B) : u.cone.Linear R :=
  A.f.coneMap_semilinear B.f u.linL u.linR _


def induce (u : A.Sq B) : A.defect →ₗ[R] B.defect :=
  u.linear_cone.H.map

lemma induce_id (u : A.Sq A) (l : u.l = A.a.id) (r : u.r = A.b.id)
    (x : A.defect) : u.induce x = x := by
  have e : u.cone = A.f.Cone.id := by ext <;> simp [cone,l,r]
  change u.cone.H x = _
  rw [e,DG.Hom.H_id]; rfl

lemma induce_comp (v : B.Sq C) (u : A.Sq B) (w : A.Sq C)
    (l : w.l = v.l.comp u.l) (r : w.r = v.r.comp u.r)
    (x) : w.induce x = v.induce (u.induce x) := by
  have e : w.cone = v.cone.comp u.cone := by ext <;> simp [cone,l,r]
  change w.cone.H x = _
  rw [e,DG.Hom.H_comp]; rfl

lemma induce_add (u v w : A.Sq B)
    (l : w.l = u.l + v.l) (r : w.r = u.r + v.r)
    (x) : w.induce x = u.induce x + v.induce x := by
  have e : w.cone = u.cone + v.cone := by ext <;> simp [cone,l,r]
  change w.cone.H x = _
  rw [e,DG.Hom.H_add]; rfl

lemma induce_smul (s : R) (u v : A.Sq B)
    (l : v.l = s • u.l) (r : v.r = s • u.r)
    (x) : v.induce x = s • u.induce x := by
  have e : v.cone = s • u.cone := by ext <;> simp [cone,l,r]
  change v.cone.H x = _
  rw [e,DG.Hom.H_smul]; rfl



section Iso
variable (u : A.Sq B) {l : B.a.Hom C.a i} {r : B.b.Hom C.b i}

theorem bijective_of_quotient (ql : Injective u.l) (qr : Injective u.r)
    (el : Exact u.l l) (er : Exact u.r r)
    (sl : Surjective l) (sr : Surjective r)
    (w : ∀ x, C.f (l x) = r (B.f x))
    (cmp : C.f.QI) : Bijective u.induce := by
  let p := B.f.coneMap C.f l r w
  have az := DG.acyclic_raise (i := -i) |>.mpr (C.f.qi_iff_cone_acyclic.mp cmp)
  suffices s : DG.SES u.cone p.toRaise from (s.triangle.qi_left_iff_acyclic.mpr az).bijective
  have f : ∀ x, u.cone x = (u.l x.1, u.r x.2) := by simp [cone]
  refine ⟨?_,?_,?_⟩
  · intro x y e
    rw [f, f] at e
    exact Prod.ext (ql (congrArg Prod.fst e)) (qr (congrArg Prod.snd e))
  · intro x
    change (tw i (l x.1), r x.2) = (0,0) ↔ _
    rw [Prod.mk.injEq, tw_eq_zero]
    constructor
    · rintro ⟨h,g⟩
      obtain ⟨a,e⟩ := (el _).mp h
      obtain ⟨b,d⟩ := (er _).mp g
      exact ⟨(a,b), (f _).trans (Prod.ext e d)⟩
    · rintro ⟨y,rfl⟩
      rw [f]
      exact ⟨(el _).mpr ⟨_,rfl⟩, (er _).mpr ⟨_,rfl⟩⟩
  · intro x
    obtain ⟨a,e⟩ := sl (tw i x.1)
    obtain ⟨b,d⟩ := sr x.2
    refine ⟨(a,b), Prod.ext ?_ d⟩
    change tw i (l a) = x.1
    rw [e, tw_tw]
end Iso
end Sq


lemma vanish (A : Comparison R) : Subsingleton A.defect ↔ A.f.QI := by
  rw [A.f.qi_iff_cone_acyclic]
  exact ⟨fun _ => DG.acyclic_iff.mpr fun x => Subsingleton.elim (α := A.defect) _ _,
    fun h => h.subsingleton⟩

lemma count {k : Type} [Field k] (A : Comparison k)
    (l : CountableRank k A.a.H) (r : CountableRank k A.b.H) :
    CountableRank k A.defect :=
  CountableRank.of_exact
    (A.f.coneIn_linear k).H.map (A.f.coneFst_linear k).H.map
    A.f.cone_les.right r l

end Comparison
end GAGA
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
