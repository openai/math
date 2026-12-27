module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GAGA.Operator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GAGA.Tandem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GAGA.Cone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.ClosedSES.RClosed

/-!
# The frame of comparison defects

We pass the identities on sheaves to comparison defects on derived sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace GAGA

namespace Mirror

variable {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y']
variable {R : Type} [CommRing R]

variable {f : CMap Y X} {g : CMap Y' X'}
  {A B C : Mirror R f} {D : Mirror R g}

@[instance_reducible]
def derived (A : Mirror R f) : Comparison R where
  a := A.L.RΓ
  b := A.H.RΓ
  f := A.cmp.RΓ
  linear := A.linear.RΓ

abbrev defect (A : Mirror R f) := A.derived.defect

lemma vanish (A : Mirror R f) : Subsingleton A.defect ↔ A.cmp.RΓ.QI :=
  A.derived.vanish

lemma count {k : Type} [Field k] (A : Mirror k f)
    (l : CountableRank k A.L.RΓ.H) (r : CountableRank k A.H.RΓ.H) :
    CountableRank k A.defect :=
  A.derived.count l r

namespace Hom

def derived (u : A.Hom B) : A.derived.Sq B.derived where
  l := u.l.RΓ
  r := u.r.RΓ
  linL := u.linL.RΓ
  linR := u.linR.RΓ
  comm x := (Sheaf.Map.RΓ_square (fun y t => (u.square y t).symm) x).symm

def induced (u : A.Hom B) : A.defect →ₗ[R] B.defect :=
  u.derived.induce

lemma induced_id (x : A.defect) : A.id.induced x = x :=
  A.id.derived.induce_id (Sheaf.Map.RΓ_id _) (Sheaf.Map.RΓ_id _) x

lemma induced_comp (v : B.Hom C) (u : A.Hom B) (x) :
    (v.comp u).induced x = v.induced (u.induced x) :=
  v.derived.induce_comp u.derived (v.comp u).derived
    (Sheaf.Map.RΓ_comp ..) (Sheaf.Map.RΓ_comp ..) x

lemma induced_add (u v : A.Hom B) :
    (u + v).induced = u.induced + v.induced :=
  LinearMap.ext <| u.derived.induce_add v.derived (u + v).derived
    (Sheaf.Map.RΓ_add ..) (Sheaf.Map.RΓ_add ..)

lemma induced_smul (s : R) (u : A.Hom B) :
    (s • u).induced = s • u.induced :=
  LinearMap.ext <| Comparison.Sq.induce_smul s u.derived (s • u).derived
    (Sheaf.Map.RΓ_smul ..) (Sheaf.Map.RΓ_smul ..)

end Hom

lemma SES.bijective {a : CMap X' X} {b : CMap Y' Y} {k : ℤ}
    {i : A.Hom B} {p : B.ClosedQuot D a b k} (e : SES i p)
    (cmp : Subsingleton D.defect) : Function.Bijective i.induced :=
  i.derived.bijective_of_quotient (C := D.derived)
    e.l.inj_RΓ e.r.inj_RΓ e.l.exact_RΓ e.r.exact_RΓ
    e.l.surj_RΓ e.r.surj_RΓ
    (fun x => (Sheaf.Map.RΓ_comm' _ _ _ _ _ p.square x).symm)
    (D.vanish.mp cmp)

@[instance_reducible]
def space (A : Mirror ℂ f) : Space := ⟨A.defect⟩

end Mirror

open BSD.Common CategoryTheory Boundary

variable {X : QP ℂ} {B C : Boundary X} {c d : Cut X.space}

namespace Tandem
variable {h : Attach c B} (q : Tandem h)

def mul : c.L.Section →ₗ[ℂ] q.K.defect →ₗ[ℂ] (pair h.big).defect where
  toFun s := (q.divi s).induced
  map_add' s t := by rw [q.divi_add, Mirror.Hom.induced_add]
  map_smul' r s := by rw [q.divi_smul, Mirror.Hom.induced_smul]; rfl

lemma mul_unit (x) :
    q.mul c.s x = (widen h.maps).induced (q.k.induced x) := by
  rw [← Mirror.Hom.induced_comp, ← q.unit]
  rfl

lemma mul_natural {i : Attach c C} (p : Tandem i)
    (e : C.MapsTo B (𝟙 X)) (s x) :
    ∃ y, p.k.induced y = (widen e).induced (q.k.induced x) ∧
      p.mul s y = (widen (i.maps_big h e)).induced (q.mul s x) := by
  obtain ⟨f,fk,fm⟩ := q.bigger p e s
  refine ⟨f.induced x, ?_, ?_⟩
  · rw [← Mirror.Hom.induced_comp, fk, Mirror.Hom.induced_comp]
  · exact ((p.divi s).induced_comp f x).symm.trans <| by
      rw [fm, Mirror.Hom.induced_comp]; rfl

lemma mul_switch {i : Attach d h.big} (p : Tandem i)
    {s} {t u : c.L.Section} (e : d.Switch s t u) (x) :
    ∃ y, p.k.induced y = q.mul t x ∧
      p.mul s y = (widen i.maps).induced (q.mul u x) := by
  obtain ⟨f,fk,fm⟩ := q.tandem p e
  refine ⟨f.induced x, ?_, ?_⟩
  · rw [← Mirror.Hom.induced_comp, fk]; rfl
  · exact ((p.divi s).induced_comp f x).symm.trans <| by
      rw [fm, Mirror.Hom.induced_comp]; rfl

end Tandem

@[instance_reducible]
def frame : Frame where
  V B := (pair B).space
  incl e := (widen e).induced
  incl_id B x := by rw [widen_id]; exact Mirror.Hom.induced_id x
  incl_comp e f x := by
    rw [widen_comp e f]
    exact (Mirror.Hom.induced_comp (widen f) (widen e) x).symm
  K h := (tandem h).K.space
  k h := (tandem h).k.induced
  mul h := (tandem h).mul
  enlarge h := by
    obtain ⟨_,s⟩ := residue h
    exact s.bijective
  kernel h := (tandem h).rest.ses.bijective
  unit h := (tandem h).mul_unit
  natural h i := (tandem h).mul_natural (tandem i)
  switch h i := (tandem h).mul_switch (tandem i)

end GAGA
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
