module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Along

/-!
# Smooth quasi-projective schemes along point families
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {k : Type} [CommRing k]

lemma QProj.along {X : Sch R} {B : Sch k}
    (h : QProj X) (hb : QProj B) (p : B.PointMap R) : QProj (X.along p) := by
  obtain ⟨I,_,i,hi⟩ := h
  have : IsImmersion (i.along p).scheme.left := Sch.prop_along @IsImmersion i hi p
  refine QProj.of_immersion ?_ (i.along p)
  exact (hb.prod (QProj.ps k I)).of_iso (Sch.alongBase B (PS k I))

namespace QP

variable {X Y Z W : QP R} {B C : QP k}

/-- Pull back along a family, viewed over the smaller base. -/
@[instance_reducible]
def along (X : QP R) {B : QP k} (p : B.space.PointMap R) : QP k :=
  B.ofSmooth (X.space.projAlong p)
    (Sch.prop_projAlong X.space @Smooth X.smooth p)
    (Sch.prop_projAlong X.space @QuasiCompact X.qc p)
    (X.qp.along B.qp p)

@[instance_reducible]
def Hom.along (u : X ⟶ Y) (p : B.space.PointMap R) :
    X.along p ⟶ Y.along p :=
  ⟨u.hom.along p⟩

@[instance_reducible]
def alongFunctor (p : B.space.PointMap R) : QP R ⥤ QP k where
  obj X := X.along p
  map u := u.along p


section
variable (X) (p : B.space.PointMap R)

@[instance_reducible]
def projAlong : X.along p ⟶ B := ⟨X.space.projAlong p⟩

@[instance_reducible]
def projAlongNat : alongFunctor p ⟶ (Functor.const (QP R)).obj B where
  app X := X.projAlong p

@[instance_reducible]
def pullAlong (g : C ⟶ B) : X.along (p.pull g.hom) ⟶ X.along p :=
  ⟨X.space.pullAlong p g.hom⟩

@[instance_reducible]
def pullAlongNat (g : C ⟶ B) : alongFunctor (p.pull g.hom) ⟶ alongFunctor p where
  app X := X.pullAlong p g

@[instance_reducible]
def fiberAlong (b : B.space.pt (.id k)) :
    X.bc (p.app _ b) ⟶ X.along p :=
  ⟨X.space.fiberAlong p b⟩

@[instance_reducible]
def fiberAlongNat (b : B.space.pt (.id k)) :
    baseChange (p.app _ b) ⟶ alongFunctor p where
  app X := X.fiberAlong p b
  naturality _ _ u := hom_ext (Sch.fiberAlong_naturality u.hom p b).symm

lemma pb_pullAlong (g : C ⟶ B) :
    PB (X.pullAlong p g) (X.projAlong (p.pull g.hom)) (X.projAlong p) g :=
  X.space.pb_pullAlong p g.hom

lemma prop_projAlong (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange]
    (h : P X.space.scheme.hom) : P (X.projAlong p).hom.scheme.left :=
  X.space.prop_projAlong _ h p

instance : Smooth (X.projAlong p).hom.scheme.left := X.prop_projAlong p @Smooth X.smooth


instance : IsIso ((trivial R).projAlong p) :=
  (isIso_iff _).mpr (Sch.isIso_trivial_projAlong p)

variable (Y) in
lemma pb_along_prod :
    PB ((prodFst X Y).along p) ((prodSnd X Y).along p)
      (X.projAlong p) (Y.projAlong p) :=
  X.space.pb_along_prod Y.space p
end

lemma Proj.along (h : X.Proj) (hb : B.Proj) (p : B.space.PointMap R) :
    (X.along p).Proj := by
  have : IsProper _ := X.prop_projAlong p @IsProper h
  exact hb.of_proper (X.projAlong p)

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

lemma Dim.along {m n : ℕ} (h : X.Dim m) (hb : B.Dim n) (p : B.space.PointMap R) :
    (X.along p).Dim (m+n) := by
  have : SmoothOfRelativeDimension _ _ :=
    X.prop_projAlong p (@SmoothOfRelativeDimension m) h
  rw [Dim, ← Over.w (X.projAlong p).hom.scheme]
  infer_instance

lemma Hom.prop_along (u : X ⟶ Y) (P : MorphismProperty Scheme)
    [P.IsStableUnderBaseChange] (h : P u.hom.scheme.left) (p : B.space.PointMap R) :
    P (u.along p).hom.scheme.left :=
  Sch.prop_along P _ h p

lemma PB.along {f : W ⟶ X} {g : W ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
    (h : PB f g u v) (p : B.space.PointMap R) :
    PB (f.along p) (g.along p) (u.along p) (v.along p) :=
  Sch.PtPullback.along h p


@[instance_reducible]
def alongBase (B C : QP k) : C.along (.base B.space) ≅ B.prod C :=
  isoMk (Sch.alongBase ..)

section Restrict
variable (X) (a : k →+* R) (ha : a.Smooth)

/-- `spec` point map with explicit `QP` domain, to aid elaboration of along. -/
@[instance_reducible]
def paramSpec : (spec a ha).space.PointMap R := Sch.PointMap.spec a

/-- Restrict the base ring, i.e. view an object over the smaller base
(not Weil restriction). -/
abbrev restrict : QP k := X.along (paramSpec a ha)

variable {X} in
abbrev Hom.restrict (u : X ⟶ Y) (a : k →+* R) (ha : a.Smooth) :
    X.restrict a ha ⟶ Y.restrict a ha :=
  u.along (paramSpec a ha)

abbrev restrictFunctor : QP R ⥤ QP k := alongFunctor (paramSpec a ha)

abbrev projRestrict : X.restrict a ha ⟶ spec a ha := X.projAlong (paramSpec a ha)

/-- Adjunction unit. -/
@[instance_reducible]
def restrictIncl : X ⟶ (X.restrict a ha).bc a :=
  ⟨X.space.restrictIncl a⟩

@[instance_reducible]
def restrictInclNat : 𝟭 (QP R) ⟶ restrictFunctor a ha ⋙ baseChange a where
  app X := X.restrictIncl a ha

@[instance_reducible]
def restrictLift (u : X ⟶ B.bc a) : X.restrict a ha ⟶ B :=
  ⟨X.space.restrictLift a u.hom⟩

variable (B) in
@[instance_reducible]
def restrictCounit : (B.bc a).restrict a ha ⟶ B :=
  restrictLift _ a ha (𝟙 _)


@[instance_reducible]
def restrictCounitNat : baseChange a ⋙ restrictFunctor a ha ⟶ 𝟭 (QP k) where
  app B := B.restrictCounit a ha
  naturality _ _ g := hom_ext (Sch.hom_ext fun _ z =>
    (g.hom.naturality (.id _) z.1.2 z.2).symm)

@[instance_reducible]
def fiberRestrict {s : k →+* S} (b : (Sch.spec a).pt s) :
    X.bc b.1 ⟶ (X.restrict a ha).bc s :=
  ⟨X.space.fiberRestrict a b⟩

@[instance_reducible]
def fiberRestrictNat {s : k →+* S} (b : (Sch.spec a).pt s) :
    baseChange b.1 ⟶ restrictFunctor a ha ⋙ baseChange s where
  app X := X.fiberRestrict a ha b

/-- Parameter after BC on parameter scheme, with explicit `QP` domain. -/
@[instance_reducible]
def paramBC (p : B.space.PointMap R) (s : k →+* S) : (B.bc s).space.PointMap R :=
  p.bc s

lemma fiberRestrict_eq {s : k →+* S} (b : (Sch.spec a).pt s) :
    X.fiberRestrict a ha b = X.fiberAlong (paramBC (paramSpec a ha) s) b :=
  hom_ext (X.space.fiberRestrict_eq a b)

/-- Restriction is left adjoint to base change. -/
@[instance_reducible]
def restrictAdj : restrictFunctor a ha ⊣ baseChange a where
  unit := restrictInclNat a ha
  counit := restrictCounitNat a ha
  left_triangle_components X := hom_ext <|
    (X.space.restrictAdj a).right_inv (𝟙 _)
  right_triangle_components B := hom_ext <|
    ((B.space.bc a).restrictAdj a).left_inv (𝟙 _)

end Restrict


namespace Hom

lemma pb_pullAlong (u : X ⟶ Y) (p : B.space.PointMap R) (g : C ⟶ B) :
    PB (u.along (p.pull g.hom)) (X.pullAlong p g) (Y.pullAlong p g) (u.along p) :=
  Sch.PtPullback.of <| .of_right (X.pb_pullAlong p g).flip.pb rfl
    (Y.pb_pullAlong p g).flip.pb

set_option backward.isDefEq.respectTransparency false in
lemma pb_fiberAlong (u : X ⟶ Y) (p : B.space.PointMap R) (b : B.space.pt (.id k)) :
    PB (u.bc (p.app _ b)) (X.fiberAlong p b) (Y.fiberAlong p b) (u.along p) := by
  refine Sch.PtPullback.of <| Sch.pb_of_scheme <|
    .of_right ?_ ?_ (Y.space.isPullback_fiberAlong p b).flip
  · erw [Over.w, ← Over.comp_left, ← Sch.scheme_comp]
    exact (X.space.isPullback_fiberAlong p b).flip
  · rw [← Over.comp_left, ← Over.comp_left, ← Sch.scheme_comp, ← Sch.scheme_comp]
    exact congrArg (fun v => v.scheme.left) (Sch.fiberAlong_naturality u.hom p b).symm

lemma pb_fiberRestrict (u : X ⟶ Y) (a : k →+* R) (ha : a.Smooth)
    {s : k →+* S} (b : (Sch.spec a).pt s) :
    PB (u.bc b.1) (X.fiberRestrict a ha b) (Y.fiberRestrict a ha b)
      ((u.restrict a ha).bc s) := by
  rw [fiberRestrict_eq, fiberRestrict_eq]
  exact u.pb_fiberAlong (paramBC (paramSpec a ha) s) b


lemma pb_restrictIncl (u : X ⟶ Y) (a : k →+* R) (ha : a.Smooth) :
    PB u (X.restrictIncl a ha) (Y.restrictIncl a ha) ((u.restrict a ha).bc a) :=
  u.pb_fiberRestrict a ha (Sch.specId a)

end Hom

-- Strictness examples
example (a : R →+* S) (p : B.space.PointMap S) :
    baseChange a ⋙ alongFunctor p = alongFunctor (p.pre a) := rfl

example (p : B.space.PointMap R) (s : k →+* S) :
    alongFunctor p ⋙ baseChange s = alongFunctor (paramBC p s) := rfl

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
