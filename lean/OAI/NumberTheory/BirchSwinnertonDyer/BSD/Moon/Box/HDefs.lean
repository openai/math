module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology

/-!
# Cohomology of a box
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X Y : Land} {A B : Box X} {f : Y ⟶ X} {x : X.Pt} {i : ℤ}

/-- Cycles as a subbox. -/
@[instance_reducible]
def cycles (A : Box X) : A.Sub where
  fn x := (A.stalk x).cycles
  persist' _ _ _ h := h.d.sep

/-- Boundaries as a subbox. -/
@[instance_reducible]
def boundaries (A : Box X) : A.Sub where
  fn x := (A.stalk x).boundaries
  persist' := by
    rintro _ f s h P k y ⟨a,e⟩
    refine A.realize f (fun y a ↦ (A.stalk (f y)).d a = s y → P y) ?_ y a e
    intro _ g eg t ht
    exact ht.d.sep_eq (h.res g) (fun z ↦ P (g z)) fun _ r er p ↦
      k (r ≫ g) (er.comp eg) (fun w ↦ ⟨_,p w⟩)

@[simp] theorem mem_cycles {a} : a ∈ A.cycles x ↔ (A.stalk x).Cycle a := Iff.rfl

@[simp] theorem mem_boundaries {a} :
    a ∈ A.boundaries x ↔ (A.stalk x).Boundary a := Iff.rfl

theorem boundaries_le_cycles : A.boundaries ≤ A.cycles :=
  fun _ ↦ DG.boundaries_le_cycles

theorem zeroD_cycles (A : Box X) : A.cycles.sub.RawZeroD :=
  fun _ ↦ DG.d_cycles

theorem pull_cycles (f : Y ⟶ X) : A.cycles.pull f = (A.pull f).cycles := rfl
theorem pull_boundaries (f : Y ⟶ X) :
    A.boundaries.pull f = (A.pull f).boundaries := rfl

theorem HGen (A : Box X) :
    Gen (fun x ↦ (A.stalk x).H)
      (fun _ f s ↦ ∃ (t : ∀ y, A.stalk (f y)) (h : ∀ y, (A.stalk (f y)).Cycle (t y)),
        A.Gl f t ∧ ∀ y, (A.stalk (f y)).cl (t y) (h y) = s y) where
  bdd := A.bdd.imp fun _ h x ↦ (h x).H
  gl_zero _ _ := ⟨_,fun _ ↦ DG.cycle_zero _, A.gl_zero _, fun _ ↦ DG.cl_zero _⟩
  gl_add := by
    rintro _ _ _ _ ⟨s,h,hs,e⟩ ⟨t,k,ht,e'⟩
    exact ⟨_, fun y ↦ (h y).add (k y), hs.add ht, fun y ↦ by rw [DG.cl_add (h y) (k y),e,e']⟩
  gl_neg := by
    rintro _ _ _ ⟨s,h,hs,e⟩
    exact ⟨_, fun y ↦ (h y).neg, hs.neg, fun y ↦ by rw [DG.cl_neg (h y),e]⟩
  gl_d _ _ _ _ := ⟨_,fun _ ↦ DG.cycle_zero _, A.gl_zero _, fun _ ↦ by simp⟩
  gl_part := by
    rintro _ _ _ ⟨s,h,hs,e⟩ i
    exact ⟨_, fun y ↦ (h y).part i, hs.part i, fun y ↦ by rw [← DG.part_cl (h y),e]⟩
  gl_res := by
    rintro _ _ _ ⟨s,h,hs,e⟩ _ g
    exact ⟨_, fun z ↦ h (g z), hs.res g, fun z ↦ e (g z)⟩
  realize _ f P k y a := by
    obtain ⟨a,h,rfl⟩ := (A.stalk _).exists_cl a
    refine A.cycles.realize f (fun y a ↦ ∀ h, P y ((A.stalk _).cl a h)) ?_ y a h h
    intro _ g eg t ht h z _
    exact k g eg _ ⟨t,h,ht,fun _ ↦ rfl⟩ z
  sep := by
    rintro _ f s ⟨t,h,ht,e⟩ P k y hy
    refine A.boundaries.persist ht P ?_ y (DG.cl_eq_zero (h y) |>.mp ((e y).trans hy))
    exact fun _ g eg t ↦ k g eg fun z ↦ by rw [← e,DG.cl_eq_zero]; exact t z

/-- Cohomology as a box. -/
@[instance_reducible]
def H (A : Box X) : Box X :=
  A.HGen.box

theorem stalk_H : A.H.stalk x = (A.stalk x).H := rfl

theorem pull_H (f : Y ⟶ X) : pull f A.H = (pull f A).H := rfl

theorem zeroD_H (A : Box X) : A.H.RawZeroD :=
  fun _ _ ↦ DG.d_H ..

theorem Gl.cl {t} (ht : A.Gl f t) (h : ∀ y, (A.stalk (f y)).Cycle (t y)) :
    A.H.Gl f (fun y ↦ (A.stalk _).cl (t y) (h y)) :=
  A.HGen.gl ⟨t,h,ht,fun _ ↦ rfl⟩

theorem H.loc {s} (h : A.H.Gl f s) :
    Loc Y (fun _ g ↦ ∃ (t : ∀ z, A.stalk (f (g z)))
      (k : ∀ z, (A.stalk (f (g z))).Cycle (t z)),
      A.Gl (g ≫ f) t ∧ ∀ z, (A.stalk _).cl (t z) (k z) = s (g z)) :=
  A.HGen.loc h

theorem H.passes {u : ∀ x, (A.stalk x).H → B.stalk x}
    (k : ∀ ⦃Y⦄ ⦃f : Y ⟶ X⦄ ⦃t⦄, A.Gl f t → ∀ h : ∀ y, (A.stalk (f y)).Cycle (t y),
      B.Gl f fun y ↦ u (f y) ((A.stalk _).cl (t y) (h y))) :
    Passes A.H B u := by
  apply A.HGen.passes
  rintro _ _ _ ⟨t,h,ht,e⟩
  exact (k ht h).congr fun y ↦ congrArg _ (e y)

/-- Take classes. -/
def classMap (A : Box X) : A.cycles.sub.raw A.H :=
  raw.ofHom (fun x ↦ (A.stalk x).classMap)
    (fun _ _ t ht ↦ (A.cycles.sub_gl.mp ht).cl (fun y ↦ (t y).prop))

theorem closed_classMap (A : Box X) : A.classMap.Closed 0 := raw.closed_ofHom ..

theorem epic_classMap (A : Box X) : A.classMap.Epic := fun _ ↦ DG.surjective_classMap _

theorem rp_classMap (f : Y ⟶ X) : rp f A.classMap = (pull f A).classMap := rfl

theorem classMap_apply (a) : A.classMap x a = (A.stalk x).cl a.val a.prop := rfl

theorem ses_classMap (A : Box X) :
    (Sub.inclusion boundaries_le_cycles).SES A.classMap :=
  ⟨Sub.closed_inclusion _, A.closed_classMap, Sub.monic_inclusion _, by
    intro x a
    rw [classMap_apply,DG.cl_eq_zero]
    exact ⟨fun h ↦ ⟨⟨a.val,h⟩, rfl⟩, by rintro ⟨a,rfl⟩; exact a.prop⟩,
  A.epic_classMap⟩

namespace RawZeroD

/-- Isomorphism with cohomology if differential zero. -/
def classIso (h : A.RawZeroD) : A.raw A.H :=
  raw.ofHom (fun x ↦ (A.stalk x).classIso (h x))
    (fun _ _ _ ht ↦ ht.cl fun _ ↦ h _ _)

theorem classIso_apply (h : A.RawZeroD) (a) :
    h.classIso x a = (A.stalk x).cl a (h x a) := rfl

theorem closed_classIso (h : A.RawZeroD) : h.classIso.Closed 0 := raw.closed_ofHom ..

theorem bij_classIso (h : A.RawZeroD) : h.classIso.Bij :=
  fun _ ↦ DG.bijective_classIso ..

/-- Inverse to taking classes. -/
def unclass (h : A.RawZeroD) : A.H.raw A :=
  raw.ofHom
    (fun x ↦ ((A.stalk x).classIso (h x)).inverse₀ ((A.stalk x).bijective_classIso (h x)))
    (H.passes fun _ _ _ ht _ ↦ ht.congr fun _ ↦
      (DG.Hom.inverse₀_apply _ ((A.stalk _).bijective_classIso (h _)) _).symm)

theorem closed_unclass (h : A.RawZeroD) : h.unclass.Closed 0 := raw.closed_ofHom ..

@[simp] theorem unclass_classIso (h : A.RawZeroD) (a) :
    h.unclass x (h.classIso x a) = a :=
  DG.Hom.inverse₀_apply _ ((A.stalk x).bijective_classIso (h x)) _

@[simp] theorem classIso_unclass (h : A.RawZeroD) (a) :
    h.classIso x (h.unclass x a) = a :=
  DG.Hom.apply_inverse₀ _ ((A.stalk x).bijective_classIso (h x)) _

@[simp] theorem unclass_cl (h : A.RawZeroD) (a) (ha) :
    h.unclass x ((A.stalk x).cl a ha) = a :=
  h.unclass_classIso a

@[simp] theorem unclass_comp_classIso (h : A.RawZeroD) :
    h.unclass.comp h.classIso = rid A :=
  raw.ext' fun _ ↦ h.unclass_classIso

@[simp] theorem classIso_comp_unclass (h : A.RawZeroD) :
    h.classIso.comp h.unclass = rid A.H :=
  raw.ext' fun _ ↦ h.classIso_unclass

theorem bij_unclass (h : A.RawZeroD) : h.unclass.Bij :=
  RawMap.bij_of_inv _ h.unclass_comp_classIso h.classIso_comp_unclass

theorem cycle_raw (h : A.RawZeroD) (g : B.RawZeroD) (u : A.raw B) :
    (A.raw B).Cycle u :=
  raw.cycle_iff.mpr fun _ ↦ DG.iHom.cycle_iff.mpr fun _ ↦ by rw [g,h,map_zero]

end RawZeroD

theorem cycle_H_raw (u : A.H.raw B.H) : (A.H.raw B.H).Cycle u :=
  A.zeroD_H.cycle_raw B.zeroD_H u

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
