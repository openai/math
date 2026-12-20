module

public import OAI.NumberTheory.BSD.C08.Pose.Defs
public import OAI.NumberTheory.BSD.C08.Pose.Basic
import OAI.NumberTheory.BSD.C03.Faithful
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# The generic and arithmetic interval of a bundle pose

`P.obj` is the arithmetic pose, `P.fiber` the generic one.
Descent will be equivalent in either. As definition `Desc` we take descent
on the generic fiber, and here we give a basic generic API.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Bundle.Pose

variable {A : AC} {B X C Y D Z : A.Bundle} (P : B.Pose X) (Q : C.Pose Y)

@[implicit_reducible] def obj : B.obj.Pose X.obj :=
  ⟨P.bar.obj, P.π.obj, P.ι.obj, P.surjective, P.injective⟩

theorem fiber_surjective : Surjective P.π.fiber :=
  P.π.surjective_fiber P.surjective

theorem fiber_injective : Injective P.ι.fiber :=
  P.ι.injective_iff.mpr P.injective

@[implicit_reducible] def fiber : B.fiber.Pose X.fiber :=
  ⟨P.bar.fiber, P.π.fiber, P.ι.fiber, P.fiber_surjective, P.fiber_injective⟩

def part (V : B.Cut) : X.Cut :=
  P.fiber.part V

structure Adm (f : B ⟶ᵦ C) : Prop where
  lo : f.fiber.map P.lo ≤ Q.lo
  hi : f.fiber.map P.hi ≤ Q.hi

/-- Descent from ambient to presented interval. Uses fiber criterion. -/
structure Desc (f : B ⟶ᵦ C) (g : X ⟶ᵦ Y) : Prop where
  fiber : P.fiber.Desc Q.fiber f.fiber g.fiber

@[simp] theorem fiber_pre (U : X.Cut) : P.fiber.pre U = P.pre U := rfl
@[simp] theorem fiber_lo : P.fiber.lo = P.lo := rfl
@[simp] theorem fiber_hi : P.fiber.hi = P.hi := rfl
@[simp] theorem fiber_part (V : B.Cut) : P.fiber.part V = P.part V := rfl

theorem pre_bot : P.pre ⊥ = P.lo := rfl
theorem pre_top : P.pre ⊤ = P.hi := rfl
theorem ker_π : P.π.fiber.ker = P.lo := P.fiber.ker_π
theorem hi_eq : P.hi = P.π.fiber.comap P.ι.fiber.range := rfl
theorem pre_mono : Monotone P.pre := P.fiber.pre_mono
theorem part_mono : Monotone P.part := P.fiber.part_mono
theorem le_pre (U : X.Cut) : P.lo ≤ P.pre U := P.fiber.le_pre U
theorem pre_le (U : X.Cut) : P.pre U ≤ P.hi := P.fiber.pre_le U
theorem le : P.lo ≤ P.hi := P.fiber.le

theorem map_pre (U : X.Cut) : P.π.fiber.map (P.pre U) = P.ι.fiber.map U :=
  P.fiber.map_pre U

@[simp] theorem part_pre (U : X.Cut) : P.part (P.pre U) = U := P.fiber.part_pre U

theorem pre_part (V : B.Cut) : P.pre (P.part V) = P.hi ⊓ (P.lo ⊔ V) :=
  P.fiber.pre_part V

theorem pre_part' (V : B.Cut) : P.pre (P.part V) = P.lo ⊔ (V ⊓ P.hi) :=
  P.fiber.pre_part' V

theorem pre_part_of_le {V : B.Cut} (h₁ : P.lo ≤ V) (h₂ : V ≤ P.hi) :
    P.pre (P.part V) = V :=
  P.fiber.pre_part_of_le h₁ h₂

theorem pre_injective : Injective P.pre := P.fiber.pre_injective

@[simp] theorem pre_le_pre {U V : X.Cut} : P.pre U ≤ P.pre V ↔ U ≤ V :=
  P.fiber.pre_le_pre U V

theorem pre_inf (U V : X.Cut) : P.pre (U ⊓ V) = P.pre U ⊓ P.pre V :=
  P.fiber.pre_inf U V

theorem pre_sup (U V : X.Cut) : P.pre (U ⊔ V) = P.pre U ⊔ P.pre V :=
  P.fiber.pre_sup U V

theorem len_pre (U : X.Cut) : len (P.pre U) = len U + len P.lo := P.fiber.len_pre U

theorem len_hi : len P.hi = X.rank + len P.lo := P.fiber.len_hi

theorem gap_pre (U V : X.Cut) : gap (P.pre U) (P.pre V) = gap U V :=
  P.fiber.gap_pre U V

theorem dist_pre (U V : X.Cut) : dist (P.pre U) (P.pre V) = dist U V := by
  simp only [dist_eq_d1, d1_eq, gap_pre]

theorem len_part (V : B.Cut) : len (P.part V) = gap (V ⊓ P.hi) P.lo :=
  P.fiber.len_part V

variable {P Q} {f : B ⟶ᵦ C} {g : X ⟶ᵦ Y}

theorem adm_iff_fiber : P.Adm Q f ↔ P.fiber.Adm Q.fiber f.fiber :=
  ⟨fun h => ⟨h.lo, h.hi⟩, fun h => ⟨h.lo, h.hi⟩⟩

theorem Adm.fiber (h : P.Adm Q f) : P.fiber.Adm Q.fiber f.fiber :=
  adm_iff_fiber.mp h

theorem desc_iff_fiber :
    P.Desc Q f g ↔ P.fiber.Desc Q.fiber f.fiber g.fiber :=
  ⟨Desc.fiber, Desc.mk⟩

namespace Desc

theorem of_square (j : P.bar ⟶ᵦ Q.bar)
    (hf : Q.π ∘ᵦ f = j ∘ᵦ P.π) (hg : Q.ι ∘ᵦ g = j ∘ᵦ P.ι) :
    P.Desc Q f g :=
  ⟨.of_square j.fiber (congrArg Hom.fiber hf) (congrArg Hom.fiber hg)⟩

theorem id (P : B.Pose X) : P.Desc P B.id X.id := ⟨.id _⟩

theorem comp {R : D.Pose Z} {f' : C ⟶ᵦ D} {g' : Y ⟶ᵦ Z}
    (d' : Q.Desc R f' g') (d : P.Desc Q f g) :
    P.Desc R (f' ∘ᵦ f) (g' ∘ᵦ g) :=
  ⟨d'.fiber.comp d.fiber⟩

theorem zero (P : B.Pose X) (Q : C.Pose Y) : P.Desc Q 0 0 :=
  ⟨.zero _ _⟩

theorem add {f' : B ⟶ᵦ C} {g' : X ⟶ᵦ Y}
    (d : P.Desc Q f g) (d' : P.Desc Q f' g') :
    P.Desc Q (f+f') (g+g') :=
  ⟨d.fiber.add d'.fiber⟩

variable (d : P.Desc Q f g)
include d

theorem map_le (U V) :
    g.fiber.map U ≤ V ↔ f.fiber.map (P.pre U) ≤ Q.pre V :=
  d.fiber.map_le U V

theorem adm : P.Adm Q f := adm_iff_fiber.mpr d.fiber.adm

theorem pre_comap (V) :
    P.pre (g.fiber.comap V) = P.hi ⊓ f.fiber.comap (Q.pre V) :=
  d.fiber.pre_comap V

theorem pre_ker : P.pre g.fiber.ker = P.hi ⊓ f.fiber.comap Q.lo :=
  d.pre_comap ⊥

theorem map (U) : g.fiber.map U = Q.part (f.fiber.map (P.pre U)) :=
  d.fiber.map U

theorem pre_map (U) :
    Q.pre (g.fiber.map U) = Q.lo ⊔ f.fiber.map (P.pre U) :=
  d.fiber.pre_map U

theorem pre_range : Q.pre g.fiber.range = Q.lo ⊔ f.fiber.map P.hi :=
  d.pre_map ⊤

theorem unique {g' : X ⟶ᵦ Y} (d' : P.Desc Q f g') : g = g' :=
  Hom.ext_fiber (d.fiber.unique d'.fiber)

end Desc

/-- The full interval. -/
@[implicit_reducible] def full (B : A.Bundle) : B.Pose B where
  bar := B
  π := B.id
  ι := B.id
  surjective := surjective_id
  injective := injective_id
  strict := by
    rw [id_obj, Obj.Hom.range_id]
    intro U _
    apply bot_unique
    intro x _
    obtain ⟨y, rfl⟩ := (⊤ : B.obj.Cut).proj_surjective x
    simp

@[simp] theorem full_pre (U : B.Cut) : (full B).pre U = U := Obj.Pose.full_pre U
@[simp] theorem full_lo (B : A.Bundle) : (full B).lo = ⊥ := full_pre _
@[simp] theorem full_hi (B : A.Bundle) : (full B).hi = ⊤ := full_pre _

theorem Desc.full (f : B ⟶ᵦ C) : (full B).Desc (full C) f f :=
  ⟨Obj.Pose.Desc.full f.fiber⟩

variable (P)

/-- Change ambient. -/
@[implicit_reducible] def pull (e : C ≅ᵦ B) : C.Pose X where
  bar := P.bar
  π := P.π ∘ᵦ e.hom
  ι := P.ι
  surjective := P.surjective.comp e.obj.surjective
  injective := P.injective
  strict := P.strict

/-- Change interval. -/
@[implicit_reducible] def push (e : X ≅ᵦ Y) : B.Pose Y where
  bar := P.bar
  π := P.π
  ι := P.ι ∘ᵦ e.symm.hom
  surjective := P.surjective
  injective := P.injective.comp e.symm.obj.injective
  strict := by
    rw [Hom.comp_obj, Obj.Hom.range_comp, Iso.hom_obj, Obj.Iso.range_hom]
    exact P.strict

theorem Desc.pull (e : C ≅ᵦ B) : (P.pull e).Desc P e.hom X.id :=
  of_square P.bar.id (Hom.id_comp _).symm ((Hom.comp_id _).trans (Hom.id_comp _).symm)

theorem Desc.pull_symm (e : C ≅ᵦ B) : P.Desc (P.pull e) e.symm.hom X.id :=
  of_square P.bar.id
    (by change (P.π ∘ᵦ e.hom) ∘ᵦ _ = _; simp [Hom.comp_assoc])
    ((Hom.comp_id _).trans (Hom.id_comp _).symm)

theorem Desc.push (e : X ≅ᵦ Y) : P.Desc (P.push e) B.id e.hom :=
  of_square P.bar.id
    ((Hom.comp_id _).trans (Hom.id_comp _).symm)
    (by change (P.ι ∘ᵦ e.symm.hom) ∘ᵦ _ = _; simp [Hom.comp_assoc])

theorem Desc.push_symm (e : X ≅ᵦ Y) : (P.push e).Desc P B.id e.symm.hom :=
  of_square P.bar.id
    ((Hom.comp_id _).trans (Hom.id_comp _).symm)
    (Hom.id_comp _).symm

theorem pull_pre (e : C ≅ᵦ B) (U : X.Cut) :
    (P.pull e).pre U = e.fiber.hom.comap (P.pre U) := rfl

theorem pull_lo (e : C ≅ᵦ B) :
    (P.pull e).lo = e.fiber.hom.comap P.lo := rfl

theorem pull_hi (e : C ≅ᵦ B) :
    (P.pull e).hi = e.fiber.hom.comap P.hi := rfl

theorem push_pre (e : X ≅ᵦ Y) (U : Y.Cut) :
    (P.push e).pre U = P.pre (e.fiber.symm.hom.map U) :=
  congrArg P.π.fiber.comap (P.ι.fiber.comp_map _ U)

@[simp] theorem push_lo (e : X ≅ᵦ Y) : (P.push e).lo = P.lo := by
  simp [lo, push_pre]

@[simp] theorem push_hi (e : X ≅ᵦ Y) : (P.push e).hi = P.hi := by
  simp [hi, push_pre]

end OAI.NumberTheory.BSD.AC.Bundle.Pose
