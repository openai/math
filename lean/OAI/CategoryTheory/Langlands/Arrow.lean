module

public import OAI.NumberTheory.Langlands.Ac.Quiver.Abel

/-!
# Two-term complexes and their cohomology

Abbreviations `Arrow.src`, `tgt`, `d`, `map`, `const` for quiver API.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

abbrev Arrow.shape : Ac.Quiver := ⟨Bool, Unit, fun _ => false, fun _ => true⟩

/-- Arrow category, i.e., two-term complexes. -/
abbrev Arrow (C : Ac) := Arrow.shape.cat C

namespace Arrow

variable {C : Ac} {X Y Z : Arrow C}

abbrev src : AF (Arrow C) C := shape.eval false
abbrev tgt : AF (Arrow C) C := shape.eval true
abbrev d (X : Arrow C) : Mor (src X) (tgt X) := shape.arrow () X

theorem comm (f : Mor X Y) : src.map f ≫ₐ d Y = d X ≫ₐ tgt.map f := shape.natural () f

abbrev map {D : Ac} (F : AF C D) : AF (Arrow C) (Arrow D) := shape.map F
abbrev const (C : Ac) : AF C (Arrow C) := shape.const C

@[instance_reducible]
def mk {A B : C} (g : Mor A B) : Arrow C :=
  shape.obj (Bool.rec A B) (fun _ => g)

def homMk (a : Mor (src X) (src Y)) (b : Mor (tgt X) (tgt Y))
    (h : a ≫ₐ d Y = d X ≫ₐ b) : Mor X Y :=
  shape.hom (Bool.rec a b) fun _ => h

@[simp] theorem src_mk {A B : C} (g : Mor A B) : src (mk g) = A := rfl
@[simp] theorem tgt_mk {A B : C} (g : Mor A B) : tgt (mk g) = B := rfl
@[simp] theorem d_mk {A B : C} (g : Mor A B) : d (mk g) = g := rfl

@[simp] theorem src_map_homMk (a : Mor (src X) (src Y)) (b : Mor (tgt X) (tgt Y)) (h) :
    src.map (homMk a b h) = a := rfl

@[simp] theorem tgt_map_homMk (a : Mor (src X) (src Y)) (b : Mor (tgt X) (tgt Y)) (h) :
    tgt.map (homMk a b h) = b := rfl

theorem ext {f g : Mor X Y} (a : src.map f = src.map g) (b : tgt.map f = tgt.map g) :
    f = g := shape.ext (Bool.rec a b)

@[instance_reducible]
def lift {D : Ac} {F G : AF C D} (t : AT F G) : AF C (Arrow D) :=
  shape.lift (Bool.rec F G) fun _ => t

variable [Abel C]

theorem comm_apply (f : Mor X Y) (x) :
    d Y (src.map f x) = tgt.map f (d X x) := shape.natural_apply () f x

theorem short_iff {f : Mor X Y} {g : Mor Y Z} : ShortExactA f g ↔
    ShortExactA (src.map f) (src.map g) ∧ ShortExactA (tgt.map f) (tgt.map g) :=
  shape.short_iff.trans ⟨fun h => ⟨h false,h true⟩,fun h => Bool.rec h.1 h.2⟩

theorem sends_ker (f : Mor X Y) : (src.map f).Sends (d X).ker (d Y).ker := by
  intro x (hx : _ = 0)
  change d Y _ = 0
  rw [comm_apply, hx, Mor.map_zero]
theorem sends_range (f : Mor X Y) : (tgt.map f).Sends (d X).range (d Y).range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_, comm_apply f x⟩

def ker : AF (Arrow C) C where
  obj X := (d X).ker.obj
  map f := (sends_ker f).restrict
  map_aid X := by
    apply (d X).ker.short.monic.cancel.mp
    simp
  map_seq {X Y Z} f g := by
    apply (d Z).ker.short.monic.cancel.mp
    rw [Mor.Sends.restrict_incl, Mor.seq_assoc, Mor.Sends.restrict_incl, ← Mor.seq_assoc,
      Mor.Sends.restrict_incl, Mor.seq_assoc, AF.map_seq]
  map_add {X Y} f g := by
    apply (d Y).ker.short.monic.cancel.mp
    simp [Mor.add_seq, Mor.seq_add]

def coker : AF (Arrow C) C where
  obj X := (d X).range.quot
  map f := (sends_range f).onQuot
  map_aid X := by
    apply (d X).range.short.epic.cancel.mp
    simp
  map_seq {X Y Z} f g := by
    apply (d X).range.short.epic.cancel.mp
    rw [Mor.Sends.proj_onQuot, ← Mor.seq_assoc, Mor.Sends.proj_onQuot, Mor.seq_assoc,
      Mor.Sends.proj_onQuot, ← Mor.seq_assoc, AF.map_seq]
  map_add {X Y} f g := by
    apply (d X).range.short.epic.cancel.mp
    simp [Mor.add_seq, Mor.seq_add]

def inc (X : Arrow C) : Mor (ker X) (src X) := (d X).ker.incl

def proj (X : Arrow C) : Mor (tgt X) (coker X) := (d X).range.proj

theorem inc_monic (X : Arrow C) : (inc X).Monic := (d X).ker.short.monic

theorem proj_epic (X : Arrow C) : (proj X).Epic := (d X).range.short.epic

theorem exact_inc (X : Arrow C) : ExactA (inc X) (d X) := (d X).exact_ker

theorem exact_proj (X : Arrow C) : ExactA (d X) (proj X) := (d X).exact_range

@[simp] theorem ker_map_inc (f : Mor X Y) :
    ker.map f ≫ₐ inc Y = inc X ≫ₐ src.map f := (sends_ker f).restrict_incl

@[simp] theorem proj_coker_map (f : Mor X Y) :
    proj X ≫ₐ coker.map f = tgt.map f ≫ₐ proj Y := (sends_range f).proj_onQuot

@[simp] theorem inc_d_apply (x : El (ker X)) : d X (inc X x) = 0 :=
  (exact_inc X _).mpr ⟨x,rfl⟩

@[simp] theorem d_proj_apply (x : El (src X)) : proj X (d X x) = 0 :=
  (exact_proj X _).mpr ⟨x,rfl⟩

@[simp] theorem ker_map_inc_apply (f : Mor X Y) (x) :
    inc Y (ker.map f x) = src.map f (inc X x) := (sends_ker f).restrict_incl_apply x

@[simp] theorem proj_coker_map_apply (f : Mor X Y) (x) :
    coker.map f (proj X x) = proj Y (tgt.map f x) := (sends_range f).proj_onQuot_apply x

end Arrow
end OAI.CategoryTheory.Langlands
