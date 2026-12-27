module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Frac.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Slice

/-!
# Localizing on slices

Extension of the localization functor to slice categories.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.SliceR
open BSD.SharedCat CategoryTheory Limits

universe u
variable {P : Probe.{u}} {U V : P.C} (p : Option ℕ) (X : SliceR U)

namespace Fracs

/-- Object in the slice obtained by localizing. -/
abbrev obj : SliceR U :=
  (Frac.obj p X.obj).over U

/-- Arrow in from a stage. -/
def ιn (n : ℕ) : X ⟶ obj p X :=
  (P.over U).map (Frac.ι_n p X.obj n)

/-- Unit of localization. -/
abbrev ι : X ⟶ obj p X := ιn p X 0

theorem ιn_succ (n : ℕ) : Frac.mult p n • ιn p X (n+1) = ιn p X n := by
  unfold ιn
  rw [← Functor.map_nsmul, Frac.ι_n_succ]

theorem isLocal (h : Frac.IsLocal p X.obj) : Frac.IsLocal p X := by
  intro n
  have := h n
  change IsIso (Frac.mult p n • 𝟙 ((P.over U).obj X.obj))
  rw [← (P.over U).map_id, ← Functor.map_nsmul]
  infer_instance

theorem isLocal_obj : Frac.IsLocal p (obj p X) :=
  isLocal _ _ (Frac.isLocal_obj _ _)

variable {X p} {Y : SliceR U}

theorem ext {f g : obj p X ⟶ Y}
    (h : ∀ n, ιn p X n ≫ f = ιn p X n ≫ g) : f = g :=
  (isColimitOfPreserves (P.over U) (colimit.isColimit (Frac.tower p X.obj))).hom_ext h

theorem hom_ext (hY : Frac.IsLocal p Y) {f g : obj p X ⟶ Y}
    (h : ι p X ≫ f = ι p X ≫ g) : f = g :=
  ext fun n => by
    induction n with
    | zero => exact h
    | succ n ih =>
      have := hY n
      rw [← cancel_mono (Frac.mult p n • 𝟙 Y)]
      simp only [Preadditive.comp_nsmul, Category.comp_id,
        ← Preadditive.nsmul_comp, ιn_succ, ih]

variable (p)

theorem exists_map (f : X ⟶ Y) :
    ∃ g : obj p X ⟶ obj p Y, ∀ n, ιn p X n ≫ g = f ≫ ιn p Y n := by
  let c : Cocone (Frac.tower p X.obj ⋙ P.over U) :=
    ⟨obj p Y, NatTrans.ofSequence (fun n => f ≫ ιn p Y n) (fun n => by
      change (P.over U).map ((Frac.tower p X.obj).map _) ≫ f ≫ ιn p Y (n+1) =
        (f ≫ ιn p Y n) ≫ 𝟙 _
      rw [Frac.tower_succ,Functor.map_nsmul,(P.over U).map_id,
        Preadditive.nsmul_comp,Category.id_comp, ← Preadditive.comp_nsmul, ιn_succ]
      exact (Category.comp_id _).symm)⟩
  let t := isColimitOfPreserves (P.over U) (colimit.isColimit (Frac.tower p X.obj))
  exact ⟨t.desc c, t.fac c⟩

def map (f : X ⟶ Y) : obj p X ⟶ obj p Y :=
  (exists_map p f).choose

@[reassoc] theorem ιn_map' (f : X ⟶ Y) (n) :
    ιn p X n ≫ map p f = f ≫ ιn p Y n :=
  (exists_map p f).choose_spec n

end Fracs

/-- Extension of `SharedCat.Frac.functor` to the slice. -/
@[instance_reducible]
def frac : SliceR U ⥤ SliceR U where
  obj := Fracs.obj p
  map := Fracs.map p
  map_id _ := Fracs.ext fun _ => by
    rw [Fracs.ιn_map', Category.id_comp, Category.comp_id]
  map_comp _ _ := Fracs.ext fun _ => by
    rw [Fracs.ιn_map', Fracs.ιn_map'_assoc, Fracs.ιn_map', Category.assoc]

@[simp] theorem frac_obj : (frac p).obj X = (Frac.obj p X.obj).over U := rfl

variable {X} {Y : SliceR U}

namespace Fracs

@[reassoc (attr := simp)] theorem ιn_map (f : X ⟶ Y) (n) :
    ιn p X n ≫ (frac p).map f = f ≫ ιn p Y n :=
  ιn_map' ..

@[reassoc] theorem ι_map (f : X ⟶ Y) :
    ι p X ≫ (frac p).map f = f ≫ ι p Y :=
  ιn_map ..

@[simp] theorem overMap_ιn (a : V ⟶ U) (n) :
    (overMap a).map (ιn p X n) = ιn p ((overMap a).obj X) n := rfl

end Fracs

instance : (frac (U := U) p).Additive where
  map_add := Fracs.ext fun _ => by
    rw [Fracs.ιn_map, Preadditive.comp_add, Fracs.ιn_map, Fracs.ιn_map,
      Preadditive.add_comp]

@[simp] theorem frac_map_over {X Y : P.RAb} (f : X ⟶ Y) :
    (frac p).map ((P.over U).map f) = (P.over U).map ((Frac.functor p).map f) :=
  Fracs.ext fun n => by
    rw [Fracs.ιn_map]
    change (P.over U).map f ≫ (P.over U).map (Frac.ι_n p Y n) =
      (P.over U).map (Frac.ι_n p X n) ≫ (P.over U).map ((Frac.functor p).map f)
    rw [← Functor.map_comp, ← Functor.map_comp, Frac.ι_n_map]

@[simp] theorem frac_map_overMap (a : V ⟶ U) (f : X ⟶ Y) :
    (frac p).map ((overMap a).map f) = (overMap a).map ((frac p).map f) :=
  Fracs.ext fun _ => by
    rw [Fracs.ιn_map, ← Fracs.overMap_ιn, ← Fracs.overMap_ιn,
      ← Functor.map_comp, ← Functor.map_comp, Fracs.ιn_map]

theorem over_comp_frac : P.over U ⋙ frac p = Frac.functor p ⋙ P.over U :=
  CategoryTheory.Functor.ext (fun _ => rfl) (by
    intro X Y f
    exact frac_map_over (U := U) p f)

theorem overMap_comp_frac (a : V ⟶ U) :
    overMap a ⋙ frac p = frac p ⋙ overMap a :=
  CategoryTheory.Functor.ext (fun _ => rfl) (by
    intro X Y f
    exact frac_map_overMap p a f)

theorem frac_map_ι_apply (a : V ⟶ U) (f : X ⟶ Y) (x : X.obj V) :
    (frac p).map f a (Frac.ι p X.obj x) = Frac.ι p Y.obj (f a x) :=
  congr_apply (Fracs.ι_map p f) a x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.SliceR
