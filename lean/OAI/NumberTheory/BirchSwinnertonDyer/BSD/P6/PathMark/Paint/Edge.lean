module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Cross
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Edges and iso invariance

An isomorphism gives a vertical edge between its endpoints. By `run_iso`,
naturally isomorphic functors induce the same map on vertical homology.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Paint

/-- Walking iso, in object universe 1. -/
inductive Rail : Type 1 | west | east

namespace Rail

instance : Category.{0} Rail where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()

def span : west ≅ east := ⟨(),(),rfl,rfl⟩

variable {C D : Type*} [Category* C] [Category* D] {X Y : C}

def ends (X Y : C) : Rail → C
  | west => X
  | east => Y

def trackMap (f : X ≅ Y) : (i j : Rail) → (ends X Y i ⟶ ends X Y j)
  | west, west => 𝟙 X
  | east, east => 𝟙 Y
  | west, east => f.hom
  | east, west => f.inv

def track (f : X ≅ Y) : Rail ⥤ C where
  obj := ends X Y
  map _ := trackMap f _ _
  map_id := by rintro (_|_) <;> rfl
  map_comp := by rintro (_|_) (_|_) (_|_) _ _ <;> simp [trackMap, ends]

theorem track_whisker (f : X ≅ Y) (F : C ⥤ D) :
    track f ⋙ F = track (F.mapIso f) := by
  apply Functor.hext
  · rintro (_|_) <;> rfl
  · rintro (_|_) (_|_) _ <;> simp [track, trackMap, ends]

def latch : Wire 1 ⥤ Rail where
  obj x := match x.c 0 with
    | .lo => west
    | .hi => east
  map _ := ()
  map_id _ := rfl
  map_comp _ _ := rfl


theorem bd_latch : bd (dab latch) = point east - point west := by
  rw [bd_dab]; simp [door]
  rfl

end Rail

open Rail

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {X Y : C}

/-- Tile path traversing one iso. -/
def traceEdge (f : X ≅ Y) : Wire 1 ⥤ C := latch ⋙ track f

@[simp] theorem traceEdge_0 (f : X ≅ Y) : (traceEdge f).obj 0 = X := rfl
@[simp] theorem traceEdge_1 (f : X ≅ Y) : (traceEdge f).obj 1 = Y := rfl
theorem traceEdge_hop (f : X ≅ Y) : (traceEdge f).map (hop 0 1) = f.hom := rfl

def edge (f : X ≅ Y) : Row C := dab (traceEdge f)

theorem at_edge (f : X ≅ Y) : At 1 (edge f) := at_dab _
@[simp] theorem aug_edge (f : X ≅ Y) : aug (edge f) = 1 := aug_dab _

@[simp] theorem bd_edge (f : X ≅ Y) : bd (edge f) = point Y - point X := by
  unfold edge traceEdge
  rw [← push_dab, ← push_bd, bd_latch, map_sub, push_point, push_point]; rfl

@[simp] theorem push_edge (F : C ⥤ D) (f : X ≅ Y) :
    push F (edge f) = edge (F.mapIso f) := by
  unfold edge traceEdge; rw [push_dab, Functor.assoc, track_whisker]

def slide {F G : C ⥤ D} (e : F ≅ G) : Rail × C ⥤ D :=
  Functor.uncurry.obj (track e)

theorem sec_uncurry {A B S : Type*} [Category* A] [Category* B] [Category* S]
    (f : A ⥤ B ⥤ S) (a : A) :
    Prod.sectR a B ⋙ Functor.uncurry.obj f = f.obj a := by
  refine Functor.hext (fun _ => rfl) ?_
  intro x y g; apply heq_of_eq
  change (f.map (𝟙 a)).app x ≫ (f.obj a).map g = (f.obj a).map g
  simp

variable {F G : C ⥤ D}

theorem slide_west (e : F ≅ G) : Prod.sectR west C ⋙ slide e = F :=
  sec_uncurry (track e) west
theorem slide_east (e : F ≅ G) : Prod.sectR east C ⋙ slide e = G :=
  sec_uncurry (track e) east

variable {d : ℤ}

/-- Invariance under natural isomorphism. -/
theorem run_iso (e : F ≅ G) : run (d := d) F = run G := by
  apply LinearMap.ext; intro z
  obtain ⟨x,rfl⟩ := rep z
  symm
  rw [run_mark, run_mark, mark_eq]
  refine ⟨push (slide e) (cross (edge span) x), ?_, ?_⟩
  · rw [add_comm]
    exact ((at_edge _).cross (at_cy x)).push _
  · rw [← push_bd, bd_cross (at_edge _)]
    simp [point_cross, push_push, slide_west, slide_east]

def spot (X : C) : V C 0 :=
  mark ⟨point X, mem_cy.mpr ⟨at_point _, bd_point _⟩⟩

@[simp] theorem aug_spot (X : C) : V.aug (spot X) = 1 := aug_point _

@[simp] theorem run_spot (F : C ⥤ D) (X) :
    run F (spot X) = spot (F.obj X) := by simp [spot]

theorem spot_iso (e : X ≅ Y) : spot X = spot Y :=
  ((mark_eq ..).mpr ⟨edge e, at_edge _, bd_edge _⟩).symm

def spin (e : X ≅ X) : V C 1 :=
  mark ⟨edge e - edge (.refl X),
    mem_cy.mpr ⟨(at_edge _).sub (at_edge _), by simp⟩⟩

@[simp] theorem aug_spin (e : X ≅ X) : V.aug (spin e) = 0 := by simp [spin]

@[simp] theorem run_spin (F : C ⥤ D) (e : X ≅ X) :
    run F (spin e) = spin (F.mapIso e) := by simp [spin]

end BSD.P6.PathMark.Paint
end
end OAI.NumberTheory.BirchSwinnertonDyer
