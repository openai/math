module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BddArrays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points

/-!
# Bounded families of points

Say a family of points is bounded if it lifts to one point over the
ring of bounded arrays. We define this and some operations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common

variable {ι κ R T U : Type} [CommRing R]
variable [SeminormedCommRing T] [SeminormedCommRing U]

namespace bddArrays

def pull (σ : ι → κ) : bddArrays κ T →+* bddArrays ι T where
  toFun x := ⟨x.val ∘ σ, x.property.imp (fun _ h i => h (σ i))⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Boundedness condition on a ring map. -/
def Bounded (f : T →+* U) : Prop :=
  ∀ C : ℝ, ∃ D : ℝ, ∀ x : T, ‖x‖ ≤ C → ‖f x‖ ≤ D

def map (f : T →+* U) (hf : Bounded f) :
    bddArrays ι T →+* bddArrays ι U where
  toFun x := ⟨fun i => f (x.val i), by
    obtain ⟨C, hC⟩ := x.property
    obtain ⟨D, hD⟩ := hf C
    exact ⟨D, fun i => hD _ (hC i)⟩⟩
  map_zero' := val_injective (funext (fun _ => map_zero f))
  map_one' := val_injective (funext (fun _ => map_one f))
  map_add' _ _ := val_injective (funext (fun _ => map_add f ..))
  map_mul' _ _ := val_injective (funext (fun _ => map_mul f ..))

@[simp] theorem pull_val (σ : ι → κ) (x : bddArrays κ T) (i : ι) :
    (pull σ x).val i = x.val (σ i) := rfl

@[simp] theorem map_val (f : T →+* U) (hf : Bounded f) (x : bddArrays ι T) (i : ι) :
    (map f hf x).val i = f (x.val i) := rfl

theorem map_triangle {g : R →+* T} {h : R →+* U}
    {f : T →+* U} (hf : Bounded f) (he : f.comp g = h) :
    (map f hf).comp ((const ι T).comp g) = (const ι U).comp h := by
  subst h; rfl

theorem map_surjective (f : T →+* U) (hf : Bounded f)
    (hs : ∀ C : ℝ, ∃ D : ℝ, ∀ y : U, ‖y‖ ≤ C → ∃ x, f x = y ∧ ‖x‖ ≤ D) :
    Function.Surjective (map (ι := ι) f hf) := by
  intro y
  obtain ⟨C, hC⟩ := y.property
  obtain ⟨D, hD⟩ := hs C
  choose x hx hx' using fun i => hD _ (hC i)
  exact ⟨⟨x, D, hx'⟩, val_injective (funext hx)⟩

end bddArrays

namespace GS
open bddArrays

variable (G : GS R) (f : R →+* T)

/-- Reading off the individual points from a point over arrays. -/
def readArrays (ι : Type) :
    G.pt ((const ι T).comp f) →+ (ι → G.pt f) :=
  AddMonoidHom.pi (fun i => G.map (g := f) (evalRingHom i) rfl)

/-- Bounded families of points. -/
def bddFamilies (ι : Type) : AddSubgroup (ι → G.pt f) :=
  (G.readArrays f ι).range

theorem readArrays_apply (x) (i : ι) :
    G.readArrays f ι x i = G.map (g := f) (evalRingHom i) rfl x := rfl

theorem mem_bddFamilies (x : ι → G.pt f) :
    x ∈ G.bddFamilies f ι ↔
      ∃ y : G.pt ((const ι T).comp f), ∀ i, G.map (g := f) (evalRingHom i) rfl y = x i :=
  exists_congr (fun _ => funext_iff)

abbrev bddFamiliesOver (T : Type) [SeminormedCommRing T] [Algebra R T] (ι : Type) :
    AddSubgroup (ι → G.pts T) :=
  G.bddFamilies (algebraMap R T) ι

theorem mem_bddFamiliesOver [Algebra R T] (x : ι → G.pts T) :
    x ∈ G.bddFamiliesOver T ι ↔
      ∃ y : G.pts (bddArrays ι T), ∀ i, G.mapPts (eval (R := T) R (i : ι)) y = x i :=
  G.mem_bddFamilies _ _

theorem readArrays_mem (x) :
    G.readArrays f ι x ∈ G.bddFamilies f ι := ⟨x,rfl⟩

theorem readArrays_const (x : G.pt f) :
    G.readArrays f ι (G.map (const ι T) rfl x) = fun _ => x := by
  funext i
  rw [readArrays_apply, map_map]
  exact G.map_id _

theorem const_mem_bddFamilies (x : G.pt f) :
    (fun _ => x) ∈ G.bddFamilies f ι :=
  ⟨_, G.readArrays_const f x⟩

variable {f}

theorem readArrays_pull (σ : ι → κ) (x : G.pt ((const κ T).comp f)) :
    G.readArrays f ι (G.map (g := (const ι T).comp f) (pull σ) rfl x) = (G.readArrays f κ x) ∘ σ := by
  funext i
  rw [readArrays_apply, map_map]
  rfl

theorem comp_mem_bddFamilies {x} (hx : x ∈ G.bddFamilies f κ) (σ : ι → κ) :
    x ∘ σ ∈ G.bddFamilies f ι := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨_, G.readArrays_pull σ y⟩

theorem readArrays_map {g : R →+* U} (s : T →+* U) (hs : Bounded s) (e : s.comp f = g)
    (x : G.pt ((const ι T).comp f)) (i : ι) :
    G.readArrays g ι (G.map (bddArrays.map (ι := ι) s hs) (map_triangle hs e) x) i =
      G.map s e (G.readArrays f ι x i) :=
  (G.map_map (f := (const ι T).comp f) (g := (const ι U).comp g)
    (bddArrays.map (ι := ι) s hs) (map_triangle hs e) (k := g) (evalRingHom i) rfl x).trans
    (G.map_map (f := (const ι T).comp f) (g := f) (evalRingHom i) rfl s e x).symm

theorem map_mem_bddFamilies {g : R →+* U} (s : T →+* U) (hs : Bounded s) (e : s.comp f = g)
    {x} (hx : x ∈ G.bddFamilies f ι) :
    (fun i => G.map s e (x i)) ∈ G.bddFamilies g ι := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨_, funext (G.readArrays_map s hs e y)⟩

variable {G} {H : GS R}

theorem NatHom.app_readArrays (u : G ⟶ H) (x : G.pt ((const ι T).comp f)) (i : ι) :
    u.app f (G.readArrays f ι x i) = H.readArrays f ι (u.app _ x) i :=
  u.naturality (g := f) (evalRingHom i) rfl x

theorem NatHom.app_mem_bddFamilies (u : G ⟶ H) {x} (hx : x ∈ G.bddFamilies f ι) :
    (fun i => u.app f (x i)) ∈ H.bddFamilies f ι := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨_, funext (fun _ => (u.app_readArrays y _).symm)⟩

end GS
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
