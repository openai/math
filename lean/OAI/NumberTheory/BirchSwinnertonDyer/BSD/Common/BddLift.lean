module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BddFamilies
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Joint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothLift

/-!
# Lifting bounded families

For a bounded family, the point over the array ring is unique
if the scheme is separated. Smoothness allows lifting bounded
families over nilpotent thickenings while preserving boundedness.

Also, mapping bounded families through uniformly bounded ring
maps. E.g. for Galois conjugation of an array.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Function (Injective)

variable {ι R T U : Type} [CommRing R] [SeminormedCommRing T] [SeminormedCommRing U]

namespace bddArrays

/-- Uniform lifting condition over bounded subsets. -/
def BoundSurj (s : T →+* U) : Prop :=
  ∀ C : ℝ, ∃ D : ℝ, ∀ y : U, ‖y‖ ≤ C → ∃ x, s x = y ∧ ‖x‖ ≤ D

theorem map_ker_pow {s : T →+* U} (hs : Bounded s)
    {n : ℕ} (hn : RingHom.ker s ^ n = 0) :
    RingHom.ker (map (ι := ι) s hs) ^ n = 0 := by
  apply le_bot_iff.mp
  intro x hx
  change x = 0
  ext i
  have le : Ideal.map (evalRingHom i) (RingHom.ker (map s hs)) ≤ RingHom.ker s := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy; change map s hs y = 0 at hy
    exact congrArg (evalRingHom i) hy
  have le' := Ideal.pow_right_mono le n
  rw [← Ideal.map_pow, hn] at le'
  exact le' (Ideal.mem_map_of_mem _ hx)

/-- Uniform boundedness condition for a family of ring maps. -/
def UnifBounded (s : ι → T →+* U) : Prop :=
  ∀ C : ℝ, ∃ D : ℝ, ∀ i (x : T), ‖x‖ ≤ C → ‖s i x‖ ≤ D

def mapFamily (s : ι → T →+* U) (hs : UnifBounded s) :
    bddArrays ι T →+* bddArrays ι U where
  toFun x := ⟨fun i => s i (x.val i), by
    obtain ⟨C, hC⟩ := x.property
    obtain ⟨D, hD⟩ := hs C
    exact ⟨D, fun i => hD i _ (hC i)⟩⟩
  map_zero' := ext (fun i => map_zero (s i))
  map_one' := ext (fun i => map_one (s i))
  map_add' _ _ := ext (fun i => map_add (s i) ..)
  map_mul' _ _ := ext (fun i => map_mul (s i) ..)

@[simp] theorem mapFamily_val (s : ι → T →+* U) (hs : UnifBounded s) (x : bddArrays ι T) (i : ι) :
    (mapFamily s hs x).val i = s i (x.val i) := rfl

end bddArrays

namespace GS

open bddArrays

variable (G : GS R) {f : R →+* T} {g : R →+* U}

theorem readArrays_injective [G.Separated] :
    Injective (G.readArrays f ι) := fun _ _ h =>
  G.maps_ext (ι := ι) (b := fun _ => f) evalRingHom (fun _ => rfl)
    (fun _ _ => bddArrays.ext) (congrFun h)

theorem mapFamily_mem_bddFamilies (s : ι → T →+* U) (hs : UnifBounded s)
    (e : ∀ i, (s i).comp f = g)
    {x} (hx : x ∈ G.bddFamilies f ι) :
    (fun i => G.map _ (e i) (x i)) ∈ G.bddFamilies g ι := by
  obtain ⟨y,rfl⟩ := hx
  have w : (mapFamily s hs).comp ((const ι T).comp f) = (const ι U).comp g := by
    ext r i; exact RingHom.congr_fun (e i) r
  refine ⟨G.map _ w y, ?_⟩
  funext i; rw [readArrays_apply, readArrays_apply, map_map, map_map]; rfl

theorem lift_bddFamilies [G.IsSmooth] (s : T →+* U) (hs : Bounded s) (e : s.comp f = g)
    (surj : BoundSurj s) (hnil : IsNilpotent (RingHom.ker s))
    {x} (hx : x ∈ G.bddFamilies g ι) :
    ∃ y ∈ G.bddFamilies f ι, ∀ i, G.map s e (y i) = x i := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨n,hn⟩ := hnil
  obtain ⟨y, rfl⟩ := G.surjective_map_nilpotent (bddArrays.map s hs)
    (map_triangle hs e) (map_surjective s hs surj) ⟨n, map_ker_pow hs hn⟩ x
  exact ⟨_, G.readArrays_mem f y, fun i => (G.readArrays_map s hs e y i).symm⟩

open AlgebraicGeometry

/-- For a local ring uniformly bounded in T, any family of points
over that ring gives a bounded family (for a quasi-compact group). -/
theorem map_local_bddFamilies [QuasiCompact G.scheme.hom]
    {S : Type} [CommRing S] [IsLocalRing S]
    {a : R →+* S} (j : S →+* T) (w : j.comp a = f)
    (h : ∃ C, ∀ x, ‖j x‖ ≤ C)
    (x : ι → G.pt a) :
    (fun i => G.map j w (x i)) ∈ G.bddFamilies f ι := by
  obtain ⟨C,hC⟩ := h
  let k : (ι → S) →+* bddArrays ι T :=
    { toFun := fun y => ⟨j ∘ y, C, fun i => hC (y i)⟩
      map_zero' := bddArrays.ext (fun _ => map_zero j)
      map_one' := bddArrays.ext (fun _ => map_one j)
      map_add' := fun _ _ => bddArrays.ext (fun _ => map_add j ..)
      map_mul' := fun _ _ => bddArrays.ext (fun _ => map_mul j ..) }
  have e : k.comp (RingHom.pi fun _ => a) = (const ι T).comp f := by
    ext r i; exact RingHom.congr_fun w r
  obtain ⟨y, rfl⟩ := G.pi_surjective_local (fun _ => a) x
  refine ⟨G.map k e y, ?_⟩
  funext i
  rw [readArrays_apply, map_map, map_map]; rfl

theorem bddFamilies_bc {S : Type} [CommRing S]
    (a : R →+* S) (b : S →+* T) :
    (G.bc a).bddFamilies b ι = G.bddFamilies (b.comp a) ι := rfl

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
