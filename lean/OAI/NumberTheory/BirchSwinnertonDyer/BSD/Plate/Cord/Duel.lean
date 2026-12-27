module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphPair

/-!
# Pairing test
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Cord

open Function
variable {G H : Mesh}

structure Duel (X Y : Cord G) (f : ∀ v, X v →ₗ[ℚ] Y v →ₗ[ℚ] ℚ) : Prop where
  left : ∀ v, Bijective (f v)
  right : ∀ v, Bijective (f v).flip
  pair : X.Pair Y (unit _) f

/-- Nondegenerate on the right. -/
structure Window (X Y : Cord G) (f : ∀ v, X v →ₗ[ℚ] Y v →ₗ[ℚ] ℚ) : Prop where
  right : ∀ v, Injective (f v).flip
  pair : X.Pair Y (unit _) f

namespace Window

variable {X Y X' Y' Z : Cord G}
variable {f : ∀ v, X v →ₗ[ℚ] Y v →ₗ[ℚ] ℚ}
variable (h : X.Window Y f)
include h

lemma restrict (m : H.Map G) :
    (X.restrict m).Window (Y.restrict m) (fun v => f (m.vert v)) :=
  ⟨fun _ => h.right _, h.pair.restrict m⟩

lemma hom {a : ∀ v, Z v →ₗ[ℚ] Y v}
    (ha : X.Pair Z (unit _) (fun v => (f v).compl₂ (a v))) :
    Z.Hom Y a :=
  h.pair.flip.curry.of_injective (fun v => h.right v) ha.flip.curry

lemma fixed {y : ∀ v, Y v}
    (hy : X.Hom (unit _) (fun v => (f v).flip (y v))) :
    Y.Fixed y :=
  (h.pair.flip.curry.fixed_iff (fun v => h.right v) _).mp hy.fixed_map

variable {g : ∀ v, X' v →ₗ[ℚ] Y' v →ₗ[ℚ] ℚ}

lemma mate (h' : X'.Window Y' g) {a} (ha : X.Hom X' a)
    {b : ∀ v, Y' v →ₗ[ℚ] Y v}
    (hb : ∀ v x y, g v (a v x) y = f v x (b v y)) :
    Y'.Hom Y b :=
  h.hom ((h'.pair.pre ha).congr_apply hb)

end Window
end Cord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
