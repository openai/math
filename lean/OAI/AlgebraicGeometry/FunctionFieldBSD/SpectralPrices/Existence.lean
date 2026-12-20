module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SpectralPrices.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.SpectralPrices.NonTree
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Extension
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic

/-!
# Planar prices in positive characteristic
Uses the spectral pricing and geodesic plane constructions.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Prices

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic

variable {K S : Type} [Field K]

def log [Finite S] (p : Price K S) : FieldLogPrice K S where
  val L T := p (Raw.of L T).obj
  d := p.d
  penalty := p.width id
  penalty_nonneg := p.width_nonneg _
  restriction _ h := p.res (Obj.res_obj.mpr h)
  prod L M T U h k := p.mul (x := (Raw.of L T).obj) (y := (Raw.of M U).obj) (Raw.obj_ne.mpr h) (Raw.obj_ne.mpr k)
  pow L T _ n := by
    change p ((Raw.of L T).power n).obj = _
    rw [Raw.power_obj,p.pow]
  wire _ _ _ _ _ := p.edge _ _
  add {X} _ L {T U} _ _ _ := by
    obtain ⟨j,b⟩ := p.summation L (fun b : Bool => if b then T else U) id (by simp)
    simp only [bits_bool,mul_one,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] at b
    apply b.trans
    split
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _

lemma laws (p : Price K S) : WireLaws p.d := by
  have h {J : Type} [Finite J] [Nonempty J] (f : J → S) : WireLaws (Distance.pull p.d f) := by
    rw [show Distance.pull p.d f = (p.pull f).d from funext
      (fun _ => funext (fun _ => (p.d_pull ..).symm))]
    exact (log (p.pull f)).laws
  -- As WireGeometry.Local.laws
  exact {
    self := fun x => (h ![x]).self 0
    comm := p.d_symm
    triangle := fun x y z => (h ![x,y,z]).triangle 0 1 2
    convex := fun a b z a' b' z' => (h ![a,b,z,a',b',z']).convex 0 1 2 3 4 5
    crossing := fun x y z w t u δ ht hu hl hr a a' m m' =>
      (h ![x,y,z,w,a,a',m,m']).crossing 0 1 2 3 t u δ ht hu hl hr 4 5 6 7
  }

public instance : Existence where
  plane K _ ℓ _ _ := by
    obtain ⟨p,h⟩ := non_tree ℓ
    have : Geometry (ZMod ℓ) := ⟨laws, Price.compact, stretch⟩
    obtain ⟨u,e⟩ := plane p h
    obtain ⟨q,g⟩ := extend_field (ZMod.castHom (dvd_refl ℓ) K) u
    exact ⟨q, (extended_d _ u q g).trans e⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Prices
