module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane.CellStamp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane.PlaneGauge
public import OAI.NumberTheory.Langlands.Witt.Laurent.PAdic

/-!
# Lift balanced witness to Witt vectors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane

open Langlands

open Langlands.AG Langlands.Witt Matrix IsLocalRing Langlands.LatticeModifications
open scoped Laurent.PAdic

variable {p : ℕ} [Fact p.Prime] {n r : ℕ}
  {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  (i : K →+* Laurent p k) (f : resField K →+* k)

local notation "𝓞" => integers K
local notation "L" => Laurent p k
local notation "W" => WittVector p k

private lemma lift (hi : Isometry i) :
    ∃ g : 𝓞 →+* W, ∀ x : 𝓞, Laurent.of (g x) = i (x : K) := by
  have l (x : 𝓞) : ∃ w, Laurent.of w = i (x : K) := by
    rw [← Laurent.fil_zero_iff, Laurent.fil_iff_norm_le,
      hi.norm_map_of_map_zero (map_zero i), Laurent.radius_coe]
    simpa using (show ‖(x : K)‖ ≤ 1 from x.property)
  choose g hg using l
  let G : 𝓞 →+* W := {
    toFun := g
    map_one' := Laurent.of_injective (by rw [hg,map_one]; exact map_one _)
    map_zero' := Laurent.of_injective (by rw [hg,map_zero]; exact map_zero _)
    map_mul' _ _ := Laurent.of_injective (by rw [hg,map_mul,hg,hg]; exact map_mul i _ _)
    map_add' _ _ := Laurent.of_injective (by rw [hg,map_add,hg,hg]; exact map_add i _ _)
  }
  exact ⟨G,hg⟩

theorem gauge_stamp (hi : Isometry i)
    (hf : ∀ x : 𝓞, (i x).digit 0 = f (residue 𝓞 x))
    (x : Plane n r (resField K)) (b : MGL n K)
    (s : Stamp p x b) :
    Lat.gauge (MatUnit.map (algebraMap L (Ghost p k)) (MatUnit.map i b))
        (upward p (base f x)) = Lat.std p n k := by
  obtain ⟨B,C,hB,hBC,h⟩ := s
  obtain ⟨g,hg⟩ := lift i hi
  refine gauge_upward _ _ (B.map g) (C.map g) ?_ ?_ ?_
  · refine Matrix.ext fun a z => ?_
    change algebraMap W _ (g (B a z)) = algebraMap L _ (i (b.val a z))
    rw [IsScalarTower.algebraMap_apply _ L, ← hB]
    exact congrArg (algebraMap L _) (hg _)
  · exact (map_mul g.mapMatrix B C).symm.trans ((congrArg _ hBC).trans (map_natCast _ _))
  · have red (x : 𝓞) : WittVector.constantCoeff (g x) = f (residue 𝓞 x) := by
      rw [← hf, ← hg]
      exact ((Laurent.digit_of_nat (g x) 0).trans (g x).digit_zero_eq).symm
    have m (D : Matrix (Fin n) (Fin n) 𝓞) :
        (D.map g).map WittVector.constantCoeff = (D.map (residue 𝓞)).map f :=
      Matrix.ext fun _ _ => red _
    rw [m,m]
    exact h.map f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane
