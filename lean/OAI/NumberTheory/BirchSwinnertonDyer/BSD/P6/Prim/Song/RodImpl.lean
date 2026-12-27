module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Rod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.BowModel.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Carve

/-!
# Constructing the torsion system at good reduction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

namespace Song

open scoped LocalNorm
variable [Palette] {p : Nat.Primes}
    {K : Type} [NontriviallyNormedField K] [LocalFld K]
    {e : AlgebraicClosure ℚ →+* AlgebraicClosure K}

local notation "Ka" => AlgebraicClosure K
local notation "G" => GalAbs K
local notation "rest" => GalAbs.ratRest e
local notation "β" g:max => Units.val (beta p (rest g))
local notation "gal" g:max => AlgEquiv.restrictScalars ℚ (g : G)
local notation "extPts" => refE.extend K Ka

open BowModel

variable (h : (refE.toAV.bc (algebraMap ℚ K)).Good)
variable {i : gField →ₐ[ℚ] K}
local notation "u" => IsScalarTower.toAlgHom ℚ K Ka
def Sits (e : Qa →+* Ka) (i : gField →ₐ[ℚ] K) :=
  (u).comp i = e.toRatAlgHom.comp gField.val

lemma Sits.cm (hi : Sits e i) (w : Gauss ℤ) (P : refE.pts K) :
    cmEt e.toRatAlgHom w (extPts P) = extPts (cmLoc i w P) :=
  congrArg (fun j => cmLoc j w (extPts P)) hi.symm |>.trans (map_cmLoc i u w P).symm

def fogA : AddSubgroup (refE.pts Ka) := fog h

lemma cm_mem (hi : Sits e i) {P} (hp : P ∈ fogA h) (w : Gauss ℤ) :
    cmEt e.toRatAlgHom w P ∈ fogA h := by
  rw [cmEt,← hi,cmLoc_apply,← map_cmHom]
  exact map_fog h hp (cmHom i w)

lemma Sits.fixes (hi : Sits e i) (g : G) : rest g ∈ gSub := by
  rw [mem_gSub]
  apply e.injective
  let x : gField := ⟨gQa,gQa_mem⟩
  rw [← gal_e]
  rw [show e gQa = algebraMap K Ka (i x) from DFunLike.congr_fun hi.symm x, g.commutes]

variable (p) [NormedAlgebra ℚ_[p] K]
lemma exists_rod (hi : Sits e i) : ∃ B : Rod p e, B.H = fogA h := by
  obtain ⟨w,hw,mem⟩ := carve p e (fogA h) (fun _ hx _ => div_fog _ hx)
    (fun _ hx => cm_mem h hi hx)
  refine ⟨{
    H := fogA h
    idm := w
    idm_sq := hw
    fixes := hi.fixes
    inertia := ?_
    note_mem_iff := mem
    gal_mem := fun hx => gal_fog _ hx
    cm_mem := cm_mem h hi
    div_mem := fun hx _ => div_fog _ hx
    tors := fun hx _ hn => tors_fog _ hx (prime_unit _ _ _ hn)
  }, rfl⟩
  intro g hg
  have ew : w * (β g - 1) = β g - 1 := gRed_ext p (fun n => (mem n _).mp (by
    rw [map_sub, show note p e n (β g) = gal g • note p e n 1 from by
      rw [gal_note _ _ (hi.fixes g), mul_one]]
    exact inertia_fog _ _ hg))
  linear_combination -ew

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
