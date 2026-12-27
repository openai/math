module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Setup.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FiniteHeightTate

/-!
# Special-fiber action

Transfer the Dieudonné action on crystalline periods via duality.
Besides the determinant comparison for isogenies (one bound suffices
for later arguments), we have rank bounds on maps factoring through
other finite-height schemes, even though these need not lift.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal

open Hodge IsLocalRing CategoryTheory Module
open scoped BSD.LocalIntAlgebra BSD.ModuleTop

variable {p : Nat.Primes} (K : Base p)
  (G : GS (LocalInt K)) [G.IsSmooth] [G.FiniteType] [G.Separated]

local notation "U" => G.intTateV K
local notation "C" => Cris K U
local notation "X" => Setup.special K G

structure SpecialAction where
  ρ : CategoryTheory.End X →+* Module.End K.unr C
  frob : ρ (X).frob * Cris.phiLin K U = 1
  natural (f : G ⟶ G) : ρ (f.bc (residue _)) = Cris.map K (f.intTateVMap K)
  det (f : X ⟶ X) (h : f.IsIsogeny) :
    ‖((GS.ker f).finOrder : K.unr)‖ ≤ ‖LinearMap.det (ρ f)‖
  rank {H : GS (LocalRes K)} (h : H.FiniteHeight) (f : X ⟶ H) (g : H ⟶ X) :
    finrank K.unr (LinearMap.range (ρ (f ≫ g))) ≤ Frame.ht p H

variable {K G} (s : Setup K)

variable {ι : Type} [Fintype ι]
  (b : Basis ι s.F.W (s.M G)) (c : Basis ι K.unr (Cris K (G.intTateV K)))
  (bc : ∀ i : ι, c.coord i = s.duality (b i))

private def ev (x : C) : s.M G →ₛₗ[s.coeff] K.unr where
  toFun d := s.duality d x
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [LinearMap.map_smulₛₗ]; rfl

include bc

omit [Fintype ι] in
private lemma separate (x y : C) (h : ∀ d, s.duality d x = s.duality d y) : x = y := by
  refine c.ext_elem fun i => ?_
  rw [← Basis.coord_apply, ← Basis.coord_apply,bc,h]

private lemma adjoint (f : X ⟶ X) :
    ∃ g : Module.End K.unr C, ∀ d x,
      s.duality d (g x) = s.duality (s.F.pull f d) x := by
  let g : Module.End K.unr C := c.equivFun.symm.toLinearMap ∘ₗ
    LinearMap.pi (fun i => s.duality (s.F.pull f (b i)))
  refine ⟨g,fun d x => ?_⟩
  have : ev s (g x) = (ev s x).comp (s.F.pull f) := by
    refine b.ext (fun i => ?_)
    change s.duality _ _ = _
    rw [← bc]
    exact congrFun (c.equivFun.apply_symm_apply _) i
  exact LinearMap.congr_fun this d

private lemma det_eq (f : X ⟶ X) (g : Module.End K.unr C)
    (h : ∀ d x, s.duality d (g x) = s.duality (s.F.pull f d) x) :
    LinearMap.det g = s.coeff (LinearMap.det (s.F.pull f)) := by
  classical
  have singled (j : ι) :
      ev s (c j) = s.coeff.toSemilinearMap.comp (b.coord j) := by
    apply b.ext
    intro i
    change s.duality (b i) (c j) = s.coeff (b.repr (b i) j)
    rw [← bc, Basis.coord_apply,Basis.repr_self,Basis.repr_self,Finsupp.single_apply,
      Finsupp.single_apply,eq_comm (a:=j) (b:=i)]
    split <;> simp
  rw [← LinearMap.det_toMatrix c, ← LinearMap.det_toMatrix b,
    RingHom.map_det, ← Matrix.det_transpose]
  congr 1
  ext i j
  change _ = s.coeff (LinearMap.toMatrix b b (s.F.pull f) i j)
  rw [Matrix.transpose_apply,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,
    ← Basis.coord_apply,bc,h]
  exact LinearMap.congr_fun (singled i) _

attribute [local instance] Hodge.D.crisFinite

omit [Fintype ι] in
private lemma rank_bound {H : GS (LocalRes K)} (h : H.FiniteHeight)
    (f : X ⟶ H) (g : H ⟶ X) (t : Module.End K.unr C)
    (ht : ∀ d x, s.duality d (t x) = s.duality (s.F.pull (f ≫ g) d) x) :
    finrank K.unr (LinearMap.range t) ≤ Frame.ht p H := by
  have := charP_localRes K p
  obtain ⟨_,_,nb⟩ := s.F.rank_bound h
  let a := finBasis s.F.W (s.F.M H)
  let e := LinearMap.pi fun j => s.duality (s.F.pull f (a j))
  have ker : LinearMap.ker e ≤ LinearMap.ker t := by
    intro x hx
    have h0 : (ev s x).comp (s.F.pull f) = 0 := by
      apply a.ext
      exact fun j => congrFun (LinearMap.mem_ker.mp hx) j
    refine separate s b c bc (t x) 0 (fun d => ?_)
    rw [ht,map_zero]
    exact LinearMap.congr_fun h0 (s.F.pull g d)
  have := LinearMap.finrank_range_add_finrank_ker e
  have := LinearMap.finrank_range_add_finrank_ker t
  have := Submodule.finrank_mono ker
  have := (LinearMap.range e).finrank_le
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at this
  omega

private lemma action (h : (X).FiniteHeight) : Nonempty (SpecialAction K G) := by
  have := charP_localRes K p
  choose g hg using adjoint s b c bc
  let ρ : CategoryTheory.End X →+* Module.End K.unr C := {
    toFun := g
    map_one' := LinearMap.ext fun x => separate s b c bc _ _ fun d => hg (𝟙 X) d x
    map_zero' := LinearMap.ext fun x => separate s b c bc _ _ fun d => by
      change s.duality d (g 0 x) = s.duality d 0
      rw [hg,map_zero, Frame.pull, D.pull_zero,map_zero]
      rfl
    map_mul' f u := LinearMap.ext fun x => separate s b c bc _ _ fun d => by
      rw [Module.End.mul_apply,hg,hg,hg]; rfl
    map_add' f u := LinearMap.ext fun x => separate s b c bc _ _ fun d => by
      change X ⟶ X at f u
      change s.duality d (g (f+u) x) = _
      rw [LinearMap.add_apply,map_add,hg,hg,hg, Frame.pull,D.pull_add,map_add]
      rfl
  }
  refine ⟨⟨ρ,?_,?_,?_,fun h' f u => rank_bound s b c bc h' f u _ (hg _)⟩⟩
  · exact LinearMap.ext fun x => separate s b c bc _ _ fun d =>
      (hg _ d (Cris.phiLin K U x)).trans (s.duality_phi d x)
  · exact fun f => LinearMap.ext fun x => separate s b c bc _ _ fun d =>
      (hg _ d x).trans (s.duality_natural f d x).symm
  · intro f hf
    obtain ⟨a,ha⟩ := s.F.det_dvd h hf
    rw [← map_natCast s.coeff,ha,map_mul,norm_mul,
      det_eq s b c bc f (ρ f) (hg f)]
    exact mul_le_of_le_one_right (norm_nonneg _) (s.norm_coeff a)

omit bc

variable (K G)

/-- The crystalline calculation in finite height. -/
theorem comparison
    (hg : (G.bc (algebraMap _ K)).FiniteHeight) (h : (X).FiniteHeight) :
    IsCris K U ∧ Weights K U 0 1 ∧
    finrank ℚ_[p] U = Frame.ht p X ∧ Nonempty (SpecialAction K G) := by
  obtain ⟨s⟩ := setup K
  have := charP_localRes K p
  obtain ⟨_,_,_⟩ := s.F.rank_bound h
  have r := G.intTateResults K hg h
  obtain ⟨adm,w,c,bc⟩ := s.comparison h r (finBasis _ _)
  refine ⟨adm,w,?_,action s _ c bc h⟩
  let a : Basis _ ℚ_[p] U := (finBasis ℤ_[p] (G.intTate K)).baseChange ℚ_[p]
  rw [finrank_eq_card_basis a,Fintype.card_fin,Frame.ht,Setup.special,r.height,
    p.2.factorization_pow]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal
