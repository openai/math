module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.AVDRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Symplectic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm.GmUnit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lang
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Elementary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteGroupsQuotient

/-!
# Semistable periods in split semistable reduction

M is a smooth model of an abelian variety with split semiabelian
special fiber. Apply crystalline comparison to its integral Tate
module. Linear crystalline Frobenius is inverse to the action of the
Frobenius endomorphism. We use

* Frob − 1 an isogeny
* Frob − q factors through the abelian quotient

and the height bounds to apply our linear semistability criterion.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal

open Hodge CategoryTheory
open scoped BSD.LocalIntAlgebra BSD.ModuleTop

variable {p : Nat.Primes}
section
open GS
variable {k : Type} [Field k]

variable (p)

private lemma ordIso {G H : GS k} (e : G ≅ H) :
    (G.tors p.val).finOrder = (H.tors p.val).finOrder :=
  finOrder_eq ((torsFunctor k p.val).mapIso e)

private lemma tor (n : ℕ) :
    ((splitTorus k (Fin n)).tors p.val).finOrder = p.val ^ n := by
  induction n with
  | zero =>
    let e : splitTorus k (Fin 0) ≅ GS.trivial k := piEmpty _
    rw [ordIso p e, finOrder_tors _ p.2.pos, dim_trivial,mul_zero]
  | succ n ih =>
    let e : splitTorus k (Fin (n+1)) ≅ (Gm k).prod (splitTorus k (Fin n)) :=
      piReindex _ (finSuccEquiv n).symm ≪≫ piOption _
    have := (Gm k).tors_finiteFree p.2.pos
    have := (splitTorus k (Fin n)).tors_finiteFree p.2.pos
    rw [ordIso p e, finOrder_eq (torsProdIso _ _ _), finOrder_prod,ih,
      Gm.tors_finOrder _ p.2.ne_zero,pow_succ']

private lemma scalar [Finite k] (T : GS k) (h : T.Split) :
    T.frob = Nat.card k • 𝟙 T := by
  obtain ⟨n,⟨e⟩⟩ := h
  have : (splitTorus k (Fin n)).frob = Nat.card k • 𝟙 _ := by
    -- As in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorusMatrix`.
    refine hom_ext fun f x => funext fun i => Gm.ext_val ?_
    exact qfrob_apply f _
  rw [← cancel_mono e.hom, frob_naturality, this, Preadditive.comp_nsmul,
    Preadditive.nsmul_comp,Category.id_comp,Category.comp_id]

private lemma factor [Finite k] (G : GS k) [h : G.IsSplitSemiAV] :
    ∃ (B : GS k) (f : G ⟶ B) (g : B ⟶ G), B.FiniteHeight ∧
      f ≫ g = Nat.card k • 𝟙 G - G.frob ∧
      2 * G.dim + Frame.ht p B = 2 * Frame.ht p G := by
  obtain ⟨T,B,i,f,ht,he⟩ := h.exists_split_extension
  obtain ⟨g,hg⟩ := he.fpqc.desc (Nat.card k • 𝟙 G - G.frob) (by
    rw [Preadditive.comp_sub, ← frob_naturality, scalar T ht.split,
      Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.id_comp,Category.comp_id, sub_self])
  refine ⟨_,f,g,finiteHeight _,hg,?_⟩
  have := G.tors_finiteFree p.2.pos
  have := B.toGS.tors_finiteFree p.2.pos
  obtain ⟨e⟩ := ht.split.exists_iso
  have n := (he.fpqc.tors (T.finiteHeight.finiteIsogeny p.2.pos).exact.fpqcEpi).finOrder
  rw [he.dim, Frame.ht,Frame.ht, ← n,ordIso p e, tor,finOrder_tors _ p.2.pos,
    ← pow_add,p.2.factorization_pow,p.2.factorization_pow]
  simp only [Finsupp.single_eq_same]
  omega

end

variable (K : Base p) (G : GS (LocalInt K)) [G.IsSmooth] [G.FiniteType] [G.Separated]
local notation "X" => Setup.special K G
local notation "U" => G.intTateV K
local notation "φ" => Cris.phiLin K U
local notation "q" => Nat.card (LocalRes K)

private lemma no_fixed (s : SpecialAction K G) [GS.IsSplitSemiAV X]
    (x) (hx : φ x = x) : x = 0 := by
  let f : End X := (X).frob
  have e : s.ρ f x = x := by
    have := LinearMap.congr_fun s.frob x
    rwa [Module.End.mul_apply,hx] at this
  obtain ⟨n,hn,g,h,_⟩ := (X).isIsogeny_lang
  change End X at g
  have r : (g : End X) * (f - 1) = n • (1 : End X) := h
  have z := LinearMap.congr_fun (congrArg s.ρ r) x
  rw [map_mul,map_sub,map_one,map_nsmul,map_one,Module.End.mul_apply,
    LinearMap.sub_apply,e,Module.End.one_apply,sub_self,map_zero,LinearMap.smul_apply,
    Module.End.one_apply] at z
  exact (smul_eq_zero.mp (show (n : K.unr) • x = 0 from
    (Nat.cast_smul_eq_nsmul _ _ _).trans z.symm)).resolve_left
      (Nat.cast_ne_zero.mpr hn.ne')

attribute [local instance] Hodge.D.crisFinite

open Module (finrank)

private lemma eig_bound (s : SpecialAction K G) [GS.IsSplitSemiAV X]
    (c : IsCris K U) (e : finrank ℚ_[p] U = Frame.ht p X) :
    2 * (X).dim ≤ finrank ℚ_[p] U + finrank K.unr (LinearMap.ker (q • φ - 1)) := by
  obtain ⟨B,f,g,h,r,d⟩ := factor p X
  let a : End X := f ≫ g
  let F : End X := (X).frob
  have m : s.ρ a * φ = q • φ - 1 := by
    have sf : s.ρ F * φ = 1 := s.frob
    rw [show a = q • (1 : End X) - F from r, map_sub,map_nsmul,map_one,
      sub_mul,sf,smul_mul_assoc,one_mul]
  have b : finrank K.unr (LinearMap.range (q • φ - 1)) ≤ Frame.ht p B := by
    rw [← m]
    exact (Submodule.finrank_mono (LinearMap.range_comp_le_range φ (s.ρ a))).trans
      (s.rank h f g)
  have dim : finrank K.unr (Cris K U) = finrank ℚ_[p] U := c.finrank_D
  have := (q • φ - 1).finrank_range_add_finrank_ker
  omega

open IsLocalRing

/-- ST calculation on a split semistable model. -/
theorem split_st {A : AV K} (s : Symplectic K (A.VpRep p))
    (M : GroupModel (LocalInt K) A.toGS)
    [M.scheme.IsSmooth] [M.scheme.FiniteType] [M.scheme.Separated] [IsIso M.generic]
    [(M.scheme.bc (residue _)).IsSplitSemiAV] :
    IsST K (A.VpRep p) ∧ Weights K (A.VpRep p) 0 1 := by
  obtain ⟨c,w,e,⟨r⟩⟩ := comparison K M.scheme
    (GS.FiniteHeight.of_iso (asIso M.generic).symm (GS.finiteHeight _))
    (GS.finiteHeight _)
  refine s.semistable (Model.inc K M) c w (Model.inc_injective K M) (no_fixed _ _ r) ?_
  suffices dim : A.toGS.dim = (Setup.special K M.scheme).dim by
    rw [show finrank ℚ_[p] (A.VpRep p) = _ from GS.finrank_Vp A.toGS p, dim]
    exact eig_bound K M.scheme r c e
  rw [← GS.dim_iso (asIso M.generic), ← GS.finrank_lie, ← GS.finrank_lie,
    Setup.special, GS.finrank_lie_bc, GS.finrank_lie_bc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal
