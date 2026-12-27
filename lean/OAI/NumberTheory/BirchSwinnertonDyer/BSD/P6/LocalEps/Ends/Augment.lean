module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends.Sites
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair.Perfect

/-!
# Relative augmentation module and orthogonal splitting
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends
open Common Hodge Function _root_.CategoryTheory CategoryTheory Module
open scoped Site

variable {p : Nat.Primes}

structure Wide (K L : Base p) [NormedAlgebra K L] : Prop where
  ram : localRam K L = 1
  large : 1 < finrank K L
  unit : IsUnit (finrank K L : ℤ_[p])

open scoped LocalNorm in
lemma exists_wide (K : Base p) :
    ∃ (L : Base p) (_ : NormedAlgebra K L) (_ : IsScalarTower K L (PadicAlgCl p)),
      Wide K L := by
  let r : ℕ+ := ⟨p.val+1, Nat.succ_pos _⟩
  suffices ∀ (F : Type) [NontriviallyNormedField F] [LocalFld F] [NormedAlgebra K F],
      localRam K F = 1 → finrank K F = r.val →
      ∃ (L : Base p) (_ : NormedAlgebra K L) (_ : IsScalarTower K L (PadicAlgCl p)), Wide K L
      from this _ (LocalFld.localRam_ur K r) (LocalFld.finrank_ur K r)
  intro F _ _ _ hr he
  let := NormedAlgebra.restrictScalars ℚ_[p] K F
  have : IsScalarTower ℚ_[p] K F := .of_algebraMap_eq (fun _ => rfl)
  let i := GalAbs.lift K F
  refine ⟨K.extend i, inferInstanceAs (NormedAlgebra K F), K.tower_extend i, hr, ?_, ?_⟩
  · exact (show 1 < r.val from Nat.succ_lt_succ p.property.pos).trans_eq he.symm
  · change IsUnit (finrank K F : ℤ_[p])
    rw [he, PadicInt.isUnit_iff]
    change ‖((r.val : ℤ_[p]) : ℚ_[p])‖ = 1
    rw [PadicInt.coe_natCast,
      Padic.norm_natCast_eq_one_iff]
    exact Nat.coprime_self_add_right.mpr (by simp)

variable (K L : Base p) [NormedAlgebra K L] [IsScalarTower K L (PadicAlgCl p)]

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

abbrev Aug : CRep R (Gp p) := (push R (K.le L)).ker
abbrev incl : Aug K L R ⟶ perm L R := (push R (K.le L)).kerι

abbrev A := Aug K L ℚ_[p]

namespace Site
scoped instance : IsModuleTopology ℚ_[p] (A K L) :=
  isModuleTopologyOfFiniteDimensional ..

scoped instance : IsModuleTopology ℤ_[p] (Aug K L ℤ_[p]) :=
  CRep.zp_moduleTopology p _
end Site
open scoped Site

abbrev ainc : CRep.SHom (algebraMap ℤ_[p] ℚ_[p]) (Aug K L ℤ_[p]) (A K L) where
  hom :=
    { toFun := fun x => ⟨pinc L x.val, by
        change push ℚ_[p] _ _ = 0
        rw [push_inc, show push ℤ_[p] (K.le L) x.val = 0 from x.property, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add (pinc L).hom x.val y.val)
      map_smul' := fun r x => Subtype.ext (LinearMap.map_smulₛₗ (pinc L).hom r x.val) }
  comm g x := Subtype.ext ((pinc L).comm g x.val)
  cont := continuous_induced_rng.mpr ((pinc L).cont.comp continuous_subtype_val)

lemma ainc_span : Submodule.span ℚ_[p] (Set.range (ainc K L)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨n,y,hy⟩ := (lattice L).invertsP.surj x.val
  have hz : push ℤ_[p] (K.le L) y = 0 := by
    apply (lattice K).injective
    change pinc K _ = pinc K _
    rw [map_zero, ← push_inc, hy, map_nsmul, show push ℚ_[p] (K.le L) x.val = 0 from x.property, smul_zero]
  apply (Submodule.smul_mem_iff _ (InvertsP.p_pow_ne_zero p n)).mp
  rw [Nat.cast_smul_eq_nsmul]
  exact Submodule.subset_span ⟨⟨y,hz⟩,Subtype.ext hy⟩

abbrev latticeA : (A K L).ZLattice p where
  T := Aug K L ℤ_[p]
  inc := ainc K L
  injective := fun _ _ e => Subtype.ext ((lattice L).injective (congrArg Subtype.val e))
  span := ainc_span K L

variable {K L}

lemma Wide.split [Algebra ℤ_[p] R] (hw : Wide K L) :
    Split (pull R (K.le L)) (incl K L R) := by
  have h := hw.unit.map (algebraMap ℤ_[p] R)
  rw [map_natCast] at h
  exact Split.kernel h (push_pull _ _)

lemma Wide.torsion_free (hw : Wide K L) :
    Module.IsTorsionFree ℤ_[p] (Aug K L ℤ_[p]).H1 := by
  have := torsion_free_H1 L
  constructor
  intro r hr x y h
  apply (hw.split ℤ_[p]).H1.injective_right
  apply Module.IsTorsionFree.isSMulRegular hr
  change r • _ = r • _
  rw [← map_smul, ← map_smul]
  exact congrArg _ h

lemma Wide.character (hw : Wide K L) (g : Gp p) :
    (P L).ρ.character g = (P K).ρ.character g + (A K L).ρ.character g :=
  (hw.split ℚ_[p]).sum.trace (fun x => ((pull ℚ_[p] (K.le L)).comm g x).symm)
    (fun y => ((incl K L ℚ_[p]).comm g y).symm)

lemma finite_A (K L : Base p) [NormedAlgebra K L] [IsScalarTower K L (PadicAlgCl p)] :
    (Set.range (A K L).ρ).Finite := by
  have key {g g' : Gp p} (h : (P L).ρ g = (P L).ρ g') :
      (A K L).ρ g = (A K L).ρ g' :=
    LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun h x.val)
  exact ((finite_range L).image (fun a => (A K L).ρ (invFun (P L).ρ a))).subset
    (by rintro _ ⟨g,rfl⟩; exact ⟨_,Set.mem_range_self g,key (invFun_eq (Set.mem_range_self g))⟩)

omit [TopologicalSpace R] [IsTopologicalRing R] in
private lemma dot_perfect {ι : Type} [Fintype ι] :
    Bijective (dotProductBilin (m := ι) (A := R) R R) := by
  classical
  have t (x : ι → R) (i) : dotProductBilin R R x (Pi.basisFun R ι i) = x i := by
    change dotProduct x _ = _
    simp
  constructor
  · intro x y h
    ext i
    rw [← t x, ← t y, h]
  · intro l
    exact ⟨_, (Pi.basisFun R ι).ext (fun i => t (l ∘ Pi.basisFun R ι) i)⟩

variable [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R]

variable (K L)

def dot : CRep.Pair (perm K R) ((perm K R).tateTwist p 1)
    (.line (tateChar ℚ_[p] p R 1)) where
  map := dotProductBilin R R
  comm g x y := by
    rw [CRep.tateTwist_ρ, map_smul]
    have h : dotProduct ((perm K R).ρ g x) ((perm K R).ρ g y) = dotProduct x y :=
      Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun i => x i * y i)
    exact congrArg (_ • ·) h
  cont := continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd))

def dotA : CRep.Pair (Aug K L R) ((Aug K L R).tateTwist p 1)
    (.line (tateChar ℚ_[p] p R 1)) where
  map := (dot L R).map.compl₁₂ (incl K L R).hom (incl K L R).hom
  comm g x y := (dot L R).comm g x.val y.val
  cont := (dot L R).cont.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))

lemma dot_pull (x y : perm K R) :
    (dot L R).map (pull R (K.le L) x) (pull R (K.le L) y) =
      (finrank K L : R) * (dot K R).map x y := by
  trans (dot K R).map x (push R (K.le L) (pull R (K.le L) y))
  · exact pull_dot R _ x _
  rw [push_pull, map_smul]
  rfl

lemma dot_orthogonal (x : perm K R) (y : Aug K L R) :
    (dot L R).map (pull R (K.le L) x) (incl K L R y) = 0 := by
  trans (dot K R).map x (push R (K.le L) y.val)
  · exact pull_dot R _ x _
  rw [show push R (K.le L) y.val = 0 from y.property, map_zero]

variable {K L}

lemma Wide.dotA_bij (hw : Wide K L) : Bijective (dotA K L R).map :=
  (hw.split R).sum.restrictPair (dot L R).map (dot_perfect R)
    (dotA K L R).map (fun _ _ => rfl)
    (dot_orthogonal K L R) (fun u v =>
      (dotProduct_comm _ _).trans (dot_orthogonal K L R v u))

lemma Wide.perfect (hw : Wide K L) :
    (dotA K L ℚ_[p]).PerfectOn (latticeA K L) ((latticeA K L).tateTwist 1) := by
  refine ⟨dotA K L ℤ_[p], hw.dotA_bij ℤ_[p], fun x y => ?_⟩
  change _ = algebraMap _ _ (∑ i, x.val i * y.val i)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => (map_mul (algebraMap ℤ_[p] ℚ_[p]) _ _).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends
