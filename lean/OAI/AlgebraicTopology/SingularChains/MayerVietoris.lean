module

public import OAI.AlgebraicTopology.SingularChains.Excision

namespace OAI

@[expose] public section
/-!
Binary MV operators in opens. Cycles supported on subcomplexes. Track orientation and formulas
on H0 for the punct.
-/
namespace AlgebraicTopology.SingularChains
open Function Set Topology
noncomputable section
variable {R : Type*} [CommRing R]
namespace DirectSum
variable (A B : ChainComplex R)
def prodComplex : ChainComplex R where
 M n := A.M n × B.M n
 d n := (A.d n).prodMap (B.d n)
 sq n _ := Prod.ext (A.sq n _) (B.sq n _)
lemma mem_cycles_iff (n) (x : (prodComplex A B).M n) : x ∈
    (prodComplex A B).Z n ↔ x.1 ∈ A.Z n ∧ x.2 ∈ B.Z n := by cases n with
| zero => simp
| succ n => rw [ChainComplex.cycle_succ_iff, ChainComplex.cycle_succ_iff, ChainComplex.cycle_succ_iff]; exact Prod.mk_inj
def low : ChainMap (prodComplex A B) A := ⟨fun n => LinearMap.fst R (A.M n) (B.M n), fun _ _ => rfl⟩
def high : ChainMap (prodComplex A B) B := ⟨fun n => LinearMap.snd R (A.M n) (B.M n), fun _ _ => rfl⟩
def homologyProdEquiv (n) : (prodComplex A B).H n ≃ₗ[R] A.H n × B.H n :=
    LinearEquiv.ofBijective (((low A B).homologyMap n).prod ((high A B).homologyMap n)) (by
 constructor
 · apply LinearMap.ker_eq_bot.mp; apply eq_bot_iff.mpr; intro x v; obtain ⟨x, h, rfl⟩ := (prodComplex A B).exists_representative n x; rw [LinearMap.mem_ker] at v
   obtain ⟨y, e⟩ := (A.class_eq_zero_iff _).1 (show A.cl _ ((low A B).cycles h) = 0 from congrArg Prod.fst v); obtain ⟨w, t⟩ := (B.class_eq_zero_iff _).1 (show B.cl _ ((high A B).cycles h) = 0 from congrArg Prod.snd v); rw [Submodule.mem_bot, ChainComplex.class_eq_zero_iff]; exact ⟨(y, w), Prod.ext e t⟩
 rintro ⟨x, y⟩; obtain ⟨c, k, rfl⟩ := A.exists_representative n x; obtain ⟨d, l, rfl⟩ := B.exists_representative n y; exact ⟨(prodComplex A B).cl _ ((mem_cycles_iff A B n (c, d)).2 ⟨k, l⟩), rfl⟩)
lemma homologyProdEquiv_apply (n) (x) (h : x ∈ (prodComplex A B).Z n) : homologyProdEquiv A B n
    ((prodComplex A B).cl x h) =
    (A.cl x.1 ((mem_cycles_iff A B n x).1 h).1, B.cl x.2 ((mem_cycles_iff A B n x).1 h).2) := rfl
end DirectSum

namespace Subcomplex
variable {D : ChainComplex R} (A B : Subcomplex D)
abbrev interLeft : ChainMap (A⊓B).complex A.complex := inclusionOfLE inf_le_left
abbrev interRight : ChainMap (A⊓B).complex B.complex := inclusionOfLE inf_le_right
abbrev unionLeft : ChainMap A.complex (A⊔B).complex := inclusionOfLE le_sup_left
abbrev unionRight : ChainMap B.complex (A⊔B).complex := inclusionOfLE le_sup_right
def diagonalChainMap : ChainMap (A⊓B).complex (DirectSum.prodComplex A.complex B.complex) :=
    ⟨fun n => ((interLeft A B).f n).prod (- (interRight A B).f n), fun n x => Prod.ext ((interLeft A B).comm n x) (by
   change -((interRight A B).f n _) = B.complex.d n (-((interRight A B).f (n+1) x)); rw [(interRight A B).comm, map_neg])⟩
def addMap : ChainMap (DirectSum.prodComplex A.complex B.complex) (A⊔B).complex :=
    ⟨fun n => ((unionLeft A B).f n).coprod ((unionRight A B).f n), fun n x => by
 change ((unionLeft A B).f n (A.complex.d n x.1))+((unionRight A B).f n (B.complex.d n x.2)) = _; rw [(unionLeft A B).comm, (unionRight A B).comm]; exact (map_add ..).symm⟩
lemma shortExact_union : ShortExact (diagonalChainMap A B) (addMap A B) := by
 constructor
 · intro n x y h; exact Subtype.ext (congrArg (fun p : (DirectSum.prodComplex A.complex B.complex).M n => p.1.val) h)
 · rintro n ⟨x, w⟩; obtain ⟨y, u, z, v, rfl⟩ := Submodule.mem_sup.mp w; exact ⟨(⟨y, u⟩, ⟨z, v⟩), rfl⟩
 intro n x; constructor
 · rintro p; have w : x.1.val+x.2.val = 0 := congrArg Subtype.val p
   have t : x.1.val= -x.2.val:= eq_neg_of_add_eq_zero_left w -- names?
   refine ⟨(⟨x.1.val, x.1.prop, t.symm ▸ (B.scope n).neg_mem x.2.prop⟩ : (A⊓B).complex.M n), Prod.ext rfl (Subtype.ext ?_)⟩; change -x.1.val = _; rw [t, neg_neg]
 rintro ⟨c, rfl⟩; exact Subtype.ext (add_neg_cancel c.val)
lemma d_pair (n) (x) : DirectSum.homologyProdEquiv A.complex B.complex n
    ((diagonalChainMap A B).homologyMap n x) =
    ((inclusionOfLE (show A ⊓ B ≤ A from inf_le_left)).homologyMap n x,- (inclusionOfLE (show A ⊓ B ≤ B from inf_le_right)).homologyMap n x) := by
 obtain ⟨x, h, rfl⟩ := (A⊓B).complex.exists_representative n x; refine Prod.ext rfl ?_; exact map_neg (B.complex.classMap n) ⟨(interRight A B).f n x, (interRight A B).cycles h⟩
lemma t_pair (n) (x y) : (addMap A B).homologyMap n
    ((DirectSum.homologyProdEquiv A.complex B.complex n).symm (x, y)) =
    (inclusionOfLE (show A ≤ A⊔B from le_sup_left)).homologyMap n x+(inclusionOfLE (show B ≤ A⊔B from le_sup_right)).homologyMap n y := by
 obtain ⟨x, h, rfl⟩ := A.complex.exists_representative n x; obtain ⟨y, v, rfl⟩ := B.complex.exists_representative n y; rw [show (A.complex.cl x h, B.complex.cl y v) = (DirectSum.homologyProdEquiv A.complex B.complex n) ((DirectSum.prodComplex A.complex B.complex).cl (x, y) ((DirectSum.mem_cycles_iff ..).2 ⟨h, v⟩)) from rfl, LinearEquiv.symm_apply_apply]; exact (A⊔B).complex.add_cl ((unionLeft A B).cycles h) ((unionRight A B).cycles v)
end Subcomplex

section
-- specialize MV formulas later for sphere etc. Direct disjoint sum version
variable (R) {X : Type*} [TopologicalSpace X]
open Chains
namespace Excision
variable (U V : Set X)
def intersectionChainMap : ChainMap (subcomplexOf R (U ∩ V)).complex
    ((subcomplexOf R U ⊓ subcomplexOf R V) : Subcomplex (singularComplex R X)).complex :=
    Subcomplex.inclusionOfLE subcomplex_inter.le
lemma bijective_merge (n) : Bijective ((intersectionChainMap R U V).f n) := by
 constructor; intro x y e; exact Subtype.ext (congrArg (fun z : (subcomplexOf R U ⊓ subcomplexOf R V : Subcomplex _).complex.M n => z.val) e)
 rintro ⟨x, h⟩; exact ⟨⟨x, (show _ from (le_of_eq subcomplex_inter.symm) n h)⟩, rfl⟩
lemma quasi_merge : (intersectionChainMap R U V).IsQuasiIso :=
    ChainMap.quasi_of_bij _ (bijective_merge R U V)
/- disjoint groups. -/
variable {U V} (h : Disjoint U V)
include h in
theorem bijective_sum (n : ℕ) : Bijective
    ((Subcomplex.addMap (subcomplexOf R U) (subcomplexOf R V)).f n) := by
 constructor
 · apply LinearMap.ker_eq_bot.mp; apply eq_bot_iff.mpr; intro x v; obtain ⟨⟨y, t⟩, k⟩ := ((Subcomplex.shortExact_union _ _).exactD n x).mp v; rw [← k]
   suffices y = 0 by subst y; rw [Submodule.mem_bot]; exact map_zero _
   change Chains R X n at y; apply (@Submodule.mem_bot R _ _ _ _ y).1
   have i : supportedIn R (U ∩ V) n =⊥ := by
     change carrier R _ =⊥; rw [show U ∩ V =∅ from disjoint_iff_inter_eq_empty.mp h, show simplicesIn (∅: Set X) n =∅ from eq_empty_of_forall_notMem (fun f w => w (vertex 0)), carrier, Finsupp.supported_empty]
   rw [← i]; exact (show y ∈ (subcomplexOf R (U ∩ V)).scope n from by rw [subcomplex_inter]; exact t)
 exact (Subcomplex.shortExact_union ..).sur n
variable (p : IsOpen U) (q : IsOpen V) (c : U ∪ V = univ)
-- geometry-facing equivalences for later
open DirectSum
abbrev homologyEquiv_subspace (n) := (subspaceMap R U).homologyEquiv (q_on R U) n -- U implicit maybe trouble

def smallChainEquiv (n) : (coverComplex R U V).complex.H n ≃ₗ[R] Homology R X n :=
    (coverComplex R U V).inclusion.homologyEquiv (quasi_un R p q c) n
def disjointUnionEquiv (n) : (Homology R (↥U) n × Homology R (↥V) n) ≃ₗ[R] Homology R X n :=
   ((LinearEquiv.prodCongr (homologyEquiv_subspace R (U := U) n) (homologyEquiv_subspace R (U := V) n)).trans ((homologyProdEquiv (subcomplexOf R U).complex (subcomplexOf R V).complex n).symm)).trans (((Subcomplex.addMap _ _).homologyEquiv (ChainMap.quasi_of_bij _ (bijective_sum R h)) n).trans (smallChainEquiv R p q c n))
lemma disjointUnionEquiv_apply (n) (x y) : disjointUnionEquiv R h p q c n (x, y) =
    (inducedMap R (incl U)).homologyMap n x+(inducedMap R (incl V)).homologyMap n y := by
 let A := subcomplexOf R U; let B := subcomplexOf R V
 change (A⊔B).inclusion.homologyMap n ((Subcomplex.addMap A B).homologyMap n ((homologyProdEquiv ..).symm ((subspaceMap R U).homologyMap n x, (subspaceMap R V).homologyMap n y))) = _; rw [Subcomplex.t_pair, map_add,← take_site,← take_site R V, ChainMap.homologyMap_comp, ChainMap.homologyMap_comp]
 rw [← LinearMap.comp_apply,← ChainMap.homologyMap_comp, show (A⊔B).inclusion.comp (Subcomplex.inclusionOfLE (A := A) _) = A.inclusion from rfl]
 have t : (A⊔B).inclusion.comp (Subcomplex.inclusionOfLE (A := B) (B := A⊔B) le_sup_right) = B.inclusion := rfl
 exact congrArg (_+ ·) (DFunLike.congr_fun (show ((A⊔B).inclusion.homologyMap n).comp ((Subcomplex.inclusionOfLE (show B ≤ A⊔B from le_sup_right)).homologyMap n) = B.inclusion.homologyMap n by rw [← ChainMap.homologyMap_comp, t]) _)
end Excision
end
end
end AlgebraicTopology.SingularChains

end

end OAI
