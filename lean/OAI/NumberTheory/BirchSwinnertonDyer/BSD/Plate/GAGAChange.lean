module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Map.MayerCover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Affine

/-!
# Proof of base change and countable dimension
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open BSD.Common
open scoped BSD.Common.Analytic


namespace Sheaf

variable {R S : Type} [CommRing R] [CommRing S]
         {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private lemma empty_zero (A : Sheaf X) : Subsingleton (A.RΓOn ∅) :=
  ⟨fun _ _ => Γ.ext fun z => z.property.elim⟩

private lemma empty_acyclic (A : Sheaf X) : (A.RΓOn ∅).Acyclic :=
  fun _ _ => ⟨0,(empty_zero A).elim ..⟩

namespace Map

lemma qbc_RΓ_of_tail {A : Sheaf X} {B : Sheaf Y} {f : CMap Y X}
    [∀ x, Module R (A.stalk x)] [A.Linear R]
    [∀ y, Module S (B.stalk y)] [B.Linear S]
    {a : R →+* S} {u : A.Map f B} (l : u.Semilinear a)
    (h : ∀ i, (u.tail i).RΓ.QBC a) : u.RΓ.QBC a := by
  obtain ⟨i,d,e⟩ := exists_ge_pair A B
  exact (h i).transport l.RΓ
    ((A.tail i).ι_linear R).RΓ ((B.tail i).ι_linear S).RΓ
    d.tail_ι_RΓ_qi e.tail_ι_RΓ_qi (fun x => congr($(u.tail_ι_RΓ i) x))

lemma qbc_physical {A : Sheaf X} {B : Sheaf Y} {f : CMap Y X}
    [∀ x, Module R (A.stalk x)] [A.Linear R]
    [∀ y, Module S (B.stalk y)] [B.Linear S]
    {a : R →+* S} (flat : a.Flat) {u : A.Map f B} (l : u.Semilinear a)
    {U V} {h : Set.MapsTo f V U} (g : (u.ΓOn h).BC a)
    (q : (A.η.on U).QI) (r : (B.η.on V).QI) :
    (u.RΓOn h).QBC a :=
  (g.qbc flat).transport (l.RΓOn h)
    ((A.η_linear R).on _) ((B.η_linear S).on _) q r
    (fun x => (u.RΓOn_η h x).symm)

lemma qbc_plaques [GoodBase R] {Z : QP R} (D : Boundary Z)
    {A : Sheaf Z.space.All} {B : Sheaf Y} {f : CMap Y Z.space.All}
    [∀ x, Module R (A.stalk x)] [A.Linear R]
    [∀ y, Module S (B.stalk y)] [B.Linear S]
    {a : R →+* S} (flat : a.Flat) {u : A.Map f B} (l : u.Semilinear a)
    (g : ∀ p : D.Plaque, (u.RΓOn (Set.mapsTo_preimage f p.c.region)).QBC a) :
    u.RΓ.QBC a := by
  apply l.qbc_RΓ_iff_univ.mpr
  refine D.of_plaques (fun U => (u.RΓOn (Set.mapsTo_preimage f U)).QBC a) ?_ ?_ g
  · exact .of_acyclic (l.RΓOn _) (empty_acyclic A) (empty_acyclic B)
  · exact fun _ _ => l.qbc_RΓOn_union flat

end Map

lemma count_plaques {k : Type} [Field k] [GoodBase k] {Z : QP k} (D : Boundary Z)
    (A : Sheaf Z.space.All) [∀ x, Module k (A.stalk x)] [A.Linear k]
    (g : ∀ p : D.Plaque, CountableRank k (A.RΓOn p.c.region).H) :
    CountableRank k A.RΓ.H := by
  apply (CountableRank.iff_QI (res_linear (A := A.R) (R := k) _)
    (DG.Hom.qi_of_bijective _ A.R.res_univ_bijective)).mpr
  refine D.of_plaques (fun U => CountableRank k (A.RΓOn U).H) ?_ ?_ g
  · have := empty_zero A
    exact CountableRank.H CountableRank.of_finite
  · intro U V o p l r t
    exact (A.flabby_R.mayer o p).triangle.countableRank_left
      (A.R.mvIn_linear k U V) (A.R.mvOut_linear k U V) (l.prod_H r) t

end Sheaf

namespace Boundary

private lemma affine {R : Type} [CommRing R] [GoodBase R] {X : QP R} {D : Boundary X}
    (p : D.Plaque) (i) : (((D.forms .alg).tail i).sheaf.η.on p.c.region).QI := by
  exact (D.affineSplit.tail i).η_on ⟨p.c,rfl⟩

theorem change_panel {R S : Type} [CommRing R] [CommRing S] [GoodBase R] [GoodBase S]
    {X : QP R} (D : Boundary X) (a : R →+* S) (ha : a.Flat) :
    (D.formsBC a).RΓ.QBC a ∧ ∀ p, ((D.formsBC a).tail p).RΓ.QBC a := by
  refine (fun h => ⟨Sheaf.Map.qbc_RΓ_of_tail (D.formsBC_semilinear a) h,h⟩) ?_
  intro i
  have l := (D.formsBC_semilinear a).tail i
  refine Sheaf.Map.qbc_plaques D ha l (fun p => Sheaf.Map.qbc_physical ha l
    (Sheaf.Map.bc_tail_ΓOn (p.bc_panel_preimage a) i) (affine p i) ?_)
  have h := affine (p.bc a) i
  rw [p.bc_region] at h
  exact h

variable {k : Type} [Field k] [GoodBase k] {X : QP k} (D : Boundary X)

theorem countable_panel :
    CountableRank k (D.forms .alg).RΓ.H ∧
      ∀ p, CountableRank k ((D.forms .alg).tail p).sheaf.RΓ.H := by
  refine (fun h => ⟨Sheaf.count_RΓ k h,h⟩) ?_
  intro i
  exact Sheaf.count_plaques D _ fun p =>
    (CountableRank.iff_QI ((Sheaf.η_linear k _).on _) (affine p i)).mp
      (CountableRank.H (p.panel_countable_tail i))

end Boundary
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
