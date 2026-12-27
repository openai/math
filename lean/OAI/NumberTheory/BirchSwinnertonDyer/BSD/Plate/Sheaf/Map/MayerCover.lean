module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Mayer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RQI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.BCExact

/-!
# Gluing comparisons over binary covers

For maps of sheaves over maps of spaces, `qi_union` (resp. `qbc_union`) glues
a quasi-isomorphism (resp. flat base change on cohomology) over binary covers
satisfying Mayer–Vietoris. Applicable e.g. to RΓ on opens.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {A' D D' E : Sheaf X} {B B' : Sheaf Y} {C C' : Sheaf Z}
  {f : CMap Y X} {g : CMap Z Y}
  {U V : Set X} {U' V' : Set Y}

open Set

namespace Map

theorem qi_union (u : A.Map f B i)
    (h : MapsTo f U' U) (k : MapsTo f V' V)
    (a : A.Mayer U V) (b : B.Mayer U' V')
    (l : (u.ΓOn h).QI) (r : (u.ΓOn k).QI)
    (t : (u.ΓOn (h.inter_inter k)).QI) :
    (u.ΓOn (h.union_union k)).QI :=
  a.triangle.qi_left b.triangle _ ((u.ΓOn h).prodMap (u.ΓOn k))
    (u.ΓOn (h.inter_inter k)) (u.mvIn_ΓOn h k) (u.mvOut_ΓOn h k)
    (l.prodMap r) t

theorem qi_Γ_iff_univ (u : A.Map f B i) :
    u.Γ.QI ↔ (u.ΓOn (mapsTo_univ f univ)).QI := by
  have e : (B.res univ).composeLeft u.Γ =
      (u.ΓOn (mapsTo_univ f univ)).composeRight (A.res univ) := rfl
  have a := DG.Hom.qi_of_bijective _ A.res_univ_bijective
  have b := DG.Hom.qi_of_bijective _ B.res_univ_bijective
  have t : ((B.res univ).composeLeft u.Γ).QI ↔ u.Γ.QI :=
    (DG.Hom.qi_cast _).trans b.compose_left_iff
  rw [← t,e]
  exact (DG.Hom.qi_cast _).trans a.compose_right_iff

theorem qi_RΓ_iff_univ (u : A.Map f B i) :
    u.RΓ.QI ↔ (u.RΓOn (mapsTo_univ f univ)).QI :=
  u.R.qi_Γ_iff_univ

theorem qi_RΓOn_union (u : A.Map f B i)
    (o : IsOpen U) (p : IsOpen V)
    (l : (u.RΓOn (mapsTo_preimage f U)).QI)
    (r : (u.RΓOn (mapsTo_preimage f V)).QI)
    (t : (u.RΓOn (mapsTo_preimage f (U ∩ V))).QI) :
    (u.RΓOn (mapsTo_preimage f (U ∪ V))).QI :=
  u.R.qi_union (mapsTo_preimage f U) (mapsTo_preimage f V)
    (A.flabby_R.mayer o p)
    (B.flabby_R.mayer (o.preimage f.continuous) (p.preimage f.continuous))
    l r t

namespace Semilinear
variable [∀ x, Module K (A.stalk x)] [A.Linear K]
  [∀ y, Module L (B.stalk y)] [B.Linear L]
  {u : A.Map f B i} {σ : K →+* L}
  (hu : u.Semilinear σ)
include hu

theorem qbc_Γ_iff_univ :
    u.Γ.QBC σ ↔ (u.ΓOn (mapsTo_univ f univ)).QBC σ :=
  DG.Hom.QBC.transport_iff hu.Γ (hu.ΓOn _) (res_linear univ) (res_linear univ)
    (DG.Hom.qi_of_bijective _ A.res_univ_bijective)
    (DG.Hom.qi_of_bijective _ B.res_univ_bijective)
    (fun _ => rfl)

theorem qbc_RΓ_iff_univ :
    u.RΓ.QBC σ ↔ (u.RΓOn (mapsTo_univ f univ)).QBC σ :=
  hu.R.qbc_Γ_iff_univ

theorem qbc_union (flat : σ.Flat)
    (h : MapsTo f U' U) (k : MapsTo f V' V)
    (a : A.Mayer U V) (b : B.Mayer U' V')
    (l : (u.ΓOn h).QBC σ) (r : (u.ΓOn k).QBC σ)
    (t : (u.ΓOn (h.inter_inter k)).QBC σ) :
    (u.ΓOn (h.union_union k)).QBC σ :=
  a.triangle.qbc_left b.triangle flat
    (A.mvIn_linear K U V) (A.mvOut_linear K U V)
    (B.mvIn_linear L U' V') (B.mvOut_linear L U' V')
    _ ((u.ΓOn h).prodMap (u.ΓOn k))
    (u.ΓOn (h.inter_inter k)) (u.mvIn_ΓOn h k) (u.mvOut_ΓOn h k)
    (hu.ΓOn _) (l.prodMap r) t

theorem qbc_RΓOn_union (flat : σ.Flat)
    (o : IsOpen U) (p : IsOpen V)
    (l : (u.RΓOn (mapsTo_preimage f U)).QBC σ)
    (r : (u.RΓOn (mapsTo_preimage f V)).QBC σ)
    (t : (u.RΓOn (mapsTo_preimage f (U ∩ V))).QBC σ) :
    (u.RΓOn (mapsTo_preimage f (U ∪ V))).QBC σ :=
  hu.R.qbc_union flat (mapsTo_preimage f U) (mapsTo_preimage f V)
    (A.flabby_R.mayer o p)
    (B.flabby_R.mayer (o.preimage f.continuous) (p.preimage f.continuous))
    l r t

end Semilinear
end Map

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
