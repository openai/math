module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Forecast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PolarisSail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.PackSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Exists

/-!
# Properties of archFil for primaries

The archimedean filtration defined by Hodge tests on paths:

* realizes the unique candidate;
* gives the period kernel on marked semiabelian systems;
* is real and natural (even for Gaussian equivariant maps);
* is trivial/full under the corresponding pole weight constraints;
* has an explicit formula for stamped extensions;
* is exact on designated sequences.

The statements do not mention a context. In the proofs we just take one.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4

private noncomputable def oneContext : Context :=
  (Context.exists 1 one_pos).choose

namespace Primary

variable (A : Primary)

public theorem candidate : A.Candidate A.obj.archFil :=
  A.forecast_in oneContext

public lemma candidate_iff (F) : A.Candidate F ↔ F = A.obj.archFil :=
  ⟨fun h => h.eq_in oneContext A, fun e => e.symm ▸ A.candidate⟩

public lemma customs_iff (F) : A.obj.Customs F ↔ A.obj.archFil ≤ F :=
  ⟨fun h => h.archFil_le, fun h => A.candidate.customs.mono h⟩

public lemma arch_real {x} : x ∈ A.obj.archFil → A.obj.archStar x ∈ A.obj.archFil := by
  obtain ⟨F,G,h,k,r⟩ := A.exists_pair
  rw [(A.candidate_iff _).mp h, (A.candidate_iff _).mp k] at r
  exact r x

public lemma arch_bot {n : ℤ} (h : A.obj.DRWeights 1 n) :
    A.obj.archFil = ⊥ :=
  Eq.symm <| Submodule.eq_of_le_of_finrank_le bot_le
    (((A.rankMatch_positive h default).trans (A.candidate.rank _).symm).ge)

public lemma arch_top {n : ℤ} (h : A.obj.DRWeights n 0) :
    A.obj.archFil = ⊤ :=
  Submodule.eq_of_le_of_finrank_le le_top
    (((A.candidate.rank default).trans (A.rankMatch_nonpositive h _).symm).ge)

public lemma arch_coupon (B C : Primary) (i : A.obj ⟶ B.obj) (q : B.obj ⟶ C.obj)
    (s : Nonempty (Matrix.Splitting i.matrix q.matrix)) (h : C.obj.KTrivial)
    (c : Coeff.Coupon i q) :
    B.obj.archFil = c.F ⊔ A.obj.archFil.map (i.matrix.castInt ℂ).toLin' :=
  Eq.symm <| (B.candidate_iff _).mp <| candidate_coupon A B C i q s h c A.candidate

end Primary

open Common

public lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.archFil
    {Y : GS ℚ} [Y.IsSplitSemiAV] {a} (M : OneMotive Y a) :
    M.cof.archFil = LinearMap.ker M.per :=
  Primary.motive_in oneContext M

open scoped _root_.Matrix

public lemma Coeff.IsKEquivariant.archFil {A B : Coeff} {f}
    (h : A.IsKEquivariant B f) (ha : A.IsPrimary) (hb : B.IsPrimary)
    {x} (hx : x ∈ A.archFil) : f.castInt ℂ *ᵥ x ∈ B.archFil :=
  Primary.map_archFil_in oneContext ⟨A,ha⟩ ⟨B,hb⟩ h hx

namespace Primary

variable {A B Q : Primary} (i : A ⟶ B) (q : B ⟶ Q)
  (h : Coeff.Designated i.hom q.hom)

open Log
include h

private lemma strict_aux {C : Context} (P : Pool C) (x : A.obj.ι → ℂ)
    (hx : i.hom.matrix.castInt ℂ *ᵥ x ∈ B.obj.archFil) : x ∈ A.obj.archFil := by
  let t := (P.desplit i q h).splJ
  let r := Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange C.R.W.archAQ
  have e : (P.mapJ i).real ≫ t.r.real = 𝟙 _ := by
    have := congrArg r.map t.i_r
    rwa [r.map_comp, r.map_id] at this
  have w : (P.projJ A).real ≫ (P.mapJ i).real =
      (P.mapD i).real ≫ (P.projJ B).real := by
    have := congrArg r.map (P.projJ_mapJ i)
    rwa [r.map_comp, r.map_comp] at this
  have z : (P.cCol A x ≫ (P.projJ A).real) ≫ (P.mapJ i).real = 0 := by
    rw [Category.assoc, w, ← Category.assoc, P.cCol_mapD, ← P.arch_mem]
    exact hx
  apply (P.arch_mem ..).mpr
  rw [← Category.comp_id (P.cCol A x ≫ _), ← e, ← Category.assoc, z, Limits.zero_comp]

public lemma arch_strict_left :
    B.obj.archFil.comap (i.hom.matrix.castInt ℂ).toLin' = A.obj.archFil := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Pool oneContext))
  exact le_antisymm (fun x hx => strict_aux i q h P x hx) (fun _ hx =>
    i.hom.isEquivariant.isKEquivariant.archFil A.property B.property hx)

public lemma arch_strict_right :
    B.obj.archFil.map (q.hom.matrix.castInt ℂ).toLin' = Q.obj.archFil := by
  refine map_eq_of_rankMatch A B Q i.hom q.hom h.split ?_ B.candidate.rank Q.candidate.rank ?_
  · rw [arch_strict_left i q h]
    exact A.candidate.rank
  · exact Submodule.map_le_iff_le_comap.mpr (fun _ hx =>
      q.hom.isEquivariant.isKEquivariant.archFil B.property Q.property hx)

end BSD.P4.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
