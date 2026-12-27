module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.FormalRangeShapiro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Quiet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Descent

/-!
# Sharpness of Shapiro (formal)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped ENNReal

open RangeSharp _root_.HomologicalComplex HomologicalComplex

variable {C : P4.Context} {S : Finset Nat.Primes}

namespace geographic

variable {K : Type} [Field K] [NumberField K] [Places K]
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K) (M : FRep (GalS K S))
    (foreign : Module.finrank ℚ K ≠ 1)

local notation "B" => FRep.coindRam i h M
local notation "src" => Atlas.M (rational S) B
local notation "dst" => Atlas.M (geographic i h r) M

variable (D : Sheet C) {J : Finset ℝ} (live : (J : Set ℝ) ⊆ C.model.axes)
    (ne : J.Nonempty) (nt : Nontrivial M.obj)

include foreign live ne nt

local notation "F₀" => Formal.incl C
local notation "Target" => Formal.incl C ⋙ Pro.const

theorem fvastKernel_global (hs : S.Nonempty) :
    VastKernel Target (homologyMap (meroMapC i h r M .f D J) (highest J)) ∧
    VastKernel Target (homologyMap (principalMapC i h r M .f D J) (highest J)) ∧
    VastKernel Target (homologyMap (compactMapC i h r M .f D J) J.card) := by
  obtain ⟨m,w,v,wind,plain⟩ := scheme_global D src live ne hs
  let N := quiet M S
  let p := rational_partitions S
  have : Nontrivial N.ab.obj := nt
  let : Fintype (SPlace ℚ S) := Fintype.ofFinite _
  obtain ⟨mr,yr⟩ := rich_pair (G:=F₀) (w:=w) (W:=fun i : SPlace ℚ S =>
    (rational S).localSystemC .f D N i.val)
    (p.principalSystemSESC .f D N) ⟨v, _, wind.1⟩
    (fsupply D w p N wind (quiet_glob M))
  constructor
  · rw [meroMapC, Route.complexMap_eqC]
    exact (spill i h r M foreign (D.richC .f _) plain (rich_quiet_glob M _ mr)
      ((src).foldC .f D) ((dst).foldC .f D)).vast
  have s : Spill Target (homologyMap (principalMapC i h r M .f D J) (highest J)) :=
    spill i h r M foreign (D.richYC .f _) plain (rich_quiet_glob M _ yr)
      ((src).foldYC .f D) ((dst).foldYC .f D)
  exact ⟨s.vast,(s.back _ _
    (compact_toPrincipalC i h r M .f D J (highest J) _ (by simp [highest]))).vast⟩

variable {U : Finset Nat.Primes}
local notation "k" => SPlace.below (K := K) (S := U) ℚ

theorem fvastKernel_local (v : SPlace ℚ U) :
    VastKernel Target (gatherMap
      (fun v : SPlace ℚ U => ((rational S).laurentC .f D J B v.val).homology (highest J)) k
      (fun j => homologyMap (laurentMapC i h r M .f D J j) (highest J)) v) := by
  obtain ⟨T,m,z,r₀,wind,hv,w,plain⟩ := scheme_dock D src live ne v.val
  let X := (rational T).L (quiet M T) v.val
  have : Nontrivial X.A.obj := nt
  simp_rw [laurentMap_eqC]
  exact (spill_local i h r M foreign (fun u => D.venueC .f (.laur u))
    (leftFoldC i h M .f D) (rightFoldC i h r M .f D) (fun _ => D.richC .f _) plain v
    (w:=w) (narrow_rich M _ (rich_quiet_laur (S:=T) M _
      (frich_laur D z ⟨_,hv⟩ X _ wind (quiet_laur M))))).vast

end geographic

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
