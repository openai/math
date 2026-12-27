module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.P3RangeShapiro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Quiet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Supply

/-!
# Sharpness of Shapiro (actual)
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

local notation "F₀" => 𝟭 (Curr C)
local notation "Target" => Pro.const

theorem vastKernel_global (hs : S.Nonempty) :
    VastKernel Target (homologyMap (meroMap i h r M D J) (highest J)) ∧
    VastKernel Target (homologyMap (principalMap i h r M D J) (highest J)) ∧
    VastKernel Target (homologyMap (compactMap i h r M D J) J.card) := by
  obtain ⟨m,w,v,wind,plain⟩ := scheme_global D src live ne hs
  let N := quiet M S
  let p := rational_partitions S
  have : Nontrivial N.ab.obj := nt
  let : Fintype (SPlace ℚ S) := Fintype.ofFinite _
  obtain ⟨mr,yr⟩ := rich_pair (G:=F₀) (w:=w) (W:=fun i : SPlace ℚ S =>
    (rational S).localSystem D N i.val)
    (p.principalSystemSES D N) ⟨v, _, wind.1⟩
    (supply p D N w wind (quiet_glob M))
  constructor
  · rw [meroMap, Route.complexMap_eq]
    exact (spill i h r M foreign (D.rich _) plain (rich_quiet_glob M _ mr)
      ((src).fold D) ((dst).fold D)).vast
  have s : Spill Target (homologyMap (principalMap i h r M D J) (highest J)) :=
    spill i h r M foreign (D.richY _) plain (rich_quiet_glob M _ yr)
      ((src).foldY D) ((dst).foldY D)
  exact ⟨s.vast,(s.back _ _
    (compact_toPrincipal i h r M D J (highest J) _ (by simp [highest]))).vast⟩

variable {U : Finset Nat.Primes}
local notation "k" => SPlace.below (K := K) (S := U) ℚ

theorem vastKernel_local (v : SPlace ℚ U) :
    VastKernel Target (gatherMap
      (fun v : SPlace ℚ U => ((rational S).laurent D J B v.val).homology (highest J)) k
      (fun j => homologyMap (laurentMap i h r M D J j) (highest J)) v) := by
  obtain ⟨T,m,z,r₀,wind,hv,w,plain⟩ := scheme_dock D src live ne v.val
  let X := (rational T).L (quiet M T) v.val
  have : Nontrivial X.A.obj := nt
  simp_rw [laurentMap_eq]
  exact (spill_local i h r M foreign (fun u => D.venue (.laur u))
    (leftFold i h M D) (rightFold i h r M D) (fun _ => D.rich _) plain v
    (w:=w) (narrow_rich M _ (rich_quiet_laur (S:=T) M _
      (rich_laur D z ⟨_,hv⟩ X _ wind (quiet_laur M))))).vast

end geographic

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
