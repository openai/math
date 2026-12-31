module

import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.WD.MapFss
import OAI.NumberTheory.Langlands.FssMore
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.CompanionsTransfer
public import OAI.NumberTheory.Langlands.Operations
public import OAI.NumberTheory.Langlands.Compatibility
public import OAI.NumberTheory.Langlands.GaloisReciprocity.FinMatch
public import OAI.NumberTheory.Langlands.GeomAPI
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.FRep.FRepRestriction
import OAI.NumberTheory.Langlands.FRep.Semisimple
import OAI.NumberTheory.Langlands.Chevalley
import OAI.NumberTheory.Langlands.GaloisReciprocity.Match
import OAI.NumberTheory.Langlands.SignTrace

/-!
# Consequences of joining Satake across coefficients
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Langlands

open Langlands.GlobalLanglandsGroup

variable [PeriodRings] {F : Type} [Field F] [NumberField F] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
  {j : AlgClosure ℚ →+* QpBar p} {j' : AlgClosure ℚ →+* QpBar q}
  {ι : QpBar p ≃+* ℂ} {κ : QpBar q ≃+* ℂ}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {e : ClosureHom ℚ F} {P : Param (ZF K e)}

section operations

variable (K)
variable [Weak K] [LiftAPI K] [ArithmeticInput] [SatakeAPI K]
  [GeoAPI] [IndGeomAPI]
include K

theorem operations (c : X.Companions j Y j') : FRep.Companions.Operations X j Y j' := by
  obtain ⟨ι,κ,a⟩ := comparisons j j'
  let e := ClosureHom.of (algebraMap ℚ F)
  have h := satake K e ι c.left
  have g := h.transfer c a
  exact {
    iso u v := (h.of_iso u.symm).companions (g.of_iso v.symm) a
      (u.geometric_iff.mp c.left) (v.geometric_iff.mp c.right)
      (u.semisimple.mp c.ss) (v.semisimple.mp c.ss')
    dual := h.dual.companions g.dual a c.left.dual c.right.dual c.ss.dual c.ss'.dual
    tate n := (h.tate n).companions (g.tate n) a (c.left.tate n) (c.right.tate n)
      (c.ss.twist _) (c.ss'.twist _)
    prod d :=
      have s := satake K e ι d.left
      (h.prod s).companions (g.prod (s.transfer d a)) a
        (c.left.prod d.left) (c.right.prod d.right) (c.ss.prod d.ss) (c.ss'.prod d.ss')
    tensor d :=
      have s := satake K e ι d.left
      (h.tensor s).companions (g.tensor (s.transfer d a)) a
        (c.left.tensor d.left) (c.right.tensor d.right) (c.ss.tensor d.ss) (c.ss'.tensor d.ss')
    galRes f :=
      let b := MotionArc.incl K (ι := e) f rfl
      (h.res c.left.finitelyRamified b).companions (g.res c.right.finitelyRamified b) a
        (c.left.galRes f) (c.right.galRes f)
        ((FRep.semisimple_comp_iff_of_finiteIndex _ _).mpr c.ss)
        ((FRep.semisimple_comp_iff_of_finiteIndex _ _).mpr c.ss')
    galInd {L} _ _ f :=
      let e₀ := ClosureHom.of (algebraMap ℚ L)
      let b := MotionArc.incl K (ι := e₀) f rfl
      have s := satake K (f.comp e₀) ι c.left
      (s.ind c.left.finitelyRamified b).companions
        ((s.transfer c a).ind c.right.finitelyRamified b) a
        (c.left.galInd f) (c.right.galInd f)
        (c.ss.ind _) (c.ss'.ind _)
  }

theorem companionsOperations : CompanionsOperations where
  result := operations K
  tateLine := by
    intro F _ _ p q _ _ j j' n
    obtain ⟨ι,κ,a⟩ := comparisons j j'
    let e := ClosureHom.of (algebraMap ℚ F)
    have c := (Satake.one K e ι).companions (Satake.one K e κ) a
      FRep.geometric_one FRep.geometric_one FRep.semisimple_one FRep.semisimple_one
    apply (operations K ((operations K c).tate n)).iso <;>
      exact (FRep.tensor_tateLine ..).symm.trans (FRep.one_tensor _)

end operations

theorem _root_.OAI.NumberTheory.Langlands.FRep.Companions.induction [GeoAPI]
    [CompanionsTheorem] [CompanionsOperations]
    {M : FRep (QpBar p) (AbsGal F) → FRep (QpBar q) (AbsGal F) → Prop}
    (c : X.Companions j Y j')
    (single : ∀ {X Y}, FRep.Companions X j Y j' → (X = 0 ∨ X.Simple) → M X Y)
    (prod : ∀ {X X' Y Y'}, FRep.Companions X j Y j' → FRep.Companions X' j Y' j' →
      M X Y → M X' Y' → M (X.prod X') (Y.prod Y'))
    (iso : ∀ {X X' Y Y'}, X.Iso X' → Y.Iso Y' → M X Y → M X' Y') :
    M X Y := by
  suffices ∀ Y, X.Companions j Y j' → M X Y from this Y c
  refine c.ss.induction (P := fun X => ∀ Y, X.Companions j Y j' → M X Y) ?_ ?_ ?_
  · intro X Z e ih Y c
    exact iso e (.refl _) (ih Y (c.operations.iso e.symm (.refl _)))
  · exact fun _ c => single c (.inl rfl)
  · intro X Z s t ih Y c
    obtain ⟨x,z⟩ := FRep.geometric_prod_iff.mp c.left
    obtain ⟨A,a⟩ := CompanionsTheorem.exists_right x s.semisimple j j'
    obtain ⟨B,b⟩ := CompanionsTheorem.exists_right z t j j'
    exact iso (.refl _) ((a.operations.prod b).unique c)
      (prod a b (single a (.inr s)) (ih B b))

open _root_.NumberField


/-- Image of parameter → WD. -/
class FssParameter : Prop where
  fss {F : Type} [Field F] [NumberField F] {v : FinPlace F}
    (A : Param (LocalWeil v.Comp × SU2)) : A.wd.Fss

variable (K) in
include K in
theorem wd_fss [LocalWDData] [FinMatch K] [FssParameter]
    (x : X.Geometric) (s : X.Semisimple) (v : FinPlace F) : (X.wd v).Fss := by
  obtain ⟨ι⟩ := exists_padic_complex_equiv p
  let e := ClosureHom.of (algebraMap ℚ F)
  rw [← WD.fss_map_iff ι.toRingHom, ← WD.Fss_cl, FinMatch.actual (K := K) e ι x s]
  exact FssParameter.fss _

private theorem ht_sum_reindex :
    (∑ τ, ((X.ht τ).sum : ℚ)) =
      ∑ σ : F →+* ℂ, ((X.ht (ι.symm.toRingHom.comp σ)).sum : ℚ) := by
  let e : (F →+* ℂ) ≃ (F →+* QpBar p) :=
    ⟨ι.symm.toRingHom.comp, ι.toRingHom.comp,
      fun σ => RingHom.ext fun x => ι.apply_symm_apply _,
      fun τ => RingHom.ext fun x => ι.symm_apply_apply _⟩
  exact (e.sum_comp (fun τ => ((X.ht τ).sum : ℚ))).symm

variable (K)
variable [GeoAPI] [CompanionsTheorem] [CompanionsOperations] [ArithmeticInput]
  [Weak K] [LiftAPI K] [SatakeAPI K] [ArchMatch K]
include K

theorem infinite_transfer (c : X.Companions j Y j') (a : ∀ x, ι (j x) = κ (j' x)) :
    (∀ σ : F →+* ℂ,
      X.ht (ι.symm.toRingHom.comp σ) = Y.ht (κ.symm.toRingHom.comp σ)) ∧
    (∀ v : InfinitePlace F, ι (X.char v.galConj) = κ (Y.char v.galConj)) := by
  refine c.induction (M := fun X Y =>
    (∀ σ : F →+* ℂ, X.ht (ι.symm.toRingHom.comp σ) = Y.ht (κ.symm.toRingHom.comp σ)) ∧
    ∀ v : InfinitePlace F, ι (X.char v.galConj) = κ (Y.char v.galConj)) ?_ ?_ ?_
  · intro X Y c hs
    obtain ⟨w,hw⟩ : ∃ w, X.HasWeight ι w := by
      rcases hs with rfl | s
      · exact ⟨0, FRep.hasWeight_zero⟩
      · exact (ArithmeticInput.properties c.left).1 s ι
    let e := ClosureHom.of (algebraMap ℚ F)
    have x := satake K e ι c.left
    have y := x.transfer c a
    have hw' := (y.hasWeight_iff _).mp ((x.hasWeight_iff _).mpr hw)
    obtain ⟨ax,sx⟩ := ArchMatch.spec (K := K) e c.left hw
    obtain ⟨ay,sy⟩ := ArchMatch.spec (K := K) e c.right hw'
    rw [y.aut_eq] at ay sy
    exact ⟨fun σ => Multiset.map_injective (HodgeBlock.angle_injective w)
      ((ax.at_embedding σ).symm.trans (ay.at_embedding σ)),
      fun v => (sx.char_galConj v x.dim).trans (sy.char_galConj v y.dim).symm⟩
  · intro X X' Y Y' c c' h h'
    constructor
    · intro σ
      rw [c.left.ht_prod c'.left, c.right.ht_prod c'.right, h.1, h'.1]
    · intro v
      simp [h.2, h'.2]
  · intro X X' Y Y' u v h
    rwa [← u.ht, ← v.ht, ← u.char, ← v.char]

theorem compatible [LocalWDData] [FinMatch K] [FssParameter]
    (c : X.Companions j Y j') : FRep.Companions.Compatible X j Y j' := by
  obtain ⟨ι,κ,a⟩ := comparisons j j'
  obtain ⟨h,t⟩ := infinite_transfer K c a
  have hp (v) : X.plusDim v = Y.plusDim v := by
    have l := congrArg ι (X.twice_plusDim v)
    have r := congrArg κ (Y.twice_plusDim v)
    simp only [map_mul, map_add, map_ofNat, map_natCast, c.dim, t] at l r
    exact_mod_cast mul_left_cancel₀ (by norm_num) (l.trans r.symm)
  refine ⟨?_, fun v => (wd_fss K c.left c.ss v).ρ, ?_, ?_, hp, ?_⟩
  · intro ι κ a v
    let e := ClosureHom.of (algebraMap ℚ F)
    rw [← WD.cl_eq_iff,
      FinMatch.actual (K := K) e ι c.left c.ss,
      FinMatch.actual (K := K) e κ c.right c.ss', transfer_aut c a]
  · intro τ
    let σ := ι.toRingHom.comp (j.comp τ)
    have il : ι.symm.toRingHom.comp σ = j.comp τ := RingHom.ext fun _ => ι.symm_apply_apply _
    have ir : κ.symm.toRingHom.comp σ = j'.comp τ := RingHom.ext fun x => by
      change κ.symm (ι (j (τ x))) = _
      rw [a,κ.symm_apply_apply]; rfl
    rw [← il,h,ir]
  · rw [FRep.arithWeight,FRep.arithWeight,c.dim,ht_sum_reindex (ι := ι),ht_sum_reindex (ι := κ)]
    simp only [h]
  · intro v
    have l := X.plus_add_minus v
    rw [hp, c.dim, ← Y.plus_add_minus v] at l
    exact add_left_cancel l

theorem companionsCompatibility [LocalWDData] [FinMatch K] [FssParameter] :
    CompanionsCompatibility where
  result := compatible K

end OAI.NumberTheory.Langlands.GaloisReciprocity
