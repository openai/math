module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.FRep.Spectrum
public import OAI.NumberTheory.Langlands.FRep.Tensor
public import OAI.NumberTheory.Langlands.SelmerGlobal
import OAI.NumberTheory.Langlands.FRep.LocBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.BlochKato.WeightClosure
import OAI.ArithmeticGeometry.Langlands.FiltrationClosure
import OAI.NumberTheory.Langlands.BlochKato.SplittingClosure
import OAI.NumberTheory.Langlands.BlochKato.VanishingClosure

/-!
# Weight filtration results

Wrappers for the semisimplicity and weight splitting assertions, including
the weight filtration proposition.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Mixed

open ArithmeticGeometry.Langlands Langlands

open Langlands.FRep Filter
open scoped Langlands.Period.Canonical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X Y Z : FRep (QpBar p) (AbsGal F)}

attribute [local instance] geoAPI weightPurity weightFiltrationTheory
  weightSplitting nonnegativeVanishing

@[expose] public section

/-- sw:zero: semisimplicity in one weight. -/
theorem sw_zero (h : X.Geometric) (ι : QpBar p ≃+* ℂ) (j : ℤ)
    (w : ∀ Y : FRep (QpBar p) (AbsGal F), Y.Simple → Y.IsSubquotient X → Y.HasWeight ι j) :
    X.Semisimple :=
  h.pure_semisimple (h.hasWeight_by_simple w)

/-- sw:zero, splitting form. -/
theorem sw_zero_split
    {i : X.Hom Y} {q : Y.Hom 1} (e : ShortExact i q)
    (h : Y.Geometric) (ι : QpBar p ≃+* ℂ) (w : X.HasWeight ι 0) :
    ∃ s : FRep.Hom 1 Y, Function.RightInverse s q := by
  exact WeightSplitting.split
    ⟨e,h.1,h.3,(e.ses.geometric h).1,geometric_one,
      w.weightsIn Set.self_mem_Ici,hasWeight_one.weightsIn Set.self_mem_Iic⟩

/-- pos:strict: strict separation implies unique splitting.
Assumes only de Rham over p (not finite ramification) on the continuous
extension. -/
theorem pos_strict
    {i : X.Hom Y} {q : Y.Hom Z} (e : ShortExact i q)
    (hx : X.Geometric) (hz : Z.Geometric)
    (hy : Y.IsContinuous)
    (dR : ∀ (v : FinPlace F) (hp), (Y.loc v).DRAdmissible (pGal _ p hp))
    (ι : QpBar p ≃+* ℂ)
    (w : ∀ j ∈ X.weightSet ι, ∀ k ∈ Z.weightSet ι, k < j) :
    ∃! s : Z.Hom Y, Function.RightInverse s q := by
  obtain ⟨a,wx,wz⟩ := hx.separate_weights hz w
  exact WeightSplitting.unique_of_strict
    ⟨e,hy,fun v => ⟨hy.loc v,dR v⟩,hx,hz,wx.mono Set.Ioi_subset_Ici_self,wz⟩ wx

theorem pos_unit
    (h : X.Geometric) (ι : QpBar p ≃+* ℂ) (w : ∀ j ∈ X.weightSet ι, 0 < j) :
    X.geomExt = ⊥ ∧
    ∀ (Y : FRep (QpBar p) (AbsGal F))
      (i : X.Hom Y) (q : Y.Hom 1), ShortExact i q → Y.IsContinuous →
      (∀ (v : FinPlace F) (hp), (Y.loc v).DRAdmissible (pGal _ p hp)) →
      ∃! s : FRep.Hom 1 Y, Function.RightInverse s q := by
  have z : (1 : FRep (QpBar p) (AbsGal F)).weightSet ι ⊆ {0} :=
    hasWeight_one.weightsIn_singleton.weightSet_subset
  refine ⟨NonnegativeVanishing.vanishing h
    (h.of_weightSet_subset (fun j hj => (w j hj).le)), ?_⟩
  intro Y i q e hy dR
  exact pos_strict e h geometric_one hy dR ι
    (fun j hj k hk => (Set.mem_singleton_iff.mp (z hk)).trans_lt (w j hj))

structure Graded (X : FRep (QpBar p) (AbsGal F))
    (ι : QpBar p ≃+* ℂ) (W : ℤ → X.Subrep) : Prop where
  mono : Monotone W
  lower : ∀ᶠ j in atBot, W j = ⊥
  upper : ∀ᶠ j in atTop, W j = ⊤
  pure (j : ℤ) (Y : FRep (QpBar p) (AbsGal F))
    (hs : Y.Simple) (sub : Y.IsSubquotient (X.subquot (W j) (W (j-1)))) :
    Y.HasWeight ι j

/-- mx:filtration: unique filtration; semisimple graded pieces. -/
theorem mx_filtration
    (h : X.Geometric) (ι : QpBar p ≃+* ℂ) :
    (∀ W, Graded X ι W ↔ W = X.weightFil ι) ∧
    (∀ j, (X.weightGr ι j).Semisimple) ∧
    (∀ i, X.weightFil i = X.weightFil ι) ∧
    X.HasWeightFiltration ι := by
  have f := h.mixed ι
  refine ⟨fun W => ⟨?_,?_⟩, fun j =>
    (f.geometric_gr j).pure_semisimple (f.weight_gr j), ?_, f.toHasWeightFiltration⟩
  · intro g
    funext j
    exact (isWeightCut_of_graded W g.mono g.lower g.upper
      (fun k => (h.of_subquotient (X.isSubquotient_subquot ..)).hasWeight_by_simple (g.pure k))
      j).fil_eq.symm
  · rintro rfl
    exact ⟨X.weightFil_mono ι, f.lower, f.upper, fun j _ _ sub =>
      (f.weight_gr j).of_isSubquotient sub⟩
  · intro i
    funext j
    exact IsWeightCut.fil_eq ⟨(h.sub _).weightsIn_change (f.cut j).low i,
      (h.quot _).weightsIn_change (f.cut j).high i⟩

theorem mx_strict
    (hx : X.Geometric) (hy : Y.Geometric) (ι : QpBar p ≃+* ℂ)
    (f : X.Hom Y) (j : ℤ) :
    (X.weightFil ι j).map f = f.range ⊓ Y.weightFil ι j :=
  (hx.mixed ι).strict (hy.mixed ι).toHasWeightFiltration f j

/-- Preservation of short exact sequences on filtration steps
and graded pieces, by the induced maps. -/
theorem mx_exact
    {i : X.Hom Y} {q : Y.Hom Z} (e : ShortExact i q)
    (hy : Y.Geometric) (ι : QpBar p ≃+* ℂ) :
    ∃ (s : ∀ j, X.weightFil ι j ≤ (Y.weightFil ι j).comap i)
      (t : ∀ j, Y.weightFil ι j ≤ (Z.weightFil ι j).comap q),
      ∀ j, ShortExact (i.mapSub _ _ (s j)) (q.mapSub _ _ (t j)) ∧
        ShortExact (i.mapSubquot _ _ _ _ (s j) (s (j-1))) (q.mapSubquot _ _ _ _ (t j) (t (j-1))) := by
  have f := (hy.mixed ι).toHasWeightFiltration
  have l := f.fil_comap i e.injective
  have r := f.fil_map q e.surjective
  exact ⟨fun j => (l j).ge, fun j => Subrepresentation.map_le_iff_le_comap.mp (r j).le,
    fun j => ⟨e.sub (l j) (r j), f.exact e j⟩⟩

theorem mx_tensor
    (hx : X.Geometric) (hy : Y.Geometric) (ι : QpBar p ≃+* ℂ) :
    (X.tensor Y).Geometric ∧
      ∀ j, ((X.tensor Y).weightFil ι j).toSubmodule = X.tensorFil Y ι j :=
  ⟨hx.tensor hy, hx.weightFil_tensor hy ι⟩

theorem mx_dual
    (hx : X.Geometric) (ι : QpBar p ≃+* ℂ) :
    X.dual.Geometric ∧
      ∀ j a, a ∈ X.dual.weightFil ι j ↔ ∀ x ∈ X.weightFil ι (-j-1), X.pair a x = 0 :=
  ⟨hx.dual, (hx.mixed ι).dual_mem_iff (hx.dual.mixed ι).toHasWeightFiltration⟩

/-- The spectrum `X.weightSet ι` used in the splitting assertions really
accounts for every simple constituent, including if weights are defined as
reals. -/
theorem constituent_weight (h : X.Geometric) (hs : Y.Simple)
    (sub : Y.IsSubquotient X) (ι : QpBar p ≃+* ℂ) :
    ∃ j ∈ X.weightSet ι, Y.HasWeight ι j ∧
      ∀ w : ℝ, (∀ᶠ v : FinPlace F in cofinite, ∀ z ∈ Y.gFrobRoots v,
        ‖ι z‖ = (v.q : ℝ) ^ (w / 2)) ↔ w = j := by
  obtain ⟨j,w⟩ := (h.of_subquotient sub).simple_weight hs ι
  exact ⟨j,⟨Y,hs,sub,w⟩,w,w.real_eq hs.dim_pos⟩

end
end OAI.NumberTheory.Langlands.BlochKato.Mixed
