module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.QCheck
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# The section test: a criterion for purity by a class resolving a section
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}


abbrev gUnit (X : Space k) := G.cl Set.univ (QC.unit X)

/-- The value test for a resolvent, at one base. -/
def TestsAt (i : T ⟶ Y) {s : Set Y.Pt} (x : WK s) : Prop :=
  capDev i s x (gUnit Y) = gUnit T

/-- A universal resolvent for a section. -/
def Resolvent (f : Y ⟶ X) (i : X ⟶ Y) {s : Set Y.Pt} (x : WK s) : Prop :=
  ∀ ⦃T U : Space k⦄ [QP T] [QP U] ⦃u : T ⟶ X⦄ ⦃v : U ⟶ Y⦄
    ⦃g : U ⟶ T⦄, IsPullback v g f u →
    ∀ ⦃j : T ⟶ U⦄, IsPullback u j i v → j ≫ g = 𝟙 T →
    TestsAt j (WK.pull v .rfl x)

variable [GBasic k]
variable [QP Y] [QP T] [QP U] [QP X]

lemma pull_gUnit {f : U ⟶ T} (hf : Flat f) :
    G.pull f _ _ (gUnit T) = gUnit U :=
  G.pull_cl hf (Set.subset_univ _) (unit_coh T)


variable [ChowBM k]

variable (k) in
/-- Smooth localization inputs for the section test. -/
class WindowAPI : Prop where
  shrink {T : Space k} [QP T] {n} (h : Whole T n) :
    ∃ (U : Space k) (_ : QP U) (j : U ⟶ T),
      Flat j ∧ FibersPureDim j 0 ∧ Whole U n ∧ Smooth (toPt U)
  window {T Y : Space k} [QP T] [QP Y] {n} (ht : Whole T n) (hs : Smooth (toPt T))
    {g : Y ⟶ T} (hg : Smooth g) {d} (hd : FibersPureDim g d) (i : T ⟶ Y) :
    ∃ (X : Space k) (_ : QP X) (U : Space k) (_ : QP U)
      (a : X ⟶ Y) (b : U ⟶ T) (j : U ⟶ X),
      IsPullback b j i a ∧ Flat a ∧ FibersPureDim a 0 ∧
      Whole U n ∧ topClass X (n + d) = rrClass X

variable [ChowField k] [BMLibrary k] [Biv (Space k)] [QOps k]
variable [GPushAPI k] [CapAPI k]

lemma TestsAt.act {i : T ⟶ Y} {s} (hi : Holds i s)
    {x : WK s} (h : TestsAt i x)
    {a : X ⟶ Y} {b : U ⟶ T} {j : U ⟶ X} (sq : IsPullback b j i a) (ha : Flat a) :
    (qCharge i s x).act sq (rrClass X) = rrClass U := by
  change (qCharge i s x).act sq (G.rr X (gUnit X)) = G.rr U (gUnit U)
  rw [hi.qCharge_act _ _ rfl, ← pull_gUnit ha,
    hi.capDev_pull (hi.base sq) sq ha, h, pull_gUnit (ha.base sq.flip)]

variable [Refinement k] [SoberAPI k] [GLengthAPI k] [WindowAPI k]
variable [HomogeneousSeeds (Space k)]

lemma TestsAt.top {i : T ⟶ Y} {s} (hi : Holds i s)
    {x : WK s} (h : TestsAt i x)
    {n} (ht : Whole T n) (hs : Smooth (toPt T))
    {g : Y ⟶ T} (hg : Smooth g) {d} (hd : FibersPureDim g d) :
    ((qCharge i s x).part d).eval (topClass Y (n+d)) = topClass T n := by
  have ri := BMLaws.rep_good i
  obtain ⟨c,hc⟩ := ht.span (z := ((qCharge i s x).part d).eval (topClass Y (n+d))) (by
    simpa using! (qCharge i s x).part_degree ri d (.id_horiz i) (top_grade Y (n+d)))
  rw [hc]
  obtain ⟨X,_,U,_,a,b,j,sq,ha,hd',hu,e⟩ := WindowAPI.window ht hs hg hd i
  have hy : Bounded Y (n+d) :=
    fun y => (hd.iDim_le y).trans (by gcongr; exact ht.bound _)
  suffices c = 1 by rw [this, one_smul]
  apply smul_left_injective ℚ hu.top_ne
  have w := ((qCharge i s x).part d).exchange (qFlat a 0) sq (topClass Y (n+d))
  rw [hc, qFlat_top a ha hd' hy, Nat.cast_zero, add_zero,
    Op.part_action _ ri _ _ (top_grade ..), add_sub_cancel_right, e, h.act hi sq ha,
    map_smul, ← Op.base_eval, qFlat_base ha hd', qFlat_top b (ha.base sq.flip)
      (hd'.base sq.flip) ht.bound, Nat.cast_zero, add_zero] at w
  simp only [one_smul]; exact w.symm

variable [RedAPI k]

lemma Resolvent.split {f : Y ⟶ X} {i : X ⟶ Y} {s} (hi : Holds i s)
    {x : WK s} (h : Resolvent f i x) (e : i ≫ f = 𝟙 X)
    (hf : Smooth f) {d} (hd : FibersPureDim f d) :
    (qFlat f d).thenAs ((qCharge i s x).part d) e = Op.unit X := by
  have ri := BMLaws.rep_good i
  refine whole_id_ext_local ?_ (Op.unit_degree _) ?_
  · simpa using (qFlat_degree hf.flat hd).thenAs ((qCharge i s x).part_degree ri d) e
  intro T _ u n ht
  obtain ⟨S,_,a,ha,ha0,hs,hS⟩ := WindowAPI.shrink ht
  refine ⟨_,inferInstance,a,ha,ha0,hs,?_⟩
  obtain ⟨U,v,g,sq⟩ := obtain_pb f (a ≫ u)
  have := Refinement.pullback sq
  obtain ⟨j,hj,ej⟩ := sq.exists_lift ((a ≫ u) ≫ i) (𝟙 S)
    (by rw [Category.assoc,e,Category.comp_id,Category.id_comp])
  have t := IsPullback.of_bot (by rw [e,ej]; exact .id_vert _) hj.symm sq
  rw [Op.unit_act, Op.thenAs_act _ _ (BMLaws.rep_good f) ri sq t ej,
    ← Op.base_eval, ← Op.base_eval (qFlat _ _), qFlat_base hf.flat hd,
    qFlat_top _ (hf.flat.base sq) (hd.base sq) hs.bound,
    Op.part_base _ ri, hi.qCharge_base _ rfl]
  exact (h sq t ej).top (hi.base t) hs hS (hf.base sq) (hd.base sq)

variable (k) in
class ResolverAPI : Prop where
  resolver {X Y : Space k} [QP X] [QP Y] {f : Y ⟶ X} {i : X ⟶ Y}
    (hf : Smooth f) (e : i ≫ f = 𝟙 X) :
    ∃ (s : Set Y.Pt) (_ : Holds i s) (x : WK s), Resolvent f i x

lemma qFlat_strong [ResolverAPI k] {f : Y ⟶ X}
    (hf : Smooth f) {d} (hd : FibersPureDim f d) :
    (qFlat f d).Strong (-d) := by
  obtain ⟨U,v,g,sq⟩ := obtain_pb f f
  have := Refinement.pullback sq
  obtain ⟨j,hj,ej⟩ := sq.exists_lift (𝟙 Y) (𝟙 Y) rfl
  obtain ⟨s,hj',x,h⟩ := ResolverAPI.resolver (hf.base sq) ej
  refine Op.Strong.of_diagonal (BMLaws.rep_good f) (qFlat_degree hf.flat hd) sq hj ej
    (δ := (qCharge j s x).part d) ?_ ?_
  · rw [neg_neg]
    exact Op.part_degree _ (BMLaws.rep_good j) d
  · rw [qFlat_base hf.flat hd]
    exact h.split hj' ej (hf.base sq) (hd.base sq)

end ChowBuild
end OAI.NumberTheory.Langlands.AG
