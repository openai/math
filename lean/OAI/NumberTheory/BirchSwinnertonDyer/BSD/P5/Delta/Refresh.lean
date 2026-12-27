module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Refill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.CompletionPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DepthCat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Biproduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.P3DepthGeom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Advance

/-!
# Pushing away from shallow depths

To compare the paired recurrence with its formal completion, apply
`tailDouble_hood`. Here we verify its uniform tail-doubling hypothesis
from the geometry of the recurrence words and the actual depth
movement at a single step.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Delta
noncomputable section

open Depth P3.Paired P4 Rope _root_.CategoryTheory CategoryTheory

variable {C O : Type*} [Category C] [Preadditive C]

namespace Push

variable {X Y Z : DSeq C} {A A' : Mat X Y} {B : Mat Y Z} {d d' c c' : ℝ}

lemma of_nondec (h : A.Nondec) : Push 0 0 A := by
  intro i j he
  rw [Real.exp_zero,one_mul,add_zero]
  exact_mod_cast h he

lemma weaken (h : Push d c A) (hl : c ≤ c') : Push d c' A :=
  fun i j he => (h i j he).trans (add_le_add le_rfl hl)

lemma mono (h : Push d c A) (hX : X.Nonneg) (hl : d' ≤ d) : Push d' c A :=
  fun i j he => le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hl)
    (by exact_mod_cast hX j)) (h i j he)

lemma zero : Push d c (0 : Mat X Y) := fun _ _ he => (he rfl).elim

lemma id (X : DSeq C) : Push 0 0 (Mat.id X) := of_nondec (.id _)

lemma neg (h : Push d c A) : Push d c (-A) := by simpa [Push] using h

lemma add (h : Push d c A) (h' : Push d c A') : Push d c (A + A') := by
  intro i j he
  by_cases e : A i j = 0
  · simp only [Mat.add_apply,e,zero_add] at he
    exact h' i j he
  · exact h i j e

lemma sum {ι : Type*} (s : Finset ι) {f : ι → Mat X Y}
    (h : ∀ i, Push d c (f i)) : Push d c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (h a).add ih

lemma rowFinite (h : Push d c A) (hX : X.Nonneg) : A.RowFinite := by
  apply Mat.rowFinite_of_bounded
  intro i
  obtain ⟨n,hn⟩ := exists_nat_gt ((Y.d i + c) / Real.exp d)
  refine ⟨n, fun j he => ?_⟩
  have hle := ((le_div_iff₀' (Real.exp_pos _)).mpr (h i j he)).trans hn.le
  have : X.d j ≤ n := by exact_mod_cast hle
  have := hX j
  omega

lemma tailDouble (h : Push d c A) (hd : 2 ≤ d)
    (n : ℕ) (hn : c ≤ n) : TailDouble n A := by
  intro i j he hj
  have h₁ : (n : ℝ) ≤ X.d j := by exact_mod_cast hj.le
  have h₂ : 3 ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
  have h₃ : 2 * (X.d j : ℝ) ≤ Y.d i := by
    linarith [mul_le_mul_of_nonneg_right h₂ ((Nat.cast_nonneg _).trans h₁), h i j he]
  exact_mod_cast h₃

lemma comp [∀ a b : C, TopologicalSpace (a ⟶ b)]
    (h : Push d c A) (h' : Push d' c' B) :
    Push (d+d') (c' + Real.exp d' * c) (A.comp B) := by
  intro i j he
  obtain ⟨k,ha,hb⟩ := Mat.exists_of_comp_ne_zero he
  rw [add_comm d, Real.exp_add, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (h _ _ ha) (Real.exp_pos _).le).trans ?_
  rw [mul_add, ← add_assoc]
  exact add_le_add (h' _ _ hb) le_rfl

end Push

variable [∀ a b : C, TopologicalSpace (a ⟶ b)]
    {S : MatSystem C O} [S.Law] {P : Config}

/-- Conditions on the lanes of the recurrence. -/
structure Firm {X : Sys P S.Cat} {R : ℤ → S.Cat} (L : Lines X R) : Prop where
  nonneg (n) : (R n).seq.Nonneg
  give (n i) : Push 0 0 (L.give n i).mat
  take (n i) : Push 0 0 (L.take n i).mat


section
variable {X : Sys P S.Cat} {a b : Test P}

private lemma leaf (e : Step P a b) (ne : a.center ≠ b.center) : b.Leaf a.center := by
  cases e with
  | arr e => exact ⟨e.1 a.mem,ne⟩
  | cut => exact (ne rfl).elim
  | inv _ e => exact (ne e.center.symm).elim
  | direct _ e => exact (ne e.center).elim
  | branch _ _ _ e => exact (ne e.center).elim

namespace Chute
variable {W : Set P3.Stars.Window} {c : ℝ}
    (h : Chute X W c) (hc : 0 ≤ c)
include h hc

lemma word (w : Word (Step P) a b)
    (hw : w.On (fun t => t.Windows W))
    (hm : w.All (fun e => -0.1 ≤ e.lo))
    (hs : w.weight Step.slow ≤ 1) :
    Push (w.weight Step.lo)
      (Real.exp (w.weight Step.lo + 1) * c * (w.weight Step.changes : ℕ))
      (w.eval X.val).mat := by
  induction w with
  | nil =>
    simp only [Word.weight,Word.eval,Nat.cast_zero,mul_zero]
    exact Push.id _
  | snoc p e ih =>
    have lo : 0 ≤ (p.snoc e).weight Step.lo + 1 :=
      (weight_lo_add_slow_nonneg _ hm).trans (add_le_add le_rfl (by exact_mod_cast hs))
    rw [Word.weight] at hs lo
    specialize ih hw.1 hm.1 (by omega)
    simp only [Word.weight,Word.eval,Nat.cast_add]
    refine (ih.comp (h e (fun ne => hw.2 _ (leaf e ne)))).weaken ?_
    rw [mul_add, add_comm (c * _)]
    apply add_le_add
    · rw [add_comm (p.weight Step.lo) e.lo, add_assoc, Real.exp_add e.lo,
        ← mul_assoc, ← mul_assoc]
    · exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hc (Real.one_le_exp lo)) (by positivity)

lemma eval {p : Expr (Step P) a b} {d D : ℝ} {l N}
    (hx : (X.obj a).seq.Nonneg) (hp : p.All (GoodWord W l N 1 d D)) :
    Push d (Real.exp (D+1) * c * ((D+4.1)/4)) (X.eval p).mat := by
  unfold Sys.eval
  induction p using Multiset.induction_on with
  | empty => rw [Expr.eval_zero]; exact Push.zero
  | cons x p ih =>
    rw [Expr.eval_cons]
    rw [Expr.all_cons] at hp
    rw [MatSystem.mat_add]
    refine Push.add ?_ (ih hp.2)
    have g := hp.1
    have lo := (weight_lo_le_hi _).trans g.hi
    have bound := g.changes_bound
    rw [Nat.cast_one, mul_one] at bound
    have k : _ ≤ Real.exp (D+1) * c * ((D+4.1)/4) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (add_le_add lo le_rfl)) hc)
        ((le_div_iff₀' (by norm_num)).mpr bound) (by positivity) (by positivity)
    have w := ((h.word hc _ g.windows g.stable_lo g.slow).weaken k).mono hx g.lo
    cases x.1
    · exact w.neg
    · exact w

end Chute

namespace Pushes
variable (h : Pushes X)
include h

lemma rowFinite (e : Step P a b) : (X.step e).mat.RowFinite :=
  let ⟨_,_,g⟩ := h.chute _ (Set.finite_singleton (b.wind a.center))
  (g e (fun _ => rfl)).rowFinite (h.nonneg _)

/-- Uniform loss bound in all degrees and blocks. -/
lemma blocks {s : Script P} (hq : s.Quality)
    {R : ℤ → S.Cat} {L : Lines X R} (hf : Firm L) :
    ∃ c, ∀ t n, Push (P.lo - 0.1) c ((s.perturbation L).get t n).mat := by
  obtain ⟨_,_,hw,fine⟩ := hq 0
  obtain ⟨c,hc,g⟩ := h.chute _ hw
  set D := 6 * P.T + 0.1
  refine ⟨Real.exp (D+1) * c * ((D+4.1)/4), fun t n => ?_⟩
  rw [Script.perturbation_get, MatSystem.mat_sum]
  refine Push.sum _ (fun i => ?_)
  rw [MatSystem.mat_sum]
  refine Push.sum _ (fun j => ?_)
  have delta := g.eval hc (h.nonneg _) (fine.delta t n i j).all
  simpa only [Sys.run,MatSystem.mat_comp,add_zero,zero_add,mul_zero,Real.exp_zero,one_mul] using
    (hf.take n i).comp (delta.comp (hf.give _ _))

end Pushes
end

/-! ### Row-finite lift -/

namespace Pushes

variable {X : Sys P S.Cat} (h : Pushes X)
    (hc : ∀ a s, (X.cut a s).mat.RowFinite)

/-- Lift a system to the row-finite category. We separately assume row
finiteness of cuts; this is only to handle the junk values outside the
sector domain, ensuring a definitional equality when we forget back. -/
@[instance_reducible] def lift : Sys P S.rf.Cat where
  obj a := ⟨(X.obj a).out⟩
  arr e := ⟨_,(X.arr e).good,h.rowFinite (.arr e)⟩
  cut a s := ⟨_,(X.cut a s).good,hc a s⟩
  inv e := ⟨_,(X.inv e).good,h.rowFinite (.inv _ e)⟩
  direct e := ⟨_,(X.direct e).good,h.rowFinite (.direct _ e)⟩
  branch e := ⟨_,(X.branch e).good,h.rowFinite (.branch _ _ _ e)⟩

lemma lift_forget : (h.lift hc).map S.rfForget = X := rfl

lemma lift_step {a b} (e : Step P a b) :
    ((h.lift hc).step e).mat = (X.step e).mat := by cases e <;> rfl

lemma lift_pushes : Pushes (h.lift hc) where
  nonneg := h.nonneg
  chute W hw := by
    obtain ⟨c, hc', g⟩ := h.chute W hw
    exact ⟨c, hc', fun e w => by rw [lift_step]; exact g e w⟩

private lemma lift_eq {X Y : S.rf.Cat} {f g : X ⟶ Y}
    (e : S.rfForget.map f = S.rfForget.map g) : f = g :=
  S.rfForget.map_injective e

lemma lift_laws (l : X.Laws) : (h.lift hc).Laws where
  arr_refl a := by apply lift_eq; exact l.arr_refl a
  arr_trans u v := by apply lift_eq; exact l.arr_trans u v
  cut_empty a := by apply lift_eq; exact l.cut_empty a
  cut_univ a := by apply lift_eq; exact l.cut_univ a
  cut_inter hs ht := by apply lift_eq; exact l.cut_inter hs ht
  cut_compl hs := by apply lift_eq; exact l.cut_compl hs
  support hs hd := by apply lift_eq; exact l.support hs hd
  arr_cut u _ hs := by apply lift_eq; exact l.arr_cut u hs
  arr_inv u := by apply lift_eq; exact l.arr_inv u
  inv_arr u := by apply lift_eq; exact l.inv_arr u
  section_direct u := by apply lift_eq; exact l.section_direct u
  direct_arr u v f g hc := by apply lift_eq; exact l.direct_arr u v f g hc
  direct_cut u _ hs := by apply lift_eq; exact l.direct_cut u hs
  direct_comm u v f g := by apply lift_eq; exact l.direct_comm u v f g
  branch_cut u _ hs := by apply lift_eq; exact l.branch_cut u hs
  arr_branch u f g gr face center v sh hw := by apply lift_eq; exact l.arr_branch u f g gr face center v sh hw

lemma lift_split
    (hs : ∀ {a b : Test P} (e : a.Shrink b),
      ∃ f : X.obj b ⟶ X.obj a, f.mat.RowFinite ∧ f ≫ X.arr e.le = 𝟙 _) :
    (h.lift hc).Split := by
  intro a b e
  obtain ⟨f,hf,he⟩ := hs e
  exact ⟨⟨⟨_,f.good,hf⟩,by apply lift_eq; exact he⟩⟩

def liftEnd (f : X ⟶ X) (hf : ∀ a, (f.app a).mat.RowFinite) :
    h.lift hc ⟶ h.lift hc where
  app a := ⟨_,(f.app a).good,hf a⟩
  naturality e := by
    apply lift_eq
    have := f.naturality e
    cases e <;> exact this

end Pushes

end
end BSD.P5.Delta

/-!
# Analytic depth renewal

For the raw recurrence on a star system of analytic depth propagators,
assume the stars have nonnegative shape, all steps actually push depth as
specified by their minimum advance, and shrink splits row-finitely.
We can then form the recurrence in the row-finite category and compare,
after realization, with the completion. The raw lanes also use
nonnegative shapes, via the disjoint-union implementation of sums.
-/


namespace BSD.P5.Delta
noncomputable section

open Depth _root_.CategoryTheory CategoryTheory Limits P3.Paired P4.Rope

universe w

variable {C : Type*} [Category C] [Preadditive C]

lemma levelId_preMask (X : DSeq C) (n : ℕ) : (Mat.preMask X n).LevelId := by
  intro y x
  by_cases e : y = x
  · subst y
    rw [Mat.preMask,Mat.diag_self]
    split
    · exact .inr ⟨rfl,rfl,rfl⟩
    · exact .inl rfl
  · exact .inl (Mat.diag_ne _ e)

lemma level_nondec {X Y : DSeq C} {A : Mat X Y} (h : A.LevelId) : A.Nondec :=
  fun i j he => ((h i j).resolve_left he).1.le

lemma level_rf {X Y : DSeq C} {A : Mat X Y} (h : A.LevelId) : A.RowFinite :=
  A.rowFinite_of_bounded fun i => ⟨(Y.d i).natAbs,fun j he => by
    rw [((h i j).resolve_left he).1]⟩

variable [∀ a b : C, TopologicalSpace (a ⟶ b)]
    {R : Type} [AddCommMonoid R] [SemilatticeSup R]
    (S : WSys.{w} C R) [S.Law]

private lemma level : S.dmat.GoodLevelId := by
  intro X Y A h
  refine ⟨Label.basic,0,DWt.of_partial_id (.const ..) (.const ..) (.const ..) ?_⟩
  exact fun _ i j => (h i j).imp_right fun ⟨hd,e⟩ => ⟨by simp; exact hd.le,e⟩

lemma levelRf : S.dmat.rf.GoodLevelId :=
  fun h => ⟨level S h, level_rf h⟩

lemma preMask_good (X : DSeq C) (n : ℕ) : S.dmat.good (Mat.preMask X n) :=
  level S (levelId_preMask _ _)

abbrev RF := S.dmat.rf.Cat

variable [IsTopCat C]
-- Specialized to give discrimination tree index after the concrete unfolding of `rf`.
instance : S.dmat.rf.Law := MatSystem.instLawRf _

lemma hasDoubleGeom [Subsingleton R] : HasDoubleGeom S.dmat :=
  fun _ _ _ h => IsPropagator.geom_double h

/-- Prefix system on row-finite propagators. -/
abbrev scan : PrefixSystem (RF S) :=
  S.dmat.prefixRF (preMask_good S)

section Lines

variable {S} {P : Config} (X : Sys P (RF S))

abbrev nodes (n : ℤ) (i : Center n) : DSeq C := (X.cell 0 n i).seq

abbrev row (n : ℤ) : RF S := ⟨DSeq.sigma (nodes X n)⟩

@[instance_reducible]
def array : Lines X (row X) where
  give n i := ⟨_, levelRf _ (Mat.levelId_inj (nodes X n) i)⟩
  take n i := ⟨_, levelRf _ (Mat.levelId_proj (nodes X n) i)⟩

lemma arrayWhole : (array X).Whole where
  self n i := MatSystem.hom_ext (Mat.inj_proj_self (nodes X n) i)
  off {n} _ _ h := MatSystem.hom_ext (Mat.inj_proj_ne (nodes X n) h)
  total n := by
    apply MatSystem.hom_ext
    rw [MatSystem.mat_sum]
    exact Mat.proj_inj_sum (nodes X n)

lemma arrayFirm (h : Pushes X) : Firm (array X) where
  nonneg _ := fun j => h.nonneg _ j.2
  give n i := .of_nondec (level_nondec (Mat.levelId_inj (nodes X n) i))
  take n i := .of_nondec (level_nondec (Mat.levelId_proj (nodes X n) i))

lemma exists_firm_raw (h : Pushes X) {s : Script P} (hs : s.Sound X) :
    ∃ x : s.Raw X, Firm x.lines :=
  ⟨hs.rawOn (arrayWhole X),arrayFirm X h⟩

end Lines

variable {S} {P : Config} {X : Sys P (RF S)}
    {D : Type*} [Category D] [Abelian D] [HasLimitsOfShape ℕᵒᵖ D]

/-- Every sufficiently deep cut works in every degree (even before additive
realization). `PrefixSystem.Hood` gives tail preservation and invertible
modified pivots; in particular `exists_cap`, `contract`, `IsCap.across` give
the common quotient and contractions of tails upon realization. -/
lemma eventually_hood [Subsingleton R]
    (h : Pushes X) {s : Script P} (hq : s.Quality)
    {Y : Pair (RF S) ℤ} {L : Lines X Y.R} (hf : Firm L) (hr : s.Realizes Y L) :
    ∀ᶠ n in Filter.atTop, (scan S).Hood Y n := by
  obtain ⟨c,b⟩ := h.blocks hq hf
  obtain ⟨k,hk⟩ := exists_nat_gt c
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  refine tailDouble_hood _ _ (hasDoubleGeom S) Y hf.nonneg n (fun t i => ?_)
  rw [hr.blocks, Script.blocks, sub_add_cancel_left, Blocks.neg_get]
  exact (b t i).neg.tailDouble (by linarith [P.min_le]) n (hk.le.trans (by exact_mod_cast hn))

/-- Replacing realization by completed realization preserves the paired
cohomology. -/
lemma quasiIso_scan [Subsingleton R] (F : RF S ⥤ D) [F.Additive]
    (h : Pushes X) {s : Script P} (hq : s.Quality)
    {Y : Pair (RF S) ℤ} {L : Lines X Y.R} (hf : Firm L) (hr : s.Realizes Y L) :
    QuasiIso ((Pair.complexFunctor D ℤ).map
      ((Pair.mapNatTrans ℤ ((scan S).comparison F)).app Y)) := by
  obtain ⟨_, g⟩ := (eventually_hood h hq hf hr).exists
  exact g.quasiIso_across F

end
end BSD.P5.Delta

end OAI.NumberTheory.BirchSwinnertonDyer
