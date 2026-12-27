module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mesh.Rewrite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank

/-!
# Height and index zero

Use the total-exponent filtration and completeness for high tails.
A strict embedding from suitable paint is an isomorphism onto the target
if the index vanishes window by window.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open Radial SharedCat
open scoped Classical ENNReal
universe v u
variable {I : Type}

namespace Mesh
open Shape
variable [Fintype I]
variable {C : Type u} [Category.{v} C] [Abelian C]
variable [SubobjectComplete C] [LengthInf C] {L : C}

variable (M : Mesh I L) {q r : Shape I} {Z Z' : Zone I} {x y : I → ℝ}
variable {i j : I} {a b s t u δ : ℝ}
variable {A B : Band}


lemma total_mono (h : x ≤ y) : total x ≤ total y := by
  rw [total_apply,total_apply]
  exact Finset.sum_le_sum (fun i _ => h i)

lemma total_rest (h : ∀ j, j ≠ i → x j ≤ y j) :
    total x - x i ≤ total y - y i := by
  rw [total_apply,total_apply,
    ← Finset.sum_erase_add _ x (Finset.mem_univ i),
    ← Finset.sum_erase_add _ y (Finset.mem_univ i),
    add_sub_cancel_right,add_sub_cancel_right]
  exact Finset.sum_le_sum fun j hj => h j (Finset.mem_erase.mp hj).1

lemma bdd_below (x : I → ℝ) (a : ℝ) :
    ((rays x).zone ⊓ (high total a)ᶜ).Bdd := by
  intro i
  refine ⟨x i,x i + a - total x,fun y hy => ⟨hy.1 i,?_⟩⟩
  have h : total y < a := lt_of_not_ge hy.2
  linarith [total_rest (x := x) (y := y) (i := i) (fun j _ => hy.1 j)]

def Retained (Z : Zone I) : Prop :=
  ∀ a, ∃ x, Z ⊓ high total a ≤ (rays x).zone

namespace Retained

lemma mono (h : Retained Z) (l : Z' ≤ Z) : Retained Z' :=
  fun a => (h a).imp fun _ k => (inf_le_inf l le_rfl).trans k

lemma box (q : Shape I) : Retained q.zone :=
  fun _ => ⟨q.lo,fun _ h => Shape.lo_le h.1⟩

lemma sup (h : Retained Z) (k : Retained Z') : Retained (Z ⊔ Z') := by
  intro a
  obtain ⟨x,l⟩ := h a
  obtain ⟨y,n⟩ := k a
  refine ⟨x ⊓ y,?_⟩
  rw [inf_sup_right]
  exact sup_le (l.trans (zone_mono (rays_anti inf_le_left)))
    (n.trans (zone_mono (rays_anti inf_le_right)))

lemma single (i : I)
    (h : ∀ j, j ≠ i → ∃ a b, ∀ x ∈ Z, x j ∈ Set.Ico a b) : Retained Z := by
  choose! x y k using h
  intro a
  refine ⟨Function.update x i (a - total y + y i), fun z hz => mem_rays.mpr fun j => ?_⟩
  by_cases e : j = i
  · rw [e,Function.update_self]
    have l : a ≤ total z := hz.2
    linarith [total_rest (x := z) (y := y) (i := i) (fun j d => (k j d z hz.1).2.le)]
  · rw [Function.update_of_ne e]
    exact (k j e z hz.1).1

lemma bdd (h : Retained Z) : (Z ⊓ slab total a b).Bdd := by
  obtain ⟨x,l⟩ := h a
  exact (bdd_below x b).mono (fun _ p => ⟨l ⟨p.1,p.2.1⟩,p.2.2⟩)

end Retained

def highPart (a : ℝ) := M.paint (high total a)

lemma highPart_anti : Antitone M.highPart :=
  fun _ _ h => M.paint_mono (high_anti _ h)

/-- Length of the height window in a subobject. -/
def win (S : Subobject L) (a b : ℝ) :=
  edefect (S ⊓ M.highPart a) (M.highPart b)

/-- A strict filtered embedding on S. -/
def Strict (S : Subobject L) (f : L ⟶ L) : Prop :=
  ∀ a, S ⊓ (M.highPart a).pull f = S ⊓ M.highPart a

open FM
variable {S T : Subobject L} {f : L ⟶ L}

lemma strict_iff :
    M.Strict S f ↔ ∀ u ∈ S, ∀ a, ap f u ∈ M.highPart a ↔ u ∈ M.highPart a := by
  simp only [Strict, FM.ext_iff, mem_inf, mem_pull, and_congr_right_iff]
  exact ⟨fun h _ k a => h a _ k,fun h a x k => h x k a⟩

namespace Strict
variable {M}

lemma mono (h : M.Strict S f) (l : T ≤ S) : M.Strict T f :=
  M.strict_iff.mpr fun u hu => M.strict_iff.mp h u (mem_of_le l hu)

lemma win_eq (h : M.Strict S f) (a b) : M.win (S.push f) a b = M.win S a b := by
  rw [win,win,← Subobject.push_inf_pull,h a,edefect_push,
    ← edefect_inf_of_le _ (show S ⊓ M.highPart a ≤ S from inf_le_left),h b,
    edefect_inf_of_le _ inf_le_left]

end Strict

lemma win_add (l : S ≤ T) (d : a ≤ b) :
    M.win T a b = M.win S a b + edefect (T ⊓ M.highPart a) (S ⊔ M.highPart b) := by
  let H := M.highPart a
  let K := M.highPart b
  have e : edefect (T ⊓ H) (S ⊔ K) = edefect (T ⊓ H) (K ⊔ S ⊓ H) := by
    rw [sup_comm S,← sup_inf_assoc_of_le _ (M.highPart_anti d),inf_comm (K ⊔ _),
      edefect_inf_of_le _ inf_le_right]
  rw [win,win,e,← edefect_sup, sup_eq_left.mpr (inf_le_inf l le_rfl)]

def riser (a : ℝ) (n : ℕ) := a + n
lemma le_riser (a n) : a ≤ riser a n := le_add_of_nonneg_right (Nat.cast_nonneg _)
lemma riser_mono (a) : Monotone (riser a) :=
  fun _ _ h => add_le_add le_rfl (Nat.cast_le.mpr h)
lemma riser_above (a b) : ∃ n, b < riser a n :=
  (exists_nat_gt (b-a)).imp fun _ => sub_lt_iff_lt_add'.mp

variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

lemma supp_high {u : El L} :
    (∀ᶠ x in M.cuts.supp u, a ≤ total x) ↔ u ∈ M.highPart a :=
  M.supp (s := high total a)

lemma high_test (b : ℝ) (h : ∀ a ≤ b, S ⊓ M.highPart a ≤ T) : S ≤ T :=
  M.orthants fun x =>
    (inf_le_inf le_rfl (M.box_paint (fun _ k => total_mono (mem_rays.mp k)) :
      M.box (rays x) ≤ M.highPart (total x))).trans
      ((inf_le_inf le_rfl (M.highPart_anti (min_le_left _ b))).trans (h _ (min_le_right ..)))

lemma high_sep (a : ℝ) : ⨅ n, M.highPart (riser a n) = ⊥ := by
  refine bot_unique ((M.paint_test _ (fun n => iInf_le _ n) ?_).trans M.paint_bot.le)
  intro x hx
  obtain ⟨n,k⟩ := riser_above a (total x)
  exact (k.not_ge (hx n)).elim

def fries (q : Shape I) (n : ℕ) :=
  ⨆ i ∈ q.active, M.box (q.back i ((n : ℝ)+1))

omit [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C] in
lemma fries_high (q : Shape I) (a : ℝ) :
    ∃ n, M.fries q n ≤ M.box q ⊓ M.highPart a := by
  obtain ⟨j,h⟩ := exists_nat_ge (a - total q.lo)
  refine ⟨j,iSup₂_le (fun i hi => ?_)⟩
  have b := Shape.back_le hi (by positivity : 0 ≤ (j : ℝ) + 1)
  refine le_inf (M.mono b) (M.box_paint ?_)
  intro y hy
  have l := Shape.lo_le (zone_mono b hy)
  have r : q.lo i + ((j:ℝ)+1) ≤ y i := (mem_zone_set.mp hy).1
  change a ≤ total y
  linarith [total_rest (i := i) (fun k _ => l k)]


lemma high_fries (q : Shape I) (n) :
    ∃ a, M.box q ⊓ M.highPart a ≤ M.fries q n := by
  let x := fun i => if i ∈ q.active then q.lo i + ((n:ℝ)+1) else q.lo i + (q i).width
  refine ⟨total x + 1,?_⟩
  rw [highPart, ← M.paint_zone,← M.paint_inf]
  refine (M.paint_mono (b := q.active.toFinset.sup
    (fun i => (q.back i ((n:ℝ)+1)).zone)) ?_).trans ?_
  · intro y hy
    have d : ¬ y ≤ x := fun h => (lt_add_one (total x)).not_ge
      (le_trans hy.2 (total_mono h))
    obtain ⟨i,e⟩ := not_forall.mp d
    by_cases hi : i ∈ q.active
    · refine Finset.le_sup (f := fun i => (q.back i ((n:ℝ)+1)).zone)
        (q.active.mem_toFinset.mpr hi) ?_
      rw [zone_back hi (by positivity)]
      refine ⟨hy.1, ?_⟩
      change q.lo i + ((n:ℝ)+1) ≤ y i
      simpa [x,hi] using (not_le.mp e).le
    exfalso
    obtain ⟨b,be⟩ := Span.seg_of_short hi
    have m := hy.1 i
    rw [be] at m
    apply e; simpa [x,hi,lo,be,Band.hi] using m.2.le
  · rw [M.paint_finset_sup]
    exact Finset.sup_le (fun i hi => le_iSup₂_of_le i (q.active.mem_toFinset.mp hi) M.paint_zone.le)

omit [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C] in
lemma fries_rays (x : I → ℝ) (n) : M.fries (rays x) n = M.tails x n := by
  simp [fries,tails]


lemma high_fill (x : I → ℝ) (a : ℝ) :
    Subobject.Fill (fun n => M.box (rays x) ⊓ M.highPart (riser a n)) := by
  refine (M.tails_fill x).cofinal (fun _ _ l =>
    inf_le_inf le_rfl (M.highPart_anti (riser_mono a l))) ?_ ?_
  · intro j
    obtain ⟨b,h⟩ := M.high_fries (rays x) j
    obtain ⟨n,k⟩ := riser_above a b
    rw [← fries_rays]
    exact ⟨n,(inf_le_inf le_rfl (M.highPart_anti k.le)).trans h⟩
  · intro n
    simpa only [fries_rays] using M.fries_high (rays x) (riser a n)

lemma win_paint (Z) (a b) :
    M.win (M.paint Z) a b = esize (M.paint (Z ⊓ slab total a b)) := by
  rw [win, highPart, highPart, ← paint_inf,
    M.paint_split _ (high total b), sup_comm, edefect_sup_of_le _
      (M.paint_mono inf_le_right), slab,sdiff_eq, ← inf_assoc]
  rw [← esize_inf_add_edefect _ (M.paint (high total b))]
  rw [((M.pair_disjoint _).symm.mono_left (M.paint_mono inf_le_right)).eq_bot,esize_bot,
    zero_add]

lemma win_pair (Z Z' : Zone I) (a b) :
    M.win (M.paint (Z ⊔ Z')) a b + M.win (M.paint (Z ⊓ Z')) a b =
      M.win (M.paint Z) a b + M.win (M.paint Z') a b := by
  let V := slab (total (ι := I)) a b
  have h : (Z ⊓ Z') ⊓ V = (Z ⊓ V) ⊓ (Z' ⊓ V) := by
    simp [inf_assoc]
  simp only [win_paint]
  rw [inf_sup_right,h, paint_sup,M.paint_inf (s := Z ⊓ V),add_comm,esize_inf_add_esize_sup]

lemma win_bot (a b) : M.win (M.paint ⊥) a b = 0 := by rw [win_paint]; simp

lemma win_union (d : Disjoint Z Z') (a b) :
    M.win (M.paint (Z ⊔ Z')) a b = M.win (M.paint Z) a b + M.win (M.paint Z') a b := by
  rw [← win_pair,d.eq_bot,win_bot,add_zero]

lemma win_finite (h : Retained Z) (a b) : M.win (M.paint Z) a b < ⊤ :=
  (M.win_paint ..).trans_lt (M.paint_finite h.bdd)

/-- A strict image of a retained region is closed. -/
theorem Strict.closed {M : Mesh I L} (h : M.Strict (M.paint Z) f) (r : Retained Z)
    (a : ℝ) (l : ∀ b, a ≤ b → S ≤ (M.paint Z).push f ⊔ M.highPart b) :
    S ≤ (M.paint Z).push f := by
  obtain ⟨x,rx⟩ := r a
  let D := M.paint Z
  let K n := M.highPart (riser a n)
  let U n := M.box (rays x) ⊓ K n
  let g := M.cuts.P Z ≫ f
  have ku : Antitone K := fun _ _ k => M.highPart_anti (riser_mono a k)
  have du : Antitone (fun n => D ⊔ U n) :=
    fun _ _ k => sup_le_sup le_rfl (inf_le_inf le_rfl (ku k))
  have du' (n) : D ⊓ K n ≤ U n :=
    le_inf ((inf_le_inf le_rfl (M.highPart_anti (le_riser a n))).trans
      (M.paint_inf.ge.trans ((M.paint_mono rx).trans M.paint_zone.le))) inf_le_right
  have test (n) (v) : v ∈ (K n).pull g ↔ ap (M.cuts.P Z) v ∈ K n := by
    rw [mem_pull, ap_comp]
    exact M.strict_iff.mp h _ (M.cut_mem Z v) _
  have ku' n : U n ≤ (K n).pull g :=
    inf_le_right.trans (FM.le_iff.mpr fun {v} hv => (test n v).mpr
      (M.supp.mp (M.cuts.ev_cut _ (M.supp.mpr hv))))
  have e n : (D ⊔ U n) ⊓ (K n).pull g = U n := by
    rw [sup_comm, sup_inf_assoc_of_le _ (ku' n)]
    refine sup_eq_left.mpr (le_trans ?_ (du' n))
    apply FM.le_iff.mpr
    intro v hv
    obtain ⟨vd,vp⟩ := mem_inf.mp hv
    exact mem_inf.mpr ⟨vd, by simpa only [M.cut_fixed.mpr vd] using (test n v).mp vp⟩
  have step n : S ≤ (D ⊔ U n).push g ⊔ K n := by
    unfold g
    rw [Subobject.push_comp]
    refine (l _ (le_riser a n)).trans (sup_le_sup (Subobject.push_mono _ ?_) le_rfl)
    exact (show D ≤ D.push (M.cuts.P Z) by unfold D; rw [push_paint_cut,inf_idem]).trans
      (Subobject.push_mono _ le_sup_left)
  have res := solve_fill g du ku e (M.high_fill x a) step
  unfold K g at res
  rw [high_sep, sup_bot_eq, Subobject.push_comp] at res
  exact res.trans (Subobject.push_mono _
    ((Subobject.push_le_image ..).trans M.image_cut.le))

/-- Index zero on all windows. -/
theorem index (r : Retained Z) (h : M.Strict (M.paint Z) f)
    (l : (M.paint Z).push f ≤ T)
    (bill : ∀ a b, M.win T a b = M.win (M.paint Z) a b) :
    (M.paint Z).push f = T := by
  refine le_antisymm l (M.high_test 0 fun a _ => h.closed r a fun b d => ?_)
  rw [← edefect_eq_zero, ← ENNReal.add_right_inj (M.win_finite r a b).ne, add_zero]
  exact (congrArg (· + _) (h.win_eq a b).symm).trans ((M.win_add l d).symm.trans (bill a b))

end Mesh
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
