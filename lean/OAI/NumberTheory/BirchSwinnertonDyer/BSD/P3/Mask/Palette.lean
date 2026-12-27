module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Travel

/-!
# Simultaneous split in disjoint directions

Patterns of directions tightened. The projection for j retains
the pattern missing j and kills the tightening at j.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 Probe

variable {R : Realization} {A : Finset ℝ} {U : R.sat.C} {ι : Type} [Fintype ι]

def tint (R : Realization) (i : ℝ) (c : Compass) : Desk :=
  ⟨i,R.ref,by simpa using R.b_pos,c⟩

structure Palette (R : Realization) (A : Finset ℝ) (ι : Type) [Fintype ι] where
  i : ℝ
  inactive : i ∉ A
  c : ι → Compass
  apart : ∀ ⦃j k⦄, j ≠ k → ∀ a, (c j).left a = 0 ∨ (c k).left a = 0
  w : ι → ℝ
  nn : ∀ j, 0 ≤ w j
  total : ∑ j, w j = 1

namespace Palette
variable (p : Palette R A ι) {D E : R.Rect} {x y : G R U}

abbrev desk (j) := tint R p.i (p.c j)

theorem scene (j) : Scene R (p.desk j) A .base := ⟨p.inactive,rfl,fun _ _ => rfl⟩

def depth (j) := (R.b * p.w j) • (p.c j).left

theorem nonneg (j) : 0 ≤ p.depth j :=
  smul_nonneg (mul_nonneg R.b_pos.le (p.nn j)) (p.c j).left_nonneg

def pole (s : Finset ι) : Pole := R.ref - ∑ j ∈ s, p.depth j

@[simp] theorem pole_empty : p.pole ∅ = R.ref := by simp [pole]

theorem width : (p.pole .univ).width = 0 := by
  simp [pole,depth,Pole.width_sum,← Finset.mul_sum,p.total]

theorem anti : Antitone p.pole :=
  fun _ _ h => sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg h
    (fun j _ _ => p.nonneg j)) _

theorem le_ref (s) : p.pole s ≤ R.ref := (p.anti (Finset.empty_subset s)).trans_eq p.pole_empty

theorem sup {s : Finset ι} {j} (h : j ∉ s) :
    p.pole s ⊔ p.pole {j} = R.ref := by
  refine le_antisymm (sup_le (p.le_ref _) (p.le_ref _)) (fun a => ?_)
  rw [Pole.sup_apply]
  by_cases g : (p.c j).left a = 0
  · exact le_sup_of_le_right (by simp [pole,depth,g])
  · refine le_sup_of_le_left ?_
    rw [pole,Pole.sub_apply,Pole.sum_apply,Finset.sum_eq_zero,sub_zero]
    intro k hk
    have z : (p.c k).left a = 0 :=
      (p.apart (ne_of_mem_of_not_mem hk h) a).resolve_right g
    simp [depth,z]

theorem inf [DecidableEq ι] {s : Finset ι} {j} (h : j ∉ s) :
    p.pole s ⊓ p.pole {j} = p.pole (insert j s) := by
  have e := inf_add_sup (p.pole s) (p.pole {j})
  rw [p.sup h] at e
  apply add_right_cancel (b:=R.ref)
  rw [e,pole,pole,pole,Finset.sum_insert h,Finset.sum_singleton]
  abel

def cut (D : R.Rect) (s) := D.update p.i (p.pole s)

theorem empty (h : On A .base D) : p.cut D ∅ = D := by
  have e : D p.i = R.ref := h p.i p.inactive
  rw [cut,p.pole_empty.trans e.symm,Box.update_eq_self]

theorem mono (h : D ≤ E) {s t} (k : s ⊆ t) : p.cut D t ≤ p.cut E s :=
  Box.update_le_update h p.i (p.anti k)

theorem le (h : On A .base D) (s) : p.cut D s ≤ D :=
  (p.mono le_rfl (Finset.empty_subset s)).trans_eq (p.empty h)

theorem single (D) (j) : p.cut D {j} = (p.desk j).high D (p.w j) := by
  simp [cut,pole,depth,desk,tint,Desk.high,Compass.high]

theorem vanish (hx : through .base x) (h : ∀ j, through (p.cut .base {j}) x) : x = 0 := by
  classical
  have k (s) : through (p.cut .base s) x := by
    induction s using Finset.induction_on with
    | empty => rwa [p.empty (.refl _ _)]
    | @insert j s hj ih =>
      refine (ih.inf (h j)).mono fun i => ?_
      by_cases e : i = p.i <;> simp [cut,e,p.inf hj]
  let d := p.pole .univ
  have w : Box.UnarySplit d d d := ⟨sup_idem _,by rw [inf_idem]; exact p.width⟩
  let z := (Z R (p.cut .base .univ)).part.zero (U:=U)
  apply ((sp R).split (w.update .base p.i) (k .univ)).unique
  · exact ⟨k _,by rw [sub_self]; exact z⟩
  · exact ⟨z,by rw [sub_zero]; exact k _⟩

open Classical
variable (j : ι)

abbrev kept := p.cut (.base : R.Rect) (Finset.univ.erase j)
abbrev hidden := p.cut (.base : R.Rect) {j}

theorem fork : Fork A p.i (.base : R.Rect) (p.kept j) (p.hidden j) := by
  have t : Box.UnarySplit (p.pole ∅) (p.pole (Finset.univ.erase j)) (p.pole {j}) :=
    ⟨(p.sup (by simp)).trans p.pole_empty.symm, by
      rw [p.inf (by simp), Finset.insert_erase (Finset.mem_univ _)]
      exact p.width⟩
  refine ⟨?_,p.inactive⟩
  have k : Box.Split p.i (p.cut .base ∅) (p.kept j) (p.hidden j) := t.update .base p.i
  rwa [p.empty (.refl _ _)] at k

def op (U) : Op R A U .base .base :=
  (p.fork j).op U ≫ ascend A U (p.fork j).split.left

def proj (x : G R U) := run (p.op j U) (𝟙 U) x

theorem spec (hx : through .base x) :
    through (p.kept j) (p.proj j x) ∧ through (p.hidden j) (x - p.proj j x) := by
  have t := (p.fork j).run_here (𝟙 U) hx
  unfold proj op
  rw [run_comp,run_ascend _ (.refl _ _) t.1]
  exact t

theorem fit (hx : through .base x) : through .base (p.proj j x) :=
  (p.spec j hx).1.mono (p.le (.refl _ _) _)

theorem through_other (hx : through .base x) {k} (h : k ≠ j) :
    through (p.cut .base {k}) (p.proj j x) :=
  (p.spec j hx).1.mono (p.mono le_rfl (by simp [h]))

theorem congr (hx : through .base x) (hy : through .base y)
    (h : through (p.cut .base {j}) (x-y)) :
    p.proj j x = p.proj j y := by
  apply ((sp R).split (p.fork j).split hx).unique (p.spec j hx)
  exact ⟨(p.spec j hy).1, by simpa using h.add (p.spec j hy).2⟩

theorem proj_eq_zero (hx : through .base x) (e : p.w j = 0) : p.proj j x = 0 := by
  apply ((sp R).split (p.fork j).split hx).unique (p.spec j hx)
  exact ⟨(Z ..).part.zero, by rwa [sub_zero,hidden,p.single,e,Desk.high_zero,(p.scene j).here]⟩

theorem sum (hx : through .base x) : ∑ j, p.proj j x = x := by
  symm; apply sub_eq_zero.mp
  apply p.vanish
  · exact (Z ..).isGroup_part.sub hx
      (((Z ..).isGroup_part.subgroup U).sum_mem (fun _ _ => p.fit _ hx))
  · intro j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_add_eq_sub_sub]
    exact (Z ..).isGroup_part.sub (p.spec j hx).2
      (((Z ..).isGroup_part.subgroup U).sum_mem (fun _ h =>
        p.through_other _ hx (Finset.mem_erase.mp h).1.symm))

variable {N : Target R U} {α t : ℝ} {z w : L R U}

theorem pass (h : Pass A N α x) : Pass A N α (p.proj j x) :=
  h.advance ((good_one ((p.fork j).carries U)).comp
    (good_one (carries_ascend _ _ (p.fork j).split.left))) (by simp)

theorem loc_split [Nonempty ι] (h : Pass A N α (cls z)) :
    Loc fun {V} a => ∃ y : ι → L R V, (∑ j : ι, y j) = pull a z ∧
      ∀ j, Pass A (N.res a) α (cls (y j)) ∧
        ∀ k, k ≠ j → through ((p.desk k).high .base (p.w k)) (cls (y j)) := by
  refine (Loc.all fun j => loc_cls (p.proj j (cls z))).mono fun a l => ?_
  have e : ∑ j, (G R).res a (p.proj j (cls z)) = cls (pull a z) := by
    rw [← PreAb.res_sum,p.sum h.fit,res_cls]
  obtain ⟨y,s,r⟩ := exists_correct e l
  refine ⟨y,s,fun j => ?_⟩
  rw [r]
  exact ⟨(p.pass j h).res a, fun k g => by
    rw [← p.single]; exact (p.through_other j h.fit g).res a⟩

theorem tooth [R.World] {u} (hp : 0 < p.w j) (hs : p.w j < u) (hq : u < 1)
    (hz : through ((p.desk j).high .base u) (cls z)) (h : Pass A N α (cls w))
    (g : α ≤ (1-p.w j/u) * t) :
    Pass A N t (p.proj j (cls (z*w))) := by
  have k := h.strict (p.scene j) hp hs hq hz g
  have u0 := (hp.trans hs).le
  have f := (hz.mono (((p.desk j).high_le _ u0).trans_eq (p.scene j).here)).mul h.fit
  rw [p.congr j f k.fit]
  · exact p.pass j k
  · have f' := (p.scene j).fits (.refl _ _) f
    rw [p.single,pr,(sp R).project_low _ _ f']
    exact ((sp R).lowCut_spec hp.le (hs.trans hq).le f').2

end Palette
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
