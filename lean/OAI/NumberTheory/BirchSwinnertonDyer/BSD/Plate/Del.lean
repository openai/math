module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Color

/-! Wirtinger differentials, defined at the level of all forms as components
of the exterior differential. They always have pure bidegrees. They sum
to `d` on the good locus; see `Stage.Good.d_split`. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Function Module
open scoped Topology ContDiff

namespace BSD.Plate

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Scene X} {D : Scene Y}
    {x : X} {a b : C.Form} {f : X → Y} {c : D.Form}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {p q : ℤ}

namespace Scene


variable (C)

/-- The (1,0) differential. -/
def del : C.Form →ₗ[ℂ] C.Form :=
  C.leftTint.shift C.leftTint 1 C.d

/-- The (0,1) differential. -/
def delbar : C.Form →ₗ[ℂ] C.Form :=
  C.rightTint.shift C.rightTint 1 C.d

lemma opp_del : C.opp.del = C.delbar := rfl
lemma opp_delbar : C.opp.delbar = C.del := by erw [delbar,C.opp_rightTint]; rfl

lemma del_left (p a) : C.del (C.left p a) = C.left (p+1) (C.del a) :=
  C.leftTint.shift_part C.leftTint 1 C.d _ _

lemma left_del (p a) : C.left p (C.del a) = C.del (C.left (p-1) a) := by
  rw [del_left,sub_add_cancel]

lemma left_del_eq (p a) : C.left p (C.del a) = C.left p (C.d (C.left (p-1) a)) :=
  C.leftTint.part_shift ..

lemma del_of_left (h : C.Left p a) : C.del a = C.left (p+1) (C.d a) :=
  C.leftTint.shift_deg _ 1 C.d h

lemma Left.del {C : Scene X} {a} (h : C.Left p a) : C.Left (p+1) (C.del a) := by
  rw [left_iff, ← del_left,h.eq]

lemma del_part (p a) : C.del (C.part p a) = C.part (p+1) (C.del a) := by
  refine C.left_ext fun i => ?_
  rw [left_del_eq,left_part,Stage.d_part,left_part,
    left_part,left_del_eq]

lemma part_del (p a) : C.part p (C.del a) = C.del (C.part (p-1) a) := by
  rw [del_part,sub_add_cancel]
lemma delbar_right (p a) : C.delbar (C.right p a) = C.right (p+1) (C.delbar a) :=
  C.rightTint.shift_part C.rightTint 1 C.d _ _

lemma right_delbar (p a) : C.right p (C.delbar a) = C.delbar (C.right (p-1) a) := by
  rw [delbar_right,sub_add_cancel]

lemma right_delbar_eq (p a) : C.right p (C.delbar a) = C.right p (C.d (C.right (p-1) a)) :=
  C.rightTint.part_shift ..

lemma delbar_of_right (h : C.Right p a) : C.delbar a = C.right (p+1) (C.d a) :=
  C.rightTint.shift_deg _ 1 C.d h

lemma Right.delbar {C : Scene X} {a} (h : C.Right p a) : C.Right (p+1) (C.delbar a) := by
  rw [right_iff, ← delbar_right,h.eq]

lemma delbar_part (p a) : C.delbar (C.part p a) = C.part (p+1) (C.delbar a) := by
  refine C.right_ext fun i => ?_
  rw [right_delbar_eq,right_part,Stage.d_part,right_part,
    right_part,right_delbar_eq]

lemma part_delbar (p a) : C.part p (C.delbar a) = C.delbar (C.part (p-1) a) := by
  rw [delbar_part,sub_add_cancel]

lemma del_right (q a) : C.del (C.right q a) = C.right q (C.del a) := by
  simpa using C.bi.map_right_of_total C.bi C.del 1 0 C.del_left C.del_part q a

lemma delbar_left (p a) : C.delbar (C.left p a) = C.left p (C.delbar a) := by
  simpa using C.bi.swap.map_right_of_total C.bi.swap C.delbar 1 0 C.delbar_right C.delbar_part p a

lemma del_of_right (h : C.Right q a) : C.del a = C.right q (C.d a) := by
  refine C.bi.swap.induction_left (P := fun a => C.del a = C.right q (C.d a)) ?_ ?_ h
  · intro p b hb
    rw [C.del_of_left hb.right]
    have ht : C.Deg _ b := hb.degree
    simpa only [show q+p+1-(p+1) = q by omega] using
      C.bi.left_right_of_total ht.d (p+1)
  · intros; simp [*]

lemma delbar_of_left (h : C.Left p a) : C.delbar a = C.left p (C.d a) := by
  refine C.bi.induction_left (P := fun a => C.delbar a = C.left p (C.d a)) ?_ ?_ h
  · intro q b hb
    rw [C.delbar_of_right hb.right]
    have ht : C.Deg _ b := hb.degree
    simpa only [show p+q+1-(q+1) = p by omega] using
      C.bi.swap.left_right_of_total ht.d (q+1)
  · intros; simp [*]

lemma right_del_eq (q a) : C.right q (C.del a) = C.right q (C.d (C.right q a)) := by
  rw [← del_right]; exact C.del_of_right (C.right_right ..)

lemma del_odd (a) : C.del (C.odd a) = - C.odd (C.del a) := by
  refine C.left_ext fun i => ?_
  rw [left_del_eq, ← odd_left, Stage.d_odd, map_neg, ← odd_left, map_neg, ← odd_left,left_del_eq]

lemma del_bar (a) : C.del (C.bar a) = C.bar (C.delbar a) := by
  refine C.left_ext fun i => ?_
  rw [left_del_eq, ← bar_right,Stage.d_bar, ← bar_right, ← bar_right,right_delbar_eq]

lemma del_one : C.del 1 = 0 := by
  rw [C.del_of_left C.leftTint.deg_one,Stage.d_one,map_zero]

lemma del_fn (u) : C.del (C.fn u) = C.left 1 (C.df u) :=
  C.del_of_left (C.left_fn u)

lemma del_fn' (u) : C.del (C.fn u) = C.right 0 (C.df u) :=
  C.del_of_right (C.right_fn u)

lemma scalar_del (a) : C.scalar (C.del a) = 0 := by
  apply C.fn_injective
  rw [map_zero, ← Stage.part_zero, part_del, C.total.nonneg (show (0:ℤ)-1 < 0 by decide) a,map_zero]

lemma del_congr (e : C.Agree x a b) : C.del a x = C.del b x := by
  refine C.left_apply_ext fun i => ?_
  rw [left_del_eq,left_del_eq]
  exact ((e.left (i-1)).d.left i).eq
lemma left_delbar_eq (q a) : C.left q (C.delbar a) = C.left q (C.d (C.left q a)) := by
  rw [← delbar_left]; exact C.delbar_of_left (C.left_left ..)

lemma delbar_odd (a) : C.delbar (C.odd a) = - C.odd (C.delbar a) := by
  refine C.right_ext fun i => ?_
  rw [right_delbar_eq, ← odd_right, Stage.d_odd, map_neg, ← odd_right, map_neg, ← odd_right,right_delbar_eq]

lemma delbar_bar (a) : C.delbar (C.bar a) = C.bar (C.del a) := by
  refine C.right_ext fun i => ?_
  rw [right_delbar_eq, ← bar_left,Stage.d_bar, ← bar_left, ← bar_left,left_del_eq]

lemma delbar_one : C.delbar 1 = 0 := by
  rw [C.delbar_of_right C.rightTint.deg_one,Stage.d_one,map_zero]

lemma delbar_fn (u) : C.delbar (C.fn u) = C.right 1 (C.df u) :=
  C.delbar_of_right (C.right_fn u)

lemma delbar_fn' (u) : C.delbar (C.fn u) = C.left 0 (C.df u) :=
  C.delbar_of_left (C.left_fn u)

lemma scalar_delbar (a) : C.scalar (C.delbar a) = 0 := by
  apply C.fn_injective
  rw [map_zero, ← Stage.part_zero, part_delbar, C.total.nonneg (show (0:ℤ)-1 < 0 by decide) a,map_zero]

lemma delbar_congr (e : C.Agree x a b) : C.delbar a x = C.delbar b x := by
  refine C.right_apply_ext fun i => ?_
  rw [right_delbar_eq,right_delbar_eq]
  exact ((e.right (i-1)).d.right i).eq

lemma del_left_local (h : ∀ᶠ y in 𝓝 x, (C.J y).Left p (a y)) :
    (C.J x).Left (p+1) (C.del a x) := by
  change C.left (p+1) (C.del a) x = _
  rw [← del_left]; exact C.del_congr h

lemma delbar_left_local (h : ∀ᶠ y in 𝓝 x, (C.J y).Left p (a y)) :
    (C.J x).Left p (C.delbar a x) := by
  change C.left p (C.delbar a) x = _
  rw [← delbar_left]; exact C.delbar_congr h

lemma del_deg_local (h : ∀ᶠ y in 𝓝 x, Blade.Deg p (a y)) :
    Blade.Deg (p+1) (C.del a x) := by
  change C.part (p+1) (C.del a) x = _
  rw [← del_part]; exact C.del_congr h

lemma supp_del (a) : C.supp (C.del a) ⊆ C.supp a := by
  refine Set.compl_subset_compl.mp fun x hx => C.notMem_supp.mpr ?_
  filter_upwards [(C.notMem_supp.mp hx).eventually] with y hy
  rw [C.del_congr hy,map_zero]
lemma delbar_right_local (h : ∀ᶠ y in 𝓝 x, (C.J y).Right p (a y)) :
    (C.J x).Right (p+1) (C.delbar a x) := by
  change C.right (p+1) (C.delbar a) x = _
  rw [← delbar_right]; exact C.delbar_congr h

lemma del_right_local (h : ∀ᶠ y in 𝓝 x, (C.J y).Right p (a y)) :
    (C.J x).Right p (C.del a x) := by
  change C.right p (C.del a) x = _
  rw [← del_right]; exact C.del_congr h

lemma delbar_deg_local (h : ∀ᶠ y in 𝓝 x, Blade.Deg p (a y)) :
    Blade.Deg (p+1) (C.delbar a x) := by
  change C.part (p+1) (C.delbar a) x = _
  rw [← delbar_part]; exact C.delbar_congr h

lemma supp_delbar (a) : C.supp (C.delbar a) ⊆ C.supp a := by
  refine Set.compl_subset_compl.mp fun x hx => C.notMem_supp.mpr ?_
  filter_upwards [(C.notMem_supp.mp hx).eventually] with y hy
  rw [C.delbar_congr hy,map_zero]
lemma del_high_local (h : ∀ᶠ y in 𝓝 x, (C.J y).High p (a y)) :
    (C.J x).High (p+1) (C.del a x) := by
  intro i hi
  have e : C.Agree x (C.left (i-1) a) 0 := h.mono fun _ hy => hy _ (by omega)
  change C.left i (C.del a) x = 0
  rw [left_del,C.del_congr e,map_zero,Pi.zero_apply]

lemma delbar_high_local (h : ∀ᶠ y in 𝓝 x, (C.J y).High p (a y)) :
    (C.J x).High p (C.delbar a x) := by
  intro i hi
  have e : C.Agree x (C.left i a) 0 := h.mono fun _ hy => hy _ hi
  change C.left i (C.delbar a) x = 0
  rw [← delbar_left,C.delbar_congr e,map_zero,Pi.zero_apply]

variable {C}

lemma High.del (h : C.High p a) : C.High (p+1) (C.del a) :=
  C.high_iff_forall.mpr fun _ => C.del_high_local (Eventually.of_forall h.apply)

lemma High.delbar (h : C.High p a) : C.High p (C.delbar a) :=
  C.high_iff_forall.mpr fun _ => C.delbar_high_local (Eventually.of_forall h.apply)

lemma Left.delbar (h : C.Left p a) : C.Left p (C.delbar a) := by
  rw [left_iff, ← delbar_left,h.eq]
lemma Right.del (h : C.Right p a) : C.Right p (C.del a) := by
  rw [right_iff, ← del_right,h.eq]

lemma Both.del (h : C.Both p q a) : C.Both (p+1) q (C.del a) :=
  ⟨Left.del h.left,Right.del h.right⟩

lemma Both.delbar (h : C.Both p q a) : C.Both p (q+1) (C.delbar a) :=
  ⟨Left.delbar h.left,Right.delbar h.right⟩

end Scene

namespace Stage
open Scene

lemma Deg.del (h : C.Deg p a) : C.Deg (p+1) (C.del a) := by
  rw [deg_iff, ← del_part,h.eq]

lemma Agree.del (e : C.Agree x a b) : C.Agree x (C.del a) (C.del b) :=
  e.eventually.mono fun _ h => C.del_congr h
lemma Deg.delbar (h : C.Deg p a) : C.Deg (p+1) (C.delbar a) := by
  rw [deg_iff, ← delbar_part,h.eq]

lemma Agree.delbar (e : C.Agree x a b) : C.Agree x (C.delbar a) (C.delbar b) :=
  e.eventually.mono fun _ h => C.delbar_congr h

lemma Good.del (ha : C.Good a x) : C.Good (C.del a) x :=
  good_iff_left.mpr fun i => by rw [left_del_eq]; exact ((ha.left _).d.left _)

lemma Good.del_pull (hc : D.Good c (f x)) (hf : C.HolAt D f x) :
    C.del (C.pull D f c) x = C.pull D f (D.del c) x := by
  refine C.left_apply_ext fun i => ?_
  rw [left_del_eq, ← hf.pull_left,left_del_eq,hf.pull_left,left_apply,left_apply,
    ← (hc.left (i-1)).d_pull hf.smooth,
    C.d_congr (hf.agree_pull_left (i-1) c)]

lemma Good.agree_del_pull (hc : D.Good c (f x)) (hf : C.HolAt D f x) :
    C.Agree x (C.del (C.pull D f c)) (C.pull D f (D.del c)) := by
  filter_upwards [hf.eventually,hf.continuousAt.eventually hc.eventually] with _ h g
  exact g.del_pull h
lemma Good.delbar (ha : C.Good a x) : C.Good (C.delbar a) x :=
  good_iff_right.mpr fun i => by rw [right_delbar_eq]; exact ((ha.right _).d.right _)

lemma Good.delbar_pull (hc : D.Good c (f x)) (hf : C.HolAt D f x) :
    C.delbar (C.pull D f c) x = C.pull D f (D.delbar c) x := by
  refine C.right_apply_ext fun i => ?_
  rw [right_delbar_eq, ← hf.pull_right,right_delbar_eq,hf.pull_right,right_apply,right_apply,
    ← (hc.right (i-1)).d_pull hf.smooth,
    C.d_congr (hf.agree_pull_right (i-1) c)]

lemma Good.agree_delbar_pull (hc : D.Good c (f x)) (hf : C.HolAt D f x) :
    C.Agree x (C.delbar (C.pull D f c)) (C.pull D f (D.delbar c)) := by
  filter_upwards [hf.eventually,hf.continuousAt.eventually hc.eventually] with _ h g
  exact g.delbar_pull h

lemma Good.del_mul (ha : C.Good a x) (hb : C.Good b x) :
    C.del (a*b) x = C.del a x * b x + C.odd a x * C.del b x := by
  apply left_induction (P := fun a =>
    C.del (a*b) x = C.del a x * b x + C.odd a x * C.del b x) _ _ ha
  · intro i a h ga
    refine left_induction (P := fun b =>
      C.del (a*b) x = C.del a x * b x + C.odd a x * C.del b x) ?_ ?_ hb
    · intro j b k gb
      rw [C.del_of_left (h.mul k), C.del_of_left h, C.del_of_left k,
        left_apply,left_apply,left_apply,ga.d_mul gb,map_add,
        (k.apply x).part_mul_right,(h.odd.apply x).part_mul]
      rw [show i+j+1-j = i+1 by omega, show i+j+1-i = j+1 by omega]
    · intros; simp only [mul_add,map_add,Pi.add_apply, *]; abel
  · intros; simp only [add_mul,map_add,Pi.add_apply, *]; abel

lemma Good.delbar_mul (ha : C.Good a x) (hb : C.Good b x) :
    C.delbar (a*b) x = C.delbar a x * b x + C.odd a x * C.delbar b x :=
  Good.del_mul (C := C.opp) ha hb

lemma Good.agree_del_mul (ha : C.Good a x) (hb : C.Good b x) :
    C.Agree x (C.del (a*b)) (C.del a * b + C.odd a * C.del b) := by
  filter_upwards [ha.eventually,hb.eventually] with _ h k
  exact h.del_mul k

lemma Good.del_smul_fn (ha : C.Good a x)
    {u} (hu : C.SmoothAt (Room ℂ) u x) :
    C.del (u • a) x = C.del (C.fn u) x * a x + u x • C.del a x := by
  rw [← fn_mul,hu.good_fn.del_mul ha,odd_fn,fn_apply,smul_mul_assoc,one_mul]
lemma Good.agree_delbar_mul (ha : C.Good a x) (hb : C.Good b x) :
    C.Agree x (C.delbar (a*b)) (C.delbar a * b + C.odd a * C.delbar b) := by
  filter_upwards [ha.eventually,hb.eventually] with _ h k
  exact h.delbar_mul k

lemma Good.delbar_smul_fn (ha : C.Good a x)
    {u} (hu : C.SmoothAt (Room ℂ) u x) :
    C.delbar (u • a) x = C.delbar (C.fn u) x * a x + u x • C.delbar a x := by
  rw [← fn_mul,hu.good_fn.delbar_mul ha,odd_fn,fn_apply,smul_mul_assoc,one_mul]

end Stage

namespace Scene

lemma del_mul (ha : ∀ x, C.Good a x) (hb : ∀ x, C.Good b x) :
    C.del (a*b) = C.del a * b + C.odd a * C.del b :=
  funext fun x => (ha x).del_mul (hb x)

lemma del_pull (hf : C.Hol D f) (hc : ∀ y, D.Good c y) :
    C.del (C.pull D f c) = C.pull D f (D.del c) :=
  funext fun x => (hc _).del_pull (hf x)

lemma LocalIso.del_zero_iff {g} (h : C.LocalIso D f g x)
    (hc : D.Good c (f x)) :
    C.del (C.pull D f c) x = 0 ↔ D.del c (f x) = 0 := by
  rw [hc.del_pull h.hol]
  simpa using (h.toLocalIso.pull_eq_iff (c := D.del c) (e := 0))
lemma delbar_mul (ha : ∀ x, C.Good a x) (hb : ∀ x, C.Good b x) :
    C.delbar (a*b) = C.delbar a * b + C.odd a * C.delbar b :=
  funext fun x => (ha x).delbar_mul (hb x)

lemma delbar_pull (hf : C.Hol D f) (hc : ∀ y, D.Good c y) :
    C.delbar (C.pull D f c) = C.pull D f (D.delbar c) :=
  funext fun x => (hc _).delbar_pull (hf x)

lemma LocalIso.delbar_zero_iff {g} (h : C.LocalIso D f g x)
    (hc : D.Good c (f x)) :
    C.delbar (C.pull D f c) x = 0 ↔ D.delbar c (f x) = 0 := by
  rw [hc.delbar_pull h.hol]
  simpa using (h.toLocalIso.pull_eq_iff (c := D.delbar c) (e := 0))

end Scene

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
