module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Form
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageCalc

/-!
# Good (smooth) forms and their exterior derivatives, via generated jets

`M.DJet x a b`: form a good near x, with (d a) x = b. This file:
definition and closure properties. Next file: Euclidean calculation, hence
uniqueness of b. Then definition of d as a total operator on forms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage

open Filter Set Function TopologicalSpace Module
open scoped Topology ContDiff ComplexConjugate

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {M : Stage X} {N : Stage Y} {P : Stage Z}
variable {x : X} {y : Y} {f : X → Y} {g : Y → X}
variable {i : ℤ} {u v : X → ℂ} {a b : M.Form} {da db : Blade (M.Tx x)}


section Grad
variable (M)

/-- Differential of a function, using `dv`. Prefer `df` for unconditional
linearity; agrees wherever the function is smooth. -/
def rawDf (u : X → ℂ) : M.Form := fun x => Blade.of (M.dv u x)

lemma rawDf_apply (u x) : M.rawDf u x = Blade.of (M.dv u x) := rfl

lemma deg_rawDf (u) : M.Deg 1 (M.rawDf u) :=
  M.deg_iff_forall.mpr fun _ => Blade.deg_of _

lemma rawDf_const (c) : M.rawDf (fun _ => c) = 0 := by
  funext x; simp [rawDf_apply]

variable {M}

lemma SmoothAt.rawDf_mul (hu : M.SmoothAt (Room ℂ) u x)
    (hv : M.SmoothAt (Room ℂ) v x) :
    M.rawDf (u*v) x = v x • M.rawDf u x + u x • M.rawDf v x := by
  rw [rawDf_apply,rawDf_apply,rawDf_apply,← map_smul,← map_smul,← map_add]
  apply congrArg; ext w
  exact (hu.dv_mul hv w).trans (by simp [mul_comm])

lemma SmoothAt.pull_rawDf (hf : M.SmoothAt N f x) {w}
    (hw : N.SmoothAt (Room ℂ) w (f x)) :
    M.Agree x (M.pull N f (N.rawDf w)) (M.rawDf (fun x => w (f x))) := by
  filter_upwards [hf.eventually,hf.continuousAt.eventually hw.eventually] with z h k
  rw [pull_apply,rawDf_apply,Blade.pull_of,rawDf_apply,h.dv_trans k]

lemma SmoothAt.bar_rawDf (hu : M.SmoothAt (Room ℂ) u x) :
    M.Agree x (M.bar (M.rawDf u)) (M.rawDf (fun x => conj (u x))) := by
  filter_upwards [hu.eventually] with z h
  rw [bar_apply,rawDf_apply,Blade.bar_of,rawDf_apply]
  exact congrArg Blade.of (h.dv_linear Complex.conjAe.toLinearMap).symm
end Grad

variable (M) in
/-- A smooth form near x with specified exterior derivative value at x. -/
inductive DJet (x : X) : M.Form → Blade (M.Tx x) → Prop
  | basic {u : _} (hu : M.SmoothAt (Room ℂ) u x) : DJet x (M.fn u) (M.rawDf u x)
  | more {a : _} {da : _} {u : _} (ha : DJet x a da) (hu : M.SmoothAt (Room ℂ) u x) :
      DJet x (a * M.rawDf u) (da * M.rawDf u x)
  | add {a b : _} {da db : _} (ha : DJet x a da) (hb : DJet x b db) : DJet x (a+b) (da+db)
  | congr {a b : _} {da : _} (ha : DJet x a da) (e : M.Agree x a b) : DJet x b da

variable (M) in
/-- Smooth form near x; see `good_room_iff` and `LocalIso.good_iff`. -/
def Good (a : M.Form) (x : X) : Prop := ∃ da, M.DJet x a da

namespace DJet

lemma good (h : M.DJet x a da) : M.Good a x := ⟨_,h⟩

lemma zero : M.DJet x 0 0 := by
  simpa [fn_const,rawDf_const] using DJet.basic (M.smoothAt_const (x:=x) (Room ℂ) (c:=0))

lemma one : M.DJet x 1 0 := by
  simpa [fn_const,rawDf_const] using DJet.basic (M.smoothAt_const (x:=x) (Room ℂ) (c:=1))

lemma df (hu : M.SmoothAt (Room ℂ) u x) : M.DJet x (M.rawDf u) 0 := by
  simpa using one.more hu

lemma smul_fn (ha : M.DJet x a da) (hu : M.SmoothAt (Room ℂ) u x) :
    M.DJet x (u • a) (M.rawDf u x * a x + u x • da) := by
  induction ha with
  | @basic v hv =>
    rw [← M.fn_mul,← map_mul,fn_apply,mul_smul_comm,mul_one,← hu.rawDf_mul hv]
    exact basic (hu.mul hv)
  | more _ hv ih =>
    rw [Pi.mul_apply,← smul_mul_assoc,← mul_assoc,← smul_mul_assoc,← add_mul]
    exact ih.more hv
  | add _ _ i j =>
    rw [smul_add,Pi.add_apply,mul_add,smul_add,add_add_add_comm]
    exact i.add j
  | congr _ e ih =>
    rw [← e.eq]; exact ih.congr (e.smul_fn (EventuallyEq.refl ..))

lemma smul (ha : M.DJet x a da) (z : ℂ) : M.DJet x (z • a) (z • da) := by
  change M.DJet x ((fun _ : X => z) • a) _
  simpa [rawDf_const] using ha.smul_fn (M.smoothAt_const (Room ℂ) (c:=z))

lemma neg (ha : M.DJet x a da) : M.DJet x (-a) (-da) := by simpa using ha.smul (-1)

lemma mul (ha : M.DJet x a da) (hb : M.DJet x b db) :
    M.DJet x (a*b) (da * b x + Blade.odd (a x) * db) := by
  induction hb with
  | basic hu =>
    rw [mul_fn,fn_apply,mul_smul_comm,mul_one,add_comm]
    nth_rw 1 [rawDf_apply,← Blade.of_mul]
    exact ha.smul_fn hu
  | more _ hu ih =>
    rw [Pi.mul_apply,← mul_assoc,← mul_assoc,← mul_assoc,← add_mul]
    exact ih.more hu
  | add _ _ i j =>
    rw [mul_add,Pi.add_apply,mul_add,mul_add,add_add_add_comm]
    exact i.add j
  | congr _ e ih =>
    rw [← e.eq]; exact ih.congr ((Agree.refl _).mul e)

lemma part (h : M.DJet x a da) (i) :
    M.DJet x (M.part i a) (Blade.part (i+1) da) := by
  induction h generalizing i with
  | @basic u hu =>
    rw [(M.deg_fn u).part,((M.deg_rawDf u).apply x).part]
    simp only [add_eq_right]
    split
    · exact basic hu
    · exact zero
  | @more _ _ u _ hu ih =>
    rw [(M.deg_rawDf u).part_mul_right, ((M.deg_rawDf u).apply x).part_mul_right,
        show i+1-1=i-1+1 by omega]
    exact (ih _).more hu
  | add _ _ j k => rw [map_add,map_add]; exact (j i).add (k i)
  | congr _ e ih => exact (ih i).congr (e.part i)

lemma bar (h : M.DJet x a da) : M.DJet x (M.bar a) (Blade.bar da) := by
  induction h with
  | basic hu =>
    rw [bar_fn,← bar_apply,hu.bar_rawDf.eq]; exact basic (hu.linear Complex.conjAe.toLinearMap)
  | more _ hu ih =>
    rw [map_mul,map_mul]
    -- M.bar (rawDf u) agrees with rawDf conjugate.
    rw [← bar_apply]
    rw [hu.bar_rawDf.eq]
    exact (ih.more (hu.linear Complex.conjAe.toLinearMap)).congr
      ((Agree.refl _).mul hu.bar_rawDf.symm)
  | add _ _ i j => rw [map_add,map_add]; exact i.add j
  | congr _ e ih => exact ih.congr e.bar

lemma pull {c dc} (h : N.DJet (f x) c dc) (hf : M.SmoothAt N f x) :
    M.DJet x (M.pull N f c) (Blade.pull (M.D N f x) dc) := by
  induction h with
  | basic hu =>
    rw [pull_fn,← pull_apply,(hf.pull_rawDf hu).eq]
    exact basic (hf.trans hu)
  | more _ hu ih =>
    rw [map_mul,map_mul]
    rw [← pull_apply,(hf.pull_rawDf hu).eq]
    exact (ih.more (hf.trans hu)).congr ((Agree.refl _).mul (hf.pull_rawDf hu).symm)
  | add _ _ i j => rw [map_add,map_add]; exact i.add j
  | congr _ e ih => exact ih.congr (e.pull hf)

lemma pull_DTo {c dc} (h : N.DJet y c dc) (hf : M.SmoothAt N f x) (he : f x = y) :
    M.DJet x (M.pull N f c) (Blade.pull (M.DTo N f x y) dc) := by
  cases he; exact h.pull hf

/-- Extension to nearby points, with differential itself closed. -/
lemma extend (h : M.DJet x a da) :
    ∃ b : M.Form, b x = da ∧ (∀ᶠ y in 𝓝 x, M.DJet y a (b y)) ∧ M.DJet x b 0 := by
  induction h with
  | basic hu => exact ⟨_,rfl,hu.eventually.mono (fun _ => basic),df hu⟩
  | @more _ _ u _ hu ih =>
    obtain ⟨b,rfl,k,t⟩ := ih
    refine ⟨b * M.rawDf u,rfl,?_,by simpa only [zero_mul] using t.more hu⟩
    filter_upwards [k,hu.eventually] with y hy hy' using hy.more hy'
  | add _ _ i j =>
    obtain ⟨b,rfl,k,t⟩ := i
    obtain ⟨c,rfl,l,u⟩ := j
    refine ⟨b+c,rfl,?_,by simpa using t.add u⟩
    filter_upwards [k,l] with y hy hy' using hy.add hy'
  | congr _ e ih =>
    obtain ⟨b,rfl,k,t⟩ := ih
    refine ⟨b,rfl,?_,t⟩
    filter_upwards [k,e.eventually] with y hy hy' using hy.congr hy'
end DJet

variable (M) in lemma good_zero : M.Good 0 x := DJet.zero.good
variable (M) in lemma good_one : M.Good 1 x := DJet.one.good
lemma SmoothAt.good_fn (hu : M.SmoothAt (Room ℂ) u x) : M.Good (M.fn u) x :=
  (DJet.basic hu).good
lemma SmoothAt.good_rawDf (hu : M.SmoothAt (Room ℂ) u x) : M.Good (M.rawDf u) x :=
  (DJet.df hu).good

namespace Good
lemma eventually (h : M.Good a x) : ∀ᶠ y in 𝓝 x, M.Good a y := by
  obtain ⟨_,_,h',_⟩ := h.choose_spec.extend
  exact h'.mono fun _ k => k.good

lemma congr (h : M.Good a x) (e : M.Agree x a b) : M.Good b x :=
  (h.choose_spec.congr e).good

lemma add (h : M.Good a x) (k : M.Good b x) : M.Good (a+b) x :=
  (h.choose_spec.add k.choose_spec).good

lemma neg (h : M.Good a x) : M.Good (-a) x := h.choose_spec.neg.good

lemma sub (h : M.Good a x) (k : M.Good b x) : M.Good (a-b) x :=
  sub_eq_add_neg a b ▸ h.add k.neg

lemma smul (h : M.Good a x) (z : ℂ) : M.Good (z • a) x :=
  (h.choose_spec.smul z).good

lemma smul_real (h : M.Good a x) (r : ℝ) : M.Good (r • a) x := by
  simpa using h.smul (r : ℂ)

lemma smul_fn (h : M.Good a x) (hu : M.SmoothAt (Room ℂ) u x) : M.Good (u • a) x :=
  (h.choose_spec.smul_fn hu).good

lemma smul_real_fn (h : M.Good a x) {w} (hw : M.SmoothAt (Room ℝ) w x) :
    M.Good (w • a) x := by
  refine (h.smul_fn (hw.clm Complex.ofRealCLM)).congr ?_
  exact Eventually.of_forall fun y => Complex.coe_smul (w y) (a y)

lemma mul (h : M.Good a x) (k : M.Good b x) : M.Good (a*b) x :=
  (h.choose_spec.mul k.choose_spec).good

lemma pow (h : M.Good a x) (n : ℕ) : M.Good (a^n) x := by
  induction n with
  | zero => simpa using M.good_one (x:=x)
  | succ _ ih => rw [pow_succ]; exact ih.mul h

lemma bar (h : M.Good a x) : M.Good (M.bar a) x := h.choose_spec.bar.good

lemma part (h : M.Good a x) (i) : M.Good (M.part i a) x := (h.choose_spec.part i).good

lemma pull {c} (h : N.Good c (f x)) (hf : M.SmoothAt N f x) : M.Good (M.pull N f c) x :=
  (h.choose_spec.pull hf).good

lemma pull_of_eq {c} (h : N.Good c y) (hf : M.SmoothAt N f x) (he : f x = y) :
    M.Good (M.pull N f c) x := by
  cases he; exact h.pull hf

lemma scalar (h : M.Good a x) : M.SmoothAt (Room ℂ) (M.scalar a) x := by
  obtain ⟨_,h⟩ := h
  induction h with
  | basic hu => simpa [scalar_fn]
  | @more a _ u =>
    refine (M.smoothAt_const (Room ℂ) (c:=0)).congr (.of_forall fun y => ?_)
    simp [scalar_apply,rawDf_apply,Blade.scalar_of]
  | add _ _ i j => rw [map_add]; exact i.add j
  | congr _ e ih => exact ih.congr e.scalar
end Good

lemma Agree.good_iff (e : M.Agree x a b) : M.Good a x ↔ M.Good b x :=
  ⟨(·.congr e),(·.congr e.symm)⟩

lemma LocalIso.good_iff (h : M.LocalIso N f g x) {c} :
    N.Good c (f x) ↔ M.Good (M.pull N f c) x :=
  ⟨(·.pull h.smooth), fun k => (k.pull_of_eq h.smooth_inv h.eq).congr (h.agree_right _)⟩

lemma LocalIso.good_inv_iff (h : M.LocalIso N f g x) :
    N.Good (N.pull M g a) (f x) ↔ M.Good a x := by
  rw [h.good_iff,(h.agree_left a).good_iff]

variable (M) in
lemma good_fn : M.Good (M.fn u) x ↔ M.SmoothAt (Room ℂ) u x :=
  ⟨fun h => by simpa [scalar_fn] using h.scalar, (·.good_fn)⟩

variable (M) in
def goodSubalgebra (x : X) : Subalgebra ℂ M.Form where
  carrier := {a | M.Good a x}
  mul_mem' := Good.mul
  add_mem' := Good.add
  algebraMap_mem' z := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact M.good_one.smul z

section
variable (M)

lemma good_sum {ι : Type*} {s : Finset ι} {h : ι → M.Form} (k : ∀ i ∈ s, M.Good (h i) x) :
    M.Good (∑ i ∈ s, h i) x := (M.goodSubalgebra x).sum_mem k

lemma good_list_prod {l : List M.Form} (k : ∀ a ∈ l, M.Good a x) : M.Good l.prod x := by
  induction l with
  | nil => exact M.good_one
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at k
    exact k.1.mul (ih k.2)

lemma good_pword {ι : Type*} [LinearOrder ι] {s : Finset ι} {h : ι → M.Form}
    (k : ∀ i ∈ s, M.Good (h i) x) : M.Good (pword h s) x :=
  M.good_list_prod (by simpa)

lemma good_part_iff {a} : (∀ i, M.Good (M.part i a) x) ↔ M.Good a x := by
  refine ⟨fun h => ?_,fun k => k.part⟩
  obtain ⟨s,e⟩ := M.total.fin a
  rw [← e]; exact M.good_sum fun i _ => h i

lemma good_bar_iff {a} : M.Good (M.bar a) x ↔ M.Good a x :=
  ⟨fun k => by simpa [bar_bar] using k.bar, (·.bar)⟩

lemma good_cut (U : Opens X) {a : M.Form} {x : U} :
    (M.cut U).Good (fun x => a x) x ↔ M.Good a x := by
  rw [← M.pull_cut]
  exact (M.localIso_cut U x).choose_spec.good_iff.symm
end

variable (N) in
lemma good_lift [T2Space X] [SecondCountableTopology X] (hf : IsLocalHomeomorph f)
    {c : N.Form} :
    (N.lift hf).Good (fun x => c (f x)) x ↔ N.Good c (f x) := by
  rw [← N.pull_lift hf]
  exact (N.localIso_lift hf x).good_iff.symm

lemma Good.mix (h : M.Good a x) (k) : M.Good (M.total.mix k a) x := by
  rw [← good_part_iff]
  intro i
  rw [Stage.part, Tint.part_mix]
  exact (h.part i).smul _

lemma Good.tail (h : M.Good a x) (p) : M.Good (M.total.tail p a) x := h.mix _

lemma Good.odd (h : M.Good a x) : M.Good (M.odd a) x := by
  rw [odd_eq_mix]; exact h.mix _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
