module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Salon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.SceneAnalytic

/-! Holomorphic differential forms. -/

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


variable (C) in
/-- Holomorphic differential form (in a neighborhood). -/
structure Holo (a : C.Form) (x : X) : Prop where
  good : C.Good a x
  eventually_right : ∀ᶠ y in 𝓝 x, (C.J y).Right 0 (a y)
  eventually_delbar : ∀ᶠ y in 𝓝 x, C.delbar a y = 0

namespace Holo

variable (ha : C.Holo a x) (hb : C.Holo b x)
include ha

lemma right : (C.J x).Right 0 (a x) := ha.eventually_right.self_of_nhds

lemma delbar : C.delbar a x = 0 := ha.eventually_delbar.self_of_nhds

lemma agree_right : C.Agree x (C.right 0 a) a := ha.eventually_right

lemma agree_delbar : C.Agree x (C.delbar a) 0 := ha.eventually_delbar

lemma eventually : ∀ᶠ y in 𝓝 x, C.Holo a y := by
  filter_upwards [ha.good.eventually,ha.eventually_right.eventually_nhds,
    ha.eventually_delbar.eventually_nhds] with _ h r d
  exact ⟨h,r,d⟩

lemma congr (e : C.Agree x a b) : C.Holo b x :=
  ⟨ha.good.congr e, (e.right 0).symm.trans (ha.agree_right.trans e),
    e.delbar.symm.trans ha.agree_delbar⟩

lemma del_eq : C.del a x = C.d a x := by rw [ha.good.d_split,ha.delbar,add_zero]

lemma agree_del : C.Agree x (C.del a) (C.d a) := ha.eventually.mono fun _ h => h.del_eq

lemma del : C.Holo (C.del a) x := by
  refine ⟨ha.good.del,ha.eventually.mono fun _ h => C.del_right_local h.eventually_right,?_⟩
  filter_upwards [ha.eventually] with y h
  rw [h.good.delbar_del,C.del_congr h.agree_delbar,map_zero,Pi.zero_apply,neg_zero]

lemma d : C.Holo (C.d a) x := ha.del.congr ha.agree_del

lemma left_eq (p) : C.left p a x = C.part p a x := by
  rw [left_apply,(C.J x).bi.left_of_right ha.right,add_zero]; rfl

lemma high_iff : (C.J x).High p (a x) ↔ Blade.total.High p (a x) := by
  simpa using (C.J x).bi.high_iff_of_right (i := p) ha.right

lemma smul (z : ℂ) : C.Holo (z • a) x := by
  refine ⟨ha.good.smul _,ha.eventually_right.mono fun _ h => h.smul z,?_⟩
  filter_upwards [ha.eventually_delbar] with y h
  simp [h]

include hb

lemma add : C.Holo (a+b) x := by
  refine ⟨ha.good.add hb.good,?_,?_⟩
  · filter_upwards [ha.eventually_right,hb.eventually_right] with _ h k; exact h.add k
  · filter_upwards [ha.eventually_delbar,hb.eventually_delbar] with _ h k; simp [h,k]

lemma mul : C.Holo (a*b) x := by
  refine ⟨ha.good.mul hb.good,?_,?_⟩
  · filter_upwards [ha.eventually_right,hb.eventually_right] with _ h k; exact h.mul k
  · filter_upwards [ha.eventually,hb.eventually] with _ h k
    rw [h.good.delbar_mul k.good,h.delbar,k.delbar]; simp

omit hb

lemma neg : C.Holo (-a) x := by simpa using ha.smul (-1)

include hb in
lemma sub : C.Holo (a-b) x := by rw [sub_eq_add_neg]; exact ha.add hb.neg

lemma part (p) : C.Holo (C.part p a) x := by
  refine ⟨ha.good.part _,ha.eventually_right.mono (fun y h => (C.J y).bi.swap.part_of_left h _),?_⟩
  filter_upwards [ha.eventually_delbar] with y h
  rw [delbar_part,Stage.part_apply,h,map_zero]

lemma left (p) : C.Holo (C.left p a) x :=
  (ha.part p).congr (ha.eventually.mono fun _ h => (h.left_eq p).symm)

end Holo

lemma Holo.pull (hc : D.Holo c (f x)) (hf : C.HolAt D f x) : C.Holo (C.pull D f c) x := by
  refine ⟨hc.good.pull hf.smooth,?_,?_⟩
  · filter_upwards [hf.eventually,hf.continuousAt.eventually hc.eventually_right] with _ h k
    exact h.right_pull k
  · filter_upwards [hf.eventually,hf.continuousAt.eventually hc.eventually] with _ h k
    rw [k.good.delbar_pull h,Stage.pull_apply,k.delbar,map_zero]

lemma Holo.pull_of_eq {y} (hc : D.Holo c y) (hf : C.HolAt D f x) (e : f x = y) :
    C.Holo (C.pull D f c) x :=
  (show D.Holo c (f x) from e.symm ▸ hc).pull hf

lemma LocalIso.holo_iff {g} (h : C.LocalIso D f g x) :
    D.Holo c (f x) ↔ C.Holo (C.pull D f c) x :=
  ⟨fun hc => hc.pull h.hol,
    fun hc => (hc.pull_of_eq h.symm.hol h.eq).congr (h.toLocalIso.agree_right _)⟩

lemma LocalIso.holo_inv_iff {g} (h : C.LocalIso D f g x) :
    D.Holo (D.pull C g a) (f x) ↔ C.Holo a x := by
  rw [← h.symm.holo_iff,h.eq]

lemma holo_iff_d_right :
    C.Holo a x ↔ C.Good a x ∧ (∀ᶠ y in 𝓝 x, (C.J y).Right 0 (a y)) ∧
      (∀ᶠ y in 𝓝 x, (C.J y).Right 0 (C.d a y)) := by
  refine ⟨fun h => ⟨h.good,h.eventually_right,h.d.eventually_right⟩,
    fun ⟨h,r,d⟩ => ⟨h,r,?_⟩⟩
  filter_upwards [d,r.eventually_nhds] with y d r
  rw [C.delbar_of_right_local r,right_apply,d.zero_of_ne (by decide)]

lemma holo_right_zero (h : C.Good a x)
    (e : ∀ᶠ y in 𝓝 x, C.delbar a y = 0) : C.Holo (C.right 0 a) x := by
  refine ⟨h.right 0,Eventually.of_forall (C.right_right _ _).apply,?_⟩
  filter_upwards [e] with y hy
  rw [delbar_right,right_apply,hy,map_zero]

variable {u : X → ℂ}

lemma HolAt.blue_dv (hu : C.HolAt (Salon ℂ) u x) : (C.J x).Blue (C.dv u x) := hu.respects

lemma HolAt.holo_fn (hu : C.HolAt (Salon ℂ) u x) : C.Holo (C.fn u) x := by
  refine ⟨hu.smooth.good_fn,Eventually.of_forall (C.right_fn _).apply,?_⟩
  filter_upwards [hu.eventually] with y h
  rw [h.smooth.delbar_fn,h.blue_dv.red,map_zero]

lemma HolAt.holo_df (hu : C.HolAt (Salon ℂ) u x) : C.Holo (C.df u) x := hu.holo_fn.d

lemma HolAt.both_df (hu : C.HolAt (Salon ℂ) u x) : (C.J x).Both 1 0 (C.df u x) := by
  rw [hu.smooth.df_apply]; exact hu.blue_dv.both

lemma Hol.both_df (hu : C.Hol (Salon ℂ) u) : C.Both 1 0 (C.df u) :=
  C.both_iff_forall.mpr fun x => (hu x).both_df

variable (C) in
lemma holo_fn : C.Holo (C.fn u) x ↔ C.HolAt (Salon ℂ) u x := by
  refine ⟨fun h => ?_, HolAt.holo_fn⟩
  have s := C.good_fn.mp h.good
  refine ⟨s,?_⟩
  filter_upwards [s.eventually,h.eventually_delbar] with y sy ey
  rw [sy.delbar_fn] at ey
  exact (C.J y).red_eq_zero.mp (Blade.of_injective (ey.trans (map_zero _).symm))

lemma holAt_scalar_iff :
    C.HolAt (Salon ℂ) u x ↔ C.SmoothAt (Room ℂ) u x ∧
      (∀ᶠ y in 𝓝 x, (C.J y).Right 0 (C.df u y)) := by
  rw [← C.holo_fn,holo_iff_d_right,Stage.good_fn]
  exact and_congr_right fun _ => and_iff_right (Eventually.of_forall (C.right_fn _).apply)

lemma Holo.scalar (ha : C.Holo a x) : C.HolAt (Salon ℂ) (C.scalar a) x :=
  C.holo_fn.mp (by rw [← Stage.part_zero]; exact ha.part 0)

lemma Holo.smul_fn (ha : C.Holo a x) (hu : C.HolAt (Salon ℂ) u x) : C.Holo (u • a) x := by
  rw [← Stage.fn_mul]; exact hu.holo_fn.mul ha

variable (C)

lemma holo_one : C.Holo 1 x :=
  ⟨C.good_one,Eventually.of_forall (fun y => (C.J y).rightTint.deg_one),
    Eventually.of_forall fun _ => by rw [delbar_one]; rfl⟩

lemma holo_zero : C.Holo 0 x := by simpa using (C.holo_one (x := x)).smul 0

def holoSubalgebra (x : X) : Subalgebra ℂ C.Form where
  carrier := {a | C.Holo a x}
  add_mem' := Holo.add
  mul_mem' := Holo.mul
  algebraMap_mem' z := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact C.holo_one.smul _

lemma holo_sum {ι : Type*} {s : Finset ι} {v : ι → C.Form}
    (h : ∀ i ∈ s, C.Holo (v i) x) : C.Holo (∑ i ∈ s, v i) x :=
  (C.holoSubalgebra x).sum_mem h

lemma holo_list_prod {l : List C.Form} (h : ∀ b ∈ l, C.Holo b x) : C.Holo l.prod x :=
  by
    induction l with
    | nil => exact C.holo_one
    | cons b l ih =>
      exact (h b (by simp)).mul (ih fun _ hm => h _ (List.mem_cons_of_mem _ hm))

lemma holo_pword {ι : Type*} [LinearOrder ι] {s : Finset ι} {v : ι → C.Form}
    (h : ∀ i ∈ s, C.Holo (v i) x) : C.Holo (pword v s) x := by
  unfold pword; apply C.holo_list_prod
  simp only [List.mem_map,Finset.mem_sort]
  rintro b ⟨i,hi,rfl⟩
  exact h _ hi

variable {C}

lemma Holo.pow (ha : C.Holo a x) (n : ℕ) : C.Holo (a^n) x :=
  (C.holoSubalgebra x).pow_mem ha n

lemma Holo.mix (ha : C.Holo a x) (g) : C.Holo (C.total.mix g a) x := by
  obtain ⟨_,e⟩ := C.total.fin a
  rw [C.total.mix_sum _ e]
  exact C.holo_sum fun _ _ => (ha.part _).smul _

lemma Holo.odd (ha : C.Holo a x) : C.Holo (C.odd a) x := by
  rw [Stage.odd_eq_mix]; exact ha.mix _

lemma Holo.tail (ha : C.Holo a x) (p) : C.Holo (C.total.tail p a) x := ha.mix _

section Salon
variable {α : E → Blade E} {z : E}

lemma Holo.holAt (h : (Salon E).Holo α z) :
    (Salon E).HolAt (Salon (Blade E)) α z := by
  refine ⟨h.good.smooth,?_⟩
  filter_upwards [h.eventually] with y hy
  exact (hy.good.delbar_zero_iff hy.eventually_right).mp hy.delbar

lemma Holo.analyticAt (h : (Salon E).Holo α z) : AnalyticAt ℂ α z := h.holAt.analyticAt

lemma holo_salon_iff :
    (Salon E).Holo α z ↔ AnalyticAt ℂ α z ∧
      ∀ᶠ y in 𝓝 z, (Turn.std E).Right 0 (α y) := by
  rw [← holAt_salon_iff]
  exact ⟨fun h => ⟨h.holAt,h.eventually_right⟩,
    fun ⟨h,r⟩ => ⟨Stage.good_room_iff.mpr h.smooth,r,
      h.eventually.mono fun _ hy => Stage.delbar_zero_of_holAt hy⟩⟩

lemma holo_const {b : Blade E} (hb : (Turn.std E).Right 0 b) :
    (Salon E).Holo (fun _ => b) z :=
  holo_salon_iff.mpr ⟨analyticAt_const,Eventually.of_forall fun _ => hb⟩

lemma holo_right_salon (h : AnalyticAt ℂ α z) :
    (Salon E).Holo ((Salon E).right 0 α) z :=
  holo_right_zero (Stage.good_room_iff.mpr (holAt_salon_iff.mpr h).smooth)
    ((holAt_salon_iff.mpr h).eventually.mono fun _ hy => Stage.delbar_zero_of_holAt hy)

end Salon

variable {s : X → E} {r : E → X}

lemma Holo.screen (ha : C.Holo a x) (h : C.LocalIso (Salon E) s r x) :
    C.HolAt (Salon (Blade E)) (fun y => C.screen s r y (a y)) x :=
  (h.holAt_iff.mp (h.holo_inv_iff.mpr ha).holAt).congr
    (h.eventually.mono fun _ hy => (hy.toLocalIso.screen_eq a).symm)

lemma LocalIso.holo_screen_iff (h : C.LocalIso (Salon E) s r x) :
    C.Holo a x ↔ C.HolAt (Salon (Blade E)) (fun y => C.screen s r y (a y)) x ∧
      (∀ᶠ y in 𝓝 x, (C.J y).Right 0 (a y)) := by
  refine ⟨fun ha => ⟨ha.screen h,ha.eventually_right⟩, fun ⟨he,hb⟩ =>
    h.holo_inv_iff.mp (holo_salon_iff.mpr ⟨?_,?_⟩)⟩
  · rw [← holAt_salon_iff,h.holAt_iff]
    exact he.congr (h.eventually.mono fun _ hy => hy.toLocalIso.screen_eq a)
  · rw [← h.eq] at hb
    filter_upwards [h.symm.eventually,h.symm.hol.continuousAt.eventually hb] with y hy hr
    exact hy.hol.right_pull hr

lemma Holo.bar (ha : C.Holo a x) : C.opp.Holo (C.bar a) x := by
  refine ⟨ha.good.bar,?_,?_⟩
  · change C.opp.Agree x (C.opp.right 0 (C.bar a)) (C.bar a)
    erw [opp_right,← C.bar_right]
    exact ha.agree_right.bar
  · erw [opp_delbar, C.del_bar]
    filter_upwards [ha.eventually_delbar] with y hy
    rw [Stage.bar_apply,hy,map_zero]

lemma holo_cut (U : TopologicalSpace.Opens X) (y : U) :
    (C.cut U).Holo (fun z => a z) y ↔ C.Holo a y := by
  rw [← C.pull_cut]
  obtain ⟨_,h⟩ := C.localIso_cut U y
  exact h.holo_iff.symm

end Scene
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
