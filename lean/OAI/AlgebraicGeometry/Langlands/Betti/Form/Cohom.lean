module

public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Complex
public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Graded

/-!
# Cohomology of smooth forms

As a graded-commutative algebra with holo and anti pullbacks.
Class operation on closed homogeneous forms.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Form

open EtaleTheory

variable (X Y Z : Type) [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  [TopologicalSpace Z] [PlotSpace Z]
  {p q i j k : ℕ}

def H : GAlg ℂ where
  toGMod := (cx X).H
  one := (cx X).cx.cls _ (d_unitCx X)
  cup := (pairCx X).H
  one_cup e x := by
    change (pairCx X).p.H e ((cx X).cx.cls _ (d_unitCx X)) x = x
    induction x using Cx.induction with
    | cls x hx =>
      rw [Cx.Pair.H_cls]
      exact Cx.cls_congr _ (val_injective (one_mul (val x)))
  cup_one e x := by
    change (pairCx X).p.H e x ((cx X).cx.cls _ (d_unitCx X)) = x
    induction x using Cx.induction with
    | cls x hx =>
      rw [Cx.Pair.H_cls]
      exact Cx.cls_congr _ (val_injective (mul_one (val x)))
  cup_assoc e f g x y z := by
    let p := (pairCx X).p
    change p.H f (p.H e x y) z = p.H (by omega) x (p.H g y z)
    induction x using Cx.induction
    induction y using Cx.induction
    induction z using Cx.induction
    rename_i x hx y hy z hz
    simp only [Cx.Pair.H_cls]
    exact Cx.cls_congr _ (val_injective (mul_assoc (val x) (val y) (val z)))
  cup_comm {i j k} e x y := by
    change (pairCx X).p.H e x y = sgn (i*j) • (pairCx X).p.H (by omega) y x
    induction x using Cx.induction
    induction y using Cx.induction
    rename_i x hx y hy
    simp only [Cx.Pair.H_cls]
    rw [← Cx.cls_zsmul]
    refine Cx.cls_congr _ (val_injective ?_)
    rw [val_pairCx, map_zsmul, val_pairCx, ← sign_smul]
    exact graded_comm (val_grade x) (val_grade y)


variable {X Y Z}

structure Cocycle (i : ℕ) (a : Form X) : Prop where
  grade : a ∈ grade X i
  closed : d a = 0

variable {a b : Form X}

namespace Cocycle

lemma zero (X : Type) [TopologicalSpace X] [PlotSpace X] (i : ℕ) :
    Cocycle i (0 : Form X) :=
  ⟨Submodule.zero_mem _, map_zero _⟩

lemma add (ha : Cocycle i a) (hb : Cocycle i b) : Cocycle i (a+b) :=
  ⟨Submodule.add_mem _ ha.grade hb.grade, by rw [map_add, ha.closed, hb.closed, add_zero]⟩

lemma sub (ha : Cocycle i a) (hb : Cocycle i b) : Cocycle i (a-b) :=
  ⟨Submodule.sub_mem _ ha.grade hb.grade, by rw [map_sub, ha.closed, hb.closed, sub_self]⟩

lemma smul (ha : Cocycle i a) (r : ℂ) : Cocycle i (r • a) :=
  ⟨Submodule.smul_mem _ _ ha.grade, by rw [map_smul, ha.closed, smul_zero]⟩

lemma one : Cocycle 0 (1 : Form X) := ⟨one_mem_grade, d_one⟩

lemma mul (ha : Cocycle i a) (hb : Cocycle j b) : Cocycle (i+j) (a*b) :=
  ⟨mul_mem_grade ha.grade hb.grade,
    by rw [d_mul, ha.closed, hb.closed, zero_mul, mul_zero, add_zero]⟩

lemma mul' (ha : Cocycle i a) (hb : Cocycle j b) (e : i+j=k) : Cocycle k (a*b) :=
  e ▸ ha.mul hb

lemma exact (ha : a ∈ Form.grade X i) : Cocycle (i+1) (d a) :=
  ⟨d_mem_grade ha, d_d _⟩


lemma pull (ha : Cocycle i a) {f : Y → X} (hf : Holo f) : Cocycle i (pull hf a) :=
  ⟨pull_mem_grade hf ha.grade, by rw [← pull_d, ha.closed, map_zero]⟩

lemma antiPull (ha : Cocycle i a) {f : Y → X} (hf : Anti f) : Cocycle i (antiPull hf a) :=
  ⟨antiPull_mem_grade hf ha.grade, by rw [← antiPull_d, ha.closed, map_zero]⟩

lemma cc (ha : Cocycle i a) : Cocycle i (cc a) :=
  ⟨cc_mem_grade ha.grade, by rw [d_cc, ha.closed, map_zero]⟩

end Cocycle

lemma val_cocycle (x : (filCx X p).cx.X i) (hx : (filCx X p).cx.d i x = 0) :
    Cocycle i (val x) :=
  ⟨val_grade x, (isCycle x).mp hx⟩

def cls (a : Form X) (ha : Cocycle i a) : H X i :=
  (cx X).cx.cls (ofGrade a ha.grade) ((isCycle _).mpr ha.closed)

lemma cls_val (x : (cx X).cx.X i) (hx) :
    cls (val x) (val_cocycle x hx) = (cx X).cx.cls x hx := rfl

lemma cls_congr {ha : Cocycle i a} {hb : Cocycle i b} (e : a = b) : cls a ha = cls b hb := by
  cases e; rfl

@[elab_as_elim] lemma induction {P : H X i → Prop}
    (cls : ∀ a ha, P (cls a ha)) (x : H X i) : P x :=
  (cx X).cx.induction (P := P) (fun y hy => cls _ (val_cocycle y hy)) x

lemma exists_cls (x : H X i) : ∃ a ha, cls a ha = x :=
  induction (fun _ _ => ⟨_, _, rfl⟩) x


lemma cls_zero (X : Type) [TopologicalSpace X] [PlotSpace X] (i : ℕ) :
    cls 0 (.zero X i) = 0 :=
  (cx X).cx.cls_zero

lemma cls_add (ha : Cocycle i a) (hb : Cocycle i b) :
    cls _ (ha.add hb) = cls a ha + cls b hb :=
  (cx X).cx.cls_add (ofGrade a ha.grade) (ofGrade b hb.grade)
    ((isCycle _).mpr ha.closed) ((isCycle _).mpr hb.closed)

lemma cls_sub (ha : Cocycle i a) (hb : Cocycle i b) :
    cls _ (ha.sub hb) = cls a ha - cls b hb :=
  (cx X).cx.cls_sub (ofGrade a ha.grade) (ofGrade b hb.grade)
    ((isCycle _).mpr ha.closed) ((isCycle _).mpr hb.closed)

lemma cls_smul (ha : Cocycle i a) (r : ℂ) : cls _ (ha.smul r) = r • cls a ha :=
  (((cx X).mul r).H_cls (ofGrade a ha.grade) ((isCycle _).mpr ha.closed)).symm

lemma cls_one : cls 1 .one = (H X).one := rfl

lemma cup_cls (e : i+j=k) (ha : Cocycle i a) (hb : Cocycle j b) :
    (H X).cup e (cls a ha) (cls b hb) = cls _ (ha.mul' hb e) :=
  (pairCx X).p.H_cls e (ofGrade a ha.grade) (ofGrade b hb.grade)
    ((isCycle _).mpr ha.closed) ((isCycle _).mpr hb.closed)

lemma cls_d (ha : a ∈ grade X i) : cls _ (.exact ha) = 0 :=
  (cx X).cx.cls_d (ofGrade _ ha)


lemma cls_zero_iff (ha : Cocycle 0 a) : cls a ha = 0 ↔ a = 0 := by
  constructor
  · intro h
    rw [cls] at h
    exact congrArg val ((cx X).cx.eq_zero_of_cls h)
  · rintro rfl
    exact cls_zero ..

lemma cls_succ_iff (ha : Cocycle (i+1) a) :
    cls a ha = 0 ↔ ∃ b ∈ grade X i, d b = a := by
  constructor
  · intro h
    rw [cls] at h
    obtain ⟨y,hy⟩ := (cx X).cx.exact_of_cls h
    exact ⟨_, val_grade y, congrArg val hy⟩
  · rintro ⟨b,hb,rfl⟩
    exact cls_d hb

lemma cls_eq_zero (ha : Cocycle i a) : cls a ha = 0 ↔ ∃ b, d b = a := by
  cases i with
  | zero =>
    rw [cls_zero_iff]
    exact ⟨by rintro rfl; exact ⟨0,map_zero _⟩, by
      rintro ⟨b,e⟩
      rw [← proj_eq ha.grade, ← e, proj_zero_d]⟩
  | succ i =>
    rw [cls_succ_iff]
    exact ⟨fun ⟨b,_,e⟩ => ⟨b,e⟩, fun ⟨b,e⟩ =>
      ⟨_, proj_mem_grade i b, by rw [← proj_d, e, proj_eq ha.grade]⟩⟩

lemma cls_eq (ha : Cocycle i a) (hb : Cocycle i b) :
    cls a ha = cls b hb ↔ ∃ z, d z = a - b := by
  rw [← sub_eq_zero, ← cls_sub, cls_eq_zero]


variable {f : X → Y} {g : Y → Z}

def pullH (hf : Holo f) : (H Y).Hom (H X) where
  f := (pullCx hf).H
  map_one := ((pullCx hf).f.H_cls _ (d_unitCx Y)).trans
    (Cx.cls_congr _ (pullCx_unit hf))
  map_cup e x y := (pullFilCx_pair hf 0 0).H e x y

def antiPullH (hf : Anti f) : (H Y).Hom (H X) where
  f := (antiPullCx hf).H
  map_one := ((antiPullCx hf).f.H_cls _ (d_unitCx Y)).trans
    (Cx.cls_congr _ (antiPullCx_unit hf))
  map_cup e x y := (antiPullCx_pair hf).H e x y

def ccH (X : Type) [TopologicalSpace X] [PlotSpace X] (i : ℕ) :
    H X i →ₛₗ[starRingEnd ℂ] H X i := (ccCx X).H i

lemma pullH_cls (hf : Holo f) {a : Form Y} (ha : Cocycle i a) :
    pullH hf i (cls a ha) = cls _ (ha.pull hf) :=
  (pullCx hf).f.H_cls (ofGrade a ha.grade) ((isCycle _).mpr ha.closed)

lemma antiPullH_cls (hf : Anti f) {a : Form Y} (ha : Cocycle i a) :
    antiPullH hf i (cls a ha) = cls _ (ha.antiPull hf) :=
  (antiPullCx hf).f.H_cls (ofGrade a ha.grade) ((isCycle _).mpr ha.closed)

lemma ccH_cls (ha : Cocycle i a) : ccH X i (cls a ha) = cls _ (ha.cc) :=
  (ccCx X).f.H_cls (ofGrade a ha.grade) ((isCycle _).mpr ha.closed)


lemma pullH_id (x : H X i) : pullH holo_id i x = x := by
  obtain ⟨a,ha,rfl⟩ := exists_cls x
  rw [pullH_cls]
  exact cls_congr (pull_id _)

lemma pullH_comp (hg : Holo g) (hf : Holo f) (x : H Z i) :
    pullH (hg.comp hf) i x = pullH hf i (pullH hg i x) := by
  obtain ⟨a,ha,rfl⟩ := exists_cls x
  simp only [pullH_cls]
  exact cls_congr (pull_comp ..)

lemma pullH_comp' {h} (hg : Holo g) (hf : Holo f) (hh : Holo h)
    (e : g ∘ f = h) (x : H Z i) :
    pullH hf i (pullH hg i x) = pullH hh i x := by
  cases e; exact (pullH_comp ..).symm

lemma antiPullH_comp_holo (hg : Anti g) (hf : Holo f) (x : H Z i) :
    antiPullH (hg.comp_holo hf) i x = pullH hf i (antiPullH hg i x) := by
  obtain ⟨a,ha,rfl⟩ := exists_cls x
  rw [antiPullH_cls, antiPullH_cls, pullH_cls]
  exact cls_congr (antiPull_comp_holo ..)

lemma antiPullH_holo_comp (hg : Holo g) (hf : Anti f) (x : H Z i) :
    antiPullH (hg.comp_anti hf) i x = antiPullH hf i (pullH hg i x) := by
  obtain ⟨a,ha,rfl⟩ := exists_cls x
  rw [antiPullH_cls, pullH_cls, antiPullH_cls]
  exact cls_congr (antiPull_holo_comp ..)


lemma pullH_comp_anti (hg : Anti g) (hf : Anti f) (x : H Z i) :
    pullH (hg.comp hf) i x = antiPullH hf i (antiPullH hg i x) := by
  obtain ⟨a,ha,rfl⟩ := exists_cls x
  rw [pullH_cls, antiPullH_cls, antiPullH_cls]
  exact cls_congr (pull_comp_anti ..)

lemma ccH_one : ccH X 0 (H X).one = (H X).one := by
  rw [← cls_one, ccH_cls]
  exact cls_congr (map_one _)

lemma ccH_cup (e : i+j=k) (x : H X i) (y : H X j) :
    ccH X k ((H X).cup e x y) = (H X).cup e (ccH X i x) (ccH X j y) :=
  (ccCx_pair X).H e x y

@[simp] lemma ccH_ccH (x : H X i) : ccH X i (ccH X i x) = x := by
  obtain ⟨a,ha,rfl⟩ := exists_cls x
  rw [ccH_cls, ccH_cls]
  exact cls_congr (cc_cc _)

lemma pullH_ccH (hf : Holo f) (x : H Y i) :
    pullH hf i (ccH Y i x) = ccH X i (pullH hf i x) := by
  obtain ⟨a,ha,rfl⟩ := exists_cls x
  simp only [ccH_cls, pullH_cls]
  exact cls_congr (pull_cc ..)

lemma antiPullH_ccH (hf : Anti f) (x : H Y i) :
    antiPullH hf i (ccH Y i x) = ccH X i (antiPullH hf i x) := by
  obtain ⟨a,ha,rfl⟩ := exists_cls x
  simp only [ccH_cls, antiPullH_cls]
  exact cls_congr (antiPull_cc ..)


/-- Hodge filtration on cohomology. -/
def filH (X : Type) [TopologicalSpace X] [PlotSpace X] (i p : ℕ) :
    Submodule ℂ (H X i) := LinearMap.range ((inclCx X p).H i)

lemma mem_filH (x : H X i) :
    x ∈ filH X i p ↔ ∃ a ∈ fil X p, ∃ ha, cls a ha = x := by
  constructor
  · rintro ⟨y,rfl⟩
    induction y using Cx.induction
    rename_i z hz
    exact ⟨_, val_fil z, val_cocycle z hz, ((inclCx X p).f.H_cls z hz).symm⟩
  · rintro ⟨a,hp,ha,rfl⟩
    have hz := (isCycle (ofForm a ha.grade hp)).mpr ha.closed
    exact ⟨Cx.cls _ _ hz, (inclCx X p).f.H_cls _ hz⟩

lemma cls_mem_filH (ha : Cocycle i a) (hp : a ∈ fil X p) : cls a ha ∈ filH X i p :=
  (mem_filH _).mpr ⟨a,hp,ha,rfl⟩

lemma filH_zero : filH X i 0 = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a,ha,rfl⟩ := exists_cls x
  exact cls_mem_filH ha (mem_fil_zero _)

lemma filH_anti (h : q ≤ p) : filH X i p ≤ filH X i q := by
  intro x hx
  obtain ⟨a,hp,ha,rfl⟩ := (mem_filH _).mp hx
  exact cls_mem_filH ha (fil_anti h hp)


lemma pullH_fil (hf : Holo f) {x} (hx : x ∈ filH Y i p) :
    pullH hf i x ∈ filH X i p := by
  obtain ⟨a,hp,ha,rfl⟩ := (mem_filH _).mp hx
  rw [pullH_cls]
  exact cls_mem_filH _ (pull_mem_fil hf hp)

lemma antiPullH_fil (hf : Anti f) {x} (hx : x ∈ filH Y i p) :
    ccH X i (antiPullH hf i x) ∈ filH X i p := by
  obtain ⟨a,hp,ha,rfl⟩ := (mem_filH _).mp hx
  rw [antiPullH_cls, ccH_cls]
  exact cls_mem_filH _ (antiPull_fil hf hp)

lemma cup_filH (e : i+j=k) {x y} (hx : x ∈ filH X i p) (hy : y ∈ filH X j q) :
    (H X).cup e x y ∈ filH X k (p+q) := by
  obtain ⟨a,hp,ha,rfl⟩ := (mem_filH _).mp hx
  obtain ⟨b,hq,hb,rfl⟩ := (mem_filH _).mp hy
  rw [cup_cls]
  exact cls_mem_filH _ (mul_mem_fil hp hq)

lemma filH_bot (h : i < p) : filH X i p = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨a,hp,ha,rfl⟩ := (mem_filH _).mp hx
  obtain rfl := fil_grade_eq_zero ha.grade hp h
  rw [cls_zero]
  exact Submodule.zero_mem _


lemma filH_bot_dim (n : ℕ) [PureDim X n] (h : n < p) : filH X i p = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨a,hp,ha,rfl⟩ := (mem_filH _).mp hx
  obtain rfl := fil_eq_zero n hp h
  rw [cls_zero]
  exact Submodule.zero_mem _

lemma high (n : ℕ) [PureDim X n] (h : 2*n < i) : Subsingleton (H X i) := by
  have g (x : H X i) : x = 0 := by
    obtain ⟨a,ha,rfl⟩ := exists_cls x
    obtain rfl := grade_eq_zero n ha.grade h
    exact cls_zero ..
  exact ⟨fun x y => (g x).trans (g y).symm⟩


lemma Cocycle.pow (ha : Cocycle i a) (n : ℕ) : Cocycle (i*n) (a^n) := by
  induction n with
  | zero => rw [pow_zero, Nat.mul_zero]; exact .one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul ha

lemma pow_cls (ha : Cocycle i a) (n : ℕ) :
    (H X).pow (cls a ha) n = cls _ (ha.pow n) := by
  induction n with
  | zero =>
    rw [GAlg.pow_zero, ← cls_one]
    exact cls_congr (pow_zero a).symm
  | succ n ih =>
    rw [GAlg.pow_succ, ih, cup_cls]
    exact cls_congr (pow_succ a n).symm

lemma Cocycle.sum {ι : Type*} (s : Finset ι) {f : ι → Form X}
    (h : ∀ t, Cocycle i (f t)) : Cocycle i (∑ t ∈ s, f t) :=
  ⟨Submodule.sum_mem _ (fun t _ => (h t).grade),
    by rw [map_sum]; exact Finset.sum_eq_zero (fun t _ => (h t).closed)⟩

lemma cls_sum {ι : Type*} (s : Finset ι) {f : ι → Form X}
    (h : ∀ t, Cocycle i (f t)) :
    cls _ (.sum s h) = ∑ t ∈ s, cls _ (h t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, cls_zero]
  | @insert t s ht ih =>
    conv_rhs => rw [Finset.sum_insert ht, ← ih, ← cls_add]
    exact cls_congr (Finset.sum_insert ht)

end OAI.AlgebraicGeometry.Langlands.Betti.Form
