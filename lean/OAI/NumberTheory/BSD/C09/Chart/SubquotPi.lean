module

public import OAI.NumberTheory.BSD.C09.Chart.Subquot
public import OAI.NumberTheory.BSD.Cat.Mat.Defs

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot

variable {C : Stage}

section

variable {A X B Y : C.Obj} (q : B.Subquot Y)

theorem mem_part_iff {y U} : y ∈ q.part U ↔ ∃ x, q.r x y ∧ x ∈ U := by
  rw [part, Hom.mem_map]
  simp only [Hom.mem_comap, q.r_iff]
  constructor
  · exact fun ⟨z, h, e⟩ => ⟨_, ⟨z, rfl, e⟩, h⟩
  · rintro ⟨_, ⟨z, rfl, e⟩, h⟩
    exact ⟨z, h, e⟩

/-! ### Change coordinates -/

variable (e : A ≅ₒ B) (f : X ≅ₒ Y)

/-- Pull back the relation by a pair of isomorphisms. -/
def along : A.Subquot X :=
  (epi e.hom e.surjective).trans (q.trans (mono f.hom f.injective))

theorem r_along (a : A) (x : X) : (q.along e f).r a x ↔ q.r (e a) (f x) := by
  simp [along, trans_r, Iso.hom_apply]

theorem pull_along (U : X.Cut) :
    (q.along e f).pull U = e.hom.comap (q.pull (f.hom.map U)) := by
  rw [along, trans_pull, trans_pull, epi_pull, mono_pull]

theorem pull_along_bot :
    (q.along e f).pull ⊥ = e.hom.comap (q.pull ⊥) := by
  rw [pull_along, Hom.map_bot]

theorem pull_along_top :
    (q.along e f).pull ⊤ = e.hom.comap (q.pull ⊤) := by
  rw [pull_along, Hom.map_top, Hom.range_eq_top.mpr f.surjective]

theorem sqIso_along : (q.along e f).SqIso q e f :=
  q.r_along e f

theorem along_along {A' X' : C.Obj} (d : A' ≅ₒ A) (g : X' ≅ₒ X) :
    (q.along e f).along d g = q.along (d.trans e) (g.trans f) :=
  ext fun _ _ => by rw [r_along, r_along, r_along]; rfl

theorem along_refl :
    q.along (.refl _) (.refl _) = q :=
  ext fun _ _ => q.r_along ..

theorem SqIso.eq_along {p : A.Subquot X} {q : B.Subquot Y}
    {e : A ≅ₒ B} {f : X ≅ₒ Y} (h : p.SqIso q e f) :
    p = q.along e f :=
  ext fun a x => (h a x).trans (q.r_along ..).symm

theorem eq_along_iff (p : A.Subquot X) :
    p = q.along e f ↔ p.SqIso q e f :=
  ⟨by rintro rfl; exact q.sqIso_along e f, fun h => h.eq_along⟩

end

/-! ### Finite products -/

variable {ι : Type} [Finite ι]
variable {A X : ι → C.Obj} (q : ∀ i, (A i).Subquot (X i))

/-- Direct sum of subquotients. -/
def pi : (C.pi A).Subquot (C.pi X) where
  r := Corr.ofCut
    ((Hom.pi fun i => (eval A i).prodMap (eval X i)).comap
      (Cut.pi fun i => (q i).r.cut))
  cover := by
    refine Corr.ext fun x y => ?_
    change (∃ a : C.pi A,
      (∀ i, (q i).r (a i) (x i)) ∧ ∀ i, (q i).r (a i) (y i)) ↔ x = y
    constructor
    · rintro ⟨a, ha, hb⟩
      exact funext fun i => (q i).cover.unique (ha i) (hb i)
    · rintro rfl
      choose a ha using fun i => (q i).cover.hit (x i)
      exact ⟨a, ha, ha⟩

theorem r_pi (a : C.pi A) (x : C.pi X) :
    (pi q).r a x ↔ ∀ i, (q i).r (a i) (x i) := .rfl

theorem pull_pi (U : ∀ i, (X i).Cut) :
    (pi q).pull (Cut.pi U) = Cut.pi (fun i => (q i).pull (U i)) := by
  refine Cut.ext fun a => ?_
  simp only [mem_pull, Cut.mem_pi, r_pi]
  constructor
  · rintro ⟨x, hr, hx⟩
    exact fun i => ⟨x i, hr i, hx i⟩
  · intro h
    choose x hr hx using h
    exact ⟨x, hr, hx⟩

theorem part_pi (U : ∀ i, (A i).Cut) :
    (pi q).part (Cut.pi U) = Cut.pi (fun i => (q i).part (U i)) := by
  refine Cut.ext fun x => ?_
  simp only [mem_part_iff, Cut.mem_pi, r_pi]
  constructor
  · rintro ⟨a, hr, ha⟩
    exact fun i => ⟨a i, hr i, ha i⟩
  · intro h
    choose a hr ha using h
    exact ⟨a, hr, ha⟩

theorem pi_pull_top : (pi q).pull ⊤ = Cut.pi (fun i => (q i).pull ⊤) := by
  rw [← pull_pi, Cut.pi_top]

theorem pi_pull_bot : (pi q).pull ⊥ = Cut.pi (fun i => (q i).pull ⊥) := by
  rw [← pull_pi, Cut.pi_bot]

theorem sq_eval (i : ι) : (pi q).Sq (q i) (eval A i) (eval X i) :=
  fun _ _ h => (r_pi ..).mp h i

theorem sq_single [DecidableEq ι] (i : ι) :
    (q i).Sq (pi q) (single A i) (single X i) := by
  intro a x h
  refine (r_pi ..).mpr fun j => ?_
  by_cases e : j = i
  · subst j
    rwa [single_apply_same, single_apply_same]
  · rw [single_apply_of_ne e, single_apply_of_ne e]
    exact Corr.zeros _

variable {q}

theorem sq_pi {B Y : C.Obj} {p : B.Subquot Y} {f : ∀ i, B ⟶ₒ A i} {g : ∀ i, Y ⟶ₒ X i}
    (h : ∀ i, p.Sq (q i) (f i) (g i)) :
    p.Sq (pi q) (Hom.pi f) (Hom.pi g) :=
  fun _ _ h' => (r_pi ..).mpr fun i => h i h'

theorem sq_descPi {B Y : C.Obj} {p : B.Subquot Y} {f : ∀ i, A i ⟶ₒ B} {g : ∀ i, X i ⟶ₒ Y}
    (h : ∀ i, (q i).Sq p (f i) (g i)) :
    (pi q).Sq p (Hom.descPi f) (Hom.descPi g) := by
  intro a x hr
  let := Fintype.ofFinite ι
  rw [Hom.descPi_apply, Hom.descPi_apply]
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact p.r.zeros
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact p.r.cut.add_mem (h i (sq_eval q i hr)) ih

variable {B Y : ι → C.Obj} {p : ∀ i, (B i).Subquot (Y i)}

theorem Sq.pi {f : ∀ i, A i ⟶ₒ B i} {g : ∀ i, X i ⟶ₒ Y i}
    (h : ∀ i, (q i).Sq (p i) (f i) (g i)) :
    (Subquot.pi q).Sq (Subquot.pi p) (Hom.piMap f) (Hom.piMap g) :=
  fun _ _ h' => (r_pi ..).mpr fun i => h i (sq_eval q i h')

theorem SqIso.pi {e : ∀ i, A i ≅ₒ B i} {f : ∀ i, X i ≅ₒ Y i}
    (h : ∀ i, (q i).SqIso (p i) (e i) (f i)) :
    (Subquot.pi q).SqIso (Subquot.pi p) (Iso.pi e) (Iso.pi f) := by
  intro a x
  rw [r_pi, r_pi]
  exact forall_congr' fun i => h i _ _

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot
