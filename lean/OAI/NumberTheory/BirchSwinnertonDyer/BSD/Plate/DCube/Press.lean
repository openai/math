module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DCube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology

/-!
# Collapsing an extendible cube to its first term
-/

@[expose] public section


/-!
If restriction to each deeper face has lifts preserving vanishing on other
faces, a cube computes the cohomology of a single complex: the subcomplex
at the empty face killed by all restrictions. Explicit cocycle descent.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DCube

open CategoryTheory Dia Finset
universe u v

variable {C : Type u} [Category.{v} C] {I : Type} [LinearOrder I]
variable (P : DCube C I) (T : Theory C)

/-- Restriction along coordinate i. -/
abbrev res (i : I) (s : Finset I) :
    (T.obj (P.X s)).Hom (T.obj (P.X (insert i s))) :=
  T.pull (P.face (subset_insert _ _))

/-- An extension hypothesis. -/
def Extendible : Prop :=
  ∀ (i : I) (s : Finset I), i ∉ s → ∀ x, ∃ y, P.res T i s y = x ∧
    ∀ j : I, P.res T j (insert i s) x = 0 → P.res T j s y = 0

/-- Vanishes on all faces. -/
def FacesZero (x : T.obj (P.X ∅)) : Prop := ∀ i : I, P.res T i ∅ x = 0

variable [Finite I]

/-- Accessor. -/
abbrev cell (s : Finset I) : P.dia.eval T →+ T.obj (P.X s) :=
  P.dia.proj T s

theorem cell_ext {x y} (h : ∀ s, P.cell T s x = P.cell T s y) : x = y :=
  Dia.eval_ext h

theorem d_cell (x : P.dia.eval T) (s) :
    P.cell T s ((P.dia.eval T).d x) =
      tw s.card ((T.obj (P.X s)).d (P.cell T s x)) +
        ∑ i ∈ s, sign s i • T.pull (P.face (erase_subset _ _)) (P.cell T (s.erase i) x) := by
  refine (get_d P.dia T x s).trans ?_
  rw [δ_dia, δ_apply]
  congr 1
  simp; rfl

theorem d_cell_empty (x : P.dia.eval T) :
    P.cell T ∅ ((P.dia.eval T).d x) = (T.obj (P.X ∅)).d (P.cell T ∅ x) := by
  simp [d_cell]

/-- Components containing i are zero. -/
def Killed (x : P.dia.eval T) (i : I) : Prop :=
  ∀ s, i ∈ s → P.cell T s x = 0

variable {P T} {x : P.dia.eval T} {i : I}

theorem killed_iff :
    P.Killed T x i ↔ ∀ s, i ∉ s → P.cell T (insert i s) x = 0 :=
  ⟨fun h _ _ => h _ (mem_insert_self ..), fun h s hi => by
    rw [← insert_erase hi]; exact h _ (notMem_erase _ _)⟩

private theorem res_congr {s t s' : Finset I}
    (h : s ⊆ t) (h' : s' ⊆ t) (e : s = s') :
    T.pull (P.face h) (P.cell T s x) = T.pull (P.face h') (P.cell T s' x) := by subst e; rfl

theorem Killed.d_insert (h : P.Killed T x i) {s : Finset I} (hi : i ∉ s) :
    P.cell T (insert i s) ((P.dia.eval T).d x) =
      sign (insert i s) i • P.res T i s (P.cell T s x) := by
  rw [d_cell, h _ (mem_insert_self ..), map_zero, tw_zero, zero_add,
    sum_eq_single_of_mem i (mem_insert_self ..)]
  · exact congrArg (_ • ·) (res_congr _ _ (erase_insert hi))
  · intro j _ e
    rw [h _ (mem_erase.mpr ⟨Ne.symm e, mem_insert_self ..⟩), map_zero, smul_zero]

theorem Killed.d_iff (h : P.Killed T x i) :
    P.Killed T ((P.dia.eval T).d x) i ↔ ∀ s, P.res T i s (P.cell T s x) = 0 := by
  rw [killed_iff]
  constructor
  · intro d s
    by_cases hi : i ∈ s
    · rw [h _ hi, map_zero]
    · have e := d s hi
      rwa [h.d_insert hi, sign, sg_smul_eq_tw, tw_eq_zero] at e
  · intro d s hi
    rw [h.d_insert hi, d, smul_zero]

namespace Extendible

theorem step (h : P.Extendible T) (d : ∀ j, P.Killed T ((P.dia.eval T).d x) j) (i : I) :
    ∃ y, ∀ j, (j = i ∨ P.Killed T x j) → P.Killed T (x - (P.dia.eval T).d y) j := by
  have L (s : Finset I) : ∃ y : T.obj (P.X s),
      (i ∈ s → y = 0) ∧
      (i ∉ s → sign (insert i s) i • P.res T i s y = P.cell T (insert i s) x) ∧
      (∀ j ∈ s, P.Killed T x j → y = 0) ∧
      (∀ j, P.Killed T x j → P.res T j s y = 0) := by
    by_cases hi : i ∈ s
    · exact ⟨0, fun _ => rfl, fun k => (k hi).elim, fun _ _ _ => rfl,
        fun _ _ => map_zero _⟩
    by_cases e : P.cell T (insert i s) x = 0
    · exact ⟨0, fun _ => rfl, fun _ => by rw [map_zero, smul_zero, e], fun _ _ _ => rfl,
        fun _ _ => map_zero _⟩
    obtain ⟨y, hy, hy'⟩ := h i s hi (P.cell T (insert i s) x)
    refine ⟨sign (insert i s) i • y, fun k => (hi k).elim, fun _ => ?_,
      fun _ hj kj => (e (kj _ (mem_insert_of_mem hj))).elim,
      fun j kj => ?_⟩
    · rw [map_zsmul, hy, sign, sg_smul_sg]
    · rw [map_zsmul, hy' j ((kj.d_iff).mp (d j) _), smul_zero]
  choose y iy ry ky fy using L
  let z := P.dia.pack T y
  have e (s) : P.cell T s z = y s := rfl
  refine ⟨z, fun j hj => ?_⟩
  rcases hj with rfl | k
  · have kz : P.Killed T z j := iy
    rw [killed_iff]
    intro s hs
    rw [map_sub, kz.d_insert hs, e, ry s hs, sub_self]
  · have kz : P.Killed T z j := fun s hs => ky s j hs k
    have kd := kz.d_iff.mpr fun s => fy s j k
    intro s hs
    rw [map_sub, k s hs, kd s hs, sub_self]

theorem descend (h : P.Extendible T) (d : ∀ i, P.Killed T ((P.dia.eval T).d x) i) :
    ∃ y, ∀ i, P.Killed T (x - (P.dia.eval T).d y) i := by
  have L (s : Finset I) : ∃ y, ∀ i ∈ s, P.Killed T (x - (P.dia.eval T).d y) i := by
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨z, hz⟩ := h.step (x := x - (P.dia.eval T).d y) (by simpa) i
      refine ⟨y + z, fun j hj => ?_⟩
      rw [map_add, ← sub_sub]
      exact hz _ ((mem_insert.mp hj).imp_right (hy j))
  let := Fintype.ofFinite I
  simpa using L univ

end Extendible

variable (P T)

/-- Put a cochain in the first component. -/
@[instance_reducible]
def seed : T.obj (P.X ∅) →+ P.dia.eval T :=
  (P.dia.pack T).comp <|
    AddMonoidHom.single (fun s : Finset I => T.obj (P.X s)) ∅

theorem seed_empty (a) : P.cell T ∅ (P.seed T a) = a :=
  Pi.single_eq_same (M := fun s : Finset I => T.obj (P.X s)) ∅ a

theorem seed_ne (a) {s : Finset I} (hs : s ≠ ∅) : P.cell T s (P.seed T a) = 0 :=
  Pi.single_eq_of_ne hs _

theorem seed_injective : Function.Injective (P.seed T) :=
  Function.LeftInverse.injective (P.seed_empty T)

/-- Test for agreement with a first-component cochain. -/
theorem eq_seed {a} {x : P.dia.eval T} (e : P.cell T ∅ x = a)
    (v : ∀ s, s ≠ ∅ → P.cell T s x = 0) : x = P.seed T a := by
  apply P.cell_ext T
  intro s
  by_cases h : s = ∅
  · rw [h, seed_empty, e]
  · rw [v s h, seed_ne _ _ _ h]

theorem killed_seed (a i) : P.Killed T (P.seed T a) i :=
  fun _ h => P.seed_ne T a (Finset.nonempty_iff_ne_empty.mp ⟨_, h⟩)

theorem eq_seed_of_killed {a} {x : P.dia.eval T} (e : P.cell T ∅ x = a)
    (k : ∀ i, P.Killed T x i) : x = P.seed T a := by
  apply P.eq_seed T e
  intro s h
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
  exact k i s hi

theorem part_seed (a n) :
    (P.dia.eval T).part n (P.seed T a) = P.seed T ((T.obj (P.X ∅)).part n a) := by
  have g (s) : P.cell T s ((P.dia.eval T).part n (P.seed T a)) =
      (T.obj (P.X s)).part (n - s.card) (P.cell T s (P.seed T a)) :=
    get_part P.dia T _ _ _
  exact P.eq_seed T (by simp [g, seed_empty]) (fun s h => by rw [g, seed_ne _ _ _ h, map_zero])

theorem seed_smul {R : Type} [CommRing R] [∀ X, Module R (T.obj X)] (r : R) (a) :
    P.seed T (r • a) = r • P.seed T a := by
  have g (s) : P.cell T s (r • P.seed T a) = r • P.cell T s (P.seed T a) :=
    congrFun (get_smul P.dia T r (P.seed T a)) s
  exact (P.eq_seed T (by rw [g, seed_empty]) (fun s h => by rw [g, seed_ne _ _ _ h, smul_zero])).symm

theorem d_seed {a} (v : P.FacesZero T a) :
    (P.dia.eval T).d (P.seed T a) = P.seed T ((T.obj (P.X ∅)).d a) := by
  refine P.eq_seed_of_killed T (by rw [d_cell_empty, seed_empty]) (fun i => ?_)
  refine (P.killed_seed T a i).d_iff.mpr fun s => ?_
  by_cases h : s = ∅
  · subst s; rw [seed_empty]; exact v i
  · rw [seed_ne _ _ _ h, map_zero]

theorem cycle_seed {a} (v : P.FacesZero T a) (da : (T.obj (P.X ∅)).Cycle a) :
    (P.dia.eval T).Cycle (P.seed T a) := by
  rw [DG.Cycle, d_seed P T v, da, map_zero]

theorem Extendible.represent (h : P.Extendible T)
    (x : P.dia.eval T) (d : ∀ i, P.Killed T ((P.dia.eval T).d x) i) :
    ∃ (a : T.obj (P.X ∅)) (y : P.dia.eval T), P.FacesZero T a ∧
      x = P.seed T a + (P.dia.eval T).d y := by
  obtain ⟨y, k⟩ := h.descend d
  exact ⟨_, y, fun i => (k i).d_iff.mp (by simpa using d i) _,
    sub_eq_iff_eq_add.mp (P.eq_seed_of_killed T rfl k)⟩

theorem Extendible.represent_cycle (h : P.Extendible T)
    (x : P.dia.eval T) (d : (P.dia.eval T).Cycle x) :
    ∃ (a : T.obj (P.X ∅)) (y : P.dia.eval T), P.FacesZero T a ∧ (T.obj (P.X ∅)).Cycle a ∧
      x = P.seed T a + (P.dia.eval T).d y := by
  obtain ⟨a, y, v, rfl⟩ := h.represent P T x (fun _ _ _ => by rw [d, map_zero])
  rw [DG.Cycle, map_add, DG.d_d, add_zero, d_seed P T v, ← map_zero (P.seed T)] at d
  exact ⟨_, _, v, P.seed_injective T d, rfl⟩

variable {A : DG} (f : A.Hom (T.obj (P.X ∅))) (v : ∀ a, P.FacesZero T (f a))

/-- Map into the total complex via the first component. -/
@[instance_reducible]
def sow (v : ∀ a, P.FacesZero T (f a)) : A.Hom (P.dia.eval T) :=
  .mkZero ((P.seed T).comp f.toAddMonoidHom)
    (fun _ _ h => (P.part_seed T _ _).trans (congrArg _ (f.deg₀ h)))
    (fun x => (P.d_seed T (v x)).trans (congrArg _ (f.d_apply₀ x)))

theorem sow_apply (a) : P.sow T f v a = P.seed T (f a) := rfl

theorem sow_linear {R : Type} [CommRing R] [Module R A] [∀ X, Module R (T.obj X)]
    (h : f.Linear R) : (P.sow T f v).Linear R := by
  intro r x
  rw [sow_apply, sow_apply, h, seed_smul]

/-- Cube totalization computes cohomology of any model for the
kernel of face restrictions. -/
theorem qi_sow (h : P.Extendible T) (inj : Function.Injective f)
    (ran : ∀ x, P.FacesZero T x → ∃ a, f a = x) : (P.sow T f v).QI := by
  constructor
  · rw [DG.Hom.H_injective_iff]
    rintro x _ ⟨z, dz⟩
    rw [sow_apply] at dz
    obtain ⟨a, y, va, rfl⟩ := h.represent P T z (dz.symm ▸ P.killed_seed T _)
    obtain ⟨b,rfl⟩ := ran a va
    rw [map_add, DG.d_d, add_zero, d_seed P T va, f.d_apply₀] at dz
    exact ⟨b, inj (P.seed_injective T dz)⟩
  · rw [DG.Hom.H_surjective_iff]
    intro x dx
    obtain ⟨a, y, va, da, rfl⟩ := h.represent_cycle P T x dx
    obtain ⟨b,rfl⟩ := ran a va
    exact ⟨b, f.cycle_of inj da, y, by rw [sow_apply, add_sub_cancel_left]⟩

variable {T}

theorem cell_eval {U : Theory C} (α : T.Hom U) (s x) :
    P.cell U s (α.eval P.dia x) = α.app _ (P.cell T s x) := rfl

theorem eval_seed {U : Theory C} (α : T.Hom U) (x) :
    α.eval P.dia (P.seed T x) = P.seed U (α.app _ x) := by
  refine P.eq_seed U ?_ (fun s h => ?_)
  · rw [cell_eval, seed_empty]
  · rw [cell_eval, seed_ne _ _ _ h, map_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DCube
