module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.HDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.TruncH

/-!
# Raw truncation subcomplexes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon.Box

open Plate CategoryTheory

variable {X Y : Land} {A B : Box X} {i j k : ℤ}

theorem Gl.sep_parts {f : Y ⟶ X} {s} (h : A.Gl f s)
    (p : ℤ → Prop) (P : Y.Pt → Prop)
    (k : ∀ ⦃Z⦄ (g : Z ⟶ Y), Et g →
      (∀ z i, p i → (A.stalk (f (g z))).part i (s (g z)) = 0) → ∀ z, P (g z))
    (y : Y.Pt) (e : ∀ i, p i → (A.stalk (f y)).part i (s y) = 0) :
    P y := by
  classical
  obtain ⟨t,ht⟩ := (A.stalk (f y)).sum_part (s y)
  let u := t.filter (fun i ↦ ¬ p i)
  have hu : ∑ i ∈ u, (A.stalk (f y)).part i (s y) = s y := (DG.sum_part_iff u).mpr (by
    intro i hi
    by_cases h : p i
    · exact e i h
    · exact (DG.sum_part_iff t).mp ht i (fun m ↦ hi (Finset.mem_filter.mpr ⟨m,h⟩)))
  refine (gl_sum u (fun i _ ↦ h.part i)).sep_eq h P ?_ y hu
  exact fun _ g eg t ↦ k g eg fun z i h ↦ (DG.sum_part_iff u).mp (t z) i
    (fun m ↦ (Finset.mem_filter.mp m).2 h)

/-- Stupid truncation above. -/
@[instance_reducible]
def tail (A : Box X) (i : ℤ) : A.Sub where
  fn x := (A.stalk x).tail i
  persist' _ _ _ h := h.sep_parts (· < i)

/-- Canonical truncation: below `i` all terms, degree `i` cycles. -/
@[instance_reducible]
def tau (A : Box X) (i : ℤ) : A.Sub where
  fn x := (A.stalk x).tau i
  persist' := by
    intro Y f s h P k y m
    obtain ⟨e,d⟩ := DG.mem_tau_iff.mp m
    refine h.sep_parts (i < ·)
      (fun y ↦ (A.stalk (f y)).Cycle ((A.stalk (f y)).part i (s y)) → P y)
      ?_ y e d
    intro Z g eg t
    exact ((h.part i).d.res g).sep (fun z ↦ P (g z)) fun _ r er b ↦
      k (r ≫ g) (er.comp eg) fun w ↦ DG.mem_tau_iff.mpr ⟨t (r w),b w⟩

variable {x : X.Pt}

theorem tail_apply : A.tail i x = (A.stalk x).tail i := rfl
theorem tau_apply : A.tau i x = (A.stalk x).tau i := rfl

theorem pull_tail (p : Y ⟶ X) : (A.tail i).pull p = (A.pull p).tail i := rfl
theorem pull_tau (p : Y ⟶ X) : (A.tau i).pull p = (A.pull p).tau i := rfl

theorem tail_anti (A : Box X) : Antitone A.tail :=
  fun _ _ e _ ↦ DG.tail_anti _ e
theorem tau_mono (A : Box X) : Monotone A.tau :=
  fun _ _ e _ ↦ DG.tau_mono _ e

theorem tail_eq_top : A.tail i = ⊤ ↔ A.RawGE i :=
  Sub.ext_iff.trans (forall_congr' fun _ ↦ DG.tail_eq_top)
theorem tau_eq_top : A.tau i = ⊤ ↔ A.RawLE i :=
  Sub.ext_iff.trans (forall_congr' fun _ ↦ DG.tau_eq_top)

theorem le_tail {S : A.Sub} : S ≤ A.tail i ↔ S.sub.RawGE i :=
  forall_congr' fun _ ↦ DG.le_tail
theorem le_tau {S : A.Sub} : S ≤ A.tau i ↔ S.sub.RawLE i :=
  forall_congr' fun _ ↦ DG.le_tau

theorem rawGE_tail (A : Box X) (i) : (A.tail i).sub.RawGE i :=
  le_tail.mp le_rfl
theorem rawLE_tau (A : Box X) (i) : (A.tau i).sub.RawLE i :=
  le_tau.mp le_rfl

theorem rawLE_tail_quot (A : Box X) (i) : (A.tail i).quot.RawLE (i-1) := by
  intro x j e a d
  obtain ⟨a,d',rfl⟩ := (A.tail i).epic_π.lift_deg (A.tail i).closed_π.deg x d
  exact ((A.tail i).π_eq_zero ..).mpr (d'.mem_tail (by omega))

theorem rawGE_tau_quot (A : Box X) (i) : (A.tau i).quot.RawGE i := by
  intro x j e a d
  obtain ⟨a,d',rfl⟩ := (A.tau i).epic_π.lift_deg (A.tau i).closed_π.deg x d
  exact ((A.tau i).π_eq_zero ..).mpr (d'.mem_tau_lt (by omega))

namespace RawMap.Closed
variable {u : A.raw B}

theorem mem_tau (cu : u.Closed k) (h : i+k ≤ j) (x a) :
    a ∈ A.tau i x → u x a ∈ B.tau j x :=
  (cu.hom x).mem_tau h

end RawMap.Closed

def tauProj (A : Box X) (i) : (A.tau i).sub.raw A.H :=
  raw.ofHom (fun x ↦ (A.stalk x).tauProj i)
    (fun _ _ t h ↦ ((A.tau i).sub_gl.mp h |>.part i).cl
      fun y ↦ DG.cycle_part_of_tau (t y).prop)

theorem closed_tauProj (A : Box X) (i) : (A.tauProj i).Closed 0 :=
  raw.closed_ofHom ..

theorem tauProj_apply (a) :
    A.tauProj i x a =
      (A.stalk x).cl ((A.stalk x).part i a.val) (DG.cycle_part_of_tau a.prop) := rfl

theorem rp_tauProj (p : Y ⟶ X) : rp p (A.tauProj i) = (A.pull p).tauProj i := rfl

end BSD.Moon.Box

namespace BSD.Plate.DG

/-- Below `i` all terms, degree `i` boundaries. -/
def low (A : DG) (i : ℤ) : A.Sub where
  carrier := {a | a ∈ A.tau i ∧ A.Boundary (A.part i a)}
  zero_mem' := ⟨(A.tau i).zero_mem, by simp⟩
  add_mem' := fun a b ↦ ⟨(A.tau i).add_mem a.1 b.1, by rw [map_add]; exact a.2.add b.2⟩
  neg_mem' := fun a ↦ ⟨(A.tau i).neg_mem a.1, by rw [map_neg]; exact a.2.neg⟩
  d_mem' := fun _ a ↦ ⟨(A.tau i).d_mem a.1, by simp⟩
  part_mem' := fun _ a j ↦ ⟨(A.tau i).part_mem a.1 j, by
    rw [part_part]; split
    · exact a.2
    · exact A.boundary_zero⟩

variable {A B : DG} {i j k : ℤ} {a : A}

theorem mem_low : a ∈ A.low i ↔ a ∈ A.tau i ∧ A.Boundary (A.part i a) := Iff.rfl

theorem low_le_tau : A.low i ≤ A.tau i := fun _ h ↦ h.1

theorem tau_le_low (e : i < j) : A.tau i ≤ A.low j :=
  fun _ h ↦ ⟨tau_mono A e.le h, by rw [(h _ e).1]; simp⟩

theorem Deg.mem_low_lt (d : A.Deg i a) (e : i < j) : a ∈ A.low j :=
  ⟨d.mem_tau_lt e, by rw [d.eq_zero e.ne']; simp⟩

theorem Hom.mem_low (f : A.Hom B k) (h : i+k ≤ j) (m : a ∈ A.low i) :
    f a ∈ B.low j := by
  rcases h.eq_or_lt with rfl|hj
  · exact ⟨f.mem_tau le_rfl m.1, by rw [f.part_apply,add_sub_cancel_right]; exact f.boundary m.2⟩
  · exact tau_le_low hj (f.mem_tau le_rfl m.1)

theorem injective_low_ι_H (A : DG) (i : ℤ) : Function.Injective (A.low i).ι.H := by
  refine Hom.injective_of_deg _ fun j a da e ↦ ?_
  rcases lt_or_ge i j with h|h
  · exact (le_tau.mp low_le_tau).H h da
  · exact Sub.ι_H_ker_of_deg (fun _ dy _ ↦ dy.mem_low_lt (by omega)) da e

theorem low_H_le (A : DG) (i : ℤ) : (A.low i).dg.H.LE (i-1) := by
  intro j hj a da
  rcases eq_or_lt_of_le (show i ≤ j by omega) with rfl|h
  · obtain ⟨x,c,d,rfl⟩ := da.exists_cl
    apply A.injective_low_ι_H
    rw [Hom.H_cl,map_zero,cl_eq_zero]
    change A.Boundary x.val
    exact (Sub.dg_deg.mp d).eq ▸ x.prop.2
  · exact (le_tau.mp low_le_tau).H h da

end BSD.Plate.DG

namespace BSD.Moon.Box

open Plate CategoryTheory

variable {X Y : Land} {A B : Box X} {i j k : ℤ}

/-- Below `i` all terms, degree `i` boundaries. -/
@[instance_reducible]
def low (A : Box X) (i : ℤ) : A.Sub where
  fn x := (A.stalk x).low i
  persist' := by
    intro Y f s h P k y m
    refine (A.tau i).persist h
      (fun y ↦ (A.stalk (f y)).Boundary ((A.stalk (f y)).part i (s y)) → P y)
      ?_ y m.1 m.2
    intro Z g eg t
    exact A.boundaries.persist ((h.part i).res g) (fun z ↦ P (g z)) fun _ r er b ↦
      k (r ≫ g) (er.comp eg) fun w ↦ ⟨t (r w),b w⟩

theorem low_apply (x) : A.low i x = (A.stalk x).low i := rfl

theorem pull_low (p : Y ⟶ X) : (A.low i).pull p = (A.pull p).low i := rfl

theorem low_le_tau : A.low i ≤ A.tau i := fun _ ↦ DG.low_le_tau
theorem tau_le_low (e : i < j) : A.tau i ≤ A.low j := fun _ ↦ DG.tau_le_low e

theorem low_mono (A : Box X) : Monotone A.low := by
  intro i j e
  rcases e.eq_or_lt with rfl|e
  · exact le_rfl
  · exact low_le_tau.trans (tau_le_low e)

theorem rawLE_low (A : Box X) (i) : (A.low i).sub.RawLE i :=
  le_tau.mp low_le_tau

theorem rawGE_low_quot (A : Box X) (i) : (A.low i).quot.RawGE i := by
  intro x j e a d
  obtain ⟨a,d',rfl⟩ := (A.low i).epic_π.lift_deg (A.low i).closed_π.deg x d
  exact ((A.low i).π_eq_zero ..).mpr (d'.mem_low_lt (by omega))

theorem RawMap.Closed.mem_low {u : A.raw B} (cu : u.Closed k) (h : i+k ≤ j) (x a) :
    a ∈ A.low i x → u x a ∈ B.low j x :=
  (cu.hom x).mem_low h

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
