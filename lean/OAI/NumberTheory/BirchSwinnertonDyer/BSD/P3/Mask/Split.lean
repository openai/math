module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Compass
public import OAI.NumberTheory.BirchSwinnertonDyer.ProbeSubobject
import Mathlib.Tactic.Abel

/-!
# Interval projections on ambient classes

Given a binary rectangle system inside an ambient group, we construct
the interval projections. Data: direction desk (contains the pole from
which to project on this axis). The function on ambient elements just
needs this desk and no other rectangle bounds; it is meaningful on each
rectangle in which this axis is set to this pole.

Arc projection is defined by low cuts and subtraction. To get membership
in the arc rectangle we also use meet of rectangle groups, only applied
later to discrete alphabets (for real alphabets we don't assume the meet
of *fields* commutes with real sections).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD.P2 _root_.CategoryTheory CategoryTheory Probe

universe u
variable {b : ℝ} {P : Probe.{u}} {X Y : P.RAb} {U V : P.C}
variable {D E : BoxAt b}

structure Splits (R : BoxAt b → Subobject X) : Prop where
  mono : Monotone R
  split : ∀ {i D E F}, Box.Split i D E F → ∀ ⦃U : P.C⦄ ⦃x : X U⦄, (R D).part x →
    ∃! y, (R E).part y ∧ (R F).part (x-y)

variable (R : BoxAt b → Subobject X) (d : Desk) (t : ℝ)

open Classical in
def lowCut (x : X U) : X U :=
  if h : ∃ y D, (R (d.low D t)).part y ∧ (R (d.high D t)).part (x-y) then h.choose else 0

def project (I : Arc) (x : X U) : X U :=
  lowCut R d I.r x - lowCut R d I.l x

theorem sum_project {n : ℕ} (hn : 0 < n) (I : Arc) (x : X U) :
    ∑ j : Fin n, project R d (I.mesh j) x = project R d I x :=
  I.sum_mesh_diff (fun t => lowCut R d t x) hn

namespace Splits

variable {R} (H : Splits R) {x y : X U} {d t}
include H

theorem mem (h : D ≤ E) : (R D).part x → (R E).part x :=
  fun hx => Subobject.part_mono (H.mono h) hx

section
variable (hs : 0 ≤ t) (ht : t ≤ 1)
include hs ht

theorem lowCut_eq
    (hl : (R (d.low D t)).part y)
    (hr : (R (d.high D t)).part (x-y)) :
    lowCut R d t x = y := by
  have hx : (R (d.full D)).part x := by
    have a := H.mem (d.low_le D ht) hl
    have e := H.mem (d.high_le D hs) hr
    simpa using (R (d.full D)).isGroup_part.add e a
  have q : ∃ y D, (R (d.low D t)).part y ∧ (R (d.high D t)).part (x-y) :=
    ⟨y, D, hl, hr⟩
  rw [lowCut,_root_.dite_eq_left q]
  obtain ⟨E,a,e⟩ := q.choose_spec
  exact (H.split (d.split (D ⊔ E) hs ht)
      (H.mem (d.full_mono le_sup_left) hx)).unique
    ⟨H.mem (d.low_mono le_sup_right le_rfl) a,
     H.mem (d.high_mono le_sup_right le_rfl) e⟩
    ⟨H.mem (d.low_mono le_sup_left le_rfl) hl,
     H.mem (d.high_mono le_sup_left le_rfl) hr⟩

theorem lowCut_spec (hx : (R (d.full D)).part x) :
    (R (d.low D t)).part (lowCut R d t x) ∧
      (R (d.high D t)).part (x - lowCut R d t x) := by
  obtain ⟨y,⟨hl,hr⟩,_⟩ := H.split (d.split D hs ht) hx
  rw [H.lowCut_eq hs ht hl hr]
  exact ⟨hl,hr⟩

theorem lowCut_id (hx : (R (d.low D t)).part x) :
    lowCut R d t x = x :=
  H.lowCut_eq hs ht hx (by rw [sub_self]; exact (R _).part.zero)

theorem lowCut_kill (hx : (R (d.high D t)).part x) :
    lowCut R d t x = 0 :=
  H.lowCut_eq hs ht (R (d.low D t)).part.zero (by rwa [sub_zero])

theorem lowCut_res (a : V ⟶ U) (hx : (R (d.full D)).part x) :
    lowCut R d t (X.res a x) = X.res a (lowCut R d t x) := by
  obtain ⟨pl,pr⟩ := H.lowCut_spec hs ht hx
  exact H.lowCut_eq hs ht ((R (d.low D t)).part.res a pl)
    (by rw [← X.res_sub]; exact (R _).part.res a pr)

theorem lowCut_add
    (hx : (R (d.full D)).part x) (hy : (R (d.full D)).part y) :
    lowCut R d t (x+y) = lowCut R d t x + lowCut R d t y := by
  obtain ⟨xl,xr⟩ := H.lowCut_spec hs ht hx
  obtain ⟨yl,yr⟩ := H.lowCut_spec hs ht hy
  refine H.lowCut_eq hs ht ((R (d.low D t)).isGroup_part.add xl yl) ?_
  rw [add_sub_add_comm]
  exact (R _).isGroup_part.add xr yr

theorem lowCut_flip (hx : (R (d.full D)).part x) :
    lowCut R d.flip t x = x - lowCut R d (1-t) x := by
  obtain ⟨pl,pr⟩ := H.lowCut_spec (sub_nonneg.mpr ht) (sub_le_self _ hs) hx
  exact H.lowCut_eq hs ht (D:=D) pr (by rw [sub_sub_cancel,Desk.flip_high]; exact pl)

/-- Compatibility under a coefficient change, or more generally
any map additive and respecting rectangle membership at sections.
(The target's axis background may differ provided the two subpieces
correspond.) -/
theorem lowCut_map {S : BoxAt b → Subobject Y} (K : Splits S)
    (f : X U →+ Y V)
    (hl : ∀ x, (R (d.low D t)).part x → (S (d.low E t)).part (f x))
    (hr : ∀ x, (R (d.high D t)).part x → (S (d.high E t)).part (f x))
    (hx : (R (d.full D)).part x) :
    f (lowCut R d t x) = lowCut S d t (f x) := by
  obtain ⟨pl,pr⟩ := H.lowCut_spec hs ht hx
  exact (K.lowCut_eq hs ht (hl _ pl) (by rw [← map_sub]; exact hr _ pr)).symm

end

theorem lowCut_zero (hx : (R (d.full D)).part x) :
    lowCut R d 0 x = 0 :=
  H.lowCut_kill le_rfl zero_le_one (by rwa [Desk.high_zero])

theorem lowCut_one (hx : (R (d.full D)).part x) :
    lowCut R d 1 x = x :=
  H.lowCut_id zero_le_one le_rfl (by rwa [Desk.low_one])

section
variable (I : Arc)

theorem project_res (a : V ⟶ U) (hx : (R (d.full D)).part x) :
    project R d I (X.res a x) = X.res a (project R d I x) := by
  rw [project,project,X.res_sub,H.lowCut_res I.r_nonneg I.le_one a hx,
    H.lowCut_res I.nonneg I.l_le_one a hx]

theorem project_add
    (hx : (R (d.full D)).part x) (hy : (R (d.full D)).part y) :
    project R d I (x+y) = project R d I x + project R d I y := by
  rw [project,H.lowCut_add I.r_nonneg I.le_one hx hy,
    H.lowCut_add I.nonneg I.l_le_one hx hy,add_sub_add_comm]
  rfl

theorem project_id (hx : (R (d.arc D I)).part x) : project R d I x = x := by
  rw [project,
    H.lowCut_id I.r_nonneg I.le_one (H.mem (d.arc_le_low D I le_rfl) hx),
    H.lowCut_kill I.nonneg I.l_le_one (H.mem (d.arc_le_high D I le_rfl) hx),sub_zero]

theorem project_kill_low (hx : (R (d.low D I.l)).part x) :
    project R d I x = 0 := by
  rw [project,H.lowCut_id I.nonneg I.l_le_one hx,
    H.lowCut_id I.r_nonneg I.le_one (H.mem (d.low_mono le_rfl I.le) hx),sub_self]

theorem project_kill_high (hx : (R (d.high D I.r)).part x) :
    project R d I x = 0 := by
  rw [project,H.lowCut_kill I.r_nonneg I.le_one hx,
    H.lowCut_kill I.nonneg I.l_le_one (H.mem (d.high_mono le_rfl I.le) hx),sub_self]

theorem project_zero (d : Desk) : project R d I (0 : X U) = 0 :=
  H.project_id I (R (d.arc .base I)).part.zero

theorem project_sum {ι : Type*} (s : Finset ι) (f : ι → X U)
    (hf : ∀ i ∈ s, (R (d.full D)).part (f i)) :
    project R d I (∑ i ∈ s, f i) = ∑ i ∈ s, project R d I (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [H.project_zero]
  | @insert i s he ih =>
    simp only [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert he, Finset.sum_insert he,
      H.project_add I hf.1 (((R _).isGroup_part.subgroup U).sum_mem hf.2), ih hf.2]

theorem project_map {S : BoxAt b → Subobject Y} (K : Splits S)
    (f : X U →+ Y V)
    (hf : ∀ D x, (R D).part x → (S D).part (f x))
    (hx : (R (d.full D)).part x) :
    f (project R d I x) = project S d I (f x) := by
  rw [project,map_sub,
    H.lowCut_map I.r_nonneg I.le_one K f (hf _) (hf _) hx,
    H.lowCut_map I.nonneg I.l_le_one K f (hf _) (hf _) hx]
  rfl

theorem project_flip (hx : (R (d.full D)).part x) :
    project R d.flip I x = project R d I.rev x := by
  rw [project,project,H.lowCut_flip I.r_nonneg I.le_one hx,
    H.lowCut_flip I.nonneg I.l_le_one hx,sub_sub_sub_cancel_left]
  rfl

theorem project_mem_low (hx : (R (d.full D)).part x) :
    (R (d.low D I.r)).part (project R d I x) :=
  (R _).isGroup_part.sub (H.lowCut_spec I.r_nonneg I.le_one hx).1
    (H.mem (d.low_mono le_rfl I.le) (H.lowCut_spec I.nonneg I.l_le_one hx).1)

theorem project_mem_high (hx : (R (d.full D)).part x) :
    (R (d.high D I.l)).part (project R d I x) := by
  have a := H.project_mem_low (d := d.flip) I.rev hx
  rwa [Desk.flip_low,H.project_flip I.rev hx,Arc.rev_r,sub_sub_cancel,
    Arc.rev_rev] at a

theorem project_mem_full (hx : (R (d.full D)).part x) :
    (R (d.full D)).part (project R d I x) :=
  H.mem (d.low_le D I.le_one) (H.project_mem_low I hx)

theorem project_mem (hi : ∀ D E, R (D ⊓ E) = R D ⊓ R E)
    (hx : (R (d.full D)).part x) :
    (R (d.arc D I)).part (project R d I x) := by
  rw [Desk.arc_eq_inf,hi,Subobject.part_inf]
  exact ⟨H.project_mem_low I hx,H.project_mem_high I hx⟩

end

theorem project_low (p : 0 < t) (q : t ≤ 1) (hx : (R (d.full D)).part x) :
    project R d (.low p q) x = lowCut R d t x := by
  simp [project,Arc.low,H.lowCut_zero hx]

theorem project_high (p : 0 ≤ t) (q : t < 1) (hx : (R (d.full D)).part x) :
    project R d (.high p q) x = x - lowCut R d t x := by
  simp [project,Arc.high,H.lowCut_one hx]

end Splits

/-! Getting actual splits -/

/-- Direct sums inside a common ambient group. -/
theorem unique_split {A B C : Subobject X} {x : X U}
    (p : (B : P.RAb) ⟶ A) (q : (C : P.RAb) ⟶ A)
    (hp : p ≫ A.arrow = B.arrow) (hq : q ≫ A.arrow = C.arrow)
    (h : Box.IsSum p q) (hx : A.part x) :
    ∃! y, B.part y ∧ C.part (x-y) := by
  obtain ⟨x,rfl⟩ := (A.part_apply _).mp hx
  obtain ⟨f,g,l,_,r,_,e⟩ := h
  have hp' (y : (B : P.RAb) U) : A.arrow (p y) = B.arrow y := RAb.congr_apply hp _
  have hq' (y : (C : P.RAb) U) : A.arrow (q y) = C.arrow y := RAb.congr_apply hq _
  refine ⟨B.arrow (f x), ⟨B.arrow_part _, ?_⟩, ?_⟩
  · have H : A.arrow x - B.arrow (f x) = C.arrow (g x) := by
      rw [sub_eq_iff_eq_add', ← hp', ← hq', ← A.arrow.app_add]
      exact congrArg _ (RAb.congr_apply e x).symm
    exact H.symm ▸ C.arrow_part _
  · rintro y ⟨hy,hz⟩
    obtain ⟨y,rfl⟩ := (B.part_apply _).mp hy
    obtain ⟨z,hz⟩ := (C.part_apply _).mp hz
    have he : x = p y + q z := by
      rw [← RAb.app_eq_iff A.arrow,A.arrow.app_add,hp',hq',hz,add_sub_cancel]
    rw [he,f.app_add,
      show f (p y) = y from RAb.congr_apply l y,
      show f (q z) = 0 from RAb.congr_apply r z,add_zero]

theorem splits_of_IsSum (mono : Monotone R)
    (H : ∀ {i D E F} (s : Box.Split i D E F),
      Box.IsSum ((R E).ofLE _ (mono s.left)) ((R F).ofLE _ (mono s.right))) :
    Splits R :=
  ⟨mono, fun s _ _ hx =>
    unique_split _ _ (Subobject.ofLE_arrow _) (Subobject.ofLE_arrow _) (H s) hx⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
