module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Integral bar chains

Basic identities for the simplices and their boundary on the homogeneous
resolution (`bord`) and on the orbits (`delta`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

variable {G H K : Type}

section
variable (s : Slat G)

theorem map_map (f : G → H) (g : H → K) :
    (s.map f).map g = s.map (g ∘ f) := by
  induction s <;> simp [Slat.map, *]

theorem map_id :
    s.map id = s := by
  induction s <;> simp [Slat.map, *]

theorem head_map (f : G → H) :
    (s.map f).head = f s.head := by cases s <;> rfl

theorem len_map (f : G → H) :
    (s.map f).len = s.len := by induction s <;> simp [len, Slat.map, *]

theorem aug_map (f : G → H) :
    (s.map f).aug = s.aug := by cases s <;> rfl

theorem aug_eq :
    s.aug = if s.len = 0 then 1 else 0 := by cases s <;> simp [aug, len]

theorem bord_map (f : G → H) :
    (s.map f).bord = s.bord.mapDomain (Slat.map f) := by
  induction s with
  | tip => simp [bord, Slat.map]
  | add v s ih =>
    rw [Slat.map, bord, bord, ih, aug_map, Finsupp.mapDomain_sub, Finsupp.mapDomain_sub,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp,
      ← Finsupp.mapDomain_comp]
    rfl

section
open Finsupp

theorem aug_bord :
    linearCombination ℤ aug s.bord = 0 := by
  cases s with
  | tip => simp [bord]
  | add v s =>
    rw [bord, map_sub, map_sub, linearCombination_mapDomain,
      show aug ∘ add v = 0 from rfl]
    simp [aug]

/-- Coning on homogeneous chains. -/
theorem bord_cone (v : G) (w : Slat G →₀ ℤ) :
    linearCombination ℤ bord (w.mapDomain (add v)) =
      w - (linearCombination ℤ bord w).mapDomain (add v) -
        single (tip v) (linearCombination ℤ aug w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w x ih ig =>
    rw [mapDomain_add, map_add, ih, ig, map_add, map_add, mapDomain_add, single_add]
    rw [sub_add_sub_comm, sub_add_sub_comm]
  | single t k =>
    rw [mapDomain_single, linearCombination_single, bord, linearCombination_single,
      linearCombination_single, mapDomain_smul, smul_sub, smul_sub]
    simp

theorem bord_bord :
    linearCombination ℤ bord s.bord = 0 := by
  induction s with
  | tip => simp [bord]
  | add v s ih =>
    rw [bord, map_sub, map_sub, bord_cone, ih, aug_bord]
    simp [bord]

end

section Faces

variable {s t : Slat G}

theorem Touches.len (h : s.Touches t) :
    s.len = t.len + 1 := by
  induction h <;> simp [Slat.len, *]

theorem touches_finite (s : Slat G) : {t | s.Touches t}.Finite := by
  induction s with
  | tip => exact Set.finite_empty.subset (fun _ h => by cases h)
  | add v s ih =>
    apply (((ih.image (add v)).insert (tip v)).insert s).subset
    intro t h
    cases h with
    | first => exact .inl rfl
    | second => exact .inr (.inl rfl)
    | later _ h => exact .inr (.inr ⟨_, h, rfl⟩)

open Finsupp

theorem touches_bord (h : s.bord t ≠ 0) : s.Touches t := by
  classical
  induction s generalizing t with
  | tip => exact (h rfl).elim
  | add v s ih =>
    by_cases g : (s.bord.mapDomain (add v)) t = 0
    swap
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (mapDomain_support (mem_support_iff.mpr g))
      exact .later v (ih (mem_support_iff.mp hu))
    rw [bord, sub_apply, sub_apply, g, sub_zero] at h
    by_cases e : s = t
    · subst t; exact .first ..
    rw [single_apply, _root_.ite_eq_right e, single_apply] at h
    split_ifs at h with a
    · subst t
      cases s
      · exact .second ..
      · simp [aug] at h
    simp at h

theorem len_bord (h : s.bord t ≠ 0) :
    s.len = t.len + 1 :=
  (touches_bord h).len

end Faces

end

variable [Group G]

section
variable (s : Slat G) (g h : G)

theorem len_tag : (s.tag g).len = s.len := len_map ..

theorem head_tag : (s.tag g).head = s.head * g := head_map ..

theorem aug_tag : (s.tag g).aug = s.aug := aug_map ..

theorem bord_tag : (s.tag g).bord = s.bord.mapDomain (tag g) := bord_map ..

theorem tag_one : s.tag 1 = s := by
  rw [tag, show (· * (1:G)) = id from funext fun x => mul_one x, map_id]

theorem tag_tag : (s.tag g).tag h = s.tag (g*h) := by
  unfold tag
  rw [map_map]
  exact congrArg (s.map) (funext fun x => mul_assoc x g h)

theorem head_core : s.core.head = 1 := by simp [core, head_tag]

theorem len_core : s.core.len = s.len := len_tag ..

theorem aug_core : s.core.aug = s.aug := aug_tag ..

theorem core_tag : (s.tag g).core = s.core := by simp [core, head_tag, tag_tag]

theorem tag_core : s.core.tag s.head = s := by simp [core, tag_tag, tag_one]

theorem core_of_head {t : Slat G} (h : t.head = 1) : t.core = t := by simp [core, h, tag_one]

open Finsupp

theorem delta_tag : (s.tag g).delta = s.delta := by
  unfold delta
  rw [bord_tag, ← mapDomain_comp,
    show core ∘ tag g = core from funext fun t => t.core_tag g]

theorem delta_core : s.core.delta = s.delta := delta_tag ..

theorem aug_delta :
    linearCombination ℤ aug s.delta = 0 := by
  rw [delta, linearCombination_mapDomain,
    show aug ∘ core = (@aug G) from funext fun t => t.aug_core, aug_bord]

theorem delta_delta :
    linearCombination ℤ delta s.delta = 0 := by
  rw [delta, linearCombination_mapDomain]
  have eq : (delta ∘ core : Slat G → _) = ⇑(lmapDomain ℤ ℤ core) ∘ bord :=
    funext fun t => t.delta_core
  rw [eq, ← apply_linearCombination, bord_bord, map_zero]

theorem of_delta {s t : Slat G} (h : s.delta t ≠ 0) :
    ∃ u, s.bord u ≠ 0 ∧ u.core = t := by
  classical
  rw [delta] at h
  simpa using mapDomain_support (mem_support_iff.mpr h)

theorem head_delta {s t : Slat G} (h : s.delta t ≠ 0) :
    t.head = 1 := by
  obtain ⟨_, _, rfl⟩ := of_delta h
  exact head_core ..

theorem len_delta {s t : Slat G} (h : s.delta t ≠ 0) :
    s.len = t.len + 1 := by
  obtain ⟨u, i, rfl⟩ := of_delta h
  rw [len_core, len_bord i]

end

open Finsupp
variable [Group H] (s : Slat G) (g : G) (f : G →* H)

theorem map_tag :
    (s.tag g).map f = (s.map f).tag (f g) := by
  unfold tag
  rw [map_map, map_map]
  exact congrArg s.map (funext fun x => map_mul f x g)

theorem map_core :
    s.core.map f = (s.map f).core := by
  unfold core
  rw [map_tag, head_map, map_inv]

theorem delta_map :
    (s.map f).delta = s.delta.mapDomain (Slat.map f) := by
  rw [delta, bord_map, ← mapDomain_comp, delta, ← mapDomain_comp,
    show Slat.map f ∘ core = core ∘ Slat.map f from funext fun t => map_core t f]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
