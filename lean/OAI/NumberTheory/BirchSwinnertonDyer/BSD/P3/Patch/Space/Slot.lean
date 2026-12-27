module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Subspace

/-!
# Slots

The quotient `X.slot ps` imposes a finite list of relations `shift a = 0`.
`X.π ps` is the canonical projection; `IsSlot ps f` describes such a projection
(up to unique isomorphism) without referring to the choice of quotient.
These quotients compose by appending the lists, and are functorial (`Map.slot`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function

namespace BSD.P3.Patch

universe u v w z
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {d : T}
variable {ps qs : List (Cut T)} {a b : Cut T}

/-- Slot relations. -/
def rel (X : Space C T) : List (Cut T) → Subspace X
  | [] => .bot X
  | a :: ps => ((X.shift a).range (X.degree_shift a)).join (X.rel ps)

@[simp] theorem mem_rel_nil (x : X) : x ∈ X.rel [] ↔ x = 0 := by
  rw [rel, Subspace.mem_bot]

theorem mem_rel_cons (x : X) :
    x ∈ X.rel (a :: ps) ↔ ∃ y z, z ∈ X.rel ps ∧ X.shift a y + z = x := by
  rw [rel, Subspace.mem_join]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨y, rfl⟩ := (Map.mem_range ..).mp hy
    exact ⟨y, z, hz, rfl⟩
  · rintro ⟨y, z, hz, rfl⟩
    exact ⟨_, (Map.mem_range ..).mpr ⟨y, rfl⟩, z, hz, rfl⟩

theorem mem_rel_singleton (x : X) :
    x ∈ X.rel [a] ↔ ∃ y, X.shift a y = x := by
  simp [mem_rel_cons]

theorem shift_mem_rel (ha : a ∈ ps) (x : X) : X.shift a x ∈ X.rel ps := by
  induction ps with
  | nil => simp at ha
  | cons b ps ih =>
    rw [mem_rel_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · exact ⟨x, 0, Subspace.zero_mem _, add_zero _⟩
    · exact ⟨0, _, ih h, by simp⟩

theorem rel_induction {x : X} (hx : x ∈ X.rel ps) {p : X → Prop}
    (zero : p 0) (mem : ∀ a ∈ ps, ∀ y, p (X.shift a y))
    (add : ∀ {y z}, p y → p z → p (y + z)) : p x := by
  induction ps generalizing x with
  | nil =>
    rw [(mem_rel_nil _).mp hx]
    exact zero
  | cons a ps ih =>
    obtain ⟨y, z, hz, rfl⟩ := (mem_rel_cons _).mp hx
    exact add (mem _ (by simp) y) (ih hz fun b hb => mem b (List.mem_cons_of_mem _ hb))

theorem rel_mono (h : ps ⊆ qs) {x : X} (hx : x ∈ X.rel ps) : x ∈ X.rel qs :=
  rel_induction hx (Subspace.zero_mem _) (fun _ ha => shift_mem_rel (h ha))
    (fun {_ _} => Subspace.add_mem _)

theorem mem_rel_append (x : X) :
    x ∈ X.rel (ps ++ qs) ↔ ∃ y ∈ X.rel ps, ∃ z ∈ X.rel qs, y + z = x := by
  constructor
  · rw [← Subspace.mem_join]
    intro hx
    refine rel_induction hx (Subspace.zero_mem _) ?_ (fun {_ _} => Subspace.add_mem _)
    intro a ha y
    rw [Subspace.mem_join]
    rcases List.mem_append.mp ha with h | h
    · exact ⟨_, shift_mem_rel h y, 0, Subspace.zero_mem _, add_zero _⟩
    · exact ⟨0, Subspace.zero_mem _, _, shift_mem_rel h y, zero_add _⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact Subspace.add_mem _
      (rel_mono (fun _ => List.mem_append_left qs) hy)
      (rel_mono (fun _ => List.mem_append_right ps) hz)

theorem Map.rel_mem (f : Map X Y) {x : X} (hx : x ∈ X.rel ps) : f x ∈ Y.rel ps := by
  refine rel_induction hx (p := fun x => f x ∈ Y.rel ps) (by simp) ?_ ?_
  · intro a ha y
    rw [f.map_shift]
    exact shift_mem_rel ha _
  · intro y z hy hz
    rw [map_add]
    exact Subspace.add_mem _ hy hz

theorem Map.exists_rel (f : Map X Y) (hs : Surjective f) {y : Y} (hy : y ∈ Y.rel ps) :
    ∃ x ∈ X.rel ps, f x = y := by
  refine rel_induction hy (p := fun y => ∃ x ∈ X.rel ps, f x = y)
    ⟨0, Subspace.zero_mem _, map_zero _⟩ ?_ ?_
  · intro a ha z
    obtain ⟨z, rfl⟩ := hs z
    exact ⟨_, shift_mem_rel ha z, f.map_shift ..⟩
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨_, Subspace.add_mem _ hx hz, map_add ..⟩

/-- A projection realizing a slot. -/
structure IsSlot (ps : List (Cut T)) (f : Map X Y) : Prop where
  degree : f.Degree 0
  surjective : Surjective f
  ker (x) : f x = 0 ↔ x ∈ X.rel ps

namespace IsSlot

variable {f : Map X Y}

theorem ker_singleton (h : IsSlot [a] f) (x) : f x = 0 ↔ ∃ y, X.shift a y = x := by
  rw [h.ker, mem_rel_singleton]

theorem kill (h : IsSlot ps f) (ha : a ∈ ps) (x) : f (X.shift a x) = 0 :=
  (h.ker _).mpr (shift_mem_rel ha x)

theorem shift (h : IsSlot ps f) (ha : a ∈ ps) : Y.shift a = 0 := by
  ext y
  obtain ⟨x, rfl⟩ := h.surjective y
  rw [← f.map_shift, h.kill ha]
  rfl

theorem mem_rel_iff (h : IsSlot ps f) (x) :
    f x ∈ Y.rel qs ↔ x ∈ X.rel (qs ++ ps) := by
  rw [mem_rel_append]
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := f.exists_rel h.surjective hx
    exact ⟨y, hy, x - y, (h.ker _).mp (by rw [map_sub, he, sub_self]), add_sub_cancel ..⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    rw [map_add, (h.ker _).mpr hz, add_zero]
    exact f.rel_mem hy

theorem comp_iff (h : IsSlot ps f) {g : Map Y Z} :
    IsSlot (qs ++ ps) (g.comp f) ↔ IsSlot qs g := by
  constructor
  · intro hg
    refine ⟨h.degree.cancel_surjective_zero h.surjective hg.degree, ?_, ?_⟩
    · intro z
      obtain ⟨x, rfl⟩ := hg.surjective z
      exact ⟨f x, rfl⟩
    · intro y
      obtain ⟨x, rfl⟩ := h.surjective y
      exact (hg.ker x).trans (h.mem_rel_iff x).symm
  · intro hg
    exact ⟨hg.degree.comp_zero h.degree, hg.surjective.comp h.surjective,
      fun x => (hg.ker _).trans (h.mem_rel_iff x)⟩

theorem comp {g : Map Y Z} (hg : IsSlot qs g) (hf : IsSlot ps f) :
    IsSlot (qs ++ ps) (g.comp f) := hf.comp_iff.mpr hg

theorem nil (h : f.Degree 0) (hb : Bijective f) : IsSlot [] f := by
  refine ⟨h, hb.2, fun x => ?_⟩
  rw [mem_rel_nil, ← map_zero f, hb.1.eq_iff]

theorem bijective (h : IsSlot [] f) : Bijective f :=
  ⟨by
    intro x y he
    apply sub_eq_zero.mp
    apply (mem_rel_nil _).mp
    exact (h.ker _).mp (by rw [map_sub, he, sub_self]), h.surjective⟩

theorem perm (h : IsSlot ps f) (e : ps.Perm qs) : IsSlot qs f :=
  ⟨h.degree, h.surjective, fun x =>
    (h.ker x).trans ⟨rel_mono e.subset, rel_mono e.symm.subset⟩⟩

/-- Descend a map killing the indicated shifts. -/
def desc (h : IsSlot ps f) (g : Map X Z)
    (hg : ∀ a ∈ ps, ∀ x, g (X.shift a x) = 0) : Map Y Z :=
  f.desc h.surjective g fun x hx =>
    rel_induction ((h.ker x).mp hx) (p := fun x => g x = 0) (map_zero _) hg
      (fun {_ _} hy hz => by rw [map_add, hy, hz, add_zero])

@[simp] theorem desc_apply (h : IsSlot ps f) (g : Map X Z) (hg) (x) :
    h.desc g hg (f x) = g x := Map.desc_apply ..

theorem degree_desc (h : IsSlot ps f) {g : Map X Z} (hd : g.Degree d) (hg) :
    (h.desc g hg).Degree d :=
  h.degree.desc _ (by simpa only [zero_add]) _

variable {g : Map X Z}

/-- The canonical comparison between two slots. -/
def compare (h : IsSlot ps f) (hg : IsSlot ps g) : Map Y Z :=
  h.desc g fun _ => hg.kill

@[simp] theorem compare_apply (h : IsSlot ps f) (hg : IsSlot ps g) (x) :
    h.compare hg (f x) = g x := h.desc_apply ..

theorem degree_compare (h : IsSlot ps f) (hg : IsSlot ps g) :
    (h.compare hg).Degree 0 := h.degree_desc hg.degree _

@[simp] theorem compare_compare (h : IsSlot ps f) (hg : IsSlot ps g) (y) :
    hg.compare h (h.compare hg y) = y := by
  obtain ⟨x, rfl⟩ := h.surjective y
  simp

theorem bijective_compare (h : IsSlot ps f) (hg : IsSlot ps g) :
    Bijective (h.compare hg) :=
  ⟨(show LeftInverse _ _ from h.compare_compare hg).injective,
    fun z => ⟨_, hg.compare_compare h z⟩⟩

end IsSlot

/-- Canonical slot. -/
def slot (X : Space C T) (ps : List (Cut T)) : Space C T := (X.rel ps).quotient

/-- Canonical projection. -/
def π (X : Space C T) (ps : List (Cut T)) : Map X (X.slot ps) := (X.rel ps).proj

theorem isSlot_π (X : Space C T) (ps) : IsSlot ps (X.π ps) :=
  ⟨(X.rel ps).degree_proj, (X.rel ps).surjective_proj, (X.rel ps).proj_eq_zero⟩

theorem degree_π (X : Space C T) (ps) : (X.π ps).Degree 0 := (X.isSlot_π ps).degree

theorem surjective_π (X : Space C T) (ps) : Surjective (X.π ps) :=
  (X.isSlot_π ps).surjective

theorem π_eq_zero (x : X) : X.π ps x = 0 ↔ x ∈ X.rel ps := (X.isSlot_π ps).ker x

theorem π_singleton_eq_zero (x : X) : X.π [a] x = 0 ↔ ∃ y, X.shift a y = x :=
  (X.isSlot_π [a]).ker_singleton x

theorem π_shift (ha : a ∈ ps) (x : X) : X.π ps (X.shift a x) = 0 :=
  (X.isSlot_π ps).kill ha x

theorem slot_shift_zero (X : Space C T) (ha : a ∈ ps) : (X.slot ps).shift a = 0 :=
  (X.isSlot_π ps).shift ha

theorem bijective_π_nil (X : Space C T) : Bijective (X.π []) := (X.isSlot_π []).bijective

namespace Map

/-- Map on slots. -/
def slot (f : Map X Y) (ps : List (Cut T)) : Map (X.slot ps) (Y.slot ps) :=
  (X.isSlot_π ps).desc ((Y.π ps).comp f) fun _ ha x => by
    rw [comp_apply, f.map_shift, π_shift ha]

@[simp] theorem slot_π (f : Map X Y) (ps) (x) : f.slot ps (X.π ps x) = Y.π ps (f x) :=
  (X.isSlot_π ps).desc_apply ..

theorem Degree.slot {f : Map X Y} (hf : f.Degree d) (ps) : (f.slot ps).Degree d :=
  (X.isSlot_π ps).degree_desc ((Y.degree_π ps).zero_comp hf) _

theorem surjective_slot {f : Map X Y} (hf : Surjective f) (ps) :
    Surjective (f.slot ps) := by
  intro z
  obtain ⟨y, rfl⟩ := Y.surjective_π ps z
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨_, slot_π ..⟩

theorem bijective_slot {f : Map X Y} (hf : Bijective f) (ps) : Bijective (f.slot ps) := by
  refine ⟨?_, surjective_slot hf.2 ps⟩
  apply LeftInverse.injective (g := (f.inverse hf).slot ps)
  intro z
  obtain ⟨x, rfl⟩ := X.surjective_π ps z
  simp

theorem slot_comp (g : Map Y Z) (f : Map X Y) (ps) :
    (g.comp f).slot ps = (g.slot ps).comp (f.slot ps) := by
  ext z
  obtain ⟨x, rfl⟩ := X.surjective_π ps z
  simp

@[simp] theorem slot_id (X : Space C T) (ps) : (Map.id X).slot ps = Map.id _ := by
  ext z
  obtain ⟨x, rfl⟩ := X.surjective_π ps z
  simp

@[simp] theorem slot_zero (ps) : (0 : Map X Y).slot ps = 0 := by
  ext z
  obtain ⟨x, rfl⟩ := X.surjective_π ps z
  simp

theorem slot_add (f g : Map X Y) (ps) : (f + g).slot ps = f.slot ps + g.slot ps := by
  ext z
  obtain ⟨x, rfl⟩ := X.surjective_π ps z
  simp

@[simp] theorem slot_shift (X : Space C T) (a) (ps) :
    (X.shift a).slot ps = (X.slot ps).shift a := by
  ext z
  obtain ⟨x, rfl⟩ := X.surjective_π ps z
  rw [slot_π, map_shift]

end Map

/-- Additive map to slot morphisms. -/
def slotAdd (ps) : Map X Y →+ Map (X.slot ps) (Y.slot ps) where
  toFun f := f.slot ps
  map_zero' := Map.slot_zero ps
  map_add' f g := Map.slot_add f g ps

@[simp] theorem slotAdd_apply (ps) (f : Map X Y) : slotAdd ps f = f.slot ps := rfl

/-- Ring map to slot endomorphisms. -/
def slotEnd (X : Space C T) (ps) : Map X X →+* Map (X.slot ps) (X.slot ps) where
  __ := slotAdd ps
  map_one' := Map.slot_id X ps
  map_mul' f g := Map.slot_comp f g ps

@[simp] theorem slotEnd_apply (ps) (f : Map X X) : X.slotEnd ps f = f.slot ps := rfl

theorem IsSlot.map_slot {f : Map X Y} (hf : IsSlot ps f) (qs) :
    IsSlot ps (f.slot qs) := by
  apply (X.isSlot_π qs).comp_iff.mp
  rw [show (f.slot qs).comp (X.π qs) = (Y.π qs).comp f from Map.ext (f.slot_π qs)]
  exact ((Y.isSlot_π qs).comp hf).perm List.perm_append_comm

/-- The constraints in `qs` refine (imply) those in `ps`. -/
def Refines (qs ps : List (Cut T)) : Prop := ∀ a ∈ ps, ∃ b ∈ qs, b ≤ a

namespace Refines
omit [IsOrderedAddMonoid T]

theorem subset (h : ps ⊆ qs) : Refines qs ps := fun a ha => ⟨a, h ha, le_rfl⟩

theorem refl (ps : List (Cut T)) : Refines ps ps := subset (fun _ h => h)

theorem trans {rs} (h : Refines rs qs) (k : Refines qs ps) : Refines rs ps := by
  intro a ha
  obtain ⟨b, hb, hba⟩ := k a ha
  obtain ⟨c, hc, hcb⟩ := h b hb
  exact ⟨c, hc, hcb.trans hba⟩

theorem singleton (h : a ≤ b) : Refines [a] [b] := by
  simpa [Refines]

end Refines

/-- Restriction of slots by refining the constraints. -/
def res (X : Space C T) (h : Refines qs ps) : Map (X.slot ps) (X.slot qs) :=
  (X.isSlot_π ps).desc (X.π qs) fun a ha x => by
    obtain ⟨b, hb, hba⟩ := h a ha
    rw [← Cut.add_diff hba, shift_add_apply, π_shift hb]

theorem degree_res (X : Space C T) (h : Refines qs ps) : (X.res h).Degree 0 :=
  (X.isSlot_π ps).degree_desc (X.degree_π qs) _

@[simp] theorem res_π (h : Refines qs ps) (x : X) : X.res h (X.π ps x) = X.π qs x :=
  (X.isSlot_π ps).desc_apply ..

theorem surjective_res (X : Space C T) (h : Refines qs ps) : Surjective (X.res h) := by
  intro z
  obtain ⟨x, rfl⟩ := X.surjective_π qs z
  exact ⟨_, res_π ..⟩

theorem isSlot_res (X : Space C T) (h : Refines qs ps) : IsSlot qs (X.res h) := by
  refine ⟨X.degree_res h, X.surjective_res h, fun z => ?_⟩
  constructor
  · obtain ⟨x, rfl⟩ := X.surjective_π ps z
    rw [res_π, π_eq_zero]
    exact (X.π ps).rel_mem
  · intro hz
    obtain ⟨x, hx, rfl⟩ := (X.π ps).exists_rel (X.surjective_π ps) hz
    rw [res_π, π_eq_zero]
    exact hx

@[simp] theorem res_refl (X : Space C T) (ps) : X.res (.refl ps) = Map.id _ := by
  ext z
  obtain ⟨x, rfl⟩ := X.surjective_π ps z
  simp

theorem res_trans (X : Space C T) {rs} (h : Refines rs qs) (k : Refines qs ps) :
    X.res (h.trans k) = (X.res h).comp (X.res k) := by
  ext z
  obtain ⟨x, rfl⟩ := X.surjective_π ps z
  simp

theorem Map.slot_res (f : Map X Y) (h : Refines qs ps) (z) :
    f.slot qs (X.res h z) = Y.res h (f.slot ps z) := by
  obtain ⟨x, rfl⟩ := X.surjective_π ps z
  simp

omit [IsOrderedAddMonoid T] in
theorem refines_append (ps qs : List (Cut T)) : Refines (qs ++ ps) ps :=
  .subset (fun _ => List.mem_append_right qs)

theorem isSlot_append (X : Space C T) (ps qs) :
    IsSlot qs (X.res (refines_append ps qs)) := by
  apply (X.isSlot_π ps).comp_iff.mp
  let h := refines_append ps qs
  rw [show (X.res h).comp (X.π ps) = X.π _ from Map.ext (res_π h)]
  exact X.isSlot_π _

end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
