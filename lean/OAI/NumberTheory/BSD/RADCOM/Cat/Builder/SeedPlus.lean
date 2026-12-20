module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.PreaddPlus

/-!
# Seed boxes

-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

namespace Seed
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  (s : Seed P Cut)
variable {A B C : O}

theorem unit (f : Hom A B) (u) : u ≤ s.comap f (s.map f u) :=
  (s.gc f _ _).mp le_rfl

theorem counit (f : Hom A B) (v) : s.map f (s.comap f v) ≤ v :=
  (s.gc f _ _).mpr le_rfl

theorem comap_inf (f : Hom A B) (v w) :
    s.comap f (v ⊓ w) = s.comap f v ⊓ s.comap f w := (s.galois f).u_inf

@[simp] theorem comap_id (v : Cut A) : s.comap (P.id A) v = v :=
  eq_of_forall_le_iff fun u => by rw [← s.gc, map_id]

theorem comap_comp (f : Hom B C) (g : Hom A B) (v) :
    s.comap (P.comp f g) v = s.comap g (s.comap f v) :=
  eq_of_forall_le_iff fun u => by simp only [← s.gc, s.map_comp]

@[simp] theorem comap_zero (A B) (v) : s.comap (0 : Hom A B) v = ⊤ :=
  eq_top_iff.mpr ((s.gc _ _ _).mp (by simp))

@[simp] theorem comap_neg (f : Hom A B) (v) : s.comap (-f) v = s.comap f v :=
  eq_of_forall_le_iff fun u => by simp only [← s.gc, s.map_neg]

/-- Box sum as a meet of cylinders. -/
def box (u : Cut A) (v : Cut B) :=
  s.comap (P.fst A B) u ⊓ s.comap (P.snd A B) v

theorem le_box (z) (u : Cut A) (v : Cut B) :
    z ≤ s.box u v ↔ s.map (P.fst A B) z ≤ u ∧ s.map (P.snd A B) z ≤ v := by
  rw [box, le_inf_iff, s.gc, s.gc]

theorem box_eq (u : Cut A) (v : Cut B) :
    s.box u v = s.map (P.inl A B) u ⊔ s.map (P.inr A B) v := by
  apply le_antisymm
  · obtain ⟨h,k⟩ := (s.le_box ..).mp (show s.box u v ≤ _ from le_rfl)
    have e := s.map_add (P.comp (P.inl A B) (P.fst A B))
      (P.comp (P.inr A B) (P.snd A B)) (s.box u v)
    rw [P.biprod, map_id, map_comp, map_comp] at e
    exact e.trans (sup_le_sup (s.monotone_map _ h) (s.monotone_map _ k))
  · simp [le_box, map_sup, ← map_comp]

@[simp] theorem map_fst_box (u : Cut A) (v : Cut B) :
    s.map (P.fst A B) (s.box u v) = u := by
  simp [box_eq, map_sup, ← map_comp]

@[simp] theorem map_snd_box (u : Cut A) (v : Cut B) :
    s.map (P.snd A B) (s.box u v) = v := by
  simp [box_eq, map_sup, ← map_comp]

@[simp] theorem comap_inl_box (u : Cut A) (v : Cut B) :
    s.comap (P.inl A B) (s.box u v) = u := by
  simp [box, comap_inf, ← comap_comp]

@[simp] theorem comap_inr_box (u : Cut A) (v : Cut B) :
    s.comap (P.inr A B) (s.box u v) = v := by
  simp [box, comap_inf, ← comap_comp]

@[simp] theorem map_copair_box (f : Hom A C) (g : Hom B C) (u) (v) :
    s.map (P.copair f g) (s.box u v) = s.map f u ⊔ s.map g v := by
  simp [box_eq, map_sup, ← map_comp]

@[simp] theorem comap_pair_box (f : Hom C A) (g : Hom C B) (u) (v) :
    s.comap (P.pair f g) (s.box u v) = s.comap f u ⊓ s.comap g v := by
  simp [box, comap_inf, ← comap_comp]

theorem sup_eq_map (u v : Cut A) :
    u ⊔ v = s.map (P.copair (P.id A) (P.id A)) (s.box u v) := by simp

theorem inf_eq_comap (u v : Cut A) :
    u ⊓ v = s.comap (P.pair (P.id A) (P.id A)) (s.box u v) := by simp

theorem map_inl (B) (u : Cut A) :
    s.map (P.inl A B) u = s.box u ⊥ := by simp [box_eq]

theorem map_inr (A) (v : Cut B) :
    s.map (P.inr A B) v = s.box ⊥ v := by simp [box_eq]

theorem comap_fst (B) (u : Cut A) :
    s.comap (P.fst A B) u = s.box u ⊤ := by simp [box]

theorem comap_snd (A) (v : Cut B) :
    s.comap (P.snd A B) v = s.box ⊤ v := by simp [box]

@[simp] theorem box_le_box (u u' : Cut A) (v v' : Cut B) :
    s.box u v ≤ s.box u' v' ↔ u ≤ u' ∧ v ≤ v' := by simp [le_box]

@[simp] theorem box_bot_bot (A B) : s.box (⊥ : Cut A) (⊥ : Cut B) = ⊥ := by simp [box_eq]

@[simp] theorem box_top_top (A B) : s.box (⊤ : Cut A) (⊤ : Cut B) = ⊤ := by simp [box]

theorem box_inf (u u' : Cut A) (v v' : Cut B) :
    s.box (u ⊓ u') (v ⊓ v') = s.box u v ⊓ s.box u' v' := by
  simp only [box, comap_inf]
  exact inf_inf_inf_comm ..

theorem box_sup (u u' : Cut A) (v v' : Cut B) :
    s.box (u ⊔ u') (v ⊔ v') = s.box u v ⊔ s.box u' v' := by
  simp only [box_eq, map_sup]
  exact sup_sup_sup_comm ..

end Seed

end OAI.NumberTheory.BSD.RADCOM.Builder
