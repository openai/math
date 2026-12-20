module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.SeedPlus

/-!
# Seed model API

-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

namespace Seed.Model

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  (m : s.Model)
variable {A B C : O}

attribute [simp] act_id sub_le sub_top sub_bot

def actHom (A B) : Hom A B →+ (m.El A →+ m.El B) :=
  AddMonoidHom.mk' m.act m.act_add

@[simp] theorem act_zero (A B) : m.act (0 : Hom A B) = 0 :=
  (m.actHom A B).map_zero

theorem act_neg (f : Hom A B) : m.act (-f) = -m.act f :=
  (m.actHom A B).map_neg f

theorem act_sub (f g : Hom A B) : m.act (f - g) = m.act f - m.act g :=
  (m.actHom A B).map_sub f g

theorem act_act (f : Hom B C) (g : Hom A B) (x) :
    m.act f (m.act g x) = m.act (P.comp f g) x := by rw [act_comp]; rfl

/-- Biproduct elements via injection pair. -/
def pair (A B) : m.El A × m.El B ≃+ m.El (P.plus A B) where
  toFun z := m.act (P.inl A B) z.1 + m.act (P.inr A B) z.2
  invFun z := (m.act (P.fst A B) z, m.act (P.snd A B) z)
  left_inv z := by simp [act_act]
  right_inv z := by
    dsimp only
    rw [act_act, act_act, ← AddMonoidHom.add_apply, ← m.act_add]
    simp [P.biprod]
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, _root_.map_add]
    exact add_add_add_comm ..

theorem pair_apply (A B z) :
    m.pair A B z = m.act (P.inl A B) z.1 + m.act (P.inr A B) z.2 := rfl

theorem pair_symm_apply (A B z) :
    (m.pair A B).symm z = (m.act (P.fst A B) z, m.act (P.snd A B) z) := rfl

@[simp] theorem fst_pair (A B z) : m.act (P.fst A B) (m.pair A B z) = z.1 :=
  congrArg Prod.fst ((m.pair A B).symm_apply_apply z)

@[simp] theorem snd_pair (A B z) : m.act (P.snd A B) (m.pair A B z) = z.2 :=
  congrArg Prod.snd ((m.pair A B).symm_apply_apply z)

@[simp] theorem pair_zero_right (A B x) :
    m.pair A B (x, 0) = m.act (P.inl A B) x := by simp [pair_apply]

@[simp] theorem pair_zero_left (A B y) :
    m.pair A B (0, y) = m.act (P.inr A B) y := by simp [pair_apply]

theorem act_pair (f : Hom C A) (g : Hom C B) (x) :
    m.act (P.pair f g) x = m.pair A B (m.act f x, m.act g x) := by
  simp [Preadd.pair, m.act_add, m.act_comp, pair_apply]

@[simp] theorem act_copair (f : Hom A C) (g : Hom B C) (z) :
    m.act (P.copair f g) (m.pair A B z) = m.act f z.1 + m.act g z.2 := by
  simp [Preadd.copair, m.act_add, m.act_comp]

theorem sub_mono : Monotone (m.sub (A := A)) :=
  fun _ _ e => (m.sub_le ..).mpr e

@[simp] theorem sub_inj (u v : Cut A) : m.sub u = m.sub v ↔ u = v := by
  simp [le_antisymm_iff]

theorem subsingleton_el (h : (⊤ : Cut A) = ⊥) : Subsingleton (m.El A) := by
  have e (x : m.El A) : x = 0 := by
    have e : x ∈ m.sub ⊤ := by rw [sub_top]; trivial
    rwa [h, sub_bot] at e
  exact ⟨fun x y => (e x).trans (e y).symm⟩

@[simp] theorem pair_mem_box (u : Cut A) (v : Cut B) (z) :
    m.pair A B z ∈ m.sub (s.box u v) ↔ z.1 ∈ m.sub u ∧ z.2 ∈ m.sub v := by
  simp [box, sub_inf, sub_comap]

theorem sub_sup (u v : Cut A) : m.sub (u ⊔ v) = m.sub u ⊔ m.sub v := by
  apply le_antisymm _ (sup_le (m.sub_mono le_sup_left) (m.sub_mono le_sup_right))
  rw [s.sup_eq_map, sub_map]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,rfl⟩ := (m.pair A A).surjective x
  have hx := (m.pair_mem_box ..).mp hx
  rw [act_copair, act_id]
  exact AddSubgroup.mem_sup.mpr ⟨_,hx.1,_,hx.2,rfl⟩

theorem act_mem_map (f : Hom A B) {u} {x} (hx : x ∈ m.sub u) :
    m.act f x ∈ m.sub (s.map f u) := by rw [sub_map]; exact ⟨x,hx,rfl⟩

theorem map_le (f : Hom A B) (u v) :
    s.map f u ≤ v ↔ ∀ x ∈ m.sub u, m.act f x ∈ m.sub v := by
  rw [s.gc, ← m.sub_le, m.sub_comap]
  exact ⟨fun h _ e => h e, fun h _ e => h _ e⟩

theorem act_eq_zero (f : Hom A B) :
    m.act f = 0 ↔ s.map f ⊤ = ⊥ := by
  rw [← le_bot_iff, m.map_le, sub_top, sub_bot]
  exact ⟨fun h _ _ => by rw [h]; rfl,
    fun h => AddMonoidHom.ext fun x => h x trivial⟩

theorem act_eq (f g : Hom A B) :
    m.act f = m.act g ↔ s.map (f - g) ⊤ = ⊥ := by
  rw [← m.act_eq_zero, act_sub, sub_eq_zero]

end Seed.Model

end OAI.NumberTheory.BSD.RADCOM.Builder
