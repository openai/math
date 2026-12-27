module
public import Mathlib.SetTheory.Cardinal.Finite


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

/-- A balanced observation on the finite string space α. -/
@[ext]
structure Obs (α : Type) where
  rel : α → α → Prop
  equivalence : Equivalence rel
  balanced : ∀ a b, Nat.card {c // rel a c} = Nat.card {c // rel b c}

namespace Obs

variable {α β : Type}

instance : CoeFun (Obs α) (fun _ => α → α → Prop) := ⟨rel⟩

variable (o p : Obs α)

@[refl] theorem refl (a : α) : o a a := o.equivalence.refl a
@[symm] theorem symm {a b : α} (h : o a b) : o b a := o.equivalence.symm h
theorem trans {a b c : α} (h : o a b) (g : o b c) : o a c := o.equivalence.trans h g

/-- Given p there are at most d possibilities for o. -/
def ListBound (d : ℕ) : Prop :=
  ∀ a, ∃ s : Finset α, s.card ≤ d ∧ ∀ b, p a b → ∃ c ∈ s, o b c

theorem ListBound.mono {o p : Obs α} {d d' : ℕ} (h : o.ListBound p d) (h' : d ≤ d') :
    o.ListBound p d' := fun a => by
  obtain ⟨s, hs, hcov⟩ := h a
  exact ⟨s, hs.trans h', hcov⟩

theorem listBound_of_forall (h : ∀ a b, p a b → o a b) : o.ListBound p 1 :=
  fun a => ⟨{a}, by simp, fun b hab => ⟨a, by simp, o.symm (h a b hab)⟩⟩

theorem listBound_self : o.ListBound o 1 := listBound_of_forall _ _ (by simp)

def comap (e : β ≃ α) : Obs β where
  rel a b := o (e a) (e b)
  equivalence := ⟨fun _ => o.refl _, o.symm, o.trans⟩
  balanced a b :=
    (Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))).trans <|
    (o.balanced (e a) (e b)).trans (Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))).symm

@[simp] theorem comap_rel (e : β ≃ α) (a b : β) : (o.comap e) a b ↔ o (e a) (e b) := .rfl

theorem ListBound.comap {o p : Obs α} {d : ℕ} (h : o.ListBound p d) (e : β ≃ α) :
    (o.comap e).ListBound (p.comap e) d := by
  intro a
  obtain ⟨s, hsize, hcov⟩ := h (e a)
  refine ⟨s.map e.symm.toEmbedding, by simpa using hsize, ?_⟩
  intro b hab
  obtain ⟨c, hc, h'⟩ := hcov _ hab
  exact ⟨e.symm c, Finset.mem_map.mpr ⟨c, hc, rfl⟩, by simpa using h'⟩

private theorem card_fst (a : α) :
    Nat.card {b : α × β // o a b.1} = Nat.card {c // o a c} * Nat.card β :=
  (Nat.card_congr Equiv.prodSubtypeFstEquivSubtypeProd).trans (Nat.card_prod _ _)

def fst : Obs (α × β) where
  rel a b := o a.1 b.1
  equivalence := ⟨fun _ => o.refl _, o.symm, o.trans⟩
  balanced a b := by rw [card_fst, card_fst, o.balanced a.1 b.1]

@[simp] theorem fst_rel (a b : α × β) : o.fst a b ↔ o a.1 b.1 := .rfl

theorem ListBound.fst {o p : Obs α} {d : ℕ} (h : o.ListBound p d) :
    (o.fst (β := β)).ListBound p.fst d := by
  classical
  intro a
  obtain ⟨s, hsize, hcov⟩ := h a.1
  refine ⟨s.image (fun c => (c, a.2)), Finset.card_image_le.trans hsize, ?_⟩
  intro b hab
  obtain ⟨c, hc, h'⟩ := hcov _ hab
  exact ⟨(c, a.2), Finset.mem_image.mpr ⟨c, hc, rfl⟩, h'⟩

variable {δ : Sort*}

/-- Construct an observation from a function with fibers of constant cardinality. -/
def ofFun (f : α → δ) (num : ℕ) (h : ∀ a, Nat.card {b // f a = f b} = num) : Obs α where
  rel a b := f a = f b
  equivalence := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  balanced a b := (h a).trans (h b).symm

@[simp] theorem ofFun_rel (f : α → δ) (num : ℕ) (h) (a b : α) :
    ofFun f num h a b ↔ f a = f b := .rfl

theorem listBound_of_cover {δ : Type*} (d : ℕ) (f : α → δ)
    (hf : ∀ a b, f a = f b → o a b)
    (h : ∀ a, ∃ s : Finset δ, s.card ≤ d ∧ ∀ b, p a b → f b ∈ s) :
    o.ListBound p d := by
  classical
  intro a
  have : Nonempty α := ⟨a⟩
  obtain ⟨s, hsize, hcov⟩ := h a
  refine ⟨s.image (Function.invFun f), Finset.card_image_le.trans hsize, ?_⟩
  intro b hab
  exact ⟨_, Finset.mem_image.mpr ⟨_, hcov b hab, rfl⟩,
    hf _ _ (Function.invFun_eq (by exact ⟨b, rfl⟩)).symm⟩

def full : Obs α := ofFun id 1 (fun a => by simp)

@[simp] theorem full_rel (a b : α) : full a b ↔ a = b := .rfl

end Obs
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
