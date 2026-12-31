module

public import OAI.GroupTheory.Langlands.GC.QZ

/-!
# Paired four lemma
-/

public section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

variable {A B A' B' : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup A'] [AddCommGroup B']
  {p : A →+ B →+ QZ} {p' : A' →+ B' →+ QZ}
  {f : A →+ A'} {g : B' →+ B}

/-- Adjoint square. -/
@[expose] def AD (p : A →+ B →+ QZ) (p' : A' →+ B' →+ QZ) (f : A →+ A') (g : B' →+ B) :=
  ∀ x y, p' (f x) y = p x (g y)

theorem AD.flip (a : AD p p' f g) : AD p'.flip p.flip g f :=
  fun x y ↦ (a y x).symm

theorem AD.inj (a : AD p p' f g) (h : SeparatesLeft p') (hf : Function.Injective f) :
    SeparatesLeft p :=
  fun x hx ↦ hf ((h _ (fun y ↦ by rw [a,hx])).trans (map_zero f).symm)

theorem AD.card_le [Finite B] (a : AD p p' f g) (h : SeparatesLeft p') :
    Nat.card f.range ≤ Nat.card g.range := by
  have := finite_QZ_dual (A := g.range)
  rw [← card_QZ_dual (A := g.range)]
  choose r hr using (fun x : f.range ↦ x.2)
  apply Nat.card_le_card_of_injective (fun x ↦ (p (r x)).comp g.range.subtype)
  intro x y e
  refine Subtype.ext (h.injective (AddMonoidHom.ext fun z ↦ ?_))
  rw [← hr,← hr,a,a]
  exact DFunLike.congr_fun e (g.rangeRestrict z)

theorem AD.card [Finite B] [Finite A'] (a : AD p p' f g)
    (h : SeparatesLeft p') (k : SeparatesRight p) :
    Nat.card f.range = Nat.card g.range :=
  le_antisymm (a.card_le h) (a.flip.card_le k.flip)

variable {A₁ B₁ A₂ B₂ A₃ B₃ : Type}
  [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
  [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
  {p₁ : A₁ →+ B₁ →+ QZ} {p₂ : A₂ →+ B₂ →+ QZ} {p₃ : A₃ →+ B₃ →+ QZ}
  {f₀ : A →+ A₁} {f₁ : A₁ →+ A₂} {f₂ : A₂ →+ A₃}
  {g₀ : B₁ →+ B} {g₁ : B₂ →+ B₁} {g₂ : B₃ →+ B₂}

theorem four [Finite A]
    (a : AD p p₁ f₀ g₀) (b : AD p₁ p₂ f₁ g₁) (c : AD p₂ p₃ f₂ g₂)
    (ef : Function.Exact f₀ f₁) (ef' : Function.Exact f₁ f₂) (eg : Function.Exact g₁ g₀)
    (h : SeparatesRight p) (h₁ : SeparatesLeft p₁) (h₃ : SeparatesLeft p₃) :
    SeparatesLeft p₂ := by
  intro x hx
  obtain ⟨x,rfl⟩ := (ef' x).mp (h₃ _ (fun y ↦ by rw [c,hx]))
  obtain ⟨u,hu⟩ := divisible_QZ.extend g₀ (p₁ x) (by
    intro y hy
    obtain ⟨y,rfl⟩ := (eg y).mp hy
    rw [← b,hx])
  obtain ⟨t,rfl⟩ := h.surjective u
  exact (ef x).mpr ⟨t, h₁.injective (AddMonoidHom.ext fun y ↦ by rw [a,hu])⟩

end OAI.GroupTheory.Langlands.GC
