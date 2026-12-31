module

public import OAI.NumberTheory.Langlands.RawPP.PPOps
public import OAI.NumberTheory.Langlands.AbelShear
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.RawPP.Model.RelModel

/-!
# Shear identities

Images recovered by joining a block with its shear; preimages by meeting.
Thus to work with a map of predicates compatible with lattice operations,
it suffices to have compatibility with direct sums and isomorphisms.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.PP

open bip

section
variable {C : Ac} (S : PP C) {X Y : C} (f : Mor X Y)

theorem prod_inf_shear (p : S.pred X) (q : S.pred Y) :
    S.prod p q ⊓ S.map (shear f).hom (S.prod p q) =
    S.prod (p ⊓ S.pre f q) q := by
  rw [map_hom]
  simp only [pp_chase, shear]
  intro x y
  constructor
  · rintro ⟨⟨hx, hy⟩, -, h⟩
    exact ⟨⟨hx, by simpa using S.model.sub_mem hy h⟩, hy⟩
  · rintro ⟨⟨hx, h⟩, hy⟩
    exact ⟨⟨hx, hy⟩, hx, S.model.add_mem hy (S.model.neg_mem h)⟩

theorem prod_sup_shear (p : S.pred X) (q : S.pred Y) :
    S.prod p q ⊔ S.map (shear f).hom (S.prod p q) =
    S.prod p (q ⊔ S.map f p) := by
  simp only [pp_chase, shear]
  intro x y
  constructor
  · rintro ⟨x₁, y₁, _, _, ⟨hx₁, hy₁⟩, ⟨x₂, y₂, ⟨hx₂, hy₂⟩, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨S.model.add_mem hx₁ hx₂, y₁ + y₂, _, S.model.add_mem hy₁ hy₂,
      ⟨x₂, hx₂, rfl⟩, add_assoc ..⟩
  · rintro ⟨hx, y₁, _, hy₁, ⟨x₂, hx₂, rfl⟩, rfl⟩
    exact ⟨x - x₂, y₁, x₂, _, ⟨S.model.sub_mem hx hx₂, hy₁⟩,
      ⟨x₂, 0, ⟨hx₂, S.model.zero_mem _⟩, rfl, zero_add _⟩, sub_add_cancel .., rfl⟩

theorem graph_eq_shear :
    S.graph f = S.map (shear f).hom (S.prod ⊤ ⊥) := by
  simp [pp_chase, shear]

private theorem prod_inj {p p' : S.pred X} {q q' : S.pred Y} (h : S.prod p q = S.prod p' q') :
    p = p' ∧ q = q' := by
  simp only [pp_chase] at *
  exact ⟨fun x => by simpa using h x 0, fun y => by simpa using h 0 y⟩

theorem shear_prod_eq_iff (p : S.pred X) (q : S.pred Y) :
    S.map (shear f).hom (S.prod p q) = S.prod p q ↔ S.map f p ≤ q := by
  constructor
  · intro h
    have e := S.prod_sup_shear f p q
    rw [h, sup_idem] at e
    exact sup_eq_left.mp (S.prod_inj e).2.symm
  · intro h
    apply le_antisymm
    · rw [← sup_eq_left, prod_sup_shear, sup_eq_left.mpr h]
    · rw [← inf_eq_left, prod_inf_shear, inf_eq_left.mpr (S.map_le_iff.mp h)]

end

section Naturality

variable {C D : Ac} (S : PP C) (T : PP D)
  {X Y : C} {X' Y' : D} (f : Mor X Y) (g : Mor X' Y')
  (u : S.pred X → T.pred X') (v : S.pred Y → T.pred Y')
  (w : S.pred (bip X Y) → T.pred (bip X' Y'))
  (prod : ∀ p q, w (S.prod p q) = T.prod (u p) (v q))
  (nat : ∀ p, w (S.map (shear f).hom p) = T.map (shear g).hom (w p))

include prod nat

theorem map_nat_of_shear (bot : v ⊥ = ⊥) (sup : ∀ a b, w (a ⊔ b) = w a ⊔ w b)
    (p : S.pred X) : v (S.map f p) = T.map g (u p) := by
  have e := congrArg w (S.prod_sup_shear f p ⊥)
  rw [bot_sup_eq, sup, nat, prod, prod, prod_sup_shear, bot, bot_sup_eq] at e
  exact (T.prod_inj e).2.symm

theorem pre_nat_of_shear (top : u ⊤ = ⊤) (inf : ∀ a b, w (a ⊓ b) = w a ⊓ w b)
    (q : S.pred Y) : u (S.pre f q) = T.pre g (v q) := by
  have e := congrArg w (S.prod_inf_shear f ⊤ q)
  rw [top_inf_eq, inf, nat, prod, prod, prod_inf_shear, top, top_inf_eq] at e
  exact (T.prod_inj e).1.symm

end Naturality

end OAI.NumberTheory.Langlands.PP

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

/-- Shears transported along an additive functor. -/
theorem bipIso_shear {C D : Ac} (F : AF C D) {X Y} (f : Mor X Y) :
    F.map (bip.shear f).hom ≫ₐ (F.bipIso X Y).hom =
    (F.bipIso X Y).hom ≫ₐ (bip.shear (F.map f)).hom := by
  simp [bip.shear, bipIso_lift, bip.seq_lift, Mor.seq_add]

end OAI.NumberTheory.Langlands.AF
