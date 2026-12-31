module
public import OAI.NumberTheory.Langlands.Ac.CuffPair.Abelian
public import OAI.NumberTheory.Langlands.TriCat.CuffCut
public import OAI.NumberTheory.Langlands.Heart
public import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.PriceCuts

/-! Cost of a cuff, and full width among complementary cuffs for monoids of loops ('fenders'). -/

public section
namespace OAI.NumberTheory.Langlands.TriCat
open CategoryTheory

variable {C : TriCat.{0}}


theorem Cuff.cost_upper {X Y : C} {p : X ⟶ X} {q : X ⟶ Y}
    (h : Cuff p q) (P : Price C) : P.cost p ≤ 2 * P.mass Y := by
  obtain ⟨_, _, _, a, b, h, k, rfl, _⟩ := h
  refine (P.cost_comp_le a b).trans ?_
  rw [P.cost_eq' h, P.cost_eq k, two_mul]

end OAI.NumberTheory.Langlands.TriCat
end

public section
namespace OAI.NumberTheory.Langlands.Reservoir
open CategoryTheory TriCat Filter Topology

variable {C : TriCat.{0}} {P : Price C} {x : C} {p w : ℝ}


structure Fender (x : C) where
  loop : ℝ → (x ⟶ x) → Prop
  any (d) : 0 ≤ d → ∃ f, loop d f
  id : loop 0 (𝟙 x)
  seq {a b f g} : 0 ≤ a → 0 ≤ b → loop a f → loop b g → loop (a+b) (f ≫ g)

namespace Fender

@[expose] def Good (s : Fender x) (w d : ℝ) {y} (q : x ⟶ y) :=
  ∀ f, s.loop d f → ∀ g, s.loop (w-d) g → CuffPair f q g

variable {s : Fender x} {d : ℝ} {y : C} {q : x ⟶ y}

theorem Good.cuff (h : s.Good w d q) (k : d ≤ w) {f} (hf : s.loop d f) : Cuff f q := by
  obtain ⟨g, hg⟩ := s.any _ (sub_nonneg.mpr k)
  exact ⟨_, h _ hf _ hg⟩

theorem Good.chain (h : s.Good w d q) (hd : 0 < d) (k : d ≤ w) : CuffChain q := by
  obtain ⟨_, hf⟩ := s.any d hd.le
  exact (h.cuff k hf).chain

theorem Good.full (h : s.Good w w q) (hw : 0 < w) (hx : P.Ioc p (p+1) x) :
    P.Z y = P.Z x := by
  obtain ⟨_, hf⟩ := s.any w hw.le
  obtain ⟨r, _, _, _, _, _, _, e⟩ := h _ hf (𝟙 x) (by rw [sub_self]; exact s.id)
  have ch := h.chain hw le_rfl
  refine (P.Z_iso ⟨q, r, e, ?_⟩).symm
  apply ch.cancel hx.1 (ch.low hx.2)
  rw [← Category.assoc, e, Category.id_comp, Category.comp_id]

end Fender
end OAI.NumberTheory.Langlands.Reservoir
end
