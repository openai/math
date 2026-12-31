module
public import OAI.CategoryTheory.Langlands.GeneratorMap.ProjectiveCover

/-! Extending raw assignments to fractions. -/

public section
namespace OAI.CategoryTheory.Langlands.GeneratorMap

open NumberTheory.Langlands
open scoped Ac

variable {A B : Ac} {ι : Type*}

/-- Partial additive functor on arrows; inverts denominators. -/
structure Mineral (a : ι → A) (b : ι → B) where
  has {i j} : Mor (a i) (a j) → Mor (b i) (b j) → Prop
  unique {i j} {f : Mor (a i) (a j)} {g h} : has f g → has f h → g = h
  unit (i) : has (aid (a i)) (aid _)
  seq {i j k} {f : Mor (a i) (a j)} {g : Mor (a j) (a k)} {u v} :
    has f u → has g v → has (f ≫ₐ g) (u ≫ₐ v)
  add {i j} {f g : Mor (a i) (a j)} {u v} :
    has f u → has g v → has (f + g) (u + v)
  frac {i j} (f : Mor (a i) (a j)) :
    ∃ s : Mor (a i) (a i), ∃ t u, s.IsIso ∧ t.IsIso ∧ has s t ∧ has (s ≫ₐ f) u

noncomputable section
namespace Mineral
open Mor

variable {a : ι → A} {b : ι → B} (M : Mineral a b) {i j : ι}

private theorem valid (f : Mor (a i) (a j)) :
    ∃ g, ∀ {k} {r : Mor (a k) (a i)} {x y},
      M.has r x → M.has (r ≫ₐ f) y → x ≫ₐ g = y := by
  obtain ⟨s, t, u, hs, ht, hst, hf⟩ := M.frac f
  obtain ⟨s', _, is⟩ := hs
  obtain ⟨t', jt, _⟩ := ht
  refine ⟨t' ≫ₐ u, ?_⟩
  intro k r x y hx hy
  obtain ⟨p, q, v, _, hq, hpq, hr⟩ := M.frac (r ≫ₐ s')
  have w := M.seq hr hst
  rw [seq_assoc, seq_assoc, is, seq_aid] at w
  have ex := M.unique (M.seq hpq hx) w
  have l := M.seq hr hf
  rw [← seq_assoc, seq_assoc p, seq_assoc r, is, seq_aid, seq_assoc] at l
  apply hq.cancel_left.mp
  rw [← seq_assoc, ex, seq_assoc, ← seq_assoc t, jt, aid_seq]
  exact M.unique l (M.seq hpq hy)

def send (f : Mor (a i) (a j)) := (M.valid f).choose

private theorem after {k} {r : Mor (a i) (a j)} {f : Mor (a j) (a k)} {x y}
    (hx : M.has r x) (hy : M.has (r ≫ₐ f) y) :
    x ≫ₐ M.send f = y :=
  (M.valid f).choose_spec hx hy

theorem send_eq {f : Mor (a i) (a j)} {x} (h : M.has f x) : M.send f = x := by
  rw [← aid_seq (M.send f)]
  exact M.after (M.unit _) (by rwa [aid_seq])


@[expose] def refineMap : GeneratorMap a B where
  obj := b
  map := M.send
  map_aid i := M.send_eq (M.unit i)
  map_seq f g := by
    obtain ⟨s, t, u, _, ht, hst, hf⟩ := M.frac f
    obtain ⟨p, q, v, _, hq, hpq, hg⟩ := M.frac (s ≫ₐ f ≫ₐ g)
    apply (hq.seq ht).cancel_left.mp
    have hg' := hg
    rw [← seq_assoc] at hg
    rw [M.after (M.seq hpq hst) hg, seq_assoc q, ← seq_assoc t,
      M.after hst hf, ← seq_assoc]
    rw [← seq_assoc s, ← seq_assoc] at hg'
    exact (M.after (M.seq hpq hf) hg').symm
  map_add f g := by
    obtain ⟨s, t, u, _, ht, hst, hf⟩ := M.frac f
    obtain ⟨p, q, v, _, hq, hpq, hg⟩ := M.frac (s ≫ₐ g)
    apply (hq.seq ht).cancel_left.mp
    have h₀ := M.seq hpq hst
    have h₁ := M.seq hpq hf
    rw [← seq_assoc] at h₁ hg
    rw [seq_add, M.after h₀ h₁, M.after h₀ hg]
    exact M.after h₀ (by rw [seq_add]; exact M.add h₁ hg)

end Mineral
end
end OAI.CategoryTheory.Langlands.GeneratorMap
