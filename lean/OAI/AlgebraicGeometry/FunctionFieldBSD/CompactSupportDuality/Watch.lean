module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Pair
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Lock

/-! # Bundling a step with high vanishing -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence AGp OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel Depot

variable {p : ℕ} [Fact p.Prime] {X Y X' Y' : AGp (Sp (G p))}

variable {tr : Trace p} {B : Biext X Y} {B' : Biext X' Y'}

structure Watch (tr : Trace p) (B : Biext X Y) (B' : Biext X' Y')
    (f : X ⟶ X') (g : Y' ⟶ Y) : Prop where
  lock : Lock (cap tr B) (cap tr B') (HCmap f 2) (g.pt _)
  high : Surjective (cap tr B') → ∀ i : ℤ, 3 ≤ i → Injective (HCmap f i)

lemma Watch.trans {X'' Y'' : AGp (Sp (G p))} {B'' : Biext X'' Y''}
    {f : X ⟶ X'} {g : Y' ⟶ Y} {f' : X' ⟶ X''} {g' : Y'' ⟶ Y'}
    (h : Watch tr B B' f g) (h' : Watch tr B' B'' f' g') :
    Watch tr B B'' (f ≫ f') (g' ≫ g) where
  lock := by rw [HCmap_comp]; exact h.lock.trans h'.lock
  high hs i hi := by
    rw [HCmap_comp]
    exact (h'.high hs i hi).comp (h.high (h'.lock.surj_of_surj hs) i hi)

def Test (tr : Trace p) (B : Biext X Y) (n : ℕ) : Prop :=
  Lock (cap tr B) (cap tr B) (nsmulAddMonoidHom n) (nsmulAddMonoidHom n) ∧
  (Surjective (cap tr B) → ∀ i : ℤ, 3 ≤ i → ∀ x : HC X i, n • x = 0 → x = 0)

lemma Watch.test {n : ℕ} (h : Watch tr B B (n • 𝟙 _) (n • 𝟙 _)) :
    Test tr B n := by
  constructor
  · rw [← HCmap_nsmul]; exact h.lock
  · intro hs i hi x hx
    apply h.high hs i hi
    rw [map_zero, HCmap_nsmul]
    exact hx

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
