module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Garb

/-!
# Loom: composing dress layouts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

open Patchwork Measurements Directed
open scoped Ac Classical

variable {D : Ac.{0}} [Tensor D] {good : D → Prop} {N Ω : Type}
variable {p : Ω → Scene D (RayStar N) good} {w : Finset (Book N)}
variable {X Y K J : Type} [Finite X] [Finite Y]
variable {A B : Space D}

namespace Garb
variable (x : Garb p A K) (y : Garb p B J)

variable (p A) in
@[implicit_reducible] def origin : Garb p A Unit :=
  ⟨A,.plain _ _,0,.id _,A,.plain _ _,0,.id _⟩

@[implicit_reducible] def act (f : Mat A B) (g : Mat B A) : Garb p B K :=
  { x with f := x.f ≫ₛ f, g := g ≫ₛ x.g }

@[implicit_reducible] def shift (t : ℝ) : Garb p A K :=
  { x with s := fun a => x.s a + t, v := fun a => x.v a + t }

variable (w) in
@[implicit_reducible] def sum {T : Space D} (l : Mat A T) (r : Mat B T)
    (a : Mat T A) (b : Mat T B) : Garb p T (K ⊕ J) where
  L := x.L.pad y.L
  low := x.low.add w y.low
  s := Sum.elim x.s y.s
  f := Mat.fst ≫ₛ x.f ≫ₛ l + Mat.snd ≫ₛ y.f ≫ₛ r
  R := x.R.pad y.R
  high := x.high.add w y.high
  v := Sum.elim x.v y.v
  g := a ≫ₛ x.g ≫ₛ Mat.inl + b ≫ₛ y.g ≫ₛ Mat.inr

@[implicit_reducible] def tensor : Garb p (A*B) (K × J) where
  L := x.L * y.L
  low := (x.low.pull Prod.fst).pair (y.low.pull Prod.snd)
  s := fun a => x.s a.1 + y.s a.2
  f := x.f ⊗ₛ y.f
  R := x.R * y.R
  high := (x.high.pull Prod.fst).pair (y.high.pull Prod.snd)
  v := fun a => x.v a.1 + y.v a.2
  g := x.g ⊗ₛ y.g

lemma raw_sum {T : Space D} (l : Mat A T) (r : Mat B T)
    (a : Mat T A) (b : Mat T B) (u) :
    (x.sum w y l r a b).raw w u = (x.raw w u).sum (y.raw w u) l r a b := by
  simp only [raw,Patch.sum,lay,Panel.sum,Panel.of,Panel.state]
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

lemma raw_tensor (u) :
    (x.tensor y).raw w u = (x.raw w u).tensor (y.raw w u) := by
  simp only [raw,Patch.tensor,lay,HMul.hMul,Mul.mul,Panel.of,Panel.state]
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

variable {x y}

lemma Fits.sum (hx : x.Fits w) (hy : y.Fits w) {T : Space D}
    (l : Mat A T) (r : Mat B T) (a : Mat T A) (b : Mat T B) :
    (x.sum w y l r a b).Fits w :=
  ⟨hx.1.add hy.1,hx.2.add hy.2⟩

lemma Fits.tensor (hx : x.Fits w) (hy : y.Fits w) : (x.tensor y).Fits w :=
  ⟨(hx.1.pull Prod.fst).pair (hy.1.pull Prod.snd),(hx.2.pull Prod.fst).pair (hy.2.pull Prod.snd)⟩

end Garb
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
