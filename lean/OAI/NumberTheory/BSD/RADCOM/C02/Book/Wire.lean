module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Page
import OAI.NumberTheory.HeckeWeil.Information.Law

/-!
# Wire coherence
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.BookData.Wire

variable {n m k : ℕ}

lemma zip_apply (h : n + m = k) (x : Wire n) (y : Wire m) :
    zip h (x,y) = Fin.append x y ∘ Fin.cast h.symm := by subst k; rfl

lemma zip_left (x : Wire 0) (y : Wire n) : zip (Nat.zero_add _) (x,y) = y := by
  rw [zip_apply]
  rw [Fin.append_left_nil _ _ rfl]
  rfl

lemma zip_right (x : Wire n) (y : Wire 0) : zip rfl (x,y) = x := by
  rw [zip_apply]
  rw [Fin.append_right_nil _ _ rfl]
  rfl

lemma zip_assoc {nm mk p : ℕ} (h₁ : n + m = nm) (h₂ : m + k = mk)
    (h₃ : nm + k = p) (h₄ : n + mk = p)
    (x : Wire n) (y : Wire m) (z : Wire k) :
    zip h₃ (zip h₁ (x,y),z) = zip h₄ (x,zip h₂ (y,z)) := by
  subst nm mk p
  rw [zip_apply h₄]
  exact Fin.append_assoc x y z

lemma cast_zip (x : Wire n) (y : Wire m) (h : n + m = k) :
    cast (congrArg Wire h) (zip rfl (x,y)) = zip h (x,y) := by
  subst k; rfl

lemma par_zip (h : n + m = k) (g : Equiv.Perm (Wire n)) (f : Equiv.Perm (Wire m))
    (x : Wire n) (y : Wire m) :
    par h g f (zip h (x,y)) = zip h (g x,f y) := by
  simp [par]

lemma swap_zip (h : n + m = k) (h' : m + n = k) (x : Wire n) (y : Wire m) :
    swap h h' (zip h (x,y)) = zip h' (y,x) := by
  simp [swap]

lemma pad_zip {α : Type} (h : n + m = k) (f : Wire n → α) (x : Wire n) (y : Wire m) :
    pad h f (zip h (x,y)) = f x := by
  simp [pad]

open OAI.NumberTheory.HeckeWeil.Information

lemma uniform_pad {α : Type} (h : n + m = k) {f : Wire n → α} (hf : Uniform f) :
    Uniform (pad h f) :=
  hf.comp ((uniform_fst _ _).comp (uniform_equiv (zip h).symm))

end OAI.NumberTheory.BSD.RADCOM.BookData.Wire
