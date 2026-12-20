module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Powers
public import OAI.NumberTheory.HeckeWeil.G.Subweb

/-!
# Transporting graph laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph

open OAI.NumberTheory.HeckeWeil AR G Filter

namespace General

variable {K : Type} [Field K] {F : Frame} [Copies F] {W V : Web F}
    [Lat W] [BlockData W] [Lat V] [BlockData V] {A : Powers F} {t : ℝ}

theorem laws_sub {s : ∀ B, Set (W B)} [∀ B, Region.Pointed (s B)]
    [∀ B, Region.Geo (s B)] [∀ B, Region.Lat (s B)]
    [∀ B, Region.ShiftClosed (s B)] [Subweb s] [Subweb.ArrayClosed s]
    {g : Plots K (W.sub s) A}
    (h : Laws t (fun c => (g c).val)) : Laws t g where
  range c := h.range c
  shape c := h.shape c
  axes c e := Region.ext (by
    rw [Subweb.val_stack]
    refine (h.axes c e).trans (congrArg _ (funext fun _ => ?_))
    split <;> rfl)
  sum _ _ _ _ _ _ _ hu := Region.ext (h.sum _ _ _ _ _ _ _ hu)
  cyl _ _ _ _ _ _ _ hu := Region.ext (h.cyl _ _ _ _ _ _ _ hu)
  swap _ _ _ _ _ hu := Region.ext (by
    rw [Subweb.val_act, Subweb.val_mix, Subweb.val_pairStack]
    exact h.swap _ _ _ _ _ hu)

section

variable (φ : ∀ {B}, W B → V B)

/-- Preserves structure needed for transporting the laws
(at unchanged time). -/
structure Preserves (A : Powers F) : Prop where
  zero {B} : φ (0 : W B) = 0
  anch {B} (t : ℝ) : φ (anchor t : W B) = anchor t
  act {B C : F} (g : B ⟶ᵍ C) (x : W B) : φ (g ▷ᵍ x) = g ▷ᵍ φ x
  ten {B C} (x : W B) (y : W C) : φ (x ⊗ᵍ y) = φ x ⊗ᵍ φ y
  stk {B} (I : Slots) (x : I → W B) : φ (stack I x) = stack I (fun i => φ (x i))
  mx {B} (I : Slots) (g : I.GLQ) (x : W (F.copy I ▣ B)) :
    φ (mix I g x) = mix I g (φ x)
  sup {I n} (x y : W (reg A I n)) : φ (x ⊔ y) = φ x ⊔ φ y
  len {I n} (x : W (reg A I n)) : len (φ x) = len x
  size {I n} (x : W (reg A I n)) : size (φ x) = size x

variable {φ}

lemma Preserves.mono (p : Preserves φ A) {I n} : Monotone (φ (B := reg A I n)) := by
  intro x y e
  simp only [← sup_eq_right, ← p.sup, sup_eq_right.mpr e]

lemma Preserves.pairStack (p : Preserves φ A) {B} (x y : W B) :
    φ (x ⊕ᵍ y) = φ x ⊕ᵍ φ y := by
  unfold G.pairStack
  rw [p.stk]
  congr 1
  funext i
  cases i <;> rfl

theorem Preserves.laws (p : Preserves φ A) {x : Plots K W A}
    (h : Laws t x) : Laws t (fun c => φ (x c)) where
  range c := ⟨(p.anch _).symm.trans_le (p.mono (h.range c).1),
    (p.mono (h.range c).2).trans_eq p.zero⟩
  shape c := by rw [p.size, p.len]; exact h.shape c
  axes c e := by
    rw [h.axes c e, p.stk]
    congr 1
    funext i
    split
    · exact p.anch _
    · exact p.zero
  sum _ _ _ _ _ _ _ hu := by rw [h.sum _ _ _ _ _ _ _ hu, p.act, p.stk]
  cyl _ _ _ _ _ _ _ hu := by rw [h.cyl _ _ _ _ _ _ _ hu, p.act, p.ten, p.zero]
  swap _ _ _ _ _ hu := by rw [h.swap _ _ _ _ _ hu, p.act, p.mx, p.pairStack, p.anch, p.zero]

end
end General
end OAI.NumberTheory.BSD.RADCOM.Graph
