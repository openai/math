module

public import OAI.NumberTheory.RankCircuits.Modular.Calculus

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Twist
open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.Transcendence.Tensor
open Equiv

variable {S X Y Z : Type} {L : Layout S X} {M : Layout S Y}

structure Cut (S : Type) where
  left : Set S
  right : Set S
  disjoint : Disjoint left right
  root : S
  left_out : root ∉ left
  right_out : root ∉ right

variable {C : Cut S}

def Cut.wall (C : Cut S) := (C.left ∪ C.right)ᶜ

theorem Cut.on_wall (C : Cut S) : C.root ∈ C.wall := by
  simpa [Cut.wall] using And.intro C.left_out C.right_out

/-- Layout with a split of legs into left/right page groups. -/
structure Fork (C : Cut S) (L : Layout S X) where
  mix : X → X → X
  local_mix (s : S) {x y x' y'} :
    L.rel s x x' → L.rel s y y' → L.rel s (mix x y) (mix x' y')
  diagonal (x : X) : mix x x = x
  rectangle (w x y z) : mix (mix w x) (mix y z) = mix w z
  left {s} : s ∈ C.left → ∀ x y, L.rel s (mix x y) x
  right {s} : s ∈ C.right → ∀ x y, L.rel s (mix x y) y

namespace Fork

def onLeft (h : ∀ s ∈ C.right, ∀ x y, L.rel s x y) : Fork C L where
  mix x _ := x
  local_mix _ _ _ _ _ hx _ := hx
  diagonal _ := rfl
  rectangle _ _ _ _ := rfl
  left _ _ _ := L.refl ..
  right hs := h _ hs

def onRight (h : ∀ s ∈ C.left, ∀ x y, L.rel s y x) : Fork C L where
  mix _ y := y
  local_mix _ _ _ _ _ _ hy := hy
  diagonal _ := rfl
  rectangle _ _ _ _ := rfl
  left hs := h _ hs
  right _ _ _ := L.refl ..

def atomLeft {a : S} (ha : a ∉ C.right) (X : Type) : Fork C (Layout.atom a X) :=
  onLeft (fun _ hs _ _ e => by subst_vars; exact (ha hs).elim)

def atomRight {a : S} (ha : a ∉ C.left) (X : Type) : Fork C (Layout.atom a X) :=
  onRight (fun _ hs _ _ e => by subst_vars; exact (ha hs).elim)

def prod (F : Fork C L) (G : Fork C M) : Fork C (L.prod M) where
  mix x y := (F.mix x.1 y.1, G.mix x.2 y.2)
  local_mix s _ _ _ _ hx hy := ⟨F.local_mix s hx.1 hy.1, G.local_mix s hx.2 hy.2⟩
  diagonal _ := Prod.ext (F.diagonal _) (G.diagonal _)
  rectangle _ _ _ _ := Prod.ext (F.rectangle ..) (G.rectangle ..)
  left hs _ _ := ⟨F.left hs _ _, G.left hs _ _⟩
  right hs _ _ := ⟨F.right hs _ _, G.right hs _ _⟩

def pow (F : Fork C L) (n : ℕ) : Fork C (L.pow n) where
  mix x y i := F.mix (x i) (y i)
  local_mix s _ _ _ _ hx hy i := F.local_mix s (hx i) (hy i)
  diagonal _ := funext fun _ => F.diagonal _
  rectangle _ _ _ _ := funext fun _ => F.rectangle ..
  left hs _ _ _ := F.left hs _ _
  right hs _ _ _ := F.right hs _ _

variable {n : ℕ}

def rotate (F : Fork C L) (σ : Perm (Fin n)) : Perm (Fin n → X) where
  toFun x i := F.mix (x i) (x (σ i))
  invFun x i := F.mix (x i) (x (σ.symm i))
  left_inv x := funext fun _ => by simp [F.rectangle, F.diagonal]
  right_inv x := funext fun _ => by simp [F.rectangle, F.diagonal]

abbrev Fixed (F : Fork C L) (u : X → ℚ) :=
  ∀ ⦃n : ℕ⦄ (σ : Perm (Fin n)) (x : Fin n → X),
    tpow u n (F.rotate σ x) = tpow u n x

theorem fixedLeft (h : ∀ s ∈ C.right, ∀ x y, L.rel s x y) (u : X → ℚ) :
    (onLeft h).Fixed u := fun _ _ _ => rfl

theorem fixedRight (h : ∀ s ∈ C.left, ∀ x y, L.rel s y x) (u : X → ℚ) :
    (onRight h).Fixed u :=
  fun _ σ x => Equiv.prod_comp σ (fun i => u (x i))

variable {F : Fork C L} {G : Fork C M} {t : X → ℚ} {u : Y → ℚ}

theorem Fixed.prod (h : F.Fixed t) (g : G.Fixed u) :
    (F.prod G).Fixed (tmul t u) := by
  intro n σ x
  simp only [tpow_apply, tmul_apply, Finset.prod_mul_distrib]
  exact congrArg₂ _ (h σ (Prod.fst ∘ x)) (g σ (Prod.snd ∘ x))

theorem Fixed.pow (h : F.Fixed t) (q : ℕ) :
    (F.pow q).Fixed (tpow t q) := by
  intro n σ x
  simp only [tpow_apply]
  rw [Finset.prod_comm]
  conv_rhs => rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ => h σ (fun i => x i j)
end Fork

/-- Label on wall: message coherently readable wherever the tensor is nonzero. -/
structure Signal (C : Cut S) (L : Layout S X) (v : X → ℚ) (Msg : Type) where
  read (s : S) (hs : s ∈ C.wall) : X → Msg
  at_site (s) (hs) : L.At s (read s hs)
  agree (s) (hs) {x} : v x ≠ 0 → read s hs x = read C.root C.on_wall x
  bit (x) : OAI.NumberTheory.RankCircuits.Modular.Small 0 (v x)

namespace Signal

variable {v : X → ℚ} {Msg : Type}

def msg (T : Signal C L v Msg) : X → Msg := T.read C.root C.on_wall

theorem at_root (T : Signal C L v Msg) : L.At C.root T.msg := T.at_site _ _

def map (T : Signal C L v Msg) (f : Msg → Z) : Signal C L v Z where
  read s hs := f ∘ T.read s hs
  at_site s hs _ _ h := congrArg f (T.at_site s hs _ _ h)
  agree s hs _ h := congrArg f (T.agree s hs h)
  bit := T.bit

def pow (T : Signal C L v Msg) (q : ℕ) :
    Signal C (L.pow q) (tpow v q) (Fin q → Msg) where
  read s hs x i := T.read s hs (x i)
  at_site s hs _ _ h := funext fun i => T.at_site s hs _ _ (h i)
  agree s hs _ h := funext fun i =>
    T.agree s hs (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i))
  bit x := by simpa using OAI.NumberTheory.RankCircuits.Modular.Small.pow_entries T.bit x

end Signal

end Twist
end OAI.NumberTheory.EllipticRank.Star
