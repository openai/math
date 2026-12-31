module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Pallet
import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Coupler
import OAI.NumberTheory.Langlands.Port.TensorLaws

/-!
# Lifting a stabilization problem
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open NumberTheory.Langlands

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

open Grid

variable {B L : WireSys W} {j : B.Emb L} {r : Expr (ℕ × ℕ) → ℝ}

def Settles (j : B.Emb L) (r : Expr (ℕ × ℕ) → ℝ) : Prop :=
  ∀ p : Bolts B, Arrives r p → Sticks j p → ∃ q : Button B, Presents r q ∧ Flickers j q.P

lemma grid_pre {ι κ : Type} {R R' : ι → W} {C C' : κ → W} {X Y : W}
    (p : ∀ i, Port (R i) (R' i)) (q : ∀ k, Port (C k) (C' k))
    (M : ∀ i k, B.pred (R i ⊗ₒ C k)) (u : Sleeve R' X) (v : Sleeve C' Y) :
    grid B (fun i k => B.ten.port ((p i).tensor (q k)) (M i k)) u v =
    grid B M (u.pre p) (v.pre q) := by
  funext e
  rw [grid, ← B.ten.port_trans, Port.tensor_trans_tensor]
  rfl

namespace Pallet

variable {D : Ac.{0}} [Tensor D] {F : TFun W D}
variable {B' L' : WireSys D} {j' : B'.Emb L'}
variable (s : Pallet F j j') (p : Bolts B)

def raise : Bolts B' where
  R := F.obj ∘ p.R
  C := F.obj ∘ p.C
  massR a := (s.src.mass_eq _).symm.trans (p.massR a)
  massC b := (s.src.mass_eq _).symm.trans (p.massC b)
  P a b := pair s.src (p.P a b)

lemma arrives (pack : Packs B.mass) (h : Arrives r p) : Arrives r (s.raise p) := by
  intro w ε he
  obtain ⟨N, hN⟩ := h w ε he
  refine ⟨N, ?_⟩
  intro a b ha hb X Y x y u v
  obtain ⟨X', x', ⟨u'⟩⟩ := pack _ (fun i => p.massR (a i))
  obtain ⟨Y', y', ⟨v'⟩⟩ := pack _ (fun i => p.massC (b i))
  rw [Bolts.read, rk_grid_same _ _ u v (u'.slide F) (v'.slide F) x y
    ((s.src.mass_eq _).symm.trans x') ((s.src.mass_eq _).symm.trans y')]
  have eq := rk_slide s.src u' v' (fun i k => p.P (a i) (b k)) w
  erw [eq]
  exact hN a b ha hb X' Y' x' y' u' v'

lemma sticks (h : Sticks j p) : Sticks j' (s.raise p) :=
  fun ε he => (h ε he).mono fun _ hx => (s.tag _ _).mpr hx

include s

theorem settles (pack : Packs B.mass) (H : Settles j' r) : Settles j r := by
  intro p ar st
  obtain ⟨q, h, f⟩ := H _ (s.arrives p pack ar) (s.sticks p st)
  obtain ⟨R, mr, ⟨a⟩⟩ := s.fit q.R q.massR
  obtain ⟨C, mc, ⟨b⟩⟩ := s.fit q.C q.massC
  obtain ⟨P, hp⟩ := pair_full s.src s.src_on (B'.ten.port (a.tensor b) q.P)
  refine ⟨⟨R, C, mr, mc, P⟩, ?_, s.flick_back P ?_⟩
  · intro X Y x y u v w
    refine (rk_slide s.src u v (fun _ _ => P) w).symm.trans ?_
    simp only [hp]
    rw [grid_pre (fun _ => a) (fun _ => b)]
    exact h _ _ ((s.src.mass_eq _).symm.trans x) ((s.src.mass_eq _).symm.trans y) _ _ w
  · rw [hp]
    exact f.port a b q.massR q.massC
      ((s.src.mass_eq _).symm.trans mr) ((s.src.mass_eq _).symm.trans mc)

end Pallet

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
