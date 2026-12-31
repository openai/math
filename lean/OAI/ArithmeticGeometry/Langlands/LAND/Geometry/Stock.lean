module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Board
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Open
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Calibrate
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Threshold

/-!
# Board supply
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open NumberTheory.Langlands

open Equiv (Perm)
open Filter

variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C] {S : LMS C}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem boards {α : Type} [Finite α] [Nonempty α]
    (h : Certified E S) (I : Type) [Fintype I] (v : α → E)
    {ε : ℝ} (hε : 0 < ε) (b : ℕ) :
    ∀ᶠ n in atTop, ∀ G : Finset (Lock n I), G.card ≤ b →
      Nonempty (Board S n I v ε G) := by
  classical
  obtain ⟨r,hr⟩ := h
  have : Nonempty (Lens (bar r).f) := by
    apply getLens
    intro m δ hδ
    let i := Finset.range m.card
    obtain ⟨y,hy⟩ := histogram_size (I := i) m (by simp [i])
    obtain ⟨n,hn⟩ := (hr i y δ hδ 0).exists
    obtain ⟨_,_,_,hc⟩ := hn ∅ (by simp) 1 one_pos
    exact ⟨chamber hc,hy.ge,le_rfl⟩
  obtain ⟨L,hL⟩ := this.some.calibrate (definite r)
  obtain ⟨δ,hδ,P,hp⟩ := prepare (I := I) (bar r) L hL v hε
  filter_upwards [hr P.K P.y _ (lt_min hδ hε) (Fintype.card (Perm P.K) * b)] with n hn
  intro G hG
  obtain ⟨_,_,_,hc⟩ := hn (request P G)
    ((count P G).trans (Nat.mul_le_mul_left _ hG)) 1 one_pos
  exact ⟨reveal P hp G hc⟩

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
