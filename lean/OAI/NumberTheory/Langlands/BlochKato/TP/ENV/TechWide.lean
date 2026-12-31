module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Tech
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wingspan

/-!
# Pull across Wing blocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Local BKF DC Matrix

variable {R : Type} [Ring R] {X : DC R} {I J K : Type}

section
variable {A : Type*} [CommRing A] (φ : A →+* End X)

theorem glide_apply [Fintype I] (M : Matrix J I A) (x : I → X) (j) :
    glide φ M x j = ∑ i, (φ (M j i)).f (x i) := rfl

variable [Fintype I] [Fintype J]

theorem glide_blocks_left (a : Matrix I I A) (b : Matrix I J A) (d : Matrix J J A)
    (x : I ⊕ J → X) (i) :
    glide φ (fromBlocks a b 0 d) x (.inl i) =
      glide φ a (x ∘ Sum.inl) i + glide φ b (x ∘ Sum.inr) i := by
  simp only [glide_apply, Fintype.sum_sum_type]
  rfl

theorem glide_blocks_right (a : Matrix I I A) (b : Matrix I J A) (d : Matrix J J A)
    (x : I ⊕ J → X) (j) :
    glide φ (fromBlocks a b 0 d) x (.inr j) =
      glide φ d (x ∘ Sum.inr) j := by
  simp [glide_apply, Fintype.sum_sum_type]

theorem glide_blocks_first (a : Matrix I I A) (b : Matrix I J A) (d : Matrix J J A)
    (x : I → X) :
    glide φ (fromBlocks a b 0 d) (Sum.elim x 0) = Sum.elim (glide φ a x) 0 := by
  funext j
  rcases j with (i|j)
  · rw [glide_blocks_left]
    change _ + glide φ b 0 i = _
    rw [glide_zero, Pi.zero_apply, add_zero]
    rfl
  · rw [glide_blocks_right]
    change glide φ d 0 j = 0
    rw [glide_zero]; rfl

end

theorem glide_int [Fintype I] (A : Matrix J I ℤ) (v : I → X) (j) :
    glide (Int.castRingHom (End X)) A v j = ∑ i, A j i • v i := by
  rw [glide_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : Int.castRingHom (End X) (A j i) = A j i • X.id :=
    (zsmul_one (R := End X) _).symm
  rw [h]
  rfl

namespace Shader.Tech

variable {p : ℕ} [Fact p.Prime] [Fintype I] [DecidableEq I] {k : Kit p I} {W : k.Wing}
    (w : W.Sound.{0}) {ρ : AbsGal ℚ → Matrix I I ℤ_[p]} (hc : Continuous ρ)
    {a c : ℝ} {m : ℕ} {φ : Light p →+* End X}
    (kill : φ ((p : Light p)^m) = 0)
include w hc kill

theorem wing {u t : I → X} (h : (ofKit k).Tech ρ a c m φ u t) :
    (ofKit W.over).Tech (pad k ρ) a c m φ (Sum.elim u 0) (Sum.elim t 0) := by
  obtain ⟨b,hb⟩ := wing_steep w hc a m
  rw [Tech, glide_congr _ hb kill, wing_Q w, glide_blocks_first, h]
  funext j
  rcases j with (i|j)
  · rfl
  · exact (map_zero _).symm

theorem right {u t} (h : (ofKit W.over).Tech (pad k ρ) a a m φ u t)
    (mono : Function.Injective (φ ((ofKit k).Q a)).f) (j) :
    t (.inr j) = u (.inr j) := by
  obtain ⟨b,hb⟩ := wing_steep w hc a m
  rw [Tech, glide_congr _ hb kill, wing_Q w] at h
  have hj := congrFun h (.inr j)
  rw [glide_blocks_right, glide_smul, glide_one] at hj
  exact mono hj

/-- The upper-coordinate expression after applying a local output map. -/
theorem wing_expression {u t} (h : (ofKit W.over).Tech (pad k ρ) a a m φ u t)
    (mono : Function.Injective (φ ((ofKit k).Q a)).f)
    (v : I → X) (x : k.Wide → X) (A : Matrix I I ℤ) (Z : Matrix I k.Pos ℤ)
    {Y : DC R} (f : X ⟶d Y)
    (eth : across f (Sum.elim v 0 + x) =
      across f (glide (Int.castRingHom (End X)) (fromBlocks A Z 0 1) t)) (i) :
    f.f (v i + x (.inl i) - ∑ j, A i j • t (.inl j) - ∑ j, Z i j • u (.inr j)) = 0 := by
  have e := congrFun eth (.inl i)
  rw [across_apply, across_apply, glide_blocks_left, glide_int, glide_int] at e
  simp only [Function.comp_apply, h.right w hc kill mono] at e
  rw [sub_sub, map_sub]
  exact sub_eq_zero.mpr e

end Shader.Tech
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
