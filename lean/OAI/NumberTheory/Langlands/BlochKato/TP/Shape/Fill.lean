module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Shape
public import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Extending from positive bands
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Shape

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U]
variable {S : Type} {B : Budget R U}

/-- Extend from the positive bands by testing positive slices. -/
def fill (X : Shape B S) : Shape B S where
  level I p t := B.wire I p ⊓
    ⨅ (J : Band) (_ : J.Pos), (X.level J p t).comap (B.slice J)

theorem mem_fill {X : Shape B S} {I : Band} {p : U} {t : S} {x : R} :
    x ∈ X.fill.level I p t ↔ x ∈ B.wire I p ∧
      ∀ (J : Band), J.Pos → B.slice J x ∈ X.level J p t := by
  simp only [fill, AddSubgroup.mem_inf, AddSubgroup.mem_iInf, AddSubgroup.mem_comap]

variable [Module ℝ U] [AddCommGroup S] [Lattice S] [Module ℝ S]

/-- Regularity tests on positive bands alone. -/
structure OnPos (X : Shape B S) [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
    [IsOrderedAddMonoid S] [PosSMulMono ℝ S] : Prop where
  zero {I : Band} (hi : I.Pos) (p : U) : X.level I p 0 = B.wire I p
  pos {I : Band} (hi : I.Pos) (p : U) (t : S) : X.level I p t⁺ = X.level I p t
  mono {I : Band} {p q : U} {s t : S} :
    I.Pos → p ≤ q → t ≤ s → X.level I p s ≤ X.level I q t
  slice_mem {I J : Band} {p : U} {t : S} {x : R} :
    I.Pos → J.Pos → x ∈ X.level I p t → B.slice J x ∈ X.level J p t
  closed {I : Band} {p d : U} {t : S} {x : R} {e : S} :
    I.Pos → 0 ≤ d → 0 ≤ e →
    (∀ ε : ℝ, 0 < ε → x ∈ X.level I (p + ε • d) (t - ε • e)) →
      x ∈ X.level I p t
  mul {I J : Band} {p q : U} {s t : S} {x y : R} :
    I.Pos → J.Pos →
    x ∈ X.level I p s → y ∈ X.level J q t →
    x * y ∈ X.level (I + J) (p + q) (s + t)
  mul_wire {I J : Band} {p q : U} {s : S} {x y : R} :
    I.Pos →
    x ∈ X.level I p s → y ∈ B.wire J q →
    x * y ∈ X.level (I + J) (p + q) s

namespace OnPos

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]

variable {X : Shape B S} (h : X.OnPos)
variable {I J : Band} {p q : U} {s t : S} {x y : R}

include h

theorem le_wire (hi : I.Pos) (p : U) (t : S) : X.level I p t ≤ B.wire I p := by
  rw [← h.zero hi, ← h.pos hi p t]
  exact h.mono hi le_rfl (posPart_nonneg _)

theorem fill_level (hi : I.Pos) (p : U) (t : S) :
    X.fill.level I p t = X.level I p t := by
  ext x
  rw [mem_fill]
  constructor
  · intro hx
    rw [← B.mem_part.mp hx.1.1]
    exact hx.2 I hi
  · intro hx
    exact ⟨h.le_wire hi _ _ hx, fun _ hj => h.slice_mem hi hj hx⟩

theorem fill_nonpos (ht : t ≤ 0) (I : Band) (p : U) :
    X.fill.level I p t = B.wire I p := by
  ext
  rw [mem_fill]
  refine ⟨And.left, fun hx => ⟨hx, fun J hj => ?_⟩⟩
  rw [← h.pos hj, posPart_of_nonpos ht, h.zero hj]
  exact B.slice_mem_wire J hx.2

private theorem fill_mul_left (hi : I.Pos) (hj : Live J t)
    (hx : x ∈ X.fill.level I p s) (hy : y ∈ X.fill.level J q t) :
    x * y ∈ X.fill.level (I + J) (p + q) (s + t) := by
  rw [h.fill_level hi] at hx
  have hi' : (I + J).Pos := add_pos_of_pos_of_nonneg hi J.lo_nonneg
  rw [h.fill_level hi']
  rcases hj with hj|hj
  · rw [h.fill_level hj] at hy
    exact h.mul hi hj hx hy
  · exact h.mono hi' le_rfl (add_le_of_nonpos_right hj) (h.mul_wire hi hx hy.1)

theorem slice_mem' (hi : I.Pos) (J : Band) (hx : x ∈ X.level I p t) :
    B.slice J x ∈ X.level I p t := by
  rcases B.slice_shrink (h.le_wire hi _ _ hx).1 J with hz|⟨K, hK, -, hk⟩
  · rw [hz]
    exact AddSubgroup.zero_mem _
  have hk' := h.slice_mem (hi.mono hK) hi (h.slice_mem hi (hi.mono hK) hx)
  rw [B.slice_slice_right hK] at hk'
  rwa [hk]

theorem fill_regular (hc : B.Closed) : X.fill.Regular where
  zero := h.fill_nonpos le_rfl
  pos I p t := by
    ext
    rw [mem_fill, mem_fill]
    exact and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun hj => by rw [h.pos hj])
  mono hi hp ht := by
    intro x hx
    rw [mem_fill] at hx ⊢
    exact ⟨B.wire_mono hi hp hx.1, fun _ hj => h.mono hj hp ht (hx.2 _ hj)⟩
  slice_mem J hx := by
    rw [mem_fill] at hx ⊢
    exact ⟨B.slice_mem_wire J hx.1.2, fun _ hk => by
      rw [B.slice_comm]
      exact h.slice_mem' hk J (hx.2 _ hk)⟩
  closed hd he hx := by
    simp only [mem_fill] at hx ⊢
    exact ⟨hc hd (fun ε hε => (hx ε hε).1),
      fun _ hj => h.closed hj hd he (fun ε hε => (hx ε hε).2 _ hj)⟩
  mul := by
    intro I J p q s t _ _ hi hj hx hy
    rcases hi with hi|hi
    · exact h.fill_mul_left hi hj hx hy
    rcases hj with hj|hj
    · have hh : I + J = J + I := Band.ext (add_comm ..) (add_comm ..)
      rw [mul_comm, hh, add_comm p, add_comm s]
      exact h.fill_mul_left hj (.inr hi) hy hx
    rw [h.fill_nonpos (add_nonpos hi hj)]
    exact B.mul_mem_wire hx.1 hy.1

end OnPos
end OAI.NumberTheory.Langlands.BlochKato.TP.Shape
