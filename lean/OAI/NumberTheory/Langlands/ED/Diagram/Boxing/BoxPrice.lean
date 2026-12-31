module

public import OAI.NumberTheory.Langlands.ED.Diagram.Boxing.BoxSlice
public import OAI.NumberTheory.Langlands.ED.Diagram.Paints.Price
public import OAI.NumberTheory.Langlands.ED.Scalar.Ambient

/-!
# Rectangle prices and charges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}

open Set
variable {e : Type} [Fintype e]
variable {A : Diagram d R.B} {B : Diagram e R.B} {X : Diagram (d ⊕ e) R.B}

open scoped InnerProductSpace

namespace Boxing
variable {i : Boxing A B X}
variable [PencilExtension.{0}] [Division.Laws] {s : Scalar R}
variable {S : Type*} [MeasurableSpace S] {k : X.EMeter S} {E : Set S}
variable {L T : Type*} [MeasurableSpace L] [MeasurableSpace T]
variable {m : A.EMeter L} {n : B.EMeter T} {F : Set L} {G : Set T}

structure Quote (s : Scalar R) (k : X.EMeter S) (m : A.EMeter L) (n : B.EMeter T)
    (E : Set S) (F : Set L) (G : Set T) : Prop where
  law : k.law.real E = m.law.real F * n.law.real G
  price_left x y : X.price k (leftRow x) (leftRow y) E = n.law.real G • A.price m x y F
  price_right x y : X.price k (rightRow x) (rightRow y) E = m.law.real F • B.price n x y G
  charge_left x : X.charge s k (leftRow x) E = n.law.real G • A.charge s m x F
  charge_right y : X.charge s k (rightRow y) E = m.law.real F • B.charge s n y G
  price_cross x y : X.price k (leftRow x) (rightRow y) E =
    ⟪B.charge s n y G, A.charge s m x F⟫_ℂ

omit [Division.Laws] [PencilExtension.{0}] in
theorem product (i : Boxing A B X) (hx : s.Family univ X) :
    s.Product A B X :=
  ⟨by rw [joint_univ]; exact hx.pencil, ⟨i⟩⟩

theorem Rectangle.quote [R.Coherent] (r : i.Rectangle k m n E F G)
    (ha : s.Horizontal A) (hb : s.Horizontal B) (hx : s.Family univ X)
    (pk : X.Paints k) (pm : A.Paints m) (pn : B.Paints n)
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hG : MeasurableSet G) :
    Quote s k m n E F G := by
  have hs := hx.valid
  have p := i.product hx
  have q := (r.slice hx pk hE).product (slice_family hx k E)
  have px : 0 < brank (X 0) := by rw [p.rank_zero]; exact mul_pos ha.pos hb.pos
  have law : k.law.real E = m.law.real F * n.law.real G := by
    apply mul_right_cancel₀ px.ne'
    rw [← measure_eq, ← pk.slice_base hE, q.rank_zero, pm.slice_base hF, pn.slice_base hG,
      measure_eq, measure_eq, p.rank_zero]
    ring
  have z : m.law.real F = 0 ∨ n.law.real G = 0 ∨
      (0 < m.law.real F ∧ 0 < n.law.real G) := by
    have lf : 0 ≤ m.law.real F := MeasureTheory.measureReal_nonneg
    have rg : 0 ≤ n.law.real G := MeasureTheory.measureReal_nonneg
    grind
  rcases z with z | z | ⟨lf,rg⟩
  · constructor <;> simp [price, charge, law, z]
  · constructor <;> simp [price, charge, law, z]
  have a := pm.slice_horizontal ha hs hF lf
  have b := pn.slice_horizontal hb hs hG rg
  refine ⟨law, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [price, price, law, a.gram_left hs b q, smul_smul, mul_comm]
  · intro x y
    rw [price, price, law, a.gram_right hs b q, smul_smul]
  · intro x
    rw [charge, charge, law, a.vec_left hs b q, smul_smul, mul_comm]
  · intro y
    rw [charge, charge, law, a.vec_right hs b q, smul_smul]
  · intro x y
    rw [price, charge, charge, law, ← a.pair_eq hs b q, ← hs.inner_vec a b,
      ← Complex.coe_smul (n.law.real G), ← Complex.coe_smul (m.law.real F),
      inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      Complex.real_smul, Complex.ofReal_mul]
    ring

end Boxing
end OAI.NumberTheory.Langlands.ED.Diagram
