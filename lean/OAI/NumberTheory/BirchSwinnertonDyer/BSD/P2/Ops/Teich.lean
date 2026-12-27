module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.TSec


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open MvPolynomial
variable {I K : Type}

namespace TSec

variable {pens : K → Pencil}

/-- Marker costs for exponent `r`. -/
def widths (σ : TSec pens) (r : ℚ) : K → ℝ :=
  fun k => r * (σ.width k : ℝ)

lemma widths_nonneg (σ : TSec pens) {r} (hr : 0 ≤ r) : 0 ≤ σ.widths r :=
  fun _ => mul_nonneg (Rat.cast_nonneg.mpr hr) (Nat.cast_nonneg _)

@[simp] lemma widths_zero (σ : TSec pens) : σ.widths 0 = 0 := by funext; simp [widths]
lemma widths_add (σ : TSec pens) (r s) : σ.widths (r+s) = σ.widths r + σ.widths s := by
  funext; simp [widths,add_mul]

lemma widths_mul [Finite K] (σ τ : TSec pens) (r) :
    (σ*τ).widths r = σ.widths r + τ.widths r := by funext; simp [widths,mul_add]

end TSec

variable [Fintype K]

/-- Weak split: the residual costs a single unit of height per total exponent,
plus arbitrarily small marker cost. -/
def Speech (P : Presentation (Coord I K)) {pens : K → Pencil}
    (p : I → TSec pens → ℚ → P.Letter) : Prop :=
  ∀ (i) {σ υ ν : TSec pens}, σ.s = υ.s + ν.s → ∀ {r ε : ℚ}, 0 < r → 0 < ε →
    ∃ (n : ℕ) (a b : Fin n → ℚ) (R : Fin n → P.Letter),
      P.Relates (axis i) (X (p i σ r))
        (∑ j, X (p i υ (a j)) * X (p i ν (b j)) * X (R j)) ∧
      ∀ j, 0 ≤ a j ∧ 0 ≤ b j ∧ 0 ≤ r - a j - b j ∧ r - a j - b j ≤ ε ∧
        P.shift (R j) ≤ onAxis i (charge (r:ℝ) (σ.widths (r - a j - b j)))

structure Teich (P : Presentation (Coord I K)) (pens : K → Pencil) extends Arithmetic P where
  height : TSec pens → ℝ
  height_nonneg (σ) : 0 ≤ height σ
  principal : I → TSec pens → ℚ → P.Letter

  shift_principal (i σ r) : P.shift (principal i σ r) =
    onAxis i (charge ((r:ℝ) * height σ) (σ.widths r))
  relates_zero (i σ) : P.Relates (axis i) (X (principal i σ 0)) 1
  relates_add (i σ) {r s} (hr : 0 ≤ r) (hs : 0 ≤ s) : P.ModUnit (axis i)
    (X (principal i σ (r+s))) (X (principal i σ r) * X (principal i σ s))
  relates_one (i) {r} (hr : 0 ≤ r) : P.Relates (axis i) (X (principal i 1 r)) 1
  relates_mul (i σ υ) {r} (hr : 0 ≤ r) : P.ModUnit (axis i)
    (X (principal i (σ*υ) r)) (X (principal i σ r) * X (principal i υ r))
  relates_X (i k) {r} (hr : 0 ≤ r) : P.Relates (axis i)
    (X (principal i (TSec.X pens k) r))
    (X (toArithmetic.point (i,some k) ((r:ℝ) * (pens k).deg)))
  relates_Y (i k) {r} (hr : 0 ≤ r) : P.Relates (axis i) (X (principal i (TSec.Y pens k) r)) 1
  relates_scalar (i) {a : Qbar} (ha : IsIntegral ℤ a) (h0 : a ≠ 0) {r} (hr : 0 ≤ r) :
    P.Relates (axis i)
      (X (principal i (TSec.scalar pens ha h0) r))
      (X (toArithmetic.pole i ((r:ℝ) • Pole.growth a)))
  relates_split : Speech P principal

namespace Teich

variable {P : Presentation (Coord I K)} {pens : K → Pencil} (t : Teich P pens)
variable {D : Finset (Coord I K)} {A L : Type*} [Ring A] [Lattice L] [OrderBot L]
variable (m : Model P D A L)
variable {i : I} {r s : ℚ}

def T (i : I) (σ : TSec pens) (r : ℚ) : A :=
  m.eval (X (t.principal i σ r))

lemma live_principal (hi : axis i ⊆ D) (σ r) : P.Live D (t.principal i σ r) := by
  intro j hj; rw [shift_principal]
  exact onAxis_other fun h => hj (hi (mem_axis.mpr h))

lemma bounds_T (hi : axis i ⊆ D) (σ r) :
    m.Bounds (t.T m i σ r) (onAxis i (charge ((r:ℝ) * t.height σ) (σ.widths r))) := by
  simpa [T,shift_principal] using m.bounds_X (t.live_principal hi σ r)

lemma T_zero (hi : axis i ⊆ D) (σ) : t.T m i σ 0 = 1 := by
  simpa [T] using m.eval_eq ((t.relates_zero i σ).mono hi)

lemma T_add (hi : axis i ⊆ D) (σ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ u v, P.shift u = 0 ∧ P.shift v = 0 ∧ m.eval (X u) * m.eval (X v) = 1 ∧
      t.T m i σ (r+s) = t.T m i σ r * t.T m i σ s * m.eval (X u) := by
  simpa [T] using (t.relates_add i σ hr hs).eval m hi

lemma T_one (hi : axis i ⊆ D) (hr : 0 ≤ r) : t.T m i 1 r = 1 := by
  simpa [T] using m.eval_eq ((t.relates_one i hr).mono hi)

lemma T_mul (hi : axis i ⊆ D) (σ υ) (hr : 0 ≤ r) :
    ∃ u v, P.shift u = 0 ∧ P.shift v = 0 ∧ m.eval (X u) * m.eval (X v) = 1 ∧
      t.T m i (σ*υ) r = t.T m i σ r * t.T m i υ r * m.eval (X u) := by
  simpa [T] using (t.relates_mul i σ υ hr).eval m hi

lemma T_X (hi : axis i ⊆ D) (k) (hr : 0 ≤ r) :
    t.T m i (TSec.X pens k) r = m.eval (X (t.point (i,some k) ((r:ℝ) * (pens k).deg))) :=
  m.eval_eq ((t.relates_X i k hr).mono hi)

lemma T_Y (hi : axis i ⊆ D) (k) (hr : 0 ≤ r) : t.T m i (TSec.Y pens k) r = 1 := by
  simpa [T] using m.eval_eq ((t.relates_Y i k hr).mono hi)

lemma T_scalar (hi : axis i ⊆ D) {a : Qbar}
    (ha : IsIntegral ℤ a) (h0 : a ≠ 0) (hr : 0 ≤ r) :
    t.T m i (TSec.scalar pens ha h0) r = t.τ m i ((r:ℝ) • Pole.growth a) :=
  m.eval_eq ((t.relates_scalar i ha h0 hr).mono hi)

lemma T_split (hi : axis i ⊆ D)
    {σ υ ν : TSec pens} (h : σ.s = υ.s + ν.s) {r ε : ℚ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ (n : ℕ) (a b : Fin n → ℚ) (R : Fin n → P.Poly),
      t.T m i σ r = ∑ j, t.T m i υ (a j) * t.T m i ν (b j) * m.eval (R j) ∧
      ∀ j, 0 ≤ a j ∧ 0 ≤ b j ∧ 0 ≤ r - a j - b j ∧ r - a j - b j ≤ ε ∧
        m.Bounds (m.eval (R j)) (onAxis i (charge (r:ℝ) (σ.widths (r - a j - b j)))) := by
  obtain ⟨n,a,b,R,rel,hR⟩ := t.relates_split i h hr hε
  refine ⟨n,a,b, fun j => X (R j), ?_, fun j => ?_⟩
  · simpa [T] using m.eval_eq (rel.mono hi)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hR j
  refine ⟨h₁,h₂,h₃,h₄,(m.bounds_X ?_).mono h₅⟩
  intro k hk
  have hz := h₅ k
  rw [onAxis_other (fun h => hk (hi (mem_axis.mpr h)))] at hz
  have fs := (P.shift (R j) k).fst_le_snd
  exact hz.antisymm ⟨fs.trans hz.2,hz.1.trans fs⟩

lemma commute_T (e : P.Poly) (i σ r) : Commute (m.eval e) (t.T m i σ r) :=
  m.commute _ _

omit [Fintype K] in
lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Arithmetic.push_charge_wire (r' : Arithmetic P)
    (hi : (i,none) ∈ D) {e : P.Poly} {x : ℝ} {w : K → ℝ}
    (hb : m.Bounds (m.eval e) (onAxis i (charge x w))) (hx : 0 ≤ x) (p B) :
    m.push (m.eval e) (r'.wire m i p B) ≤
      r'.wire m i (p + x • Pole.H) (B + onAxis i (charge 0 w)) := by
  refine (r'.push_wire_le m hi hb hx (by simp) p B).trans (r'.wire_box_compare m ?_ _)
  rintro ⟨j,k⟩ _ h
  by_cases e : j = i
  · subst j; cases k <;> simp_all
  · simp [e]

lemma push_T_wire (hi : axis i ⊆ D) (σ) (hr : 0 ≤ r) (p B) :
    m.push (t.T m i σ r) (t.wire m i p B) ≤
      t.wire m i (p + ((r:ℝ) * t.height σ) • Pole.H) (B + onAxis i (charge 0 (σ.widths r))) := by
  exact t.push_charge_wire m (hi (mem_axis.mpr rfl)) (t.bounds_T m hi σ r)
    (mul_nonneg (Rat.cast_nonneg.mpr hr) (t.height_nonneg _)) p B

@[simp] lemma T_freeze [DecidableEq (Coord I K)] {D'} (h : D' ⊆ D) (F i σ r) :
    t.T (m.freeze h F) i σ r = t.T m i σ r := rfl

end Teich
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
