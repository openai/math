module

public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.Calc
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.Numeric

/-!
# The four-curve configuration
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Four

/-- Refinement-compatible configuration. -/
structure Config where
  face : Label → Face
  refines : ∀ ⦃i j⦄, i ≤ j → (face i).Refines (face j)

/-! ## The complex -/

namespace Config

variable (c : Config)

def Valid (d : Face → Prop) : Prop := ∀ i, d (c.face i)
def ValidLow (d : Face → Prop) : Prop := ∀ i : Label, i.free ≤ 1 → d (c.face i)

def term {n : ℕ} (f : Fin n → Label) : Bundle :=
  { ι := Fin n, face := fun i => c.face (f i) }

def base : Fin 2 → Label := fun _ => .P
def curves : Fin 4 → Label := ![.A, .B, .C, .H]

def upper : Fin 3 → Label := ![.X, .Y, .Z]
def top : Fin 1 → Label := fun _ => .D

open ResTest

def s₁ : Fin 2 → Fin 4 → Sign :=
  ![![.pos, .zero, .neg, .zero], ![.pos, .neg, .zero, .neg]]

def s₂ : Fin 4 → Fin 3 → Sign :=
  ![![.zero, .pos, .pos], ![.pos, .pos, .zero],
    ![.zero, .pos, .pos], ![.neg, .zero, .pos]]

def s₃ : Fin 3 → Fin 1 → Sign := fun i _ => ![.pos, .neg, .pos] i

def d₁ : Diff (c.term curves) (c.term base) := ⟨s₁⟩
def d₂ : Diff (c.term upper) (c.term curves) := ⟨s₂⟩
def d₃ : Diff (c.term top) (c.term upper) := ⟨s₃⟩

theorem ref₁ : ∀ j i, s₁ j i ≠ .zero → base j ≤ curves i := by decide
theorem ref₂ : ∀ j i, s₂ j i ≠ .zero → curves j ≤ upper i := by decide
theorem ref₃ : ∀ j i, s₃ j i ≠ .zero → upper j ≤ top i := by decide

theorem chain₁ : ComplexPair c.d₂ c.d₁ := by
  change ∀ k i, ∑ j, sgn (s₁ k j) * sgn (s₂ j i) = 0
  simp only [Fin.sum_univ_four]
  decide

theorem chain₂ : ComplexPair c.d₃ c.d₂ := by
  change ∀ k i, ∑ j, sgn (s₂ k j) * sgn (s₃ j i) = 0
  simp only [Fin.sum_univ_three]
  decide

variable {c} {d : Face → Prop}

theorem Valid.low (hc : c.Valid d) : c.ValidLow d := fun i _ => hc i

theorem ValidLow.one (hc : c.ValidLow d) : c.d₁.Valid d where
  src i := hc (curves i) ((by decide : ∀ j, (curves j).free ≤ 1) i)
  tgt i := hc (base i) (by exact Nat.zero_le _)
  refines h := c.refines (ref₁ _ _ h)

theorem Valid.one (hc : c.Valid d) : c.d₁.Valid d := hc.low.one

theorem Valid.two (hc : c.Valid d) : c.d₂.Valid d where
  src i := hc (upper i)
  tgt i := hc (curves i)
  refines h := c.refines (ref₂ _ _ h)

theorem Valid.three (hc : c.Valid d) : c.d₃.Valid d where
  src i := hc (top i)
  tgt i := hc (upper i)
  refines h := c.refines (ref₃ _ _ h)

/-! ## Numerical behavior -/

variable {T : Tower} {C : Sheet} (c) (W : Grid T C) (D : GridDom) (A : HMat ℕ)

/-- All faces restrict monomorphically to the point. -/
structure GoodSite : Prop where
  conf : c.Valid D.Node
  site : W.Site D A
  mono (i) : (W.res (c.face i) (c.face .P) A).Mono

variable {c W D A}

theorem GoodSite.resMono (h : c.GoodSite W D A) {i j : Label} (ji : j ≤ i) :
    (W.res (c.face i) (c.face j) A).Mono := by
  have pj : Label.P ≤ j := by
    change (⊥ : (Bool × Bool) × (Bool × Bool)) ≤ j
    exact bot_le
  exact Sheet.Arr.Mono.of_comp (g := W.res (c.face j) (c.face .P) A) (by
    rw [h.site.res_trans (h.conf i) (h.conf j) (h.conf .P) (c.refines ji) (c.refines pj)]
    exact h.mono i)

variable [C.Length] {u : ℝ}

def vals (c : Config) (u : ℝ) (W : Grid T C) (A : HMat ℕ) : Values where
  k := u * c.d₁.test.len W A
  t := u * c.d₂.test.len W A
  r i := u * (W.X (c.face i) A).rk

theorem vals_k_le (c : Config) (hu : 0 ≤ u) (W : Grid T C) (A : HMat ℕ) :
    (c.vals u W A).k ≤
      (c.vals u W A).r .A + (c.vals u W A).r .B +
      (c.vals u W A).r .C + (c.vals u W A).r .H := by
  have b : c.d₁.test.len W A ≤ (c.term curves).rk W A := c.d₁.test.len_le_rk ..
  rw [Bundle.rk_eq] at b
  change _ ≤ ∑ i : Fin 4, (W.X (c.face (curves i)) A).rk at b
  rw [Fin.sum_univ_four] at b
  simp only [vals, ← mul_add]
  exact mul_le_mul_of_nonneg_left b hu

private theorem rk_top :
    (c.term top).rk W A = (W.X (c.face .D) A).rk := by
  rw [Bundle.rk_eq]
  exact Fin.sum_univ_one (fun i => (W.X (c.face (top i)) A).rk)

private theorem rk_upper :
    (c.term upper).rk W A =
      (W.X (c.face .X) A).rk + (W.X (c.face .Y) A).rk + (W.X (c.face .Z) A).rk := by
  rw [Bundle.rk_eq]
  exact Fin.sum_univ_three (fun i => (W.X (c.face (upper i)) A).rk)

theorem GoodSite.zero (h : c.GoodSite W D A) :
    c.d₃.test.len W A = 0 := by
  refine le_antisymm ?_ (c.d₃.test.len_nonneg ..)
  have hp : Peels c.d₃ (fun _ => 1) := by
    change ∀ i, (1 : ℕ) ≠ 0 → ∃ j, s₃ j i ≠ .zero ∧
      ∀ k, k ≠ i → s₃ j k ≠ .zero → (1 : ℕ) < 1
    decide
  apply (hp.len_le h.conf.three h.site (fun j i nz => h.resMono (ref₃ j i nz))).trans
  simp

private theorem GoodSite.bound₂ (h : c.GoodSite W D A)
    (depth : Fin 3 → ℕ)
    (hp : ∀ i, depth i ≠ 0 → ∃ j, s₂ j i ≠ .zero ∧
      ∀ k, k ≠ i → s₂ j k ≠ .zero → depth k < depth i) :
    c.d₂.test.len W A ≤ ∑ i, if depth i = 0 then (W.X (c.face (upper i)) A).rk else 0 :=
  (show Peels c.d₂ depth from hp).len_le h.conf.two h.site
    (fun j i nz => h.resMono (ref₂ j i nz))

private theorem GoodSite.bound₁ (h : c.GoodSite W D A)
    (depth : Fin 4 → ℕ)
    (hp : ∀ i, depth i ≠ 0 → ∃ j, s₁ j i ≠ .zero ∧
      ∀ k, k ≠ i → s₁ j k ≠ .zero → depth k < depth i) :
    c.d₁.test.len W A ≤ ∑ i, if depth i = 0 then (W.X (c.face (curves i)) A).rk else 0 :=
  (show Peels c.d₁ depth from hp).len_le h.conf.one h.site
    (fun j i nz => h.resMono (ref₁ j i nz))

theorem GoodSite.good (h : c.GoodSite W D A) (hu : 0 < u) :
    (c.vals u W A).Good where
  lower_t := by
    have := c.chain₂.bound h.conf.three h.conf.two h.site
    rw [h.zero, zero_add, rk_top] at this
    exact mul_le_mul_of_nonneg_left this hu.le
  lower_k := by
    simp only [vals, ← mul_add, ← rk_upper]
    exact mul_le_mul_of_nonneg_left (c.chain₁.bound h.conf.two h.conf.one h.site) hu.le
  upper_t := by
    simp only [vals, le_min_iff, mul_le_mul_iff_right₀ hu]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [Fin.sum_univ_three] using! h.bound₂ ![0, 1, 1] (by decide)
    · simpa [Fin.sum_univ_three] using! h.bound₂ ![1, 0, 1] (by decide)
    · simpa [Fin.sum_univ_three] using! h.bound₂ ![1, 1, 0] (by decide)
  upper_k := by
    simp only [vals, le_min_iff, ← mul_add, mul_le_mul_iff_right₀ hu]
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩

    · simpa [Fin.sum_univ_four] using! h.bound₁ ![1, 0, 2, 0] (by decide)
    · simpa [Fin.sum_univ_four] using! h.bound₁ ![0, 0, 1, 1] (by decide)
    · simpa [Fin.sum_univ_four] using! h.bound₁ ![0, 1, 1, 0] (by decide)
    · rw [add_comm]
      simpa [Fin.sum_univ_four] using! h.bound₁ ![1, 0, 0, 2] (by decide)
    · simpa [Fin.sum_univ_four] using! h.bound₁ ![1, 2, 0, 0] (by decide)

private theorem exactK (hu : 0 < u) :
    (c.vals u W A).ExactK ↔
      (c.term upper).rk W A = c.d₂.test.len W A + c.d₁.test.len W A := by
  simp only [Values.ExactK, vals, ← mul_add, ← rk_upper, mul_right_inj' hu.ne']

private theorem GoodSite.exactT (h : c.GoodSite W D A) (hu : 0 < u) :
    (c.vals u W A).ExactT ↔
      (c.term top).rk W A = c.d₃.test.len W A + c.d₂.test.len W A := by
  simp only [Values.ExactT, vals, ← rk_top, mul_right_inj' hu.ne', h.zero, zero_add]

variable {B L : HMat ℕ}

private theorem mid (P : Grid.Pencil D W A B L)
    {τ : ResTest} (h : τ.Valid D.Node) (hu : 0 ≤ u) :
    2 * (u * τ.len W B) ≤ u * τ.len W A + u * τ.len W L := by
  rw [two_mul, ← mul_add, ← mul_add, ← P.len h]
  exact mul_le_mul_of_nonneg_left (h.len_le_add P.left P.right
    (fun _ i => P.mono i) (fun _ i => P.exact i)) hu

theorem GoodSite.step (a : c.GoodSite W D A) (b : c.GoodSite W D B) (e : c.GoodSite W D L)
    (P : Grid.Pencil D W A B L) (hu : 0 < u) :
    Values.Step (c.vals u W A) (c.vals u W B) (c.vals u W L) where
  mid_k := mid P a.conf.one hu.le
  mid_t := mid P a.conf.two hu.le
  down_t h := (a.exactT hu).mpr (c.chain₂.propagate a.conf.three a.conf.two P a.site
    ((b.exactT hu).mp h) (by rw [a.zero, e.zero, b.zero, mul_zero, add_zero]))
  down_k h aff := by
    apply (exactK hu).mpr
    apply c.chain₁.propagate a.conf.two a.conf.one P a.site ((exactK hu).mp h)
    simp only [vals, two_mul, ← mul_add, mul_right_inj' hu.ne'] at aff
    rw [two_mul, aff]

variable [C.Linear KB]

theorem vals_mid_k (h : c.ValidLow D.Node) (hu : 0 ≤ u)
    (d : D.Closed) (w : W.Regular D)
    {p : Wall ℤ} (ha : D.Valid A) (hp : D.Step p) :
    2 * (c.vals u W (A + p.wt)).k ≤
      (c.vals u W A).k + (c.vals u W (A + p.wt + p.wt)).k :=
  (w.pencil d ha hp).elim (fun P => mid P h.one hu)


end Config

end OAI.NumberTheory.BSD.RADCOM.C05.Four
