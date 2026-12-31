module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemEquations

/-!
# Weights for the AP system

The same calculation gives covariance for spatial zooms, short-pulse stretches,
and rotations of the spin frame. Two scalar fields are associated at weight k
if the second is obtained from the first by multiplying by the k-th power of a
fixed complex number. When the number can be zero, we also require that negative
weights occur only in components necessarily zero. This way the zero-parameter
stretch is covered by the same finite-dimensional identities.

The grading has two degrees of freedom: the weights `d, h` of radial and
(first) angular derivatives. They determine all other weights in this module.
Combining the identities with covariance of actual derivatives happens in
separate modules for each transform.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

@[expose] public section

/-- Data for comparing AP fields by weight. -/
structure Grade where
  z : ℂ
  /-- Conjugation on weights. -/
  bar : ℤ →+ ℤ
  invol : Function.Involutive bar
  compatible (k : ℤ) : conj (z ^ k) = z ^ bar k
  bar_real : z = 0 → ∀ k, bar k = k
  d : ℤ
  bar_d : bar d = d
  h : ℤ

namespace Grade
variable (g : Grade)

/-- Association at weight k. -/
structure W (k : ℤ) (x x' : ℂ) : Prop where
  eq : x' = g.z ^ k * x
  vanish : g.z = 0 → k < 0 → x = 0

/-- Weight for a lower coordinate index. -/
def idx : Fin 4 → ℤ := quad (g.h + g.bar g.h - g.d) g.h (g.bar g.h) g.d

/-- Weight for Weyl spinor component. -/
def weyl (j : ℕ) : ℤ :=
  (j - 1) * g.d + (3 - j) * g.h + g.bar g.h

/-- Weight k covariant row. -/
def Lower (k : ℤ) (u u' : Row) : Prop := ∀ i, g.W (k + g.idx i) (u i) (u' i)

/-- Weight k contravariant row. -/
def Upper (k : ℤ) (u u' : Row) : Prop := ∀ i, g.W (k - g.idx i) (u i) (u' i)

structure Rel (s s' : State) : Prop where
  a : g.Lower 0 s.a s'.a
  b : g.Lower (-g.h) s.b s'.b
  c : g.Lower g.h s.c s'.c
  t : g.Lower (g.d - g.h) s.t s'.t
  q : g.Lower g.d s.q s'.q
  ψ (j) : g.W (g.weyl j) (s.ψ j) (s'.ψ j)

lemma bar_idx (i) : g.bar (g.idx i) = g.idx (flip i) := by
  fin_cases i
  · change g.bar (g.h + g.bar g.h - g.d) = g.h + g.bar g.h - g.d
    rw [map_sub, map_add, g.invol _, g.bar_d, add_comm]
  · rfl
  · exact g.invol _
  · exact g.bar_d

variable {g} {k l : ℤ} {u v u' v' : Row}

namespace W
variable {x x' y y' : ℂ}

lemma of_eq (hz : g.z ≠ 0) (he : x' = g.z ^ k * x) : g.W k x x' :=
  ⟨he, fun hz' => (hz hz').elim⟩

lemma same (g : Grade) (x : ℂ) : g.W 0 x x :=
  ⟨by rw [zpow_zero, one_mul], fun _ h => (lt_irrefl _ h).elim⟩

lemma eq_of_zero (h : g.W 0 x x') : x' = x := by
  rw [h.eq, zpow_zero, one_mul]

lemma zero (g : Grade) (k : ℤ) : g.W k 0 0 :=
  ⟨(mul_zero _).symm, fun _ _ => rfl⟩

lemma zero_of_left (h : g.W k x x') (hx : x = 0) : x' = 0 := by
  rw [h.eq, hx, mul_zero]

lemma change (h : g.W k x x') (he : k = l) : g.W l x x' := he ▸ h

lemma neg (h : g.W k x x') : g.W k (-x) (-x') :=
  ⟨by rw [h.eq, mul_neg], fun z n => by rw [h.vanish z n, neg_zero]⟩

lemma add (h : g.W k x x') (hy : g.W k y y') : g.W k (x + y) (x' + y') :=
  ⟨by rw [h.eq, hy.eq, mul_add],
    fun z n => by rw [h.vanish z n, hy.vanish z n, add_zero]⟩

lemma sub (h : g.W k x x') (hy : g.W k y y') : g.W k (x - y) (x' - y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add hy.neg

lemma star (h : g.W k x x') : g.W (g.bar k) (conj x) (conj x') := by
  refine ⟨by rw [h.eq, map_mul, g.compatible], fun z n => ?_⟩
  rw [g.bar_real z k] at n
  rw [h.vanish z n, map_zero]

lemma mul (h : g.W k x x') (hy : g.W l y y') : g.W (k + l) (x * y) (x' * y') := by
  rw [h.eq, hy.eq, mul_mul_mul_comm]
  by_cases hz : g.z ≠ 0
  · exact of_eq hz (by rw [zpow_add₀ hz])
  push Not at hz
  rcases lt_or_ge k 0 with hk | hk
  · rw [h.vanish hz hk, zero_mul, mul_zero]; exact zero ..
  rcases lt_or_ge l 0 with hl | hl
  · rw [hy.vanish hz hl, mul_zero, mul_zero]; exact zero ..
  exact ⟨by rw [zpow_add' (Or.inr (by omega))], fun _ n =>
    (not_lt_of_ge (add_nonneg hk hl) n).elim⟩

lemma const_mul (c : ℂ) (h : g.W k x x') : g.W k (c * x) (c * x') :=
  ((same g c).mul h).change (zero_add k)

end W

lemma Lower.star (h : g.Lower k u u') : g.Lower (g.bar k) (rc u) (rc u') :=
  fun i => (h (flip i)).star.change (by rw [map_add, bar_idx, flip_flip])

lemma Upper.star (h : g.Upper k u u') : g.Upper (g.bar k) (rc u) (rc u') :=
  fun i => (h (flip i)).star.change (by rw [map_sub, bar_idx, flip_flip])

lemma Lower.add (h : g.Lower k u u') (hv : g.Lower k v v') :
    g.Lower k (u + v) (u' + v') := fun i => (h i).add (hv i)

lemma Lower.sub (h : g.Lower k u u') (hv : g.Lower k v v') :
    g.Lower k (u - v) (u' - v') := fun i => (h i).sub (hv i)

lemma weigh_wed (i j) (h : g.Lower k u u') (hv : g.Lower l v v') :
    g.W (k + l + g.idx i + g.idx j) (wed u v i j) (wed u' v' i j) :=
  (((h i).mul (hv j)).change (by omega)).sub
    (((h j).mul (hv i)).change (by omega))

lemma weigh_pair (h : g.Lower k u u') (hv : g.Upper l v v') :
    g.W (k + l) (pair u v) (pair u' v') := by
  have s (i) : g.W (k + l) _ _ := ((h i).mul (hv i)).change (by omega)
  exact (((s 0).add (s 1)).add (s 2)).add (s 3)

end Grade
end

/-! ## Pointwise AP operations -/

namespace Grade

variable {g : Grade} {s s' : State} {w w' : ℝ}

section
variable {k l : ℤ}
variable {u u' : Row} {x x' : ℂ}

private lemma Lower.mul (hx : g.W k x x') (hu : g.Lower l u u') :
    g.Lower (k + l) (x • u) (x' • u') :=
  fun i => (hx.mul (hu i)).change (by omega)

private lemma Lower.change (hu : g.Lower k u u') (h : k = l) : g.Lower l u u' :=
  h ▸ hu

private lemma W.div_const (hx : g.W k x x') (c : ℂ) : g.W k (x / c) (x' / c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact (hx.mul (.same ..)).change (add_zero _)

end
namespace Rel

variable (f : g.Rel s s') (hw : g.W (-g.d) w w')

public section

lemma y (g : Grade) (l : ℝ) : g.Lower (-g.idx 0) (y l) (y l) := by
  intro i
  fin_cases i
  · rw [show (⟨0, _⟩ : Fin 4) = 0 from rfl, neg_add_cancel]
    exact .same ..
  all_goals exact .zero ..

lemma X (g : Grade) : g.Lower (-g.d) X X := by
  intro i
  fin_cases i
  · exact .zero ..
  · exact .zero ..
  · exact .zero ..
  · exact (W.same ..).change (neg_add_cancel g.d).symm

include f hw

lemma k : g.Lower 0 (s.k w) (s'.k w') :=
  (f.a.add (f.a.star.change (map_zero _))).add ((f.q.mul hw).change (by omega))

lemma x : g.Lower (-g.d) (s.x w) (s'.x w') :=
  (X g).add (((f.k hw).mul hw).change (by omega))

lemma z : g.Lower (-g.h) (s.z w) (s'.z w') :=
  fun i => (f.b i).neg.add ((hw.mul (f.t i)).change (by omega))

lemma zbar : g.Lower (-g.bar g.h) (rc (s.z w)) (rc (s'.z w')) :=
  (f.z hw).star.change (map_neg _ _)

/-- No singular factor in the determinant: there are two angular indices. -/
lemma det : s'.det w' = s.det w := by
  apply Complex.ofReal_injective
  unfold State.det
  simp only [Complex.ofReal_sub, Complex.normSq_eq_conj_mul_self]
  have p := f.z hw
  have q := f.zbar hw
  have i1 := ((q 2).mul (p 1)).change
    (show (-g.bar g.h + g.bar g.h) + (-g.h + g.h) = 0 by omega)
  have i2 := ((q 1).mul (p 2)).change
    (show (-g.bar g.h + g.h) + (-g.h + g.bar g.h) = 0 by omega)
  exact (i1.sub i2).eq_of_zero

lemma metric (L : ℝ) (i j : Fin 4) :
    g.W (-g.h - g.bar g.h + g.idx i + g.idx j)
      (s.metric w L i j) (s'.metric w' L i j) := by
  have X := f.x hw
  have Y := y g L
  change g.Lower (-(g.h + g.bar g.h - g.d)) _ _ at Y
  have Z := f.z hw
  have Zb := f.zbar hw
  unfold State.metric
  exact ((((Y i).mul (X j)).change (by omega)).add
      (((X i).mul (Y j)).change (by omega))).neg.add
    ((((Z i).mul (Zb j)).change (by omega)).add (((Zb i).mul (Z j)).change (by omega)))

lemma Z : g.Upper g.h (s.Z w) (s'.Z w') := by
  simp only [State.Z, f.det hw]
  have p := ((f.zbar hw) 2).div_const (s.det w)
  have r := ((f.zbar hw) 1).neg.div_const (s.det w)
  have p' : g.W (g.h - g.idx 1) _ _ :=
    p.change (show -g.bar g.h + g.bar g.h = g.h - g.h by omega)
  have r' : g.W (g.h - g.idx 2) _ _ :=
    r.change (show -g.bar g.h + g.h = g.h - g.bar g.h by omega)
  intro i
  fin_cases i
  · exact .zero ..
  · exact p'
  · exact r'
  · exact (hw.neg.mul (((f.k hw 1).mul p').add
      (((f.k hw 2).mul r').change (by omega)))).change
      (show _ = g.h - g.d by omega)

lemma Zbar : g.Upper (g.bar g.h) (rc (s.Z w)) (rc (s'.Z w')) :=
  (f.Z hw).star

lemma Y (L : ℝ) : g.Upper (g.idx 0) (s.Y w L) (s'.Y w' L) := by
  have b : g.Upper (g.idx 0) (basis 0) (basis 0) := by
    intro i
    fin_cases i
    · exact (W.same ..).change (sub_self (g.idx 0)).symm
    all_goals exact .zero ..
  have c : g.Upper g.d AP.X AP.X := by
    intro i
    fin_cases i
    · exact .zero ..
    · exact .zero ..
    · exact .zero ..
    · exact (W.same ..).change (sub_self g.d).symm
  exact fun i =>
    ((((b i).sub (((f.z hw 0).mul (f.Z hw i)).change (by omega))).sub
      (((f.zbar hw 0).mul (f.Zbar hw i)).change (by omega))).sub
      (((hw.mul (f.k hw 0)).mul (c i)).change (by omega))).div_const _

omit f hw in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Grade.weyl_succ (g : Grade) (j : ℕ) :
    g.weyl (j + 1) = g.weyl j + g.d - g.h := by
  unfold Grade.weyl
  push_cast
  ring

lemma chi (L : ℝ) (j : ℕ) (a b : Fin 4) :
    g.W (g.weyl (j + 1) - g.h - g.bar g.h + g.idx a + g.idx b)
      (s.chi w L j a b) (s'.chi w' L j a b) := by
  have Z := f.z hw
  have Zb := f.zbar hw
  have X := f.x hw
  have Y := y g L
  change g.Lower (-(g.h + g.bar g.h - g.d)) _ _ at Y
  have := g.weyl_succ j
  have : g.weyl (j + 2) = _ := g.weyl_succ (j + 1)
  have diag := (weigh_wed a b Y X).sub ((weigh_wed a b Z Zb).change (by omega))
  exact ((((f.ψ j).mul (weigh_wed a b Y Z)).change (by omega)).add
    (((f.ψ (j + 1)).mul diag).change (by omega))).add
      (((f.ψ (j + 2)).mul (weigh_wed a b Zb X)).change (by omega))

end
end Rel
end Grade

/-! ## Lower-order terms -/

namespace Grade
variable {g : Grade} {s s' : State} {w w' e e' : ℝ}

private lemma basis_weight (g : Grade) (i : Fin 4) :
    g.Lower (-g.idx i) (basis i) (basis i) := by
  intro j
  simp only [basis, beq_iff_eq]
  split
  · subst j; rw [neg_add_cancel]; exact .same ..
  · exact .zero ..

private lemma W.sq {k} {x x' : ℂ} (h : g.W k x x') :
    g.W (k + k) (x ^ 2) (x' ^ 2) := by
  rw [pow_two, pow_two]; exact h.mul h

namespace Rel
variable (f : g.Rel s s') (hw : g.W (-g.d) w w') (l : ℝ) (i j : Fin 4)
include f hw

omit hw in
private lemma abar : g.Lower 0 (rc s.a) (rc s'.a) := by
  simpa only [map_zero] using f.a.star

private lemma χ₀ : g.W (g.h + g.idx i + g.idx j)
    (s.chi w l 0 i j) (s'.chi w' l 0 i j) :=
  (f.chi hw l 0 i j).change (by unfold weyl; push_cast; ring)

private lemma χ₁ : g.W (g.d + g.idx i + g.idx j)
    (s.chi w l 1 i j) (s'.chi w' l 1 i j) :=
  (f.chi hw l 1 i j).change (by unfold weyl; push_cast; ring)

private lemma χ₂ : g.W (g.d + g.d - g.h + g.idx i + g.idx j)
    (s.chi w l 2 i j) (s'.chi w' l 2 i j) :=
  (f.chi hw l 2 i j).change (by unfold weyl; push_cast; ring)

public section

lemma fa (he : g.W (g.h + g.bar g.h) ((e : ℂ) ^ 2 / 2) ((e' : ℂ) ^ 2 / 2)) :
    g.W (0 + g.idx i + g.idx j) (s.fa e w l i j) (s'.fa e' w' l i j) := by
  have b₁ : g.Lower (-g.h) _ _ := basis_weight g 1
  have b₂ : g.Lower (-g.bar g.h) _ _ := basis_weight g 2
  exact (((he.mul (weigh_wed i j b₁ b₂)).change (by omega)).add
    ((weigh_wed i j f.b f.c).change (by omega))).add
      ((hw.mul (f.χ₁ hw l i j)).change (by omega))

lemma fb : g.W (-g.h + g.idx i + g.idx j)
    (s.fb w l i j) (s'.fb w' l i j) :=
  (((weigh_wed i j f.a f.b).const_mul 2).change (by omega)).add
    ((hw.sq.mul (f.χ₂ hw l i j)).change (by omega))

lemma fc : g.W (g.h + g.idx i + g.idx j)
    (s.fc w l i j) (s'.fc w' l i j) :=
  (((weigh_wed i j f.a f.c).const_mul (-2)).change (by omega)).sub
    (f.χ₀ hw l i j)

omit hw in
lemma fy : g.W (-g.idx 0 + g.idx i + g.idx j)
    (s.fy l i j) (s'.fy l i j) := by
  have : g.idx 0 = g.h + g.bar g.h - g.d := rfl
  exact (((weigh_wed i j (f.a.add f.abar) (y g l)).change (by omega)).add
    ((weigh_wed i j f.b f.t.star).change (by rw [map_sub, g.bar_d]; omega))).add
    ((weigh_wed i j f.b.star f.t).change (by rw [map_neg]; omega))

lemma ft : g.W (g.d - g.h + g.idx i + g.idx j)
    (s.ft w l i j) (s'.ft w' l i j) := by
  have : g.idx 0 = g.h + g.bar g.h - g.d := rfl
  exact ((((weigh_wed i j (f.a.sub f.abar) f.t).change (by omega)).add
    ((weigh_wed i j f.b f.q).change (by omega))).add
    ((weigh_wed i j f.c.star (y g l)).change (by omega))).add
    ((hw.mul (f.χ₂ hw l i j)).change (by omega))

lemma fq : g.W (g.d + g.idx i + g.idx j)
    (s.fq w l i j) (s'.fq w' l i j) :=
  (((((weigh_wed i j (f.a.add f.abar) f.q).neg.change (by omega)).add
    ((weigh_wed i j f.c f.t).change (by omega))).add
    ((weigh_wed i j f.c.star f.t.star).change (by rw [map_sub, g.bar_d]; omega))).sub
    (f.χ₁ hw l i j)).sub
    ((f.χ₁ hw l (flip i) (flip j)).star.change
      (by rw [map_add, map_add, g.bar_d, bar_idx, bar_idx, flip_flip, flip_flip]))

lemma nabLow (n : ℕ) : g.Lower (g.weyl n) (s.nabLow w n) (s'.nabLow w' n) := by
  intro k
  have := g.weyl_succ n
  refine ((((((f.a k).const_mul (-(4 - 2 * n))).mul (f.ψ n)).change (by omega)).sub
    ((((f.k hw k).const_mul (1 + n)).mul (f.ψ n)).change (by omega))).sub
    ((((hw.const_mul (4 - n)).mul (f.c k)).mul (f.ψ (n + 1))).change (by omega))).sub ?_
  cases n with
  | zero => simp only [Nat.cast_zero, zero_mul]; exact .zero ..
  | succ n =>
    have := g.weyl_succ n
    exact ((((f.t k).const_mul (Nat.succ n)).mul (f.ψ n)).change (by omega))

end
end Rel
end Grade

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
