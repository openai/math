module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Crystal

/-!
# Coefficients of a single symbol

`flake h R` is the third-difference coefficient at tile R.
Convention: gives the log derivative for `u_h` evaluated at **−R**.
`burr n`: n-fold convolution of the third difference, as occurs in
signed edge symbols.

Also the finite (symplectic) Fourier transform, including markings.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate



variable {D : ℕ}

/-- Point mass at a tile. -/
def dot (R : Tile D) (P : Tile D) : ℚ := if P = R then 1 else 0

@[simp] lemma dot_at (R : Tile D) : dot R R = 1 := by simp [dot]
lemma dot_else {R P : Tile D} (h : P ≠ R) : dot R P = 0 := _root_.ite_eq_right h

def third {E : Type*} [AddCommGroup E] [Module ℚ E] (h : Tile D) (f : Tile D → E) (R : Tile D) :=
  f (R+h+h) - (3 : ℚ) • f (R+h) + (3 : ℚ) • f R - f (R-h)

def flake (h R : Tile D) : Tile D → ℚ := third h dot R

def burr : ℕ → Tile D → Tile D → Tile D → ℚ
  | 0, _, R => dot R
  | n+1, h, R => third h (burr n h) R

lemma burr_one (h R : Tile D) : burr 1 h R = flake h R := rfl

lemma flake_support {h R P : Tile D} (ne : flake h R P ≠ 0) :
    P = R+h+h ∨ P = R+h ∨ P = R ∨ P = R-h := by
  contrapose! ne
  simp [flake, third, dot, ne]

lemma flake_line {h R P : Tile D} (ne : flake h R P ≠ 0) :
    ∃ u : ZMod D, P = R + u • h := by
  rcases flake_support ne with rfl|rfl|rfl|rfl
  · exact ⟨2, by rw [two_smul, add_assoc]⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨-1, by simp [sub_eq_add_neg]⟩

lemma Off.prev {h R : Tile D} (o : Off h R) : Off h (R-h) := by simpa using o.sub 1

lemma burr_zero {h R : Tile D} (o : Off h R) (n : ℕ) : burr n h R 0 = 0 := by
  induction n generalizing R with
  | zero => exact dot_else o.ne.symm
  | succ n ih => simp [burr, third, ih o, ih o.next, ih o.next.next, ih o.prev]

variable [NeZero D]

lemma sum_dot_smul {E : Type*} [AddCommGroup E] [Module ℚ E]
    (R : Tile D) (f : Tile D → E) : ∑ P, dot R P • f P = f R := by
  simp [dot, ite_smul]

lemma sum_flake_smul {E : Type*} [AddCommGroup E] [Module ℚ E]
    (h R : Tile D) (f : Tile D → E) :
    ∑ P, flake h R P • f P = third h f R := by
  simp only [flake, third, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, sub_smul, add_smul,
    smul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum,
    sum_dot_smul]

lemma sum_flake (h R : Tile D) (f : Tile D → ℚ) :
    ∑ P, flake h R P * f P = f (R+h+h) - 3*f (R+h) + 3*f R - f (R-h) :=
  sum_flake_smul h R f

lemma sum_flake_cast (h R : Tile D) (f : Tile D → ℂ) :
    ∑ P, (flake h R P : ℂ) * f P = f (R+h+h) - 3*f (R+h) + 3*f R - f (R-h) := by
  simpa [third, Rat.smul_def] using sum_flake_smul h R f

/-! ## Fourier transform -/

/-- Finite Fourier transform. -/
def aurora : (Tile D → ℂ) →ₗ[ℂ] (Tile D → ℂ) where
  toFun c v := ∑ P, c P * frost P v
  map_add' _ _ := by ext1; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext1; simp [mul_assoc, Finset.mul_sum]

lemma aurora_def (c : Tile D → ℂ) (v) : aurora c v = ∑ P, c P * frost P v := rfl

@[simp] lemma aurora_at_zero (c : Tile D → ℂ) : aurora c 0 = ∑ P, c P := by
  simp [aurora_def]

lemma card_tile (D : ℕ) [NeZero D] : Fintype.card (Tile D) = D^2 := by
  simp [Tile, Row]

lemma aurora_twice (c : Tile D → ℂ) (P) :
    aurora (aurora c) P = D^2 * c P := by
  simp_rw [aurora_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e (Q v) : frost Q v * frost v P = frost (Q + -P) v := by
    rw [frost_add_left, frost_swap v, ← frost_neg]
  simp_rw [mul_assoc, e, ← Finset.mul_sum]
  rw [Finset.sum_eq_single P]
  · simp [mul_comm]
  · intro Q _ h
    rw [frost_sum_zero (by simpa [← sub_eq_add_neg, sub_eq_zero]), mul_zero]
  · simp


lemma aurora_sum (c : Tile D → ℂ) : ∑ v, aurora c v = D^2 * c 0 := by
  simpa using aurora_twice c 0

lemma aurora_neg (c : Tile D → ℂ) (v) :
    aurora c (-v) = aurora (fun P => c (-P)) v := by
  apply (Fintype.sum_equiv (Equiv.neg _) _ _ _)
  intro P
  simp only [Equiv.neg_apply, neg_neg, frost_neg]

/-- Rational abstract coefficients transported to chart. -/
def mount (M : Label D) : (Tile D → ℚ) →ₗ[ℚ] (Tile D → ℂ) where
  toFun c P := (c (display M⁻¹ P) : ℂ)
  map_add' _ _ := by ext1; simp
  map_smul' _ _ := by ext1; simp [Rat.smul_def]

omit [NeZero D] in
lemma mount_def (M : Label D) (c : Tile D → ℚ) (P) :
    mount M c P = c (display M⁻¹ P) := rfl

omit [NeZero D] in
lemma mount_display (M : Label D) (c : Tile D → ℚ) (P) :
    mount M c (display M P) = c P := by simp [mount_def]

omit [NeZero D] in
lemma mount_zero (M : Label D) (c : Tile D → ℚ) :
    mount M c 0 = c 0 := by simp [mount_def]

lemma mount_sum (M : Label D) (c : Tile D → ℚ) :
    ∑ P, mount M c P = (∑ P, c P : ℚ) := by
  simp_rw [mount_def, ← Rat.cast_sum]
  congr 1
  exact Equiv.sum_comp (display M⁻¹).toEquiv c

omit [NeZero D] in
lemma mount_cov (M N : Label D) (c : Tile D → ℚ) (P) :
    mount (M*N) c (display N P) = mount M c P := by
  simp [mount_def, display_mul]


/-- Fourier transform in a marking. -/
def glint (M : Label D) : (Tile D → ℚ) →ₗ[ℚ] (Tile D → ℂ) :=
  (aurora.restrictScalars ℚ).comp (mount M)

lemma glint_def (M : Label D) (c : Tile D → ℚ) :
    glint M c = aurora (mount M c) := rfl

lemma glint_sum (M : Label D) (c : Tile D → ℚ) :
    ∑ v, glint M c v = D^2 * (c 0 : ℂ) := by rw [glint_def, aurora_sum, mount_zero]

lemma glint_at_zero (M : Label D) (c : Tile D → ℚ) :
    glint M c 0 = (∑ P, c P : ℚ) := by rw [glint_def, aurora_at_zero, mount_sum]

lemma glint_apply (M : Label D) (c : Tile D → ℚ) (v) :
    glint M c v = ∑ P, (c P : ℂ) * frost (display M P) v :=
  (Fintype.sum_equiv (display M).toEquiv _ _ (fun P => by rw [← mount_display M c P]; rfl)).symm

lemma glint_neg (M : Label D) (c : Tile D → ℚ) (v) :
    glint M c (-v) = glint M (fun P => c (-P)) v := by
  simp only [glint_def, aurora_neg]
  rw [aurora_def, aurora_def]
  simp [mount_def]

lemma glint_bar (M : Label D) (c : Tile D → ℚ) (v) :
    conj (glint M c v) = glint M c (-v) := by
  simp [glint_apply, frost_conj, frost_neg]


lemma glint_cov (M : Label D) (g : Step D) (c : Tile D → ℚ) (v) :
    glint (M * incl D g) c (display (incl D g) v) = glint M c v := by
  simp [glint_apply, display_mul, frost_step]

lemma glint_dot (M : Label D) (R v) :
    glint M (dot R) v = frost (display M R) v := by
  simp [glint_apply, dot, apply_ite (Rat.cast : ℚ → ℂ)]

/-- Spur identity. -/
lemma glint_burr (M : Label D) (n : ℕ) (h R v) :
    glint M (burr n h R) v =
      frost (display M R) v * spur (frost (display M h) v)^n := by
  induction n generalizing R with
  | zero => simp [burr, glint_dot]
  | succ n ih =>
    rw [burr, third]
    rw [map_sub, map_add, map_sub, map_smul, map_smul]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ih, Rat.smul_def,
      Rat.cast_ofNat, show R - h = R + -h from sub_eq_add_neg ..,
      map_add, map_neg, frost_add_left, frost_inv, pow_succ]
    generalize frost (display M R) v = z
    generalize spur (frost (display M h) v)^n = a
    rw [spur]
    linear_combination (-z*a) * (mul_inv_cancel₀ (frost_ne_zero (display M h) v))

lemma glint_flake (M : Label D) (h R v) :
    glint M (flake h R) v =
      frost (display M R) v * spur (frost (display M h) v) := by
  rw [← burr_one, glint_burr, pow_one]


lemma crystal_glint (t : ℕ) (h R : Tile D) (M z v) :
    crystal t h R M z v = glint M (burr (t+1) h R) (tile D v) / vz v z ^ (t+2) := by
  rw [glint_burr]
  rfl

lemma wintry_glint (h R : Tile D) (M z v) :
    wintry h R M z v = glint M (flake h R) (tile D v) / vz v z := by
  rw [glint_flake]
  rfl

lemma sum_burr_zero (n : ℕ) (h R : Tile D) :
    ∑ P, burr (n+1) h R P = 0 := by
  simpa [glint_at_zero, spur, ← Rat.cast_sum] using glint_burr (D := D) 1 (n+1) h R 0

lemma sum_flake_zero (h R : Tile D) :
    ∑ P, flake h R P = 0 := sum_burr_zero 0 ..

/-! ### Parity projector -/

def polarize (m : ℕ) : (Tile D → ℚ) →ₗ[ℚ] (Tile D → ℚ) where
  toFun c P := (c P + (-1)^m * c (-P))/2
  map_add' _ _ := by ext1; simp; ring
  map_smul' _ _ := by ext1; simp; ring

omit [NeZero D] in
lemma polarize_def (m : ℕ) (c : Tile D → ℚ) (P) :
    polarize m c P = (c P + (-1)^m * c (-P))/2 := rfl

omit [NeZero D] in
lemma mount_polarize (M : Label D) (m) (c : Tile D → ℚ) (P) :
    mount M (polarize m c) P = (mount M c P + (-1)^m * mount M c (-P))/2 := by
  simp [mount_def, polarize_def]

lemma glint_polarize (M : Label D) (m) (c : Tile D → ℚ) (v) :
    glint M (polarize m c) v = (glint M c v + (-1)^m * glint M c (-v))/2 := by
  have : polarize m c = (2⁻¹ : ℚ) • (c + ((-1 : ℚ)^m) • (fun P => c (-P))) := by
    ext1
    simp [polarize_def]
    ring
  rw [this, map_smul, map_add, map_smul, glint_neg]
  simp [Rat.smul_def]
  ring

/-- Degree-zero sum on nonzero labels. -/
structure Leaf (c : Tile D → ℚ) : Prop where
  zero : c 0 = 0
  sum : ∑ P, c P = 0

lemma burr_leaf (n : ℕ) {h R : Tile D} (o : Off h R) : Leaf (burr (n+1) h R) :=
  ⟨burr_zero o _, sum_burr_zero ..⟩

lemma flake_leaf {h R : Tile D} (o : Off h R) : Leaf (flake h R) := burr_leaf 0 o

lemma Leaf.polarize {c : Tile D → ℚ} (h : Leaf c) (m) : Leaf (polarize m c) where
  zero := by simp [polarize_def, h.zero]
  sum := by
    simp only [polarize_def, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    have : ∑ P, c (-P) = ∑ P, c P := Equiv.sum_comp (Equiv.neg _) c
    simp [this, h.sum]

omit [NeZero D] in
lemma polarize_zero (m : ℕ) {c : Tile D → ℚ} (h : c 0 = 0) : polarize m c 0 = 0 := by
  simp [polarize_def,h]

lemma leaf_polarize_one {c : Tile D → ℚ} (h : c 0 = 0) : Leaf (polarize 1 c) where
  zero := polarize_zero _ h
  sum := by
    have : ∑ P, c (-P) = ∑ P, c P := Equiv.sum_comp (Equiv.neg _) c
    simp only [polarize_def, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, this]
    simp

/-! ## Smoothing -/

omit [NeZero D] in
lemma mount_dot (M : Label D) (P Q : Tile D) :
    mount M (dot P) Q = if display M P = Q then 1 else 0 := by
  simp only [mount_def,dot, ← (display M).injective.eq_iff (a := display M⁻¹ Q) (b := P)]
  simp [eq_comm,apply_ite (Rat.cast : ℚ → ℂ)]

/-- Coefficient for the c-smoothed unit or moment. -/
def bean (n c : ℕ) (P : Tile D) : Tile D → ℚ :=
  ((c : ℚ)^2) • dot P - ((c : ℚ)^(1 - (n : ℤ))) • dot (c • P)

omit [NeZero D] in
lemma bean_support {n c} {P Q : Tile D} (h : bean n c P Q ≠ 0) :
    Q = P ∨ Q = c • P := by
  contrapose! h
  simp only [bean, Pi.sub_apply, Pi.smul_apply, dot_else h.1, dot_else h.2, smul_zero, sub_zero]

omit [NeZero D] in
lemma bean_zero (c : ℕ) (P : Tile D) :
    bean 0 c P = (c:ℚ)^2 • dot P - (c:ℚ) • dot (c • P) := by
  simp [bean]

omit [NeZero D] in
lemma bean_succ (t c : ℕ) (P : Tile D) :
    bean (t+1) c P = (c:ℚ)^2 • dot P - ((c:ℚ)^t)⁻¹ • dot (c • P) := by
  rw [bean, show 1-((t+1:ℕ):ℤ) = -(t:ℤ) by omega, zpow_neg, zpow_natCast]

omit [NeZero D] in
lemma bean_at_zero {c : ℕ} {P : Tile D} (h : c • P ≠ 0) (n : ℕ) :
    bean n c P 0 = 0 := by
  have hp : P ≠ 0 := fun he => h (by rw [he, smul_zero])
  rw [bean, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, dot_else hp.symm, dot_else h.symm]
  simp

lemma sum_bean_smul {E : Type*} [AddCommGroup E] [Module ℚ E]
    (n c : ℕ) (P : Tile D) (f : Tile D → E) :
    ∑ Q, bean n c P Q • f Q =
      (c:ℚ)^2 • f P - (c:ℚ)^(1-(n:ℤ)) • f (c • P) := by
  simp only [bean, Pi.sub_apply, Pi.smul_apply, sub_smul, smul_assoc, Finset.sum_sub_distrib,
    ← Finset.smul_sum, sum_dot_smul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
