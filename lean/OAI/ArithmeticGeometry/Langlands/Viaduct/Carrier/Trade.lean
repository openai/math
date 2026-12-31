module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Spread

/-!
# Trade potential
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands.ArithmeticIntersections Arith Filter
open scoped NumberTheory.Langlands.Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


/-- Coordinates: total budget for Lipschitz constants on factors, accumulated gains.
No positivity restrictions in this type synonym. -/
def Trade (V T : R.Bundle) := ℝ × (V.Cut → ℝ) × (T.Cut → ℝ) × ((V.tensor T).Cut → ℝ)
deriving AddCommGroup, Module ℝ

namespace Trade

def cost : Trade V T →ₗ[ℝ] ℝ where
  toFun g := g.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def left : Trade V T →ₗ[ℝ] (V.Cut → ℝ) where
  toFun g := g.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def right : Trade V T →ₗ[ℝ] (T.Cut → ℝ) where
  toFun g := g.2.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def whole : Trade V T →ₗ[ℝ] ((V.tensor T).Cut → ℝ) where
  toFun g := g.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Fit (g : Trade V T) : Prop where
  xl : Jump (left g) (cost g)
  xr : Jump (right g) (cost g)
  vl : Venue (left g)
  vr : Venue (right g)

structure OK (g : Trade V T) : Prop extends Fit g where
  law : Accepts (left g) (right g) (whole g)

variable (n : ℕ) (z : (V.tensor T).Cut)

def quote (x : ℕ → V.Cut) (y : ℕ → T.Cut) : Trade V T →ₗ[ℝ] ℝ where
  toFun g := whole g z - (T.rank * avg n (fun i => left g (x i)) +
    V.rank * avg n (fun i => right g (y i)))
  map_smul' := by
    intro r g
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, avg_mul]
    ring
  map_add' := by
    intro g h
    simp only [map_add, Pi.add_apply, avg_add]
    ring

def potential (a : ℝ) (g : Trade V T) : ℝ :=
  T.rank * soft n a (left g) + V.rank * soft n a (right g) - whole g z

/-- Quote error in the optimality estimate. -/
def noise (V T : R.Bundle) (n : ℕ) : ℝ := 2 * V.rank * T.rank / n

lemma noise_nn : 0 ≤ noise V T n := by
  have := rank_nn V
  have := rank_nn T
  unfold noise
  positivity

def picks (a : ℝ) (f : V.Cut → ℝ) (i : ℕ) : V.Cut :=
  head f (i*(2*a)+a)

variable [Coherent R] {g h : Trade V T} {a : ℝ}

lemma OK.floor (hg : OK g) (hz : Paid z) (hn : 0 < n)
    (ha : 0 ≤ a) :
    -(fee z + 4 * n * V.rank * T.rank * a) ≤ potential n z a g := by
  have h := hg.law (hg.vl.best _) (hg.vr.best _) hz
  rw [net] at h
  unfold potential
  linarith only [h,
    mul_le_mul_of_nonneg_left (hg.vl.raise hn ha) (rank_nn T),
    mul_le_mul_of_nonneg_left (hg.vr.raise hn ha) (rank_nn V)]

omit [Coherent R] in
lemma quote_eq (x : ℕ → V.Cut) (y : ℕ → T.Cut) (g : Trade V T) :
    quote n z x y g = whole g z - (T.rank * avg n (fun i => left g (x i)) +
      V.rank * avg n (fun i => right g (y i))) := rfl

lemma quote_self (hv : V.Neutral) (ht : T.Neutral) (ha : 0 ≤ a) (g : Trade V T) :
    quote n z (picks a (left g)) (picks a (right g)) g ≤ -potential n z a g := by
  rw [quote_eq, potential, neg_sub]
  exact sub_le_sub le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left (soft_le hv ha _) (rank_nn T))
    (mul_le_mul_of_nonneg_left (soft_le ht ha _) (rank_nn V)))

lemma Fit.rise (hg : Fit g) (hgh : Fit (g+h)) {L : ℝ}
    (xl : Jump (left h) L) (xr : Jump (right h) L) (ha : L < a) :
    potential n z a (g+h) - potential n z a g ≤
      -quote n z (picks a (left g)) (picks a (right g)) h + noise V T n * L := by
  have l := hgh.vl
  have r := hgh.vr
  rw [map_add] at l r
  have hl := mul_le_mul_of_nonneg_left (hg.vl.rise l xl ha n) (rank_nn T)
  have hr := mul_le_mul_of_nonneg_left (hg.vr.rise r xr ha n) (rank_nn V)
  simp only [potential, map_add, Pi.add_apply, quote_eq, picks, noise]
  simp only [div_eq_mul_inv] at hl hr ⊢
  linarith only [hl,hr]

end Trade

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
