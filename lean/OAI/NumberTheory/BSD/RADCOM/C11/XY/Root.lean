module

public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Normal

/-!
# Root coordinates of a path
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

variable {T k R : Type*} [Zero T] [Field k] [Ring R] [Algebra k R]
variable {B : Base T k} {U : ℕ → Set (T → R)}
local notation "ι" => algebraMap k R

/-- The coordinates of a normalized path, with a witness `ν` in the
degree-two code. -/
structure Root (B : Base T k) (U : ℕ → Set (T → R)) where
  normal : Normal B U
  X : R
  Y : R
  comm : Commute X Y
  cubic : Y^2 = X^3 - X
  ν : T → R
  mem : ν ∈ U 2
  at_zero : ν 0 = 1
  x_eq (t : T) (ht : t ≠ 0) : ι (B.x t) * ν t = ν t * X + ι (B.y t) + Y
  y_eq (t : T) (ht : t ≠ 0) :
    ι (B.y t) * ν t = ν t * Y + (ι (B.x t)^2 + ι (B.x t) * X + (X^2 - 1))

lemma Normal.root [Infinite T] (N : Normal B U) : Nonempty (Root B U) := by
  obtain ⟨ν, hm, ho, X, Y, hx⟩ := N.generator
  obtain ⟨hc, he, hy⟩ := N.derive_y hm ho hx
  exact ⟨N, X, Y, hc, he, ν, hm, ho, hx, hy⟩

namespace Root

variable (z : Root B U)

lemma secant {t} (ht : t ≠ 0) : z.ν t * (ι (B.x t) - z.X) = ι (B.y t) + z.Y := by
  rw [mul_sub, ← Algebra.commutes, z.x_eq t ht, add_assoc, add_sub_cancel_left]

lemma same_x {t u} (ht : t ≠ 0) (hu : u ≠ 0) (e : B.x t = B.x u) :
    (z.ν t - z.ν u) * (ι (B.x t) - z.X) = ι (B.y t - B.y u) := by
  rw [sub_mul, z.secant ht, e, z.secant hu, map_sub, add_sub_add_right_eq_sub]

omit [Algebra k R] in
private lemma branch_identity (x X Y v : R) (hx : v * (x - X) = Y)
    (hy : 0 = v * Y + (x^2 + x * X + (X^2 - 1))) (hc : x * X = X * x) :
    ((2 * x + X) - v^2) * (x - X) = 3 * x^2 - 1 := by
  have h : -(x^2 + x * X + (X^2 - 1)) = v * Y := by
    rw [neg_eq_iff_add_eq_zero, add_comm]; exact hy.symm
  rw [sub_mul, sq v, mul_assoc v, hx, ← h, add_mul, mul_sub X, ← hc]
  clear h hx hy hc
  grind

lemma branch {t} (ht : t ≠ 0) (hy : B.y t = 0) :
    ((2 * ι (B.x t) + z.X) - z.ν t ^ 2) * (ι (B.x t) - z.X) =
      ι (3 * B.x t ^ 2 - 1) := by
  rw [map_sub, map_one, map_mul, map_ofNat, map_pow]
  exact branch_identity _ _ z.Y _ (by rw [z.secant ht, hy, map_zero, zero_add])
    (by simpa [hy] using z.y_eq t ht) (Algebra.commutes ..)

lemma avoid [IsDedekindFiniteMonoid R] {t} (ht : t ≠ 0) :
    IsUnit (ι (B.x t) - z.X) := by
  rcases B.branches t ht with ⟨hy, hne⟩|⟨u, hu, e, ne⟩
  · have h := (isUnit_iff_ne_zero.mpr hne).map ι
    rw [← z.branch ht hy] at h
    exact isUnit_of_mul_isUnit_right h
  · have h := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map ι
    rw [← z.same_x ht hu e] at h
    exact isUnit_of_mul_isUnit_right h

section Map

variable [IsDedekindFiniteMonoid R]
variable {R' : Type*} [Ring R'] [Algebra k R'] {U' : ℕ → Set (T → R')}

lemma map_ν (z' : Root B U') (φ : R →ₐ[k] R')
    (hx : φ z.X = z'.X) (hy : φ z.Y = z'.Y) :
    (fun t => φ (z.ν t)) = z'.ν := by
  funext t
  by_cases ht : t = 0
  · rw [ht, z.at_zero, z'.at_zero, map_one]
  apply ((z.avoid ht).map φ).mul_right_cancel
  rw [← map_mul, z.secant ht, map_sub, map_add, hx, hy, φ.commutes,
    φ.commutes, z'.secant ht]

lemma map_coeff [Infinite T] (z' : Root B U') (φ : R →ₐ[k] R')
    (hx : φ z.X = z'.X) (hy : φ z.Y = z'.Y)
    {d} (hd : 1 ≤ d) {D : Finset T} (hc : D.card = d) (s t) :
    φ (coeff (U d) D s t) = coeff (U' d) D s t := by
  have c := z.normal.code hd
  have c' := z'.normal.code hd
  have m := z.normal.map_of_generator z'.normal φ z.mem z.at_zero
    (by rw [z.map_ν z' φ hx hy]; exact z'.mem) hd (c.coeff_mem hc s)
  refine congrFun (c'.ext m (c'.coeff_mem hc s) hc ?_) t
  intro r hr
  rw [(c.coeff_spec hc s).2 r hr, (c'.coeff_spec hc s).2 r hr]
  split <;> simp

end Map

section Read

variable [DecidableEq T]

lemma read_diff {u} (hu : u ≠ 0) {t} (ht : t ≠ 0) :
    z.ν t - z.ν u = coeff (U 2) {0,u} 0 t := by
  let f := z.ν - (fun t => B.s t • z.ν u)
  have c := z.normal.c2
  have m : f ∈ U 2 := c.sub z.mem (z.normal.scalar B.s_mem _)
  have hc : ({0,u} : Finset T).card = 2 := card_pair hu.symm
  have h : f = coeff (U 2) {0,u} 0 := by
    refine c.ext m (c.coeff_mem hc _) hc (fun r hr => ?_)
    rw [(c.coeff_spec hc _).2 r hr]
    rw [mem_insert, mem_singleton] at hr
    rcases hr with rfl|e
    · simp [f, B.s0, z.at_zero]
    · rw [e, ite_eq_right hu]; simp [f, B.s1 u hu]
  rw [← h]; simp [f, B.s1 t ht]

lemma read_X {t u} (ht : t ≠ 0) (hu : u ≠ 0)
    (e : B.x t = B.x u) (ne : t ≠ u) :
    z.X = ι (B.x t) - coeff (U 2) {t,u} t 0 * ι (B.y t - B.y u) := by
  have one := z.normal.c2.coeff_back (D := {u}) (s := t) (t := 0)
    (by simp) (by simpa using ne) (by simpa using hu.symm)
  rw [← z.same_x ht hu e, z.read_diff hu ht, ← mul_assoc, one, one_mul, sub_sub_cancel]

lemma read_ν {t v} (ht : t ≠ 0) (hv : v ≠ 0) (ne : B.x t ≠ B.x v) :
    z.ν t =
      (coeff (U 2) {0,v} 0 t * (ι (B.x v) - z.X) - ι (B.y t - B.y v)) *
        ι ((B.x v - B.x t)⁻¹) := by
  rw [← z.read_diff hv ht, sub_mul (z.ν t), z.secant hv, map_sub]
  have a : ι (B.x v) - z.X = (ι (B.x t) - z.X) + ι (B.x v - B.x t) := by
    rw [map_sub]; grind
  rw [a, mul_add, z.secant ht]
  have b (s t w x : R) : (s+w+x) - (t+w) - (s-t) = x := by grind
  rw [b, mul_assoc, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr ne.symm), map_one, mul_one]

omit [DecidableEq T] in
lemma read_Y {t} (ht : t ≠ 0) : z.Y = z.ν t * (ι (B.x t) - z.X) - ι (B.y t) := by
  rw [z.secant ht, add_sub_cancel_left]

end Read

/-- Uniform polynomial reading, expressed relationally to allow
intertwining between parallel paths. -/
lemma read_pair {V} (z' : Root B V) (P : R → R → Prop)
    (scalar : ∀ a, P (ι a) (ι a))
    (sub : ∀ {x x' y y'}, P x x' → P y y' → P (x - y) (x' - y'))
    (mul : ∀ {x x' y y'}, P x x' → P y y' → P (x*y) (x'*y'))
    (h : ∀ {D : Finset T}, D.card = 2 → ∀ s ∈ D, ∀ t,
      P (coeff (U 2) D s t) (coeff (V 2) D s t)) :
    P z.X z'.X ∧ P z.Y z'.Y := by
  obtain ⟨t,u,v,ht,hu,hv,e,ne,diff⟩ := B.rich
  have htu : t ≠ u := fun he => ne (congrArg _ he)
  have hx : P z.X z'.X := by
    rw [z.read_X ht hu e htu, z'.read_X ht hu e htu]
    exact sub (scalar _) (mul (h (card_pair htu) _ (mem_insert_self ..) _) (scalar _))
  have hn : P (z.ν t) (z'.ν t) := by
    rw [z.read_ν ht hv diff, z'.read_ν ht hv diff]
    exact mul (sub (mul (h (card_pair hv.symm) _ (mem_insert_self ..) _)
      (sub (scalar _) hx)) (scalar _)) (scalar _)
  rw [z.read_Y ht, z'.read_Y ht]
  exact ⟨hx, sub (mul hn (sub (scalar _) hx)) (scalar _)⟩

lemma intertwine {V} (z' : Root B V) (p : R)
    (h : ∀ {D : Finset T}, D.card = 2 → ∀ s ∈ D, ∀ t,
      p * coeff (U 2) D s t = coeff (V 2) D s t * p) :
    p * z.X = z'.X * p ∧ p * z.Y = z'.Y * p := by
  refine z.read_pair z' (fun x y => p*x = y*p)
    (fun _ => (Algebra.commutes ..).symm) ?_ ?_ h
  · intro x x' y y' hx hy
    rw [mul_sub, hx, hy, sub_mul]
  · intro x x' y y' hx hy
    rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

end Root
end OAI.NumberTheory.BSD.RADCOM.C11.XY
