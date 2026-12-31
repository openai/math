module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.VialBasic

/-!
# A common-lift criterion

The joint test in `Vial` is on classes. To verify it, we lift each pair
to a better module. The X-component of the pair is not in general
computed by a linear projection from there! But we can embed X into
an auxiliary space at *any denominator* so that scaling and projecting
the lift to that space computes the action on the X-side by scalars of
the form integer/denominator (`shift`).

The hypothesis `drop` is the gap argument at the heart of the proof:
at not-too-large denominators, the auxiliary projection and the P-side
projection can't both be zero, except for lifts negligible under all
hyperinteger operations. We'll verify this hypothesis elsewhere,
using gaps on coefficients and exactness in cohomology.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo
open Scale Filter

variable {R Z P X : Type} [Ring R]
  [AddCommGroup Z] [Module R Z]
  [AddCommGroup P] [Module R P]
  [AddCommGroup X] [Module R X]

variable {p : ℕ} [Fact p.Prime]
  {pair : P → X → Prop}
  {x : raindrop →+* Module.End R X}
  {y : (ℕ → ℤ_[p]) →+* Module.End R P}

public theorem Vial.prism
    (lifts : Z → X → Prop)
    (vp : Z →ₗ[R] P)
    (g : HZ →+* Module.End R Z)
    {fog : HR → Type} [∀ d, AddCommGroup (fog d)] [∀ d, Module R (fog d)]
    (fade : ∀ d, Z →ₗ[R] fog d)
    (tiny : ∀ t : raindrop, QP (topCut * uf.cls t.val) → x t = 0)
    (trunc : ∀ t, (∀ᶠ n in uf.f, (p : ℤ_[p]) ^ height p n ∣ t n) → y t = 0)
    (lift : ∀ b a, pair b a → ∃ z, lifts z a ∧ vp z = b)
    (inter : ∀ (T : ℕ → ℤ) z, vp (g (uf.cls T) z) = y (fun n => T n) (vp z))
    (kill : g M = 0)
    (shift : ∀ d : HZ, Den d → ∃ e : X →ₗ[R] fog d.intReal,
      Function.Injective e ∧
      ∀ T : HZ, ∀ t : raindrop, T.intReal = d.intReal * uf.cls t.val →
      ∀ z a, lifts z a → fade d.intReal (g T z) = e (x t a))
    (drop : ∀ d : HR, d ≥ 1 → (∀ c, QP c → c * d < Q.intReal) →
      ∀ z, fade d z = 0 → vp z = 0 →
      ∀ t c, c ≥ 1 → fade c (g t z) = 0) :
    Vial pair x y where
  tiny := tiny
  trunc := trunc
  joint {α _ _ d} hd gap T t hr seamless a b hp hx hy := by
    choose z hz hzz using fun i => lift _ _ (hp i)
    let u i := ∑ j, g (uf.cls (T i j)) (z j)
    have f (i) : fade d.intReal (u i) = 0 := by
      obtain ⟨e, _, he⟩ := shift _ hd
      rw [show (0 : fog _) = e (∑ j, x (t i j) (a j)) from by rw [hx, map_zero]]
      unfold u
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl (fun j _ => he _ _ (hr i j) _ _ (hz j))
    have p (i) : vp (u i) = 0 := by
      simp_rw [u, map_sum, inter, hzz]
      exact hy i
    obtain ⟨c, B, C, hc, mat⟩ := seamless
    have inv (i) : ∑ k, g (B i k) (u k) = g c (z i) := by
      calc
        _ = ∑ j, g ((B * T.map uf.cls) i j) (z j) := by
          simp_rw [u, Matrix.mul_apply, map_sum, LinearMap.sum_apply, map_mul]
          rw [Finset.sum_comm]
          rfl
        _ = ∑ j, if i = j then g c (z j) else 0 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [mat, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, map_add]
          rw [smul_eq_mul (a := M), map_mul, kill, zero_mul, add_zero]
          split
          · subst j; rw [Matrix.one_apply_eq, smul_eq_mul, mul_one]
          · rw [Matrix.one_apply_ne (by assumption), smul_zero, map_zero]; rfl
        _ = _ := by simp
    funext i
    obtain ⟨e, inj, he⟩ := shift c hc
    apply inj
    have one : uf.cls (1 : raindrop).val = 1 := rfl
    rw [← Module.End.one_apply (R := R) (a i), ← map_one x, ← he c 1 (by rw [one, mul_one]) _ _ (hz i),
      ← inv i, map_sum, Pi.zero_apply, map_zero]
    exact Finset.sum_eq_zero fun j _ =>
      drop _ hd.one_le gap _ (f j) (p j) _ _ hc.one_le


end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
