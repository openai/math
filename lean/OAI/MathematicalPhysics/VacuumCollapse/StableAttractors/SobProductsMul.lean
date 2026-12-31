module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsConv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Sobolev multiplication on the torus

Bounds via a positive trilinear convolution estimate (`Conv`). In
particular `bd_mulD` can take negative exponents and go all the
way to the endpoint `a+b=0`. Also algebra and locality rules for
these distributional products.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

open scoped Price

open Torus
variable {d : ℕ} {a b c : ℝ} {u u' v v' w : D d}

namespace Torus

set_option linter.unusedVariables false in
/-- Sobolev tame multiplication. A high-frequency input of level a can
be paired against level b', and symmetrically. `hb0` only for symmetry. -/
theorem bd_mulD_mixed (d : ℕ) (a b a' b' c : ℝ)
    (ha : c ≤ a) (hb : c ≤ b) (ha0 : 0 ≤ a + b') (hb0 : 0 ≤ a' + b)
    (had : d / 2 < a + b' - c) (hbd : d / 2 < a' + b - c) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃u v A B A' B'⦄,
      (tor d).Bd a u A → (tor d).Bd b v B → (tor d).Bd a' u A' → (tor d).Bd b' v B' →
      (tor d).Bd c (mulD u v) (C * (A * B' + A' * B)) := /-impl-/ by
  -- By the asymmetric split, high-high only uses a+b' (not a'+b)
  obtain ⟨C, hC, H⟩ := bil_mixed d 0 0 0 0 c a' b a b' (by simpa using hb)
    (by price only [hbd]) (by simpa using ha) (by simpa using ha) ha0
    (by simpa using ha0) (by price only [had])
  refine ⟨C, hC, ?_⟩
  intro u v A B A' B' hu hv hu' hv'
  have hs : Shape 0 0 0 0 (fun (_ _ : Z d) => 1) 1 :=
    ⟨zero_le_one, fun _ _ _ => by simp, fun _ _ _ => by norm_num⟩
  rw [add_comm]
  have eq : mulD u v = bil (fun _ _ => 1) u v := by
    funext k; simp only [bil, mulD, one_mul]
  rw [eq]
  simpa only [mul_one] using H hs hu' hv hu hv'

/-- Plain Sobolev multiplication. -/
theorem bd_mulD (d : ℕ) (a b c : ℝ)
    (ha : c ≤ a) (hb : c ≤ b) (h0 : 0 ≤ a + b) (hd : d / 2 < a + b - c) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃u v A B⦄, (tor d).Bd a u A → (tor d).Bd b v B →
      (tor d).Bd c (mulD u v) (C * A * B) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := bd_mulD_mixed d a b a b c ha hb h0 h0 hd hd
  refine ⟨C+C, add_pos hC hC, ?_⟩
  intro u v A B hu hv
  rw [mul_assoc, add_mul, ← mul_add]
  exact H hu hv hu hv

theorem op_mulD_sob (d : ℕ) (a b c : ℝ)
    (ha : c ≤ a) (hb : c ≤ b) (h0 : 0 ≤ a + b) (hd : d / 2 < a + b - c) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃u A⦄, (tor d).Bd a u A →
      (tor d).Op b (tor d) c (mulD u) (C * A) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := bd_mulD d a b c ha hb h0 hd
  refine ⟨C, hC, ?_⟩
  intro u A hu
  exact {
    add := fun hx hy => mulD_add (hu.has.compat hx h0) (hu.has.compat hy h0)
    smul := fun z _ _ => mulD_smul u z _
    bd := fun hx => H hu hx
  }

/-- Standard tame bound, high norm at least low. -/
theorem bd_mulD_tame (d : ℕ) (s r : ℝ) (hr : d / 2 < r) (hs : r ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃u v A B A' B'⦄,
      (tor d).Bd s u A → (tor d).Bd s v B → (tor d).Bd r u A' → (tor d).Bd r v B' →
      (tor d).Bd s (mulD u v) (C * (A * B' + A' * B)) := /-impl-/ by
  apply bd_mulD_mixed <;> price

end Torus

theorem HScale.Has.mulD_sob (hu : (tor d).Has a u) (hv : (tor d).Has b v)
    (ha : c ≤ a) (hb : c ≤ b) (h0 : 0 ≤ a + b) (hd : d / 2 < a + b - c) :
    (tor d).Has c (mulD u v) := /-impl-/ by
  obtain ⟨_, _, H⟩ := bd_mulD d a b c ha hb h0 hd
  exact (H hu.bd hv.bd).has

theorem HScale.Has.slow_mulD (hu : (tor d).Has a u) (hv : (tor d).Has b v)
    (h0 : 0 ≤ a + b) : Slow (mulD u v) := /-impl-/
  ⟨_, hu.order_mulD hv h0⟩

namespace Torus

section Bilinear

variable (hu : (tor d).Has a u) (hv : (tor d).Has b v) (h0 : 0 ≤ a + b)
include hu hv h0

theorem summable_mulD_sob (k : Z d) : Summable fun l => u l * v (k - l) := /-impl-/
  hu.compat hv h0 k

theorem add_mulD_sob (hu' : (tor d).Has a u') :
    mulD (u + u') v = mulD u v + mulD u' v := /-impl-/
  add_mulD (hu.compat hv h0) (hu'.compat hv h0)

theorem sub_mulD_sob (hu' : (tor d).Has a u') :
    mulD (u - u') v = mulD u v - mulD u' v := /-impl-/
  sub_mulD (hu.compat hv h0) (hu'.compat hv h0)

theorem mulD_add_sob (hv' : (tor d).Has b v') :
    mulD u (v + v') = mulD u v + mulD u v' := /-impl-/
  mulD_add (hu.compat hv h0) (hu.compat hv' h0)

theorem mulD_sub_sob (hv' : (tor d).Has b v') :
    mulD u (v - v') = mulD u v - mulD u v' := /-impl-/
  mulD_sub (hu.compat hv h0) (hu.compat hv' h0)

end Bilinear

theorem dp_mulD_sob (hu : (tor d).Has a u) (hv : (tor d).Has b v) (h : 1 ≤ a + b)
    (i : Fin d) :
    dp i (mulD u v) = mulD (dp i u) v + mulD u (dp i v) := /-impl-/ by
  exact dp_mulD i ((hu.dp i).compat hv (by price)) (hu.compat (hv.dp i) (by price))

section Associative

variable (hu : (tor d).Has a u) (hv : (tor d).Has b v) (hw : (tor d).Has c w)
  (hab : 0 ≤ a + b) (hbc : 0 ≤ b + c) (hac : 0 ≤ a + c) (h : d / 2 < a + b + c)
include hu hv hw hab hbc hac h

-- begin internal

private theorem compat_three : Compat₃ u v w := by
  have hvw := hv.tor_norm.mulD_sob (c := -a) hw.tor_norm
    (by price only [hab]) (by price only [hac]) hbc (by price only [h])
  exact (hv.compat hw hbc).compat₃ (hu.compat hvw (add_neg_cancel a).ge)

-- end internal

theorem mulD_assoc_sob : mulD (mulD u v) w = mulD u (mulD v w) := /-impl-/
  mulD_assoc (compat_three hu hv hw hab hbc hac h)

theorem pair_mulD_sob : pair (mulD u v) w = pair u (mulD v w) := /-impl-/
  pair_mulD (compat_three hu hv hw hab hbc hac h)

end Associative

-- begin internal

private theorem eqIn_second {s : Set (X d)} (hvv : EqIn v v' s)
    {b' : ℝ} (hu : (tor d).Has a u) (hv : (tor d).Has b v) (hv' : (tor d).Has b' v')
    (h : 0 ≤ a + b) (h' : 0 ≤ a + b') :
    EqIn (mulD u v) (mulD u v') s := by
  intro f hf hs
  rw [pair_mulD (hu.compat₃_fast hv h hf.fast),
    pair_mulD (hu.compat₃_fast hv' h' hf.fast),
    hvv.cutoff hv.slow hv'.slow hf hs]

-- end internal

/-- Locality of Sobolev products. Even comparing two different regularity splits. -/
theorem EqIn.mulD_sob {s : Set (X d)} (huu : EqIn u u' s) (hvv : EqIn v v' s)
    {a' b' : ℝ} (hu : (tor d).Has a u) (hv : (tor d).Has b v)
    (hu' : (tor d).Has a' u') (hv' : (tor d).Has b' v')
    (h : 0 ≤ a + b) (h' : 0 ≤ a' + b') :
    EqIn (mulD u v) (mulD u' v') s := /-impl-/ by
  wlog hle : a ≤ a' generalizing a a' b b' u u' v v'
  · exact (this huu.symm hvv.symm hu' hv' hu hv h' h (le_of_not_ge hle)).symm
  have hcross : 0 ≤ a' + b := by price only [h, hle]
  refine EqIn.trans ?_ (eqIn_second hvv hu' hv hv' hcross h')
  rw [mulD_comm u, mulD_comm u']
  exact eqIn_second huu hv hu hu' (by rwa [add_comm]) (by rwa [add_comm])

end Torus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
