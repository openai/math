module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Sub
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C08.Split.Codec

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {C : Stage}

/-- Minimal structure on a family of "polynomial objects" of all degrees, suitable
for tensoring. `U b` represents polynomials of degree < b (coefficients in `M`).
`e b i` evaluates at i. `j b i` multiplies by x − i. -/
public structure Book (C : Stage) where
  M : C.Obj
  vol_M : M.vol = 1
  U : ℕ → C.Obj
  vol_U (b) : (U b).vol = b
  e (b i : ℕ) : U b ⟶ₒ M
  j (b i : ℕ) : U b ⟶ₒ U (b+1)
  eval (b i i') : (e (b+1) i').comp (j b i) =
    ((i' : ℤ) - i : ℤ) • e b i'
  lift (b i) : (e (b+1) i).ker ≤ (j b i).range

namespace Book

variable (M : C.Obj)

/-- Bare coefficient tuple, constant term first. -/
@[implicit_reducible] private def coeff : ℕ → C.Obj
  | 0 => (⊥ : M.Cut).sub
  | b+1 => M ×ₒ coeff b

private theorem coeff_vol (h : M.vol = 1) (b : ℕ) : (coeff M b).vol = b := by
  induction b with
  | zero => simp [coeff]
  | succ b ih => simp [coeff, h, ih, add_comm]

private def value : (b i : ℕ) → coeff M b ⟶ₒ M
  | 0, _ => 0
  | b+1, i => fst .. + (i : ℤ) • ((value b i).comp (snd ..))

private def cst (b : ℕ) : M ⟶ₒ coeff M (b+1) := inl ..

private def root : (b i : ℕ) → coeff M b ⟶ₒ coeff M (b+1)
  | 0, _ => 0
  | b+1, i =>
    ((-(i : ℤ)) • (fst ..)).prod
      ((cst M b).comp (fst ..) + (root b i).comp (snd ..))

private theorem zh {X Y : C.Obj} (z : ℤ) (f : X ⟶ₒ Y) (x : X) :
    (z • f) x = z • f x :=
  map_zsmul (⟨⟨fun g => g x, rfl⟩, fun _ _ => rfl⟩ : (X ⟶ₒ Y) →+ Y) ..

private theorem valeq (b i : ℕ) (a : M) (p : coeff M b) :
    value M (b+1) i (a,p) = a + (i : ℤ) • value M b i p := by
  rw [value, Hom.add_apply, zh]
  rfl

private theorem valeq_cst (b i : ℕ) (a : M) :
    value M (b+1) i (cst M b a) = a := by
  change value M (b+1) i (a,0) = a
  rw [valeq, map_zero, smul_zero, add_zero]

private theorem rooteq (b i : ℕ) (a : M) (p : coeff M b) :
    root M (b+1) i (a,p) = ((-(i : ℤ)) • a, cst M b a + root M b i p) := by
  rw [root, Hom.prod_apply, zh]
  rfl

private theorem value_root (b i i' : ℕ) (p : coeff M b) :
    value M (b+1) i' (root M b i p) = ((i' : ℤ) - i) • value M b i' p := by
  induction b with
  | zero =>
    rw [root, Hom.zero_apply, map_zero]
    change 0 = _ • (0 : M)
    rw [smul_zero]
  | succ b ih =>
    obtain ⟨a,p⟩ := p
    rw [rooteq, valeq, valeq, map_add, valeq_cst, ih, smul_add, smul_add, smul_comm (i' : ℤ),
        neg_smul, sub_smul _ _ a]
    abel

private theorem lift_root (b i : ℕ) (p : coeff M (b+1)) (hp : value M (b+1) i p = 0) :
    ∃ q, root M b i q = p := by
  induction b with
  | zero =>
    obtain ⟨a,p⟩ := p
    have : p = 0 := Subtype.ext (Cut.mem_bot.mp p.property)
    subst p
    rw [valeq, map_zero, smul_zero, add_zero] at hp
    subst a
    exact ⟨0, map_zero _⟩
  | succ b ih =>
    obtain ⟨a,p⟩ := p
    rw [valeq, add_eq_zero_iff_eq_neg, ← neg_smul] at hp
    let c := value M (b+1) i p
    obtain ⟨q,hq⟩ := ih (p - cst M b c) (by rw [map_sub, valeq_cst, sub_self])
    refine ⟨(c,q), ?_⟩
    rw [rooteq, hq, add_sub_cancel, hp]

public theorem exists_basic (h : M.vol = 1) : Nonempty (Book C) :=
  ⟨M, h, coeff M, coeff_vol M h, value M, root M,
    fun b i i' => Hom.ext fun p => (value_root M b i i' p).trans (zh ..).symm,
    fun b i p hp => Hom.mem_range.mpr (lift_root M b i p (Hom.mem_ker.mp hp))⟩

/-- Along two successive polynomial sizes, the image by evaluation of the kernel
of the larger decoding map is at least as big as the gain in kernel length. We
need only the evaluation-kernel lift property and an injective intertwiner. -/
public theorem ker_gain {U V W Z : C.Obj} {f : U ⟶ₒ W} {g : V ⟶ₒ W}
    {e : V ⟶ₒ Z} {j : U ⟶ₒ V} {t : W ⟶ₒ W}
    (hlift : e.ker ≤ j.range) (h : g.comp j = t.comp f) (ht : Function.Injective t) :
    len g.ker - len f.ker ≤ len (e.map g.ker) := by
  have hi : g.ker ⊓ e.ker ≤ j.map f.ker := by
    intro x hx
    obtain ⟨hxg,hxe⟩ := Cut.mem_inf.mp hx
    obtain ⟨y,rfl⟩ := Hom.mem_range.mp (hlift hxe)
    refine Hom.mem_map.mpr ⟨y, Hom.mem_ker.mpr (ht ?_), rfl⟩
    rw [map_zero, ← Hom.comp_apply, ← h]
    exact Hom.mem_ker.mp hxg
  rw [← e.rank g.ker]
  rw [sub_le_iff_le_add]
  gcongr
  exact (len_mono hi).trans (j.len_map_le _)

end Book

/-! ## Scalar majorant

Bound k(n,b) ≲ sqrt((b−nθ)^2+n), for k(n+1,b) ≤ (1−θ)k(n,b)+θk(n,b−1)
(b>0), k(n,0)=0, k(0,b) ≤ b.
Think of the expected positive part after subtracting n Bernoulli(θ) steps;
we just induct using a second moment and the recurrence. We also allow additive
noise ζ per step.
-/

@[expose] public def bound (θ ζ : ℝ) (n b : ℕ) : ℝ :=
  Real.sqrt (((b : ℝ) - n*θ)^2 + n) + n*ζ

variable {θ ζ : ℝ}

public theorem bound_nonneg (hζ : 0 ≤ ζ) (n b : ℕ) : 0 ≤ bound θ ζ n b := by
  unfold bound
  positivity

public theorem bound_zero (b : ℕ) : bound θ ζ 0 b = b := by
  simp [bound]

private theorem jensen (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (x y : ℝ) :
    ((1-θ)*x + θ*y)^2 ≤ (1-θ)*x^2 + θ*y^2 := by
  linear_combination (mul_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) hθ.1) (sq_nonneg (x-y)))

private theorem step_sqrt (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (d n : ℝ) (hn : 0 ≤ n) :
    (1-θ)*Real.sqrt (d^2 + n) + θ*Real.sqrt ((d-1)^2 + n) ≤
    Real.sqrt ((d-θ)^2 + (n+1)) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity : 0 ≤ (d-θ)^2 + (n+1))]
  refine (jensen hθ ..).trans ?_
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  cash only [hθ.2, sq_nonneg θ]

public theorem bound_step (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {n b : ℕ} {x y : ℝ}
    (hx : x ≤ bound θ ζ n (b+1)) (hy : y ≤ bound θ ζ n b) :
    x - (θ*(x-y) - ζ) ≤ bound θ ζ (n+1) (b+1) := by
  have h := step_sqrt hθ ((b : ℝ)+1-n*θ) n (by positivity)
  rw [show (b : ℝ)+1-n*θ-1 = b-n*θ by ring,
      show (b : ℝ)+1-n*θ-θ = (b : ℝ)+1-(n+1)*θ by ring] at h
  unfold bound at *
  push_cast at *
  have hθ₀ := hθ.1; have hθ₁ := sub_nonneg.mpr hθ.2
  linear_combination (1-θ)*hx + θ*hy + h

/-- Choose block size and rate, and normalization factor. -/
public theorem parameters (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hζ : 0 < ζ) :
    ∃ (n b : ℕ) (ρ : ℝ), 0 < ρ ∧ n*ρ = 1 ∧ b*ρ ≤ θ ∧ θ ≤ b*ρ + ζ ∧
      bound θ ζ n b * ρ ≤ 2*ζ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max 1 (1/ζ)) (2 / ζ^2))
  rw [max_lt_iff, max_lt_iff, div_lt_iff₀ hζ, div_lt_iff₀ (sq_pos_of_pos hζ)] at hn
  have hn₀ : 0 < (n : ℝ) := one_pos.trans hn.1.1
  let b := ⌊n*θ⌋₊
  have hb₁ : (b : ℝ) ≤ n*θ := Nat.floor_le (mul_nonneg hn₀.le hθ.1)
  have hb₂ : (n : ℝ)*θ < b + 1 := Nat.lt_floor_add_one _
  refine ⟨n, b, n⁻¹, inv_pos.mpr hn₀, mul_inv_cancel₀ hn₀.ne', ?_, ?_, ?_⟩
  · cash -zeta
  · cash -zeta
  · have h₁ : ((b : ℝ) - n*θ)^2 ≤ 1 := by cash -zeta
    have h₂ : ((b : ℝ) - n*θ)^2 + n ≤ (n * ζ)^2 := by
      cash -zeta only [mul_le_mul_of_nonneg_left hn.2.le hn₀.le, h₁, hn.1.1]
    have h₃ := Real.sqrt_le_iff.mpr ⟨by positivity, h₂⟩
    unfold bound
    cash -zeta

end OAI.NumberTheory.BSD.C08.Split.Codec
