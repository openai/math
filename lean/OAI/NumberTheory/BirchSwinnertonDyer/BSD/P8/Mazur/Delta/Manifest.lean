module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta.Delta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta.Volume

/-! # Good reduction log estimates: the smooth-model interface -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur

open Common Function
open Nat (Primes)

namespace Delta

variable (p : Primes)

namespace Integral

scoped instance (K : Type) [NontriviallyNormedField K] [LocalFld K] :
    P6.Patch.Tight (LocalInt K) where

scoped instance (K : Type) [NontriviallyNormedField K] [LocalFld K] [NormedAlgebra ℚ_[p] K] :
    Algebra ℤ_[p] (LocalInt K) := LocalInt.alg ℚ_[p] K

lemma coeff {K : Type} [NontriviallyNormedField K] [LocalFld K] [NormedAlgebra ℚ_[p] K]
    (z : ℤ_[p]) :
    (algebraMap ℤ_[p] (LocalInt K) z : K) = algebraMap ℚ_[p] K z := rfl

end Integral

open scoped Integral

/-- A smooth group realizing good reduction, with p-adic log normalization at each stage. -/
structure Manifest (A : EC ℚ) (s : ℚ) (u : ℕ) where
  G : GS ℤ_[p]
  [smooth : G.IsSmooth]
  b : Axis G
  positive : 0 < u
  count : Nat.card (G.pt PadicInt.toZMod) = u
  recurrence : Recurs G (p.val + 1 - u)
  normalized (K : Type) [NontriviallyNormedField K] [LocalFld K] [NormedAlgebra ℚ_[p] K] :
    ∃ e : G.pts (LocalInt K) ≃+ A.pts K,
      ∀ x, stageLog A s (e (E b x)) = p.val^2 • (x : K)

attribute [instance] Manifest.smooth

variable {p} {A : EC ℚ} {s : ℚ} {u : ℕ} (M : Manifest p A s u)
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [NormedAlgebra ℚ_[p] K]
variable {F : Type} [Field F]

include M in
lemma Manifest.vol (k : LocalRes K ≃+* ZMod p) (i : K →+* F) :
    let l := i.toAddMonoidHom.comp (stageLog A s)
    let j := (i.comp (algebraMap (LocalInt K) K)).toAddMonoidHom
    let D := (p.val^2 • j).range
    D ≤ l.range ∧ D.relIndex j.range ≠ 0 ∧
    p.val * Nat.card l.ker * D.relIndex l.range = u * D.relIndex j.range := by
  intro l j D
  obtain ⟨e,h⟩ := M.normalized K
  have hj : Injective j := i.injective.comp Subtype.val_injective
  have h' (x) : i (stageLog A s (e (E M.b x))) = p.val^2 • j x :=
    (congrArg i (h x)).trans (map_nsmul ..)
  simpa only [M.count] using volume M.b k j hj e l h'

open IsLocalRing

private lemma near {n : ℕ} (t : LocalInt K) (ht : t^(p.val^n) = 1) :
    t - 1 ∈ maximalIdeal (LocalInt K) := by
  let f := residue (LocalInt K)
  have hm : (p.val : LocalInt K) ∈ maximalIdeal (LocalInt K) :=
    P6.Patch.Tight.prime_mem _ p
  have hz : (p.val : LocalRes K) = 0 := by
    rw [← map_natCast f]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have := CharP.of_ringHom_of_ne_zero (ZMod.castHom (ringChar.dvd hz)
    (ResidueField (LocalInt K))) p.val p.property.ne_zero
  have h : f (t - 1) ^ (p.val^n) = 0 := by
    rw [map_sub, sub_pow_char_pow, ← map_pow, ht, map_one, one_pow, sub_self]
  have hf : f (t-1) = 0 := not_not.mp fun h' => pow_ne_zero _ h' h
  exact Ideal.Quotient.eq_zero_iff_mem.mp hf

include M in
lemma Manifest.specialize (i : K →+* F) (f : ℤ_[p] →+* F)
    (hf : ∀ c : ℤ_[p], i (algebraMap ℚ_[p] K c) = f c)
    (j : ℕ) (c d : ℤ_[p]) (hc : (u : ℤ_[p]) ∣ j - c)
    (n : ℕ) (t : ℕ → F) (ht : ∀ m, t m ^ p.val = t (m-1))
    (hz : ∀ m, t m ^ (p.val^m) = 1)
    (lift : ∀ m ≤ n, t m ∈ Set.range (i.comp (algebraMap (LocalInt K) K))) :
    ∃ r : ℕ → F, r 0 = 0 ∧ r n ∈ (i.toAddMonoidHom.comp (stageLog A s)).range ∧
      ∀ m ≤ n, p.val * r m - (p.val + 1 - u : F) * r (m-1) + r (m-2) =
        p.val * (pulse j (f c) (t m) - f d * pulse j (f c) (t (m-1))) := by
  let g := i.comp (algebraMap (LocalInt K) K)
  have hinj : Injective g := i.injective.comp Subtype.val_injective
  choose! T hT using lift
  change ∀ m ≤ n, g (T m) = t m at hT
  have Tz m (hm : m ≤ n) : T m ^ (p.val^m) = 1 :=
    hinj (by rw [map_pow, hT m hm, map_one, hz])
  have step m (hm : m ≤ n) : T m ^ p.val = T (m-1) :=
    hinj (by rw [map_pow, hT m hm, hT _ (by omega), ht])
  obtain ⟨e, he⟩ := M.normalized K
  let q := i.toAddMonoidHom.comp ((stageLog A s).comp e.toAddMonoidHom)
  have hq y : q (E M.b y) = p.val^2 • g y := (congrArg i (he y)).trans (map_nsmul ..)
  obtain ⟨x,hx,hp⟩ := pull (LocalInt K) M.recurrence M.b j c d (by simpa using hc)
  refine ⟨fun m => q (x (T m)), ?_, ⟨e (x (T n)),rfl⟩, fun m hm => ?_⟩
  · beta_reduce
    rw [show T 0 = 1 by simpa using Tz 0 (by omega), hx, map_zero]
  have h := congrArg q (hp _ (near _ (Tz m hm)))
  have hcf y : g (algebraMap ℤ_[p] (LocalInt K) y) = f y := hf y
  rw [map_nsmul, map_add, map_sub, map_nsmul, map_zsmul, hq, step _ hm, step _ (by omega),
    Nat.sub_sub, map_sub, map_mul, pulse_map, pulse_map, hcf, hcf, hT m hm, hT _ (by omega)] at h
  simp only [nsmul_eq_mul, zsmul_eq_mul, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    Int.cast_one, Nat.cast_mul, pow_two, mul_assoc] at h
  have hn : (p.val : F) ≠ 0 := by
    rw [← map_natCast i]
    exact (map_ne_zero i).mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)
  exact mul_left_cancel₀ hn h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta
