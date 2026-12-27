module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Arithmetic.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Kernel.Decode
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LevelTower
import OAI.NumberTheory.BirchSwinnertonDyer.Decomposition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.ArtinSigned
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Mult

/-! # Recovery of subfields, identity-color assertion -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery

open Arithmetic Common P1 IntermediateField Filter
open scoped ComplexConjugate Topology

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
variable (M N : IntermediateField ℚ F)

private abbrev trivial := FiniteRep.of (Representation.trivial ℂ Gal(F/M) ℂ)

omit [IsGalois ℚ F] in
private lemma mult_perm (r : Irr Gal(F/ℚ)) :
    (r.mult ((trivial M).galCoind ℚ).ρ : ℂ) = fixedDim M.fixingSubgroup r := by
  classical
  let φ : Gal(F/M) →* Gal(F/ℚ) := AlgEquiv.restrictScalarsHom ℚ
  change (Module.finrank ℂ (r.rep.IntertwiningMap
    (Representation.coind φ (trivial M).ρ)) : ℂ) = _
  rw [(Representation.coindReciprocity ..).finrank_eq,
    ← Representation.character_hom_dim, fixedDim_char, ← r.character_rep]
  let e : Gal(F/M) ≃ M.fixingSubgroup :=
    (Equiv.inv _).trans M.fixingSubgroupEquiv.symm.toEquiv
  rw [Nat.card_congr e, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl (fun g _ => ?_)
  have h : (trivial M).ρ.character g = 1 := by
    change LinearMap.trace ℂ ℂ 1 = 1
    simp
  rw [h, one_mul]
  rfl

lemma perm_combo : ArtinRep.Combo (perm M) (fun r : Irr Gal(F/ℚ) => r.artin)
    (fun r => (fixedDim M.fixingSubgroup r : ℤ)) := by
  intro g
  change ((trivial M).artin.coind ℚ).character g = _
  rw [← (trivial M).character_artin_galCoind ℚ]
  simp only [FiniteRep.character_artin _ IsAlgClosed.lift, Irr.character_artin _ IsAlgClosed.lift,
    Int.cast_natCast, ← mult_perm]
  exact Irr.decompose _ _

lemma perm_divisor (s : ℂ) :
    (completed M).ord s = ∑ r, (fixedDim M.fixingSubgroup r : ℤ) * signedOrder r s := by
  simp_rw [signedOrder_eq]
  exact ord_combo (perm_combo M) s

lemma perm_support {s : ℂ} (hs : s ∉ Set.range center) :
    (completed M).ord s = 0 := by
  simp [perm_divisor, signedOrder_not_center _ hs]

/-- Dedekind multiplicity at a critical ordinate. -/
def zetaMult (y : ℝ) : ℤ := (continued M).ord (center y)

omit [IsGalois ℚ F] in
lemma zetaMult_ord (y : ℝ) : zetaMult M y = (completed M).ord (center y) :=
  continued_ord M (by norm_num [InStrip, center])

lemma mult_eq (y : ℝ) :
    zetaMult M y = ∑ r, (fixedDim M.fixingSubgroup r : ℤ) * mult r y := by
  simp [zetaMult_ord, perm_divisor, signedOrder_center]

theorem sameZeta_iff_mult : SameZeta M N ↔ ∀ y, zetaMult M y = zetaMult N y := by
  simp only [zetaMult_ord, sameZeta_iff]
  refine ⟨fun h y => h _, fun h s => ?_⟩
  by_cases hs : s ∈ Set.range center
  · obtain ⟨y,rfl⟩ := hs
    exact h y
  rw [perm_support _ hs, perm_support _ hs]

namespace Kernel

open Finset

variable (k : Kernel) (j : F →ₐ[ℚ] Qbar) (H : Subgroup Gal(F/ℚ))

/-- Include the DC contribution from the baseline. -/
def full (g : Gal(F/ℚ)) (y : ℝ) : ℂ :=
  k.coeff H g y + if y = 0 then (k.twice j H : ℂ) else 0

lemma full_limit {d : ℕ} (hd : 0 < d) (r : ℕ) (g : Gal(F/ℚ)) (v : ℝ) :
    Tendsto (ap d r v (fun a => k.echo j H a g)) atTop (𝓝 (k.full j H g v)) := by
  have hc := (cesaro_schedule hd r (-v)).mul_const (k.twice j H : ℂ)
  simp only [Complex.ofReal_neg, ← neg_mul_comm, neg_eq_zero, ite_mul, one_mul, zero_mul] at hc
  refine ((k.ap_limit j H hd r g v).add hc).congr (fun n => ?_)
  simp only [ap, expect_mul, ← expect_add_distrib, ← mul_add, Complex.ofReal_sub, sub_add_cancel]

lemma full_sum (a : ℝ) (g : Gal(F/ℚ)) :
    HasSum (fun y : ℝ => Complex.exp (Complex.I*y*a) * k.full j H g y)
      (k.echo j H a g : ℂ) := by
  simp only [full,mul_add]
  have hc := hasSum_single (f := fun y : ℝ => Complex.exp (Complex.I*y*a)
    * if y = 0 then (k.twice j H : ℂ) else 0) 0 (fun y hy => by simp [hy])
  simpa using (k.echo_sum j H a g).add hc

lemma full_eq {J : Subgroup Gal(F/ℚ)} {g : Gal(F/ℚ)} {d : ℕ} (hd : 0 < d) (r : ℕ)
    (h : ∀ n : ℕ, k.echo j H (schedule (d*n+r)) g = k.echo j J (schedule (d*n+r)) g)
    (v : ℝ) : k.full j H g v = k.full j J g v :=
  tendsto_nhds_unique (k.full_limit j H hd r g v)
    ((k.full_limit j J hd r g v).congr (fun N => by simp [ap,h]))

lemma mass_mult (y : ℝ) :
    k.mass M.fixingSubgroup y = zetaMult M y * (k.theta y)^2 := by
  rw [mult_eq]
  push_cast
  rw [sum_mul, mass]
  exact sum_congr rfl (fun _ _ => by ring)

/-- Identity-color cosine formula. Here the combined ±y coefficients
at a fixed color were already exploited in the complex expansion
(`echo_sum`), so that `full_limit` at y ≠ 0 will give the weight
without any factor of two. -/
theorem cosine (a : ℝ) :
    HasSum (fun y => zetaMult M y * (k.theta y)^2 * (1 + Real.cos (a*y)))
      (k.echo j M.fixingSubgroup a 1) := by
  have hs := (Complex.hasSum_re (k.echo_sum j M.fixingSubgroup a 1)).add
    (k.sum_mass j M.fixingSubgroup)
  rw [Complex.ofReal_re, sub_add_cancel] at hs
  refine hs.congr_fun (fun y => ?_)
  rw [← mass_mult, coeff_one]
  simp [Complex.exp_re, mul_comm y a]
  ring

private lemma mult_of_full
    (h : ∀ y, k.full j M.fixingSubgroup 1 y = k.full j N.fixingSubgroup 1 y) (y : ℝ) :
    zetaMult M y = zetaMult N y := by
  suffices he : k.mass M.fixingSubgroup y = k.mass N.fixingSubgroup y by
    rw [mass_mult, mass_mult] at he
    exact_mod_cast mul_right_cancel₀ (pow_ne_zero _ (k.theta_pos y).ne') he
  have h' (v : ℝ) (hv : v ≠ 0) : k.mass M.fixingSubgroup v = k.mass N.fixingSubgroup v := by
    simpa [full,coeff_one,hv] using h v
  by_cases hy : y = 0
  · subst y
    -- Having detected non-central zeros, compare the constant terms.
    have hd := ((k.sum_mass j M.fixingSubgroup).sub (k.sum_mass j N.fixingSubgroup)).unique
      (hasSum_single 0 (fun v hv => sub_eq_zero.mpr (h' v hv)))
    have he := h 0
    simp only [full,coeff_one,↓reduceIte, ← Complex.ofReal_add, Complex.ofReal_inj] at he
    linarith
  exact h' y hy

/-- The identity-only sequence agrees iff the two fields are arithmetically
equivalent. -/
theorem identity_iff :
    (∀ n : ℕ, 0 < n → k.echo j M.fixingSubgroup (schedule n) 1 =
      k.echo j N.fixingSubgroup (schedule n) 1) ↔ SameZeta M N := by
  rw [sameZeta_iff_mult]
  constructor
  · intro h
    exact mult_of_full M N k j
      (k.full_eq j M.fixingSubgroup Nat.one_pos 1 (fun n => h _ (by omega)))
  · intro h n _
    apply (cosine M k j (schedule n)).unique
    simpa only [h] using cosine N k j (schedule n)

end Kernel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery
