module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CPlus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Deep

/-!
# Ink: Fontaine scalar ring and base change
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

variable (p : Nat.Primes)

lemma CPlus.norm_p : ‖(p : CPlus p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (CPlus p)), norm_algebraMap', Padic.norm_p]

instance : WNice (CPlus p) where
  power_norm := norm_pow

variable (A : Type*) [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]

instance : WPrime p A where
  norm_mul_p x := by
    rw [← map_natCast (algebraMap (CPlus p) A), ← Algebra.smul_def, norm_smul, CPlus.norm_p]
  isUnit_p := by
    rw [← map_natCast (algebraMap (CPlus p) A)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)).map _

/-- The Fontaine ring of the enhanced scalar field. -/
abbrev Ink := Font p (CPlus p)

/-- Compatible scalar algebra choices. Bundled in order to specialize
to the standard self-algebra on Ink. Only needed as a parameter when
the algebra structure is used. On a BandAlg we assign a standard
instance automatically. -/
class FontFrame where
  [tilt : Algebra (Tilt p (CPlus p)) (Tilt p A)]
  [font : Algebra (Ink p) (Font p A)]
  sharp : ∀ x : Tilt p (CPlus p), ∀ j,
    Tilt.sharp (Tilt.phi j (algebraMap _ (Tilt p A) x)) =
      algebraMap _ _ (Tilt.sharp (Tilt.phi j x))
  ghost : ∀ x : Ink p, ∀ j,
    Font.ghost j (algebraMap _ (Font p A) x) = algebraMap _ _ (Font.ghost j x)
  digit : ∀ x : Ink p, ∀ i,
    (algebraMap _ (Font p A) x).digit i = algebraMap _ _ (x.digit i)

instance [FontFrame p A] : Algebra (Tilt p (CPlus p)) (Tilt p A) :=
  FontFrame.tilt

instance [FontFrame p A] : Algebra (Ink p) (Font p A) :=
  FontFrame.font

instance : FontFrame p (CPlus p) where
  tilt := Algebra.id _
  font := Algebra.id _
  sharp _ _ := rfl
  ghost _ _ := rfl
  digit _ _ := rfl

lemma FontFrame.nonempty : Nonempty (FontFrame p A) := by
  obtain ⟨t,m,h₁,h₂,h₃⟩ := Font.exists_maps (p := p) (algebraMap (CPlus p) A)
    (fun x h => by simpa using h)
  exact ⟨@FontFrame.mk _ _ _ _ _ t.toAlgebra m.toAlgebra h₁ h₂ h₃⟩

section Frame

variable {p} [FontFrame p A]

namespace Tilt

lemma sharp_phi_algebraMap (x : Tilt p (CPlus p)) (j : ℤ) :
    sharp (phi j (algebraMap _ (Tilt p A) x)) = algebraMap _ _ (sharp (phi j x)) :=
  FontFrame.sharp ..

lemma phi_algebraMap (x : Tilt p (CPlus p)) (j : ℤ) :
    phi j (algebraMap _ (Tilt p A) x) = algebraMap _ _ (phi j x) := by
  apply ext_all; intro i
  rw [← phi_add, sharp_phi_algebraMap, sharp_phi_algebraMap, phi_add]

lemma sharp_algebraMap (x : Tilt p (CPlus p)) :
    sharp (algebraMap _ (Tilt p A) x) = algebraMap _ _ (sharp x) := by
  simpa using sharp_phi_algebraMap A x 0

lemma norm_algebraMap_tilt (x : Tilt p (CPlus p)) :
    ‖algebraMap _ (Tilt p A) x‖ = ‖x‖ := by
  rw [← norm_sharp, sharp_algebraMap, norm_algebraMap', norm_sharp]

variable {A}

lemma algebraMap_dvd (x : Tilt p (CPlus p)) (y : Tilt p A) :
    algebraMap _ _ x ∣ y ↔ ‖y‖ ≤ ‖x‖ :=
  map_dvd _ (sharp_phi_algebraMap A) _ _

lemma norm_algebraMap_mul (x : Tilt p (CPlus p)) (y : Tilt p A) :
    ‖algebraMap _ _ x * y‖ = ‖x‖ * ‖y‖ :=
  norm_map_mul _ (sharp_algebraMap A) _ _

lemma norm_smul_tilt (x : Tilt p (CPlus p)) (y : Tilt p A) :
    ‖x • y‖ = ‖x‖ * ‖y‖ := by rw [Algebra.smul_def, norm_algebraMap_mul]

end Tilt

namespace Font

lemma ghost_algebraMap (x : Ink p) (j : ℤ) :
    ghost j (algebraMap _ (Font p A) x) = algebraMap _ _ (ghost j x) :=
  FontFrame.ghost ..

lemma digit_algebraMap (x : Ink p) (i : ℕ) :
    (algebraMap _ (Font p A) x).digit i = algebraMap _ _ (x.digit i) :=
  FontFrame.digit ..

lemma lead_algebraMap (x : Ink p) :
    lead (algebraMap _ (Font p A) x) = algebraMap _ _ (lead x) := by
  rw [lead_eq_digit, lead_eq_digit, digit_algebraMap]

lemma phi_algebraMap (x : Ink p) (j : ℤ) :
    phi j (algebraMap _ (Font p A) x) = algebraMap _ _ (phi j x) := by
  apply ext_ghost; intro i
  rw [ghost_phi, ghost_algebraMap, ghost_algebraMap, ghost_phi]

lemma algebraMap_teich (x : Tilt p (CPlus p)) :
    algebraMap _ (Font p A) (teich x) = teich (algebraMap _ _ x) := by
  apply ext_ghost; intro j
  rw [ghost_algebraMap, ghost_teich, ghost_teich, Tilt.sharp_phi_algebraMap]

variable {A}

lemma phi_smul (j : ℤ) (x : Ink p) (y : Font p A) :
    phi j (x • y) = phi j x • phi j y := by
  rw [Algebra.smul_def, map_mul, phi_algebraMap, Algebra.smul_def]

lemma ghost_smul (j : ℤ) (x : Ink p) (y : Font p A) :
    ghost j (x • y) = ghost j x • ghost j y := by
  rw [Algebra.smul_def, map_mul, ghost_algebraMap, Algebra.smul_def]

lemma lead_smul (x : Ink p) (y : Font p A) :
    lead (x • y) = lead x • lead y := by
  rw [Algebra.smul_def, map_mul, lead_algebraMap, Algebra.smul_def]

lemma digit_teich_smul (x : Tilt p (CPlus p)) (y : Font p A) (i : ℕ) :
    (teich x • y).digit i = x • y.digit i := by
  rw [Algebra.smul_def, algebraMap_teich, digit_teich_mul, Algebra.smul_def]

omit [FontFrame p A] in
lemma factor {x : Font p A} (hx : x ≠ 0) :
    ∃ (n : ℕ) (y : Font p A), x = (p : Font p A)^n * y ∧ lead y ≠ 0 := by
  classical
  have hx' : ∃ i, x.digit i ≠ 0 := by
    by_contra! h
    exact hx (Font.ext (fun i => by simpa using h i))
  let n := Nat.find hx'
  obtain ⟨y, hy⟩ := (pow_dvd x n).mpr (fun i hi => not_not.mp (Nat.find_min hx' hi))
  refine ⟨n, y, hy, fun h => Nat.find_spec hx'
    ((pow_dvd x (n+1)).mp ?_ n (by simp))⟩
  rw [hy, pow_succ]
  exact mul_dvd_mul_left _ ((lead_zero y).mp h)

lemma eq_zero_or_eq_zero_of_smul_eq_zero {x : Ink p} {y : Font p A}
    (h : x • y = 0) : x = 0 ∨ y = 0 := by
  by_contra! hc
  obtain ⟨n,u,rfl,hu⟩ := factor hc.1
  obtain ⟨m,v,rfl,hv⟩ := factor hc.2
  have h' : u • v = 0 := by
    apply (p_regular.pow (n+m)).left
    beta_reduce
    rw [mul_zero, pow_add, mul_assoc, mul_smul_comm]
    rw [mul_smul, Algebra.smul_def, map_pow, map_natCast] at h
    exact h
  have hz : ‖lead u‖ * ‖lead v‖ = 0 := by
    rw [← Tilt.norm_smul_tilt, ← lead_smul, h', map_zero, norm_zero]
  simp [hu,hv] at hz

instance : Module.IsTorsionFree (Ink p) (Font p A) :=
  .of_smul_eq_zero (fun _ _ => eq_zero_or_eq_zero_of_smul_eq_zero)

instance : IsDomain (Ink p) := by
  have : NoZeroDivisors (Ink p) := ⟨fun {a b} => eq_zero_or_eq_zero_of_smul_eq_zero (x := a) (y := b)⟩
  exact NoZeroDivisors.to_isDomain _

end Font
end Frame

variable {p A}
namespace Font

lemma unit_iff (x : Font p A) : IsUnit x ↔ IsUnit (lead x) := by
  refine ⟨fun h => h.map _, fun h => ?_⟩
  obtain ⟨z, hz⟩ := isUnit_iff_dvd_one.mp h
  obtain ⟨y, rfl⟩ := lead_surjective z
  have hx : x*y-1 ∈ (⊥ : Ideal (Font p A)).jacobson :=
    IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton.mpr
      ((lead_zero _).mp (by rw [map_sub, map_mul, map_one, ← hz, sub_self])))
  have hy := Ideal.mem_jacobson_bot.mp hx 1
  rw [mul_one, sub_add_cancel] at hy
  exact isUnit_iff_dvd_one.mpr (dvd_trans (dvd_mul_right x y) (isUnit_iff_dvd_one.mp hy))

end Font

namespace Ink

open Font

instance : CharZero (Ink p) where
  cast_injective n m h := by simpa using congrArg (ghost 0) h

lemma unit_iff (x : Ink p) : IsUnit x ↔ ‖lead x‖ = 1 :=
  (Font.unit_iff x).trans (Tilt.unit_iff _)

lemma nonunit_iff (x : Ink p) : ¬IsUnit x ↔ ‖lead x‖ < 1 := by
  rw [unit_iff, ← Ne.eq_def, lt_iff_le_and_ne, and_iff_right (Tilt.norm_le_one _)]

instance : IsLocalRing (Ink p) :=
  .of_nonunits_add fun x y hx hy => (nonunit_iff _).mpr (by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
      (max_lt ((nonunit_iff _).mp hx) ((nonunit_iff _).mp hy)))

lemma sharp_surj (x : CPlus p) (hx : ‖x‖ ≤ 1) :
    ∃ a : Tilt p (CPlus p), Tilt.sharp a = x := by
  choose y hy using fun t : CPlus p => IsAlgClosed.exists_pow_nat_eq t p.2.pos
  let f (n : ℕ) := y^[n] x
  have hf (n : ℕ) : f (n+1) ^ (p:ℕ) = f n := by simp [f, Function.iterate_succ_apply', hy]
  obtain ⟨a,ha⟩ := Tilt.sharp_surj f hf (by
    intro n; induction n with
    | zero => exact hx
    | succ n ih =>
      apply le_of_pow_le_pow_left₀ p.2.ne_zero zero_le_one
      rwa [← norm_pow, hf, one_pow])
  exact ⟨a, by simpa [f] using ha 0⟩

lemma ghost_surj (j : ℤ) (x : CPlus p) (hx : ‖x‖ ≤ 1) :
    ∃ a : Ink p, ghost j a = x := by
  obtain ⟨a,ha⟩ := sharp_surj x hx
  exact ⟨teich (Tilt.phi (-j) a), by rw [ghost_teich, ← Tilt.phi_add]; simpa⟩

lemma ghostPlus_surjective (j : ℤ) :
    Function.Surjective (ghostPlus j : Ink p →+* _) :=
  fun x => (ghost_surj j _ x.prop).imp fun _ h => Subtype.ext ((coe_ghostPlus ..).trans h)

lemma norm_sub_sharp_le (x : Ink p) :
    ‖ghost 0 x - Tilt.sharp (lead x)‖ ≤ (p : ℝ)⁻¹ := by
  simpa using norm_sub_ghost_le x 0

lemma unit_iff_ghost (x : Ink p) (j : ℤ) :
    IsUnit x ↔ ‖ghost j x‖ = 1 := by
  constructor
  · intro h
    apply le_antisymm (norm_ghost_le ..)
    obtain ⟨y,hy⟩ := isUnit_iff_dvd_one.mp h
    simpa [← norm_mul, ← map_mul, ← hy] using
      mul_le_of_le_one_right (norm_nonneg (ghost j x)) (norm_ghost_le y j)
  · intro h
    have hh : ‖ghost 0 (phi j x)‖ = 1 := by rwa [ghost_phi, zero_add]
    have hu : IsUnit (phi j x) := by
      by_contra h'
      have hs := (nonunit_iff _).mp h'
      rw [← Tilt.norm_sharp] at hs
      apply hh.not_lt
      simpa using (IsUltrametricDist.norm_add_le_max ..).trans_lt
        (max_lt ((norm_sub_sharp_le (phi j x)).trans_lt (WPrime.inv_lt_one _)) hs)
    simpa using hu.map (phi j).symm

end Ink

namespace Ink

variable (p)
lemma p_one_lt : 1 < (p : ℝ) := Nat.one_lt_cast.mpr p.2.one_lt
lemma p_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr p.2.pos
lemma logp_pos : 0 < Real.log p := Real.log_pos (p_one_lt _)
lemma pz_pos (j : ℤ) : 0 < (p : ℝ)^j := zpow_pos (p_pos _) j

lemma exp_neg_logp : Real.exp (-Real.log p) = (p : ℝ)⁻¹ := by
  rw [Real.exp_neg, Real.exp_log (p_pos _)]

end Ink

lemma Tilt.deep_phi (x : Tilt p A) (j : ℤ) (b : ℝ) :
    Deep ((p:ℝ)^j * b) (phi j x) ↔ Deep b x := by
  induction j using Int.negInduction generalizing x b with
  | nat n =>
    rw [phi_nat, zpow_natCast, ← Nat.cast_pow]
    exact ⟨Deep.of_pow (pow_ne_zero n p.2.ne_zero) (Tilt.norm_pow _ _), fun h => h.pow _⟩
  | neg ih n =>
    rw [← ih n, ← phi_add, ← mul_assoc, ← zpow_add₀ (Ink.p_pos p).ne']
    simp

lemma Font.deep_ghost (x : Font p A) (j : ℤ) {b : ℝ} (hb : (p:ℝ)^j * b ≤ Real.log p) :
    Deep ((p:ℝ)^j * b) (ghost j x) ↔ Deep b (lead x) := by
  have h := norm_sub_ghost_le x j
  rw [← Ink.exp_neg_logp, ← Deep] at h
  rw [(h.mono hb).iff_of_sub, ← Tilt.deep_phi _ j b, Deep, Tilt.norm_sharp, Deep]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
