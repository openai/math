module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Ell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Zinc

/-!
# Cyclotomic log versus torsion Kummer tags
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop

open Filter BSD.Common Hodge

variable {p : Nat.Primes}

section

variable {L n : ℕ}

/-- Cyclotomic log divided by the width. -/
def splice (L : ℕ) (g : Zephyr p) : ℚ_[p] :=
  ell g.res / L

lemma splice_mul (g h : Zephyr p) : splice L (g*h) = splice L g + splice L h := by
  simp [splice, ell_mul, add_div]

lemma splice_conj (g h : Zephyr p) : splice L (g⁻¹*h*g) = splice L h := by
  rw [splice_mul, splice_mul, add_comm _ (splice L h), add_assoc, ← splice_mul, inv_mul_cancel]
  simp [splice, ell_one]

variable [NeZero L]

/-- An exponent acting on specified roots of unity can be chosen
arbitrarily close to the p-adic cyclotomic character. -/

private lemma exponent (g : Zephyr p) {ε : ℝ} (he : 0 < ε) :
    ∃ a : ℕ, 0 < a ∧
    ‖((cyc ℚ_[p] p g.res).val : ℚ_[p]) - a‖ ≤ ε ∧
    ∀ z : Sea p, z ^ L = 1 → g • z = z ^ a := by
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one he (Padic.norm_p_lt_one (p := p.val))
  let M := L * p.val ^ m
  have : NeZero M := by unfold M; infer_instance
  let w := (cycMod ℚ_[p] M g.res).val
  let a := w.val + M
  refine ⟨a, Nat.add_pos_right _ (NeZero.pos _), ?_, ?_⟩

  · refine le_trans ?_ hm.le
    rw [← PadicInt.coe_natCast, ← PadicInt.coe_sub]
    change ‖(cyc ℚ_[p] p g.res).val - a‖ ≤ _
    rw [Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg,
      PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, map_natCast, cyc_toZModPow, cycMod_cast _ (show p.val ^ m ∣ M from dvd_mul_left ..)]
    have ha : (a : ZMod M) = w := by
      simp [a]
    change (ZMod.castHom _ _) w - _ = _
    rw [← ha, map_natCast, sub_self]
  · intro z hz
    have h : z ^ M = 1 := by rw [show M = _ from rfl, pow_mul, hz, one_pow]
    rw [smul_pow_root h, show a = _ from rfl, pow_add, h, mul_one]

private lemma twice {x : ℚ_[p]} (h : ‖x‖ ≤ 2) : ‖2 * x‖ ≤ 1 := by
  rw [norm_mul]
  by_cases h₂ : p.val = 2
  · have h' : ‖(2 : ℚ_[p])‖ = (2 : ℝ)⁻¹ := by
      simpa only [show (p.val : ℚ_[p]) = 2 by exact_mod_cast h₂,
        show (p.val : ℝ) = 2 by exact_mod_cast h₂] using Padic.norm_p (p := p.val)
    rw [h']; linarith
  have hx : ‖x‖ ≤ 1 := by
    rcases eq_or_ne x 0 with rfl|hne
    · simp
    rw [Padic.norm_eq_zpow_neg_valuation hne] at h ⊢
    have hp : (2 : ℝ) < p.val := by exact_mod_cast lt_of_le_of_ne p.2.two_le (Ne.symm h₂)
    have hp' : (1 : ℝ) < p.val := by linarith
    rw [← zpow_zero (p.val : ℝ), zpow_le_zpow_iff_right₀ hp']
    have hx : -x.valuation < 1 := by
      rw [← zpow_lt_zpow_iff_right₀ hp', zpow_one]
      exact h.trans_lt hp
    omega
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hx
  exact_mod_cast IsUltrametricDist.norm_natCast_le_one ℚ_[p] 2

private lemma norm_dvd {a b : ℕ} (h : a ∣ b) : ‖(b : ℚ_[p])‖ ≤ ‖(a : ℚ_[p])‖ := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)

/-- Twice the log replacement, uniformly also at p=2. -/
private lemma splice_est (g : Zephyr p) (hp : p.val ∣ L)
    (hg : ∀ z : Sea p, z ^ L = 1 → g • z = z) :
    ‖splice L g‖ ≤ 1 ∧
    ∃ a : ℕ, ‖2 * splice L g - 2 * a‖ ≤ ‖(L : ℚ_[p])‖ ∧
      ∀ z : Sea p, z ^ (L * L) = 1 → g • z = z ^ (1+L*a) := by
  have hL : (L : ℚ_[p]) ≠ 0 := NeZero.ne _
  have pos := norm_pos_iff.mpr hL
  have half : ‖(L : ℚ_[p])‖ ≤ 1 / 2 := by
    apply (norm_dvd hp).trans
    rw [Padic.norm_p, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast p.2.two_le)
  obtain ⟨d,hd,h,e⟩ := exponent (L := L*L) g (sq_pos_of_pos pos)
  obtain ⟨d',rfl⟩ := Nat.exists_eq_add_of_le hd
  have dvd : L ∣ d' := by
    obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Sea p) L
    have eq := e z (by rw [pow_mul, hz.pow_eq_one, one_pow])
    rw [hg z hz.pow_eq_one, pow_add, pow_one] at eq
    exact hz.dvd_of_pow_eq_one _ (mul_left_cancel₀ (hz.ne_zero (NeZero.ne L)) (by rw [mul_one]; exact eq.symm))

  obtain ⟨a,rfl⟩ := dvd
  let χ : ℚ_[p] := (cyc ℚ_[p] p g.res).val
  have hx : ‖χ - 1 - L*a‖ ≤ ‖(L : ℚ_[p])‖ ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, sub_add_eq_sub_sub] using h
  have ha := IsUltrametricDist.norm_natCast_le_one ℚ_[p] a
  have hχ : ‖χ - 1‖ ≤ ‖(L : ℚ_[p])‖ := by
    rw [← sub_add_cancel (χ-1) (L*a)]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx.trans (by nlinarith)) ?_)
    rw [norm_mul]; exact mul_le_of_le_one_right pos.le ha
  have err : ‖splice L g - a‖ ≤ 2 * ‖(L : ℚ_[p])‖ := by
    have hb : ‖ell g.res - (χ - 1)‖ ≤ 2 * ‖(L : ℚ_[p])‖ ^ 2 :=
      (ulog_error p (hχ.trans half)).trans (by gcongr)
    rw [splice, div_sub' hL, norm_div, div_le_iff₀ pos, mul_assoc, ← sq]
    rw [← sub_add_sub_cancel (ell g.res) (χ-1)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le hb (hx.trans (by nlinarith)))
  constructor
  · rw [← sub_add_cancel (splice L g) a]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (err.trans (by linarith)) ha)
  refine ⟨a, ?_, e⟩
  have ht : ‖(splice L g - a) / L‖ ≤ 2 := by rwa [norm_div, div_le_iff₀ pos]
  have := twice ht
  rwa [← mul_div_assoc, mul_sub, norm_div, div_le_iff₀ pos, one_mul] at this

lemma splice_le (g : Zephyr p) (hp : p.val ∣ L)
    (hg : ∀ z : Sea p, z ^ L = 1 → g • z = z) :
    ‖splice L g‖ ≤ 1 := (splice_est g hp hg).1

section

variable {x y : ℚ_[p]}

/-- Reduction of a p-adic integer. -/
def salt (n : ℕ) (x : ℚ_[p]) := snip n (algebraMap _ (Sea p) x)

omit [NeZero L] in
lemma salt_add (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    salt n (x+y) = salt n x + salt n y := by
  rw [salt, salt, salt, map_add, snip_add] <;> rwa [norm_algebraMap']

lemma salt_zero : salt n (0 : ℚ_[p]) = 0 := by rw [salt, map_zero, snip_zero]

lemma salt_natCast (k : ℕ) : salt n (k : ℚ_[p]) = k := by
  rw [salt, map_natCast, snip_natCast]

lemma salt_mul_natCast (k : ℕ) (hx : ‖x‖ ≤ 1) :
    salt n ((k : ℚ_[p])*x) = (k : Zinc p n) * salt n x := by
  rw [salt, map_mul, map_natCast, snip_mul (IsUltrametricDist.norm_natCast_le_one _ _)
    ((norm_algebraMap' ..).trans_le hx), snip_natCast]
  rfl

lemma smul_salt (g : Zephyr p) (x : ℚ_[p]) : g • salt n x = salt n x := by
  rw [salt, smul_snip, Zephyr.smul_qp]

lemma reduce_salt {m : ℕ} (h : m ≤ n) (x : ℚ_[p]) :
    Zinc.reduce h (salt n x) = salt m x :=
  Zinc.reduce_snip h _

lemma salt_eq (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h : ‖x-y‖ ≤ ‖(p : ℚ_[p]) ^ n‖) :
    salt n x = salt n y := by
  refine (snip_eq_snip ((norm_algebraMap' ..).trans_le hx)
    ((norm_algebraMap' ..).trans_le hy)).mpr ?_
  rwa [← map_sub, norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] (Sea p)),
    ← map_pow, norm_algebraMap']

end

lemma salt_splice (Φ : Sea p ≃+* ℂ) (g : Zephyr p)
    (hp : p.val ∣ L) (hd : p.val ^ n ∣ L)
    (hg : ∀ z : Sea p, z ^ L = 1 → g • z = z)
    {z : Sea p} (hz : z ^ L = 1) {i : ZMod (p.val ^ n)}
    (hi : (z ^ (L / p.val ^ n)) ^ i.val = tooth Φ (1 : ZMod (p.val ^ n))) :
    2 * (Zinc.cast i * kappa Φ n z g) = 2 * salt n (splice L g) := by
  obtain ⟨bound, a, ha,h⟩ := splice_est g hp hg
  have hb : bud n z ^ L = z ^ (L / p.val ^ n) := by
    conv_rhs => rw [← bud_pow n z, ← pow_mul, Nat.mul_div_cancel' hd]

  have nz : z ≠ 0 := by intro e; simp [e, NeZero.ne L] at hz
  have eq : tooth Φ (tag Φ n z g) = (z ^ (L / p.val ^ n)) ^ a := by
    apply mul_right_cancel₀ (bud_ne n nz)
    rw [← tag_root _ _ nz (hg z hz)]
    rw [h _ (by rw [pow_mul, hb, pow_right_comm, hz, one_pow]),
      pow_add, pow_one, pow_mul, hb, mul_comm]
  have e : i * tag Φ n z g = a := by
    apply tooth_injective Φ
    rw [tooth_mul, eq, pow_right_comm, hi, ← tooth_natCast_mul, mul_one]
  rw [kappa, ← map_mul, e, map_natCast]
  have e₂ : salt n (((2 : ℕ) : ℚ_[p]) * splice L g) =
      salt n (((2 : ℕ) : ℚ_[p]) * (a : ℚ_[p])) := by
    apply salt_eq
    · rw [norm_mul]
      exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ..)) bound
    · rw [← Nat.cast_mul]; exact IsUltrametricDist.norm_natCast_le_one ..
    · rw [Nat.cast_ofNat, ← Nat.cast_pow]
      exact ha.trans (norm_dvd hd)
  rw [salt_mul_natCast _ bound, ← Nat.cast_mul, salt_natCast, Nat.cast_mul,
    Nat.cast_ofNat] at e₂
  exact e₂.symm

end

/-!
## Geometric subgroup of the Laurent Galois group
-/

variable {n : ℕ}

/-- Geometric subgroup. -/
def Billow (p : Nat.Primes) := (Zephyr.res (p := p)).ker

lemma billow_res (t : Billow p) : t.val.res = 1 := t.property

lemma billow_smul_rift (t : Billow p) (x : Rift p) :
    t • algebraMap _ (Sea p) x = algebraMap _ _ x := by
  change t.val • (_ : Sea p) = _
  rw [Zephyr.smul_rift, billow_res, one_smul]

lemma billow_chi (t : Billow p) : chi n t.val = 1 := by
  rw [chi, MonoidHom.comp_apply, billow_res, map_one]

lemma billow_Zinc_chi (t : Billow p) : Zinc.chi n t.val = 1 := by
  rw [Zinc.chi, MonoidHom.comp_apply, billow_chi, map_one]

/-- Pullback by g (right conjugation). -/
def roll (g : Zephyr p) (t : Billow p) : Billow p :=
  ⟨g⁻¹ * t * g, show Zephyr.res _ = 1 by simp [billow_res]⟩

lemma mul_roll (g : Zephyr p) (t : Billow p) : g * roll g t = t * g := by
  simp [roll, mul_assoc]

variable {Φ : Sea p ≃+* ℂ}

lemma kappa_roll (g : Zephyr p) (t : Billow p) :
    Zinc.chi n g * kappa Φ n (Sea.S p) (roll g t) = kappa Φ n (Sea.S p) t := by
  have e := congrArg (kappa Φ n (Sea.S p)) (mul_roll g t)
  rw [kappa_mul _ Sea.S_ne_zero (Zephyr.smul_S _) (Zephyr.smul_S _),
    kappa_mul _ Sea.S_ne_zero (Zephyr.smul_S _) (Zephyr.smul_S _),
    billow_Zinc_chi, one_mul, add_comm (kappa _ _ _ t.val)] at e
  exact add_left_cancel e

/-- The pullback of an arithmetic subgroup. -/
def Gust (J : Subgroup (Gp p)) : Subgroup (Zephyr p) := J.comap Zephyr.res

def billow (J : Subgroup (Gp p)) : Billow p →* Gust J :=
  Subgroup.inclusion (by intro t ht; exact show t.res ∈ J from (show t.res = 1 from ht) ▸ J.one_mem)

lemma mul_billow_roll {J : Subgroup (Gp p)} (g : Gust J) (t : Billow p) :
    g * billow J (roll g t) = billow J t * g := Subtype.ext (mul_roll ..)

lemma tendsto_billow (J : Subgroup (Gp p)) :
    Tendsto (billow J) (mist (Billow p)) (mist (Gust J)) := mist_inclusion _

/-- An obstruction relation on a geometric cochain. -/
def Knock (Φ : Sea p ≃+* ℂ) (J : Subgroup (Gp p)) (r : Zinc p n) : Prop :=
  ∃ a : Billow p → Zinc p n,
    (∀ᶠ t in mist (Billow p), a t = 0) ∧
    (∀ s t, a (s*t) = a s + s • a t) ∧
    ∀ g : Gust J, ∃ e, ∀ t,
      Zinc.chi n g.val * (g • a (roll g t)) - a t =
        (t • e - e) + kappa Φ n (Sea.S p) t * r * salt n (ell g.val.res)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop
