module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameRoot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue

/-!
# A fundamental character

Packages a level D, a root π^(p^D - 1) = p and a tame generator;
ω(σ) the reduction of σ(π)/π.
Also lifts roots of unity of this order to characteristic zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings

open BSD.Modular
open scoped LocalNorm

abbrev K (p : Nat.Primes) := AlgebraicClosure ℚ_[p]
abbrev O (p : Nat.Primes) := LocalInt (K p)
abbrev k (p : Nat.Primes) := AlgebraicClosure (ZMod p)

variable {p : Nat.Primes}

def into (p : Nat.Primes) : LocalRes (K p) →+* k p :=
  let e : LocalRes ℚ_[p] ≃+* ZMod p := PadicInt.residueField
  letI := ((algebraMap (ZMod p) (k p)).comp e.toRingHom).toAlgebra
  (IsAlgClosed.lift (R := LocalRes ℚ_[p])).toRingHom

/-- A fixed reduction map. -/
def red (p : Nat.Primes) : O p →+* k p :=
  (into p).comp (IsLocalRing.residue _)

lemma red_eq {x y : O p} : red p x = red p y ↔ ‖(x : K p) - y‖ < 1 :=
  (into p).injective.eq_iff.trans LocalInt.residue_eq

lemma norm_of_red {x : O p} (h : red p x ≠ 0) : ‖(x : K p)‖ = 1 := by
  apply x.prop.antisymm
  by_contra! e
  exact h (by rw [← map_zero (red p), red_eq]; simpa using e)

lemma norm_p : ‖(p.val : K p)‖ = (p.val : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (K p)), norm_algebraMap', Padic.norm_p]

lemma norm_p_lt : ‖(p.val : K p)‖ < 1 := by
  rw [norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)

private lemma red_inj {n : ℕ} (hn : ¬ p.val ∣ n) {x y : O p} (hx : x ^ n = 1) (hy : y ^ n = 1)
    (e : red p x = red p y) : x = y := by
  have hn' : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; exact hn (dvd_zero _))
  let z := x * y ^ (n-1)
  have hz : z ^ n = 1 := by rw [mul_pow, hx, ← pow_mul, mul_comm (n-1), pow_mul, hy, one_pow, one_mul]
  have hzy : y * y ^ (n-1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hn', hy]
  have he : red p z = 1 := by rw [map_mul, e, ← map_mul, hzy, map_one]
  have h := geom_sum_mul z n
  rw [hz, sub_self] at h
  rcases mul_eq_zero.mp h with h|h
  · exact (hn ((CharP.cast_eq_zero_iff (k p) p.val _).mp (by
      simpa [he] using congrArg (red p) h))).elim
  · have hz1 := sub_eq_zero.mp h
    calc
      x = z * y := by rw [mul_assoc, mul_comm _ y, hzy, mul_one]
      _ = y := by rw [hz1, one_mul]

/-- Data for one level and tame generator. -/
structure Radical (p : Nat.Primes) where
  D : ℕ
  pos : 0 < D
  τ : Iq p
  gen : IsTameGen τ.val
  π : K p
  rad : π ^ (p.val ^ D - 1) = p.val

namespace Radical

variable (L : Radical p)

def N : ℕ := p.val ^ L.D - 1

lemma exists_of_gen (D : ℕ) (hD : 0 < D) {τ : Gq p} (h : IsTameGen τ) :
    ∃ L : Radical p, L.D = D ∧ L.τ.val = τ := by
  have hN : 0 < p.val ^ D - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ p.prop.one_lt hD.ne')
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (p.val : K p) hN
  exact ⟨⟨D, hD, ⟨τ, h.mem⟩, h, π, hπ⟩, rfl, rfl⟩

lemma rad' : L.π ^ L.N = p.val := L.rad

lemma N_pos : 0 < L.N := Nat.sub_pos_of_lt (one_lt_pow₀ p.prop.one_lt L.pos.ne')

instance : NeZero L.N := ⟨L.N_pos.ne'⟩

lemma cop : ¬ p.val ∣ L.N :=
  mt (Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ p.prop.pos) (dvd_pow_self _ L.pos.ne')).mp
    (Nat.not_dvd_of_pos_of_lt Nat.one_pos p.prop.one_lt)

lemma div : p.val - 1 ∣ L.N := Nat.sub_one_dvd_pow_sub_one ..

lemma ne : L.π ≠ 0 := by
  intro h
  have := L.rad'
  rw [h, zero_pow L.N_pos.ne'] at this
  exact (NeZero.ne _) this.symm

lemma norm_pow_gt {a : ℕ} (ha : a < L.N) :
    ‖(p.val : K p)‖ < ‖L.π ^ a‖ := by
  have h := norm_p_lt (p := p)
  rw [← L.rad', norm_pow] at h ⊢
  rw [norm_pow]
  exact pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr L.ne)
    (lt_of_not_ge (fun h' => h.not_ge (one_le_pow₀ h'))) ha

def ratio (σ : Iq p) : O p := ⟨σ.val L.π / L.π, by
  change ‖_‖ ≤ 1
  rw [norm_div, σ.val.norm_apply]; exact div_self_le_one _⟩

lemma coe_ratio (σ : Iq p) : (L.ratio σ : K p) = σ.val L.π / L.π := rfl

lemma ratio_pow (σ : Iq p) : L.ratio σ ^ L.N = 1 := by
  refine Subtype.ext ?_
  change (σ.val L.π / L.π) ^ _ = 1
  rw [div_pow, ← map_pow, L.rad', map_natCast, div_self (NeZero.ne _)]

/-- Fundamental character. -/
def ω : Iq p →* k p where
  toFun σ := red p (L.ratio σ)
  map_one' := by
    rw [show L.ratio 1 = 1 from Subtype.ext (div_self L.ne), map_one]
  map_mul' σ g := by
    have h := fixes_root σ.prop L.cop (x := (L.ratio g : K p))
      (congrArg Subtype.val (L.ratio_pow g))
    rw [← map_mul, mul_comm]
    congr 1
    apply Subtype.ext
    change σ.val (g.val L.π) / L.π = (L.ratio g : K p) * (L.ratio σ : K p)
    rw [← h, coe_ratio, coe_ratio, map_div₀, div_mul_div_cancel₀ ((map_ne_zero _).mpr L.ne)]

lemma ω_pow (σ : Iq p) : L.ω σ ^ L.N = 1 :=
  show red p _ ^ _ = _ by rw [← map_pow, L.ratio_pow, map_one]

lemma primitive : IsPrimitiveRoot (L.ω L.τ) L.N := by
  refine ⟨L.ω_pow _, fun n hn => (L.gen.root L.cop L.rad').dvd_of_pow_eq_one n ?_⟩
  have h : L.ratio L.τ ^ n = 1 :=
    red_inj L.cop (by rw [← pow_mul, mul_comm, pow_mul, L.ratio_pow, one_pow]) (one_pow _)
      (by rw [map_pow, map_one]; exact hn)
  exact congrArg Subtype.val h

lemma ω_wild {w : Iq p} (hw : w.val ∈ Wq p) : L.ω w = 1 := by
  have : w.val L.π = L.π := wild_fixes_root hw L.cop (by rw [L.rad', map_natCast])
  have e : L.ratio w = 1 := Subtype.ext (show w.val L.π / L.π = 1 by rw [this, div_self L.ne])
  exact show red p (L.ratio w) = _ by rw [e, map_one]

open Filter in
lemma ω_lc : IsLocallyConstant L.ω := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have h : Tendsto (fun g : Iq p => σ.val⁻¹ * g.val) (nhds σ) (nhds 1) := by
    rw [← inv_mul_cancel σ.val]
    exact tendsto_const_nhds.mul (continuous_subtype_val.tendsto σ)
  filter_upwards [h.eventually (gal_eventually_one L.π)] with g hg
  have : g.val L.π = σ.val L.π := σ.val.symm_apply_eq.mp hg
  apply congrArg (red p)
  exact Subtype.ext (by rw [coe_ratio, coe_ratio, this])

lemma ω_cyclo (σ : Iq p) :
    L.ω σ ^ (L.N / (p.val - 1)) =
      algebraMap _ _ (cycMod ℚ_[p] p σ.val).val := by
  let n := L.N / (p.val - 1)
  let u := (tameCyclo p σ.val).val
  rw [← tameCyclo_eq]
  change red p (L.ratio σ) ^ n = algebraMap _ _ u
  rw [← ZMod.natCast_zmod_val u, map_natCast, ← map_natCast (red p), ← map_pow, red_eq]
  have h : ‖L.π ^ n‖ ^ (p.val - 1) = (p.val : ℝ)⁻¹ := by
    rw [← norm_pow, ← pow_mul, Nat.div_mul_cancel L.div, L.rad', norm_p]
  have e := ratio_tameCyclo σ.prop h
  rw [map_pow, ← div_pow] at e
  exact e

lemma exists_lift {u : k p} (hu : u ^ L.N = 1) :
    ∃ v : O p, v ^ L.N = 1 ∧ red p v = u := by
  obtain ⟨i, -, rfl⟩ := L.primitive.eq_pow_of_pow_eq_one hu
  exact ⟨L.ratio L.τ ^ i, by rw [← pow_mul, mul_comm, pow_mul, ratio_pow, one_pow],
    map_pow _ _ _⟩

lemma exists_teich {F : Type} [Field F] (ι : F →+* k p) (h : ∀ u : Fˣ, u.val ^ L.N = 1) :
    ∃ χ : Fˣ →* O p, (∀ u, χ u ^ L.N = 1) ∧ ∀ u, red p (χ u) = ι u.val := by
  choose c hc he using fun u => L.exists_lift (u := ι (u : Fˣ).val) (by rw [← map_pow, h, map_one])
  exact ⟨{
    toFun := c
    map_one' := red_inj L.cop (hc _) (one_pow _) (by rw [he, Units.val_one, map_one, map_one])
    map_mul' u v := red_inj L.cop (hc _) (by rw [mul_pow, hc, hc, one_mul])
      (by rw [map_mul, he, he, he, Units.val_mul, map_mul])
  }, hc, he⟩

lemma action_teich (σ : Iq p) (c : O p) (hc : c ^ L.N = 1) (a : ℕ) (h : red p c = L.ω σ ^ a) :
    σ.val (L.π ^ a) = c * L.π ^ a := by
  have e : c = L.ratio σ ^ a :=
    red_inj L.cop hc (by rw [← pow_mul, mul_comm, pow_mul, ratio_pow, one_pow]) (by rw [map_pow]; exact h)
  rw [e, map_pow]
  change _ = (L.ratio σ : K p) ^ a * _
  rw [coe_ratio, ← mul_pow, div_mul_cancel₀ _ L.ne]

end Radical
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings
