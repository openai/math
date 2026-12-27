module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance.Kummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Gauge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.ArtinAPI

/-!
# Inverse finite Kummer in coordinates; valuation test and gauge transform
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance

open Common Orbit.Sieve
open Nat (Primes)

section

/-! ## Singular classes and valuations -/

open NumberField

variable {K : Type} [Field K] {q : ℕ}

lemma cl_div (x y : Kˣ) : cl q (x / y) = cl q x - cl q y := by
  rw [div_eq_mul_inv, cl_mul, cl_inv, sub_eq_add_neg]

/-- Pushing a q-torsion-valued homomorphism down to classes. -/
def sense (f : Additive Kˣ →+ ZMod q) : M K q →+ ZMod q :=
  (QuotientGroup.lift _ f.toMultiplicative (by
    rintro _ ⟨x, rfl⟩
    change f (Additive.ofMul (x ^ q)) = 0
    rw [ofMul_pow, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul])).toAdditive

variable [NumberField K] [Places K]

/-- Valuation mod q. -/
def dip (w : FPlace K) : M K q →+ ZMod q :=
  sense ((Int.castAddHom _).comp (globalOrd w))

lemma dip_cl (w : FPlace K) (x : Kˣ) :
    dip w (cl q x) = globalOrd w (.ofMul x) := rfl

lemma dip_cl_zero (w : FPlace K) (x : Kˣ) :
    dip w (cl q x) = 0 ↔ (q : ℤ) ∣ globalOrd w (.ofMul x) := by
  rw [dip_cl, ZMod.intCast_zmod_eq_zero_iff_dvd]

open FractionalIdeal
open scoped nonZeroDivisors

lemma singular {x : M K q} :
    x ∈ V K q ↔ ∀ w : FPlace K, dip w x = 0 := by
  obtain ⟨x, rfl⟩ := surj_cl q x
  rw [mem_V, Rill.mem_V]
  simp only [dip_cl_zero, globalOrd_def, toMul_ofMul, ← coe_toPrincipalIdeal]
  constructor
  · rintro ⟨I, h⟩ w
    rw [h, Units.val_pow_eq_pow_val, count_pow]
    exact dvd_mul_right _ _
  · intro h
    let a := ((divisorOrd K (.ofMul x)).equivMapDomain FPlace.equivPrime).mapRange
      (· / (q : ℤ)) (Int.zero_ediv _)
    let I : FractionalIdeal (𝓞 K)⁰ K := a.prod fun v k => v.asIdeal ^ k
    have hI : I ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ =>
      zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot)
    refine ⟨Units.mk0 I hI, Units.ext ?_⟩
    rw [← finprod_heightOneSpectrum_factorization' K (toPrincipalIdeal (𝓞 K) K x).ne_zero,
      ← finprod_heightOneSpectrum_factorization' K (Units.mk0 I hI ^ q).ne_zero]
    refine finprod_congr fun v => ?_
    obtain ⟨w, rfl⟩ := FPlace.equivPrime.surjective v
    rw [Units.val_pow_eq_pow_val, count_pow, Units.val_mk0, count_finsuppProd]
    have ha : a (FPlace.equivPrime w) = globalOrd w (.ofMul x) / q := by
      simp [a, Finsupp.equivMapDomain_apply, divisorOrd_apply]
    rw [ha, globalOrd_def, toMul_ofMul, ← coe_toPrincipalIdeal,
      Int.mul_ediv_cancel' (h w)]
    rfl

end

open scoped West
local notation "Γ" => GalAbs ℚ

variable {p : Primes} {n : ℕ}
local notation "L" => rayField p
local notation "Q" => ZMod (p.val ^ n)
local notation "q" => (p.val ^ n : ℕ)
local notation "Δ" => GLabel p
local notation "X" => Skin p n

section

/-! ## Kummer on the bottom subgroup with finite coefficients -/

variable {x x' : (rayField p)ˣ} {f f' : GalAbs ℚ → ZMod (p.val ^ n)}

/-- Relation between a projected cocycle (restricted to the bottom subgroup)
and Kummer elements of L. -/
def Twinkles (f : Γ → Q) (x : Lˣ) : Prop :=
  ∃ y : Qa, y ^ q = value x ∧ ∀ h ∈ depth p, h y = y * omega p n (f h)

namespace Twinkles

lemma exists_of (ct : IsLocallyConstant f)
    (law : ∀ g ∈ depth p, ∀ h ∈ depth p, f (g * h) = f g + kappa p n g * f h) :
    ∃ x, Twinkles f x := by
  obtain ⟨y, ny, hy⟩ := hilbert (depth p) f ct law
  have mem : y ^ q ∈ L := in_field.mpr <| by
    intro g hg
    rw [map_pow, hy g hg, mul_pow, omega_pow, mul_one]
  refine ⟨Units.mk0 ⟨_, mem⟩ ?_, y, rfl, hy⟩
  exact fun h => pow_ne_zero _ ny (congrArg Subtype.val h)

lemma add (t : Twinkles f x) (t' : Twinkles f' x') :
    Twinkles (f + f') (x * x') := by
  obtain ⟨y, hy, H⟩ := t
  obtain ⟨z, hz, K⟩ := t'
  refine ⟨y * z, by rw [mul_pow, hy, hz, map_mul], ?_⟩
  intro g hg
  rw [map_mul, H g hg, K g hg, Pi.add_apply, omega_add, mul_mul_mul_comm]

lemma congr (t : Twinkles f x) (h : ∀ g ∈ depth p, f g = f' g) :
    Twinkles f' x := by
  obtain ⟨y, hy, H⟩ := t
  exact ⟨y, hy, fun g hg => (h g hg) ▸ H g hg⟩

lemma at_one : Twinkles f 1 ↔ ∃ z, ∀ g ∈ depth p, f g = kappa p n g * z - z := by
  constructor
  · rintro ⟨y, hy, H⟩
    rw [map_one] at hy
    obtain ⟨z, rfl⟩ := omega_onto hy
    exact ⟨z, fun g hg => by
      rw [eq_sub_iff_add_eq, add_comm]
      apply omega_injective
      rw [omega_add, ← H g hg, omega_map]⟩
  · rintro ⟨z, hz⟩
    refine ⟨omega p n z, by rw [omega_pow, map_one], fun g hg => ?_⟩
    rw [omega_map, ← omega_add, hz g hg, add_sub_cancel]

lemma zero : Twinkles (0 : Γ → Q) 1 :=
  at_one.mpr ⟨0, by simp⟩

lemma nsmul (t : Twinkles f x) (k : ℕ) : Twinkles (k • f) (x ^ k) := by
  induction k with
  | zero => rw [zero_smul, pow_zero]; exact zero
  | succ k ih =>
    rw [succ_nsmul, pow_succ]
    exact ih.add t

private lemma not_zero {y : Qa} (hy : y ^ q = value x) : y ≠ 0 := by
  rintro rfl
  rw [zero_pow (pow_ne_zero _ p.prop.ne_zero)] at hy
  exact value_ne x hy.symm

lemma fibre (t : Twinkles f x) :
    Twinkles f x' ↔ ∃ z : Lˣ, z ^ q = x' / x := by
  obtain ⟨y, hy, H⟩ := t
  constructor
  · rintro ⟨b, hb, K⟩
    have mem : b / y ∈ L := in_field.mpr fun g hg => by
      rw [map_div₀, K g hg, H g hg, mul_div_mul_right _ _ (omega_ne _)]
    let z : Lˣ := Units.mk0 ⟨_, mem⟩ fun h =>
      div_ne_zero (not_zero hb) (not_zero hy) (congrArg Subtype.val h)
    refine ⟨z, value_injective ?_⟩
    rw [map_pow, show value z = b / y from rfl, div_pow, hb, hy, div_eq_iff (value_ne _),
      ← map_mul, div_mul_cancel]
  · rintro ⟨z, hz⟩
    refine ⟨value z * y, ?_, fun g hg => ?_⟩
    · rw [mul_pow, hy, ← map_pow, hz, ← map_mul, div_mul_cancel]
    · rw [map_mul, rotate_depth z hg, H g hg, mul_assoc]

lemma rotate (t : Twinkles f x) (g : Γ) :
    Twinkles (fun h => kappa p n g * f (g⁻¹ * h * g)) (rotate g x) := by
  obtain ⟨y, hy, H⟩ := t
  refine ⟨g y, by rw [← map_pow, hy, rotate_value], fun h hh => ?_⟩
  rw [← omega_map, ← map_mul, ← H _ ((inferInstance : (depth p).Normal).conj_mem' h hh g)]
  exact (g.apply_symm_apply _).symm

lemma drop {m : ℕ} (t : Twinkles f x) (hm : m ≤ n) :
    Twinkles (fun g => ZMod.castHom (pow_dvd_pow p.val hm) (ZMod (p.val ^ m)) (f g)) x := by
  obtain ⟨y, hy, H⟩ := t
  refine ⟨y ^ (p.val ^ (n - m)), ?_, fun g hg => ?_⟩
  · rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hm, hy]
  · rw [map_pow, H g hg, mul_pow, omega_drop hm]

variable {r : Primes}

private abbrev inc : L →ₐ[ℚ] Qa :=
  AlgHom.mk' (L).val.toRingHom (by simp)

lemma away (t : Twinkles f x) (w : FPlace L)
    (hr : w.p.val ≠ 2) (rp : w.p ≠ p)
    (hf : ∀ g : Γ, ∀ h ∈ (ratPlace w.p).inertia, f (g⁻¹ * h * g) = 0) :
    (q : ℤ) ∣ globalOrd w (.ofMul x) := by
  obtain ⟨y, hy, H⟩ := t
  refine divides_of_quiet inc (ratPlace w.p) hy ?_ w w.below_rat
  intro g h hh
  rw [H, hf g h hh, omega_zero, mul_one]
  exact (inferInstance : (depth p).Normal).conj_mem' h (inertia_le_depth hr rp hh) g

lemma quiet (t : Twinkles f x) (hr : r.val ≠ 2) (rp : r ≠ p)
    (hx : ∀ w : FPlace L, (q : ℤ) ∣ globalOrd w (.ofMul x))
    {g : Γ} (hg : g ∈ (ratPlace r).inertia) :
    f g = 0 := by
  obtain ⟨y, hy, H⟩ := t
  apply omega_injective
  apply mul_left_cancel₀ (not_zero hy)
  have dep := inertia_le_depth hr rp hg
  rw [omega_zero, mul_one, ← H g dep]
  have hn : ¬ r.val ∣ p.val :=
    fun dv => rp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq r.prop p.prop).mp dv))
  exact quiet_of_divides inc _ hy (fun hd => hn (r.prop.dvd_of_dvd_pow hd))
    (hx _) hg (fun z => in_field.mp z.property g dep)

end Twinkles

end

/-! ## Kummer transformation graph -/

/-- Graph of Kummer inverse: single cocycle coordinate and L-class. -/
def Beam (f : Γ → Q) (x : X) : Prop :=
  ∃ y, Twinkles f y ∧ cl q y = x

namespace Beam

variable {f f' : GalAbs ℚ → ZMod (p.val ^ n)} {x x' : Skin p n}

theorem unique (b : Beam f x) (b' : Beam f x') : x = x' := by
  obtain ⟨y, t, rfl⟩ := b
  obtain ⟨z, u, rfl⟩ := b'
  rw [← sub_eq_zero, ← cl_div, cl_eq_zero]
  exact u.fibre.mp t

lemma at_zero : Beam f 0 ↔ ∃ u, ∀ g ∈ depth p, f g = kappa p n g * u - u := by
  rw [← Twinkles.at_one]
  constructor
  · rintro ⟨y, t, z⟩
    rw [t.fibre, ← cl_eq_zero, cl_div, cl_one, z, sub_zero]
  · exact fun t => ⟨1, t, cl_one _⟩

lemma congr (b : Beam f x) (eq : ∀ g ∈ depth p, f g = f' g) : Beam f' x := by
  obtain ⟨y, t, rfl⟩ := b
  exact ⟨_, t.congr eq, rfl⟩

lemma add (b : Beam f x) (b' : Beam f' x') : Beam (f + f') (x + x') := by
  obtain ⟨y, t, rfl⟩ := b
  obtain ⟨z, u, rfl⟩ := b'
  exact ⟨_, t.add u, cl_mul ..⟩

lemma smul (b : Beam f x) (r : Q) : Beam (r • f) (r • x) := by
  obtain ⟨y, t, rfl⟩ := b
  rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact ⟨_, t.nsmul _, cl_pow ..⟩

lemma wake (b : Beam f x) (g : Γ) :
    Beam (fun h => kappa p n g * f (g⁻¹ * h * g)) (wake g x) := by
  obtain ⟨y, t, rfl⟩ := b
  exact ⟨_, t.rotate g, rfl⟩

lemma exists_of (ct : IsLocallyConstant f)
    (law : ∀ g ∈ depth p, ∀ h ∈ depth p, f (g * h) = f g + kappa p n g * f h) :
    ∃ x, Beam f x := by
  obtain ⟨y, t⟩ := Twinkles.exists_of ct law
  exact ⟨_, _, t, rfl⟩

lemma drop (b : Beam f x) {m : ℕ} (h : m ≤ n) :
    Beam (fun g => ZMod.castHom (pow_dvd_pow p.val h) (ZMod (p.val ^ m)) (f g))
      (lower (pow_dvd_pow p.val h) x) := by
  obtain ⟨y, t, rfl⟩ := b
  exact ⟨_, t.drop h, rfl⟩

lemma away (b : Beam f x) (w : FPlace L)
    (hr : w.p.val ≠ 2) (rp : w.p ≠ p)
    (hf : ∀ g : Γ, ∀ h ∈ (ratPlace w.p).inertia, f (g⁻¹ * h * g) = 0) :
    dip w x = 0 := by
  obtain ⟨y, t, rfl⟩ := b
  exact (dip_cl_zero ..).mpr (t.away _ hr rp hf)

lemma quiet (b : Beam f x) (hx : x ∈ V L q)
    {r : Primes} (hr : r.val ≠ 2) (rp : r ≠ p)
    {g : Γ} (hg : g ∈ (ratPlace r).inertia) :
    f g = 0 := by
  obtain ⟨y, t, rfl⟩ := b
  exact t.quiet hr rp (fun w => (dip_cl_zero ..).mp (singular.mp hx w)) hg

end Beam

section

/-! ## Killing valuation modules over 2 and p -/

variable (hp : p.val ≠ 2)

lemma ord_turn (d : Δ) (w : FPlace L)
    (hd : ∃ g ∈ (w.below gField).decomp, ray p g = d)
    (x : Lˣ) :
    globalOrd w (.ofMul (turn hp d x)) = globalOrd w (.ofMul x) := by
  obtain ⟨g, hg, rfl⟩ := hd
  generalize hv : w.below gField = v at hg
  obtain ⟨i, rfl⟩ := v.exists_over hv
  rw [globalOrd_eq, ← FPlace.abs_apply, ← FPlace.abs_apply, v.abs_over, v.abs_over]
  have eq : (spin hp).symm (ray p g) = GalAbs.quotient i g := by
    obtain ⟨s, hs⟩ := GalAbs.quotient_conj i (rayEmb p)
    apply (spin hp).injective
    rw [hs, map_mul, map_mul, map_inv, spin_quotient, MulEquiv.apply_symm_apply,
      mul_comm _ (ray p g), mul_inv_cancel_right]
  change v.absClosure (i ((spin hp).symm (ray p g) x)) = _
  rw [eq, GalAbs.quotient_apply]
  exact v.mem_decomp_iff.mp hg _

lemma ord_turn_two (w : FPlace L) (hw : w.p = evenPrime)
    (x : Lˣ) :
    globalOrd w (.ofMul (turn hp gIU x)) = globalOrd w (.ofMul x) := by
  apply ord_turn
  obtain ⟨g, hg, h⟩ := ray_i_two hp ((w.p_below gField).trans hw)
  exact ⟨g, (w.below gField).inertia_le_decomp hg, h⟩

lemma ord_turn_prime {b : Δ} (hb : Anchors p b) (w : FPlace L) (hw : w.p = p)
    (x : Lˣ) :
    globalOrd w (.ofMul (turn hp b x)) = globalOrd w (.ofMul x) :=
  ord_turn hp _ _ (hb.dec _ ((w.p_below gField).trans hw)) _

end

/-! ## Singularity on the masked part -/

lemma dip_delta (hp : p.val ≠ 2) (w : FPlace L) (d : Δ)
    (hd : ∀ x, globalOrd w (.ofMul (turn hp d x)) = globalOrd w (.ofMul x))
    (x : X) :
    dip w (delta (sweep hp) d x) = 0 := by
  obtain ⟨x, rfl⟩ := surj_cl _ x
  rw [delta_apply, map_sub, sweep_cl, dip_cl, dip_cl, hd, sub_self]

/-- Restricted unramifiedness gives divisibility outside 2,p.
The mask kills valuations above 2,p. Hence the Kummer class is singular. -/
theorem Beam.sing {x : X} {f : Γ → Q} (t : Beam f x)
    {hp : p.val ≠ 2} {b : Δ} (hb : Anchors p b)
    (hx : ∃ y, mask (sweep hp) gIU b y = x)
    (hf : ∀ (r : Primes), r.val ≠ 2 → r ≠ p →
      ∀ g : Γ, ∀ h ∈ (ratPlace r).inertia, f (g⁻¹ * h * g) = 0) :
    x ∈ V L q := by
  rw [singular]
  obtain ⟨y, rfl⟩ := hx
  intro w
  by_cases hr : w.p.val = 2
  · exact dip_delta hp w _ (ord_turn_two hp w (Subtype.ext hr)) _
  by_cases rp : w.p = p
  · rw [mask_apply, delta_delta]
    exact dip_delta hp w _ (ord_turn_prime hp hb w rp) _
  exact t.away w hr rp (hf _ hr rp)

/-! ## Gauged Kummer on L× -/

/-- Gauge σ acts by label i. -/
def Calibrates (p : Primes) (o : Gauge) : Prop :=
  o.σ ∈ gSub ∧ betaMod p o.σ = gIU

variable (hp : p.val ≠ 2) {o : Gauge} (ok : Calibrates p o)

include ok in
lemma value_dif (x : Lˣ) :
    value (dif hp gIU x) = o.D (value x) := by
  unfold dif
  rw [Gauge.D_apply, ← rotate_value, ← rotate_value, ← turn_beta hp ok.1,
    ← turn_beta hp (gSub.inv_mem ok.1), beta_inverse ok.1, ok.2,
    ← map_pow, ← map_mul, eq_div_iff (value_ne _), ← map_mul, div_mul_cancel]

include hp ok in
lemma value_dark (x : Lˣ) : o.Dark (value x) := by
  refine ⟨value_ne _, fun g => ?_⟩
  rw [← value_dif hp ok, ← rotate_value, ← rotate_value,
    ← value_dif hp ok, rotate_dif hp _ (by simp)]

/-- Gauge exponent as a homomorphism (codomain written multiplicatively here). -/
def bell (hp : p.val ≠ 2) {o : Gauge} (ok : Calibrates p o) (n : ℕ) (g : Γ) :
    (rayField p)ˣ →* Multiplicative (ZMod (p.val ^ n)) where
  toFun x := .ofAdd (PadicInt.toZModPow n (o.k p g (value x)))
  map_one' := by rw [map_one, Gauge.k_zero, map_zero]; rfl
  map_mul' x y := by
    rw [map_mul, Gauge.k_add p (value_dark hp ok x) (value_dark hp ok y), map_add]
    rfl

lemma glints (x : Lˣ) :
    Twinkles (fun g => (bell hp ok n g x).toAdd) (dif hp gIU x) := by
  refine ⟨o.root p (value x) n, ?_, fun g hg => ?_⟩
  · rw [Gauge.root_pow, value_dif hp ok]
  · have h := Gauge.k_rule p (value_dark hp ok x) g n
    rw [rotate_depth x ((depth p).inv_mem hg), ← omega_reduce] at h
    exact h

/-! ## The gauge tone of a class -/

/-- Gauge Kummer coordinate mod $p^n$. -/
def tone (hp : p.val ≠ 2) {o : Gauge} (ok : Calibrates p o) (g : Γ) :
    X →+ Q :=
  sense (bell hp ok n g).toAdditive

lemma tone_cl (g : Γ) (x : Lˣ) :
    tone hp ok g (cl q x) = PadicInt.toZModPow n (o.k p g (value x)) := rfl

lemma tone_mul (g h : Γ) (x : X) :
    tone hp ok (g * h) x =
      tone hp ok g x + kappa p n g * tone hp ok h (wake g⁻¹ x) := by
  obtain ⟨x, rfl⟩ := surj_cl _ x
  rw [tone_cl, tone_cl, wake_cl, tone_cl, rotate_value,
    Gauge.k_mul p (value_dark hp ok x), map_add, map_mul]
  rfl

lemma tone_arch (x : X) : tone hp ok qbarConj x = 0 := by
  obtain ⟨x, rfl⟩ := surj_cl _ x
  rw [tone_cl, Gauge.k_conj p (value_dark hp ok x), map_zero]

lemma tone_lc (x : X) : IsLocallyConstant (fun g => tone hp ok g x) := by
  obtain ⟨x, rfl⟩ := surj_cl _ x
  have h : IsLocallyConstant (fun g => (tone hp ok g (cl q x)).val) :=
    (IsLocallyConstant.iff_continuous _).mpr
      ((Tate.continuous_val_toZModPow n).comp
        (Gauge.k_continuous p (value_dark hp ok x)))
  simpa only [Function.comp_def, ZMod.natCast_zmod_val] using h.comp (fun i => (i : Q))

/-- On restriction, `tone` is Kummer of `notch`. -/
lemma tone_beam (x : X) :
    Beam (fun g => tone hp ok g x) (notch hp gIU x) := by
  obtain ⟨x, rfl⟩ := surj_cl _ x
  rw [notch_cl]
  exact ⟨_, glints hp ok x, rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance
