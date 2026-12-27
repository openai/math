module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.HodgeJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule.Levels
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule.Expansion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ACrisLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
Period jets and Kummer paths.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule

open Common Common.Hodge Finset

variable (p : Nat.Primes) (t : ℕ)

/-- Period jet ring through degree t. -/
abbrev J := Jet p (t+1)

/-- Fontaine's t in the jet ring. -/
def τ : J p t := algebraMap _ _ (BDRPlus.t p)

lemma τ_eq : τ p t = algebraMap _ _ (BDRPlus.t p) := by rfl

/-- ℚ action. -/
def ration : ℚ →+* J p t :=
  (algebraMap ℚ_[p] _).comp (algebraMap ℚ ℚ_[p])

lemma ration_eq (r : ℚ) : ration p t r = algebraMap _ _ (r : ℚ_[p]) := by rfl

lemma nat_u : NatUnits (J p t) := natUnits ℚ_[p]

variable {p t}

lemma θτ : Jet.θ (τ p t) = 0 := by rw [τ_eq, Jet.θ_algebraMap, BDRPlus.θ_t]

lemma nil {x : J p t} (hx : Jet.θ x = 0) : x ^ (t+1) = 0 := by
  obtain ⟨x,rfl⟩ := Jet.surjective _ _ x
  rw [Jet.θ_algebraMap] at hx
  rw [← map_pow, Jet.eq_zero]
  exact pow_dvd_pow_of_dvd ((Jet.t_dvd_iff _).mpr hx) _

lemma unit {x : J p t} (hx : Jet.θ x ≠ 0) : IsUnit x := by
  obtain ⟨x,rfl⟩ := Jet.surjective _ _ x
  rw [Jet.θ_algebraMap] at hx
  exact ((BDRPlus.isUnit_iff _).mpr hx).map _

lemma θ_smul_zero {x : J p t} (hx : Jet.θ x = 0) (c : ℚ_[p]) :
    Jet.θ (c • x) = 0 := by rw [Algebra.smul_def, map_mul, hx, mul_zero]

lemma θ_exp {x : J p t} (hx : Jet.θ x = 0) : Jet.θ (expJet t x) = 1 :=
  (map_expJet (nat_u p t) Jet.θ.toRingHom x).trans
    (by change expJet t (Jet.θ x) = _; rw [hx, expJet_zero])

lemma log_mul {x y : J p t} (hx : Jet.θ x = 1) (hy : Jet.θ y = 1) :
    logJet (t+1) (x*y) = logJet (t+1) x + logJet (t+1) y := by
  apply logJet_mul (nat_u p t) <;> apply nil <;> simp [hx, hy]

lemma log_prod {ι : Type*} (s : Finset ι) (f : ι → J p t)
    (h : ∀ i ∈ s, Jet.θ (f i) = 1) :
    logJet (t+1) (∏ i ∈ s, f i) = ∑ i ∈ s, logJet (t+1) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs := fun i (hi : i ∈ s) => h i (mem_insert_of_mem hi)
    rw [prod_insert ha, sum_insert ha, log_mul (h a (mem_insert_self ..))
      (by rw [map_prod]; exact prod_eq_one hs), ih hs]

private lemma log_zero {x : J p t} (hx : Jet.θ x = 1) (h : logJet (t+1) x = 0) : x = 1 := by
  have d := dvd_logJet_sub (show 2 ≤ t+2 by omega) x
  rw [logJet_eq (m := t+1) (by omega) (nil (by simp [hx])), h, logJet_two] at d
  obtain ⟨v, hv⟩ := d
  have u : IsUnit (1 + (x-1) * v) := unit (by simp [hx])
  apply u.mul_left_cancel
  linear_combination -hv

private lemma roots_eq {x y : J p t} (N : ℕ) (hN : N ≠ 0)
    (hx : Jet.θ (x ^ N) = 1) (hθ : Jet.θ x = Jet.θ y)
    (hl : logJet (t+1) (x ^ N) = logJet (t+1) (y ^ N)) :
    x = y := by
  have ne : Jet.θ x ≠ 0 := by
    intro e
    rw [map_pow, e, zero_pow hN] at hx
    exact zero_ne_one hx
  obtain ⟨v,rfl⟩ := (unit ne).dvd (a := y)
  have hv : Jet.θ v = 1 := by
    rw [map_mul] at hθ
    exact mul_left_cancel₀ ne (by rw [← hθ, mul_one])
  rw [mul_pow, log_mul hx (by simp [hv]), left_eq_add, logJet_pow (nat_u p t)
    (nil (by simp [hv]))] at hl
  rw [log_zero hv ((nat_u p t N hN).mul_left_cancel (by rw [hl, mul_zero])), mul_one]

/-! ## Galois, roots and embedding -/

variable (p)

/-- Cyclotomic argument as a Qp number. -/
def arg (g : ΓQ) : ℚ_[p] := (cyc ℚ p g).val

lemma arg_eq (g : ΓQ) : arg p g = ((cyc ℚ p g).val : ℚ_[p]) := by rfl

lemma arg_mul (g h : ΓQ) : arg p (g * h) = arg p g * arg p h := by simp [arg]

lemma arg_norm (g : ΓQ) : ‖arg p g‖ = 1 := by simp [arg]

lemma eps_cyc (n : ℕ) (g : ΓQ) :
    eps p n (cyc ℚ p g).val = g (bettiRoot (p.val ^ n)) := by
  rw [eps_def, cyc_toZModPow]
  have h := bettiRoot_primitive (pow_ne_zero n p.prop.ne_zero)
  exact (cycMod_spec _ h.pow_eq_one).symm

variable {p}

/-- Abbreviation taking a local g to its global restriction. -/
abbrev glob (g : Gp p) : ΓQ := (ratPlace p).loc g

lemma glob_cyc (g : Gp p) : cyc ℚ p (glob g) = cyc ℚ_[p] p g := cyc_loc (ratPlace p) p g

/-- Local action. -/
def σ (t : ℕ) (g : Gp p) : J p t →ₐ[ℚ_[p]] J p t :=
  MulSemiringAction.toAlgHom _ _ g

lemma σ_eq (g : Gp p) (x : J p t) : σ t g x = g • x := by rfl

lemma continuous_σ (t : ℕ) (g : Gp p) : Continuous (σ t g) :=
  continuous_const_smul g

lemma στ (g : Gp p) :
    σ t g (τ p t) = arg p (glob g) • τ p t := by
  rw [σ_eq, τ_eq, ← Jet.algebraMap_smul, BDRPlus.smul_t, arg_eq, glob_cyc, algebraMap.smul]
  exact (algebraMap_smul ℚ_[p] _ _).symm

@[expose] def emb (p : Nat.Primes) (t : ℕ) : Ω →+* J p t :=
  (algebraMap (PadicAlgCl p) _).comp (ratPlace p).prolong.toRingHom

private lemma σ_cl (g : Gp p) (x : PadicAlgCl p) :
    σ t g (algebraMap _ _ x) = algebraMap _ _ (g x) := by
  rw [σ_eq, IsScalarTower.algebraMap_apply _ (BDRPlus p),
    ← Jet.algebraMap_smul, IsScalarTower.algebraMap_apply (PadicAlgCl p) (BDRPlus p) (J p t) (g x)]
  congr 1
  apply BDRPlus.inj p
  rw [BDRPlus.algebraMap_smul, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply, BDR.smul_algebraMap]

lemma σ_emb (g : Gp p) (x : Ω) :
    σ t g (emb p t x) = emb p t (glob g x) := by
  change σ _ _ (algebraMap (PadicAlgCl p) (J p t) ((ratPlace p).prolong x)) =
    algebraMap (PadicAlgCl p) (J p t) ((ratPlace p).prolong _)
  rw [σ_cl]
  exact congrArg (algebraMap (PadicAlgCl p) (J p t)) (GalAbs.restrict_apply (ratPlace p).prolong g x).symm

def embC (p : Nat.Primes) : Ω →+* Cp p :=
  (algebraMap (PadicAlgCl p) _).comp (ratPlace p).prolong.toRingHom

lemma θ_emb (x : Ω) : Jet.θ (emb p t x) = embC p x :=
  Jet.θ.commutes ((ratPlace p).prolong x)

/-! ## Teichmüller paths -/

private lemma exists_path {ζ} (h : Good ζ) :
    ∃ w : TiltInt p, ∀ n, Tilt.coord n w.val = embC p (path p ζ n) := by
  obtain ⟨w,hw⟩ := Tilt.exists_coord (fun n => embC p (path p ζ n))
    (fun n => by rw [← map_pow, path_next p h])
  refine ⟨⟨w, ?_⟩, hw⟩
  change ‖w‖ ≤ 1
  rw [← Tilt.norm_sharp, Tilt.sharp, hw, path_zero p h, map_sub, map_one, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_one, norm_neg, h.norm,
    max_self])

open Classical in
private def lift (p : Nat.Primes) (ζ : Ω) : TiltInt p :=
  if h : Good ζ then (exists_path h).choose else 0

private lemma lift_coord {ζ} (h : Good ζ) (n : ℕ) :
    Tilt.coord n (lift p ζ).val = embC p (path p ζ n) := by
  rw [lift, _root_.dite_eq_left h]
  exact (exists_path h).choose_spec n

private lemma eps_coord (a : ℤ_[p]) (n : ℕ) :
    Tilt.coord n (epsPow p a).val = embC p (eps p n a) := by
  rw [epsPow_coord, eps_def, map_pow, zetaPow, map_pow]
  rfl

private lemma smul_C (x : Ω) (g : Gp p) :
    g • embC p x = embC p (glob g x) := by
  rw [← θ_emb (t := 0), ← Jet.θ_smul, ← σ_eq, σ_emb, θ_emb]

private lemma smul_lift {ζ} (h : Good ζ) (g : Gp p) :
    g • lift p ζ = lift p (glob g ζ) * epsPow p (kum p (glob g) (glob g ζ)) := by
  refine Subtype.ext (Tilt.ext fun n => ?_)
  change Tilt.coord n (g • (lift p ζ).val) =
    Tilt.coord n ((lift p (glob g ζ)).val * (epsPow p _).val)
  rw [map_mul, Tilt.coord_smul, lift_coord h, lift_coord (h.map _), eps_coord,
    ← map_mul, ← kum_rule p (h.map _) (glob g), smul_C]
  rw [show (glob g)⁻¹ (glob g ζ) = ζ from (glob g).symm_apply_apply _]

private lemma prod_lift {ζ} (h : Good ζ) :
    ∏ ξ ∈ kids p ζ, lift p ξ = lift p ζ := by
  refine Subtype.ext (Tilt.ext fun n => ?_)
  rw [lift_coord h, ← prod_path p p h, map_prod]
  let f : TiltInt p →* Tilt p := ⟨⟨Subtype.val,rfl⟩,fun _ _ => rfl⟩
  change Tilt.coord n (f _) = _
  rw [map_prod, map_prod]
  exact prod_congr rfl fun ξ hξ => lift_coord (h.kid p hξ) _

private def teich (t : ℕ) : TiltInt p →* J p t :=
  (algebraMap (AInf p) _).toMonoidHom.comp AInf.teich.toMonoidHom

private lemma norm_teich (w : TiltInt p) : ‖teich t w‖ ≤ 1 := Jet.norm_ainf_le _ _

private lemma teich_bd (w : TiltInt p) :
    teich t w = algebraMap (BDRPlus p) (J p t)
      (algebraMap (AInf p) _ (AInf.teich w)) :=
  IsScalarTower.algebraMap_apply _ _ _ _

private lemma σ_teich (g : Gp p) (w : TiltInt p) :
    σ t g (teich t w) = teich t (g • w) := by
  rw [teich_bd, teich_bd, σ_eq, ← Jet.algebraMap_smul, BDRPlus.smul_ainf, AInf.teich_smul]

private lemma θ_teich (w : TiltInt p) :
    Jet.θ (teich t w) = Tilt.coord 0 w.val := by
  rw [teich_bd, Jet.θ_algebraMap, BDRPlus.θ_teich, TiltInt.coe_sharp]

def twist (t : ℕ) (a : ℤ_[p]) : J p t := teich t (epsPow p a)

lemma θ_twist (a : ℤ_[p]) : Jet.θ (twist t a) = 1 := by
  rw [twist, θ_teich, epsPow_coord, zetaPow_zero_left, map_one]

lemma log_twist (a : ℤ_[p]) :
    logJet (t+1) (twist t a) = (a : ℚ_[p]) • τ p t := by
  rw [twist, teich_bd, ← map_logJet (natUnits ℚ_[p]), τ_eq]
  have h := BDRPlus.log_spec (BDRPlus.θ_uPow p a) (t+1)
  rw [BDRPlus.log_uPow, ← BDRPlus.span_t, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, ← Jet.eq_zero, map_sub, algebraMap.smul, sub_eq_zero,
    ← algebraMap_smul ℚ_[p]] at h
  exact h.symm

/-- Denominator used against the cyclotomic numerator. -/
def den (p : Nat.Primes) (t : ℕ) (ζ : Ω) : J p t := teich t (lift p ζ)

variable {ζ : Ω}

lemma θ_den (h : Good ζ) :
    Jet.θ (den p t ζ) = 1 - embC p ζ := by
  rw [den, θ_teich, lift_coord h, path_zero p h, map_sub, map_one]

lemma ne_θ_den (h : Good ζ) : Jet.θ (den p t ζ) ≠ 0 := by
  rw [θ_den h, ← map_one (embC p)]
  exact sub_ne_zero.mpr ((embC p).injective.ne h.ne_one.symm)

lemma den_unit (h : Good ζ) : IsUnit (den p t ζ) := unit (ne_θ_den h)

lemma σ_den (h : Good ζ) (g : Gp p) :
    σ t g (den p t ζ) =
      den p t (glob g ζ) * twist t (kum p (glob g) (glob g ζ)) := by
  rw [den, σ_teich, smul_lift h, map_mul]
  rfl

lemma prod_den (h : Good ζ) :
    ∏ ξ ∈ kids p ζ, den p t ξ = den p t ζ := by
  unfold den
  rw [← map_prod, prod_lift h]

private lemma den_step (h : Good ζ) {ξ} (hξ : ξ ∈ kids p ζ) :
    ‖Ring.inverse (den p t ξ)‖ ≤ ‖Ring.inverse (den p t ζ)‖ := by
  classical
  let e := ∏ β ∈ (kids p ζ).erase ξ, den p t β
  have he : den p t ξ * e = den p t ζ :=
    (mul_prod_erase _ _ hξ).trans (prod_den h)
  have ne : ‖e‖ ≤ 1 :=
    (Finset.norm_prod_le ..).trans (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_teich _))
  have eq : Ring.inverse (den p t ξ) = e * Ring.inverse (den p t ζ) := by
    have u : IsUnit (den p t ξ) := den_unit (h.kid p hξ)
    apply u.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ u, ← mul_assoc, he, Ring.mul_inverse_cancel _ (den_unit h)]
  rw [eq]
  exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) ne)

lemma den_bound (p : Nat.Primes) (t : ℕ) (d : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 1 ≤ n → ∀ ζ ∈ level (tower p d n),
      ‖Ring.inverse (den p t ζ)‖ ≤ C := by
  refine ⟨∑ ζ ∈ level (tower p d 1), ‖Ring.inverse (den p t ζ)‖, by positivity, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact fun ζ hζ => single_le_sum (fun x _ => norm_nonneg (Ring.inverse (den p t x))) hζ
  | succ n hn ih =>
    intro ξ hξ
    have h := (down hn).mp hξ
    exact (den_step (good (high hn) h) ((kids_iff p).mpr rfl)).trans (ih _ h)

/-! ## The exponential and its bound -/

def scale (p : Nat.Primes) (t N : ℕ) : J p t :=
  (N : ℚ_[p])⁻¹ • τ p t

lemma θ_scale (N : ℕ) : Jet.θ (scale p t N) = 0 := θ_smul_zero θτ _

lemma scale_cancel {N : ℕ} (hn : N ≠ 0) : N * scale p t N = τ p t := by
  rw [scale, Algebra.smul_def, ← map_natCast (algebraMap ℚ_[p] (J p t)) N,
    ← mul_assoc, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), map_one, one_mul]

/-- exp(a τ/N). -/
def ex (t N : ℕ) (a : ℚ_[p]) : J p t :=
  expJet t (a • scale p t N)

lemma ex_eq (N : ℕ) (a : ℚ_[p]) :
    ex t N a = expJet t (a • scale p t N) := by rfl

lemma ex_zero (N : ℕ) : ex t N (0 : ℚ_[p]) = 1 := by rw [ex_eq, zero_smul, expJet_zero]

lemma θ_ex (N : ℕ) (a : ℚ_[p]) : Jet.θ (ex t N a) = 1 :=
  θ_exp (θ_smul_zero (θ_scale N) _)

lemma σ_ex (g : Gp p) (N : ℕ) (a : ℚ_[p]) :
    σ t g (ex t N a) = ex t N (arg p (glob g) * a) := by
  have m (x : J p t) : σ t g (expJet t x) = expJet t (σ t g x) :=
    map_expJet (nat_u p t) (σ t g).toRingHom x
  rw [ex_eq, m, ex_eq, scale, map_smul, map_smul, στ, mul_smul,
    smul_comm _ (arg _ _), smul_comm a (arg _ _)]

lemma ex_old (N : ℕ) (a : ℚ_[p]) :
    ex t (N * p.val) a = ex t N (a * (p.val : ℚ_[p])⁻¹) := by
  rw [ex_eq, ex_eq, scale, scale, Nat.cast_mul, mul_inv_rev, mul_smul, ← mul_smul a]

lemma ex_next (N : ℕ) (a : ℚ_[p]) :
    ex t (N * p.val) a ^ p.val = ex t N a := by
  rw [ex_old, ex_eq, ex_eq, expJet_pow (ration p t) (nil (θ_smul_zero (θ_scale _) _)),
    ← map_natCast (algebraMap ℚ_[p] (J p t)) p.val, ← Algebra.smul_def, ← mul_smul,
    mul_left_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr p.prop.ne_zero), mul_one]

private lemma ex_pow {N : ℕ} (hn : N ≠ 0) (a : ℚ_[p]) :
    ex t N a ^ N = expJet t (a • τ p t) := by
  rw [ex_eq, expJet_pow (ration p t) (nil (θ_smul_zero (θ_scale _) _)),
    mul_smul_comm, scale_cancel hn]

private lemma sharp_bound {N : ℕ} (hn : N ≠ 0) (g : ΓQ) :
    ‖emb p t (g (bettiRoot N)) * ex t N (arg p g)‖ ≤ 1 := by
  let a := (cyc ℚ p g).val
  obtain ⟨y, hy⟩ := Tilt.exists_coord (fun n => embC p (g (bettiRoot (N * p.val ^ n))))
    (fun n => by rw [pow_succ, ← mul_assoc, ← map_pow, ← map_pow,
      bettiRoot_mul_pow _ _ p.prop.ne_zero])
  have eq : y ^ N = (epsPow p a).val := by
    refine Tilt.ext fun n => ?_
    rw [map_pow, hy, eps_coord, eps_cyc, ← map_pow, ← map_pow, Nat.mul_comm,
      bettiRoot_mul_pow _ _ hn]
  have norm : ‖y‖ ≤ 1 := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one hn, ← norm_pow, eq, one_pow]
    exact (epsPow p a).property
  let w : TiltInt p := ⟨y,norm⟩
  have hw : w ^ N = epsPow p a := Subtype.ext eq
  suffices emb p t (g (bettiRoot N)) * ex t N (arg p g) = teich t w by
    rw [this]
    exact norm_teich _
  have vp : teich t w ^ N = twist t a := by rw [← map_pow, hw]; rfl
  symm
  refine roots_eq _ hn (by rw [vp, θ_twist]) ?_ ?_
  · rw [θ_teich, map_mul, θ_emb, θ_ex, mul_one]
    simpa using hy 0
  · rw [vp, log_twist, mul_pow, ← map_pow, ← map_pow,
      (bettiRoot_primitive hn).pow_eq_one, map_one, map_one, one_mul, ex_pow hn,
      log_expJet (ration p t) (nil (θ_smul_zero θτ _))]
    rfl

lemma ex_bound (p : Nat.Primes) (t : ℕ) (d : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (g : ΓQ) (ζ : Ω),
      g (bettiRoot (tower p d n)) = ζ ^ p.val →
      ‖emb p t ζ * ex t (tower p d (n+1)) (arg p g)‖ ≤ C := by
  refine ⟨∑ β ∈ kids p 1, ‖emb p t β‖, by positivity, fun n g ζ h => ?_⟩
  let ξ := g (bettiRoot (tower p d (n+1)))
  have ne : ξ ≠ 0 := (map_ne_zero g).mpr ((bettiRoot_primitive pos.ne').ne_zero
    pos.ne')
  have hβ : ζ / ξ ∈ kids p 1 := by
    rw [kids_iff, div_pow, div_eq_one_iff_eq (pow_ne_zero _ ne)]
    exact h.symm.trans (root_next n g).symm
  rw [← div_mul_cancel₀ ζ ne, map_mul, mul_assoc]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (sharp_bound pos.ne' g)).trans (single_le_sum (fun β _ => norm_nonneg (emb p t β)) hβ))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule
