module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings.Correction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings.Yamamoto
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Character
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Accessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Cyclo

/-!
# The conductor-one rank-one factor

Convert χ.geo to additive notation with `CFT.QZ.e`, and take **minus** the
local invariant (uniformizer to geometric Frobenius). Use the additive
character with negative sign at finite places.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section
namespace BSD.P8.Bearings

open Common Br CFT

variable {p : Nat.Primes} (χ : DirichletCharacter ℂ p)

private lemma log_exists : ∃ ψ : (ZMod p)ˣ →* CFT.QZ, ∀ x,
    CFT.QZ.e (ψ x) = χ ((x⁻¹ : (ZMod p)ˣ) : ZMod p) := by
  let f : (ZMod p)ˣ →* ℂ := ⟨⟨fun x => χ ((x⁻¹ : (ZMod p)ˣ) : ZMod p), by simp⟩, (by
      intros; dsimp only; rw [mul_inv,Units.val_mul,map_mul])⟩
  exact CFT.QZ.lift_hom f (fun x => ⟨_,Nat.card_pos,
    by rw [←map_pow,pow_card_eq_one',map_one]⟩)

private def log := (log_exists χ).choose

private def logChar : Br.Char ℚ where
  hom := (log χ).comp (cycMod ℚ p)
  open_ker := Subgroup.isOpen_mono
    (fun _ hg => (congrArg (log χ) hg).trans (map_one _)) (cycMod_open_ker ℚ p)

private lemma exp_log (g : GalAbs ℚ) :
    CFT.QZ.e ((logChar χ).hom g) = χ.geo g :=
  (log_exists χ).choose_spec _

private abbrev vp := Place.finite (ratPlace p)
private abbrev localChar : Br.Char ℚ_[p] := (logChar χ).atPlace vp

/-- Local character at p via geometric reciprocity. -/
public def eta : ℚ_[p]ˣ →* ℂ :=
  ⟨⟨fun x => CFT.QZ.e (.ofAdd (- invariant ℚ_[p] ((localChar χ).symbol x))), by simp [Char.symbol_one]⟩,
    (fun x y => by
      dsimp only
      rw [Char.symbol_mul,map_add, neg_add,← map_mul]
      rfl)⟩

private lemma eta_p {π : ℚ_[p]ˣ} (hp : (π : ℚ_[p]) = p.val) : eta χ π = 1 := by
  let x : ℚˣ := Units.mk0 p.val (Nat.cast_ne_zero.mpr p.property.ne_zero)
  have hx v : (inclUnit v x : v.Completion) = p.val := map_natCast (algebraMap ℚ _) _
  let a := Place.finite (ratPlace p)
  let y (v : Place ℚ) := invariant v.Completion (loc v ((logChar χ).symbol x))
  have z (v : Place ℚ) (ha : v ≠ a) : y v = 0 := by
    cases v with
    | finite v =>
      have hv : ¬ v.p.val ∣ p.val := fun d => ha (congrArg Place.finite
        (Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.property p.property).mp d)))
      have ur : v.inertia ≤ (logChar χ).hom.ker := fun g hg =>
        CFT.QZ.inj ((exp_log χ g).trans
          ((χ.geo_inertia v hv hg).trans (map_one _).symm))
      unfold y
      rw [loc_symbol]
      refine (frob_formula (logChar χ) v ur _).trans ?_
      rw [(norm_iff v _ 0).mp ?_,zero_smul]
      rw [v.localDegree_rat,pow_one,neg_zero,zpow_zero]
      erw [hx]
      exact Padic.norm_natCast_eq_one_iff.mpr (v.p.property.coprime_iff_not_dvd.mpr hv)
    | infinite v =>
      -- As in CycloImpl.
      let : NontriviallyNormedField (Place.infinite v).Completion :=
        inferInstanceAs (NontriviallyNormedField ℝ)
      let z : v.Completionˣ :=
        (Units.mk0 (Real.sqrt p.val) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr p.property.pos)).ne')
      have eq : inclUnit (.infinite v) x = z^2 :=
        Units.ext ((hx _).trans (Real.sq_sqrt (Nat.cast_nonneg _)).symm)
      unfold y
      rw [loc_symbol,eq,Char.symbol_pow,map_nsmul]
      exact (_root_.ite_eq_left v.localDegree_rat).mp (((invariant_arch v).2 _).mp ⟨_,rfl⟩)
  have e : y a = 0 := (finsum_eq_single y a z).symm.trans
    ((exact_global _ (loc_finite _)).mp ⟨_,fun _ => rfl⟩)
  unfold y at e
  rw [loc_symbol,show inclUnit a x = π from Units.ext ((hx _).trans hp.symm)] at e
  change invariant ℚ_[p] ((localChar χ).symbol π) = 0 at e
  change CFT.QZ.e (.ofAdd (- invariant ℚ_[p] ((localChar χ).symbol π))) = 1
  rw [e,neg_zero]
  exact map_one _

public abbrev embed : ℤ_[p]ˣ →* ℚ_[p]ˣ :=
  Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom

private lemma exact_cyc (m : ℕ) [NeZero m] (e : m = p.val^1)
    (ψ : (ZMod m)ˣ →* CFT.QZ)
    (h : ∀ g, (localChar χ).hom g = ψ (cycMod ℚ_[p] m g)) :
    ∃ r : ℤ_[p] →+* ZMod m, ∀ x : ℤ_[p]ˣ,
      invariant ℚ_[p] ((localChar χ).symbol (embed x)) =
        -(ψ (Units.map r.toMonoidHom x)).toAdd := by
  subst m
  refine ⟨PadicInt.toZModPow 1, fun x => ?_⟩
  have eq := inv_symbol_cycMod (localChar χ) ψ h (embed x) x (by rw [Algebra.norm_self]; rfl)
  rw [bhn_eq] at eq
  exact eq

private lemma eta_unit :
    ∃ r : ℤ_[p] →+* ZMod p, ∀ x : ℤ_[p]ˣ, (eta χ (embed x))⁻¹ = χ (r x) := by
  have h : ∀ g, (localChar χ).hom g = log χ (cycMod ℚ_[p] p g) :=
    fun g => congrArg (log χ) (cycMod_galRestrict p (vp.prolong) g)
  obtain ⟨r,hr⟩ := exact_cyc χ p (pow_one _).symm (log χ) h
  refine ⟨r,fun x => ?_⟩
  let y := Units.map r.toMonoidHom x
  change (CFT.QZ.e (.ofAdd (- invariant ℚ_[p] ((localChar χ).symbol (embed x)))))⁻¹ = χ y
  rw [hr,neg_neg]
  have e : CFT.QZ.e (log χ y) = χ ((y⁻¹ : (ZMod p)ˣ) : ZMod p) :=
    (log_exists χ).choose_spec _
  apply inv_eq_of_mul_eq_one_left
  rw [show Multiplicative.ofAdd (log χ (Units.map r.toMonoidHom x)).toAdd = log χ y from rfl,
    e, ←map_mul]
  rw [←Units.val_mul, mul_inv_cancel,Units.val_one,map_one]

@[expose] public section

def liftUnit (x : ZMod p) (hx : x ≠ 0) : ℤ_[p]ˣ :=
  IsUnit.unit (a := (x.val : ℤ_[p])) <| by
    apply PadicInt.isUnit_iff.mpr
    change ‖algebraMap ℤ_[p] ℚ_[p] (x.val : ℤ_[p])‖ = _
    rw [map_natCast,Padic.norm_natCast_eq_one_iff]
    exact ((ZMod.isUnit_iff_coprime ..).mp (by rw [ZMod.natCast_zmod_val]; exact isUnit_iff_ne_zero.mpr hx)).symm

lemma eta_lift (x : ZMod p) (hx : x ≠ 0) : (eta χ (embed (liftUnit x hx)))⁻¹ = χ x := by
  obtain ⟨r,hr⟩ := eta_unit χ
  rw [hr,liftUnit,IsUnit.unit_spec,map_natCast,ZMod.natCast_zmod_val]

def First :=
  (∀ (x : ℤ_[p]ˣ) (a : ℤ_[p]), x.val = 1 + p.val * a → eta χ (embed x) = 1) ∧
    ∃ x, eta χ (embed x) ≠ 1

lemma conductor_one (h : χ ≠ 1) : First χ := by
  constructor
  · intro x a e
    obtain ⟨r,hr⟩ := eta_unit χ
    rw [← inv_eq_one,hr,e,map_add,map_one,map_mul,map_natCast,ZMod.natCast_self,
      zero_mul,add_zero,map_one]
  · by_contra! c
    apply h
    ext x
    rw [←eta_lift χ _ x.ne_zero,c, inv_one,MulChar.one_apply_coe]

/-- Rank-one factor for the conductor-one case. -/
def gauss : ℂ :=
  eta χ (Units.mk0 p.val (Nat.cast_ne_zero.mpr p.property.ne_zero)) *
    (∑ x : ZMod p, if hx : x = 0 then 0
      else (eta χ (embed (liftUnit x hx)))⁻¹ * ZMod.stdAddChar (-x)) /
    Real.sqrt p.val

lemma gauss_eq : gauss χ = H χ / Real.sqrt p.val := by
  rw [gauss, eta_p χ rfl, one_mul, H]
  refine congrArg (· / (Real.sqrt p.val : ℂ)) (Finset.sum_congr rfl fun x _ => ?_)
  split
  · subst x
    rw [MulChar.map_zero,zero_mul]
  · rw [eta_lift]

lemma gauss_sq : gauss χ ^ 2 = U χ := by
  rw [gauss_eq,minus,div_pow,mul_pow,← map_pow,neg_one_sq,map_one,one_mul,
    ← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast,U]

/-!
## The infinite factor

Sign twist on an induced weight-one Hodge block (in either order convention).
-/

/-- The real parameter is unchanged by tensoring with χ. To see this one
conjugates each induced block: here for any involution as conjugation, the
character scales the j-generator, leaving the complex generator diagonal
alone. -/
def SameBlock := ∀ g : GalAbs ℚ, g^2 = 1 →
    ∃ e : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ),
      (∀ z w : ℂ, ∀ v : ℂ × ℂ, e (z*v.1,w*v.2) = (z*(e v).1,w*(e v).2)) ∧
      ∀ v : ℂ × ℂ, e (-v.2,v.1) = χ.geo g • (-(e v).2,(e v).1)

lemma same_block : SameBlock χ := by
  intro g hg
  let c := χ.geo g
  have b : c*c = 1 := by rw [← sq,←map_pow,hg,map_one]
  let e : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) := {
    toFun v := (v.1,c*v.2)
    invFun v := (v.1,c*v.2)
    left_inv v := Prod.ext rfl (by dsimp;rw [←mul_assoc,b,one_mul])
    right_inv v := Prod.ext rfl (by dsimp;rw [←mul_assoc,b,one_mul])
    map_add' x y := Prod.ext rfl (mul_add ..)
    map_smul' x y := Prod.ext rfl (mul_left_comm ..) }
  exact ⟨e, fun _ _ _ => Prod.ext rfl (mul_left_comm ..), fun v =>
    Prod.ext (by change -_ = c*(-(c*_)); rw [mul_neg, ←mul_assoc,b,one_mul]) rfl⟩

end
end BSD.P8.Bearings

end

/-!
# Comparing functional equations

`RelativeFE` specifies the hypothesis, including epsilon rules in ratio form:
* unramified twist of a Weil representation;
* twisting an unramified determinant-one representation by a character;
* conductor-one rank-one factor;
* monodromy correction;
* sign twist preserving blocks at infinity.

`Charts` and `Ready` express the conditions for invoking the rules at the
parameters we want. We prove these and compute the resulting ratios.
-/

@[expose] public noncomputable section
namespace BSD.P8.Bearings

open Common Module MeasureTheory

attribute [local instance] padicComplex acAlg

abbrev MapSet (A) := ∀ p, Seed A p

variable {A : AV ℚ} {p q : Nat.Primes}

/-- Weil–Deligne parameter of Tate: generators are inertia (w) and chosen
geometric Frobenius (fro). The relation uses conjugation by the inverse
(`fi`). Also keeping Artin conductor. -/
structure Charts (s : Seed A p) : Prop where
  det : LinearMap.det (fro A p) ≠ 0
  fw (g) : s.w g * fro A p = fro A p * s.w (fi p g)
  opens : IsOpen (s.w.ker : Set (IGroup p))
  wn (g) : Commute (s.w g) s.N
  fn : s.N * fro A p = (p.val : ℂ) • (fro A p * s.N)
  read (g : IGroup p) : tau A p g = s.w g * (1 + s.T g • s.N)
  area : IntegrableOn s.fee (Set.Ioi (-1)) ∧
    (∫ r in Set.Ioi (-1 : ℝ), s.fee r) = (s.artin : ℝ)

variable (s : MapSet A) (χ : DirichletCharacter ℂ q)

/-- Away: local ratios at other primes. -/
def other (p) :=
  if p = q then 1 else
    phase (χ.geo (geom p) ^ (s p).artin *
      ((s p).correction χ.geo / (s p).correction 1))

def ratio :=
  (∏ᶠ p, other s χ p) *
  phase (gauss χ ^ finrank ℂ (V A q) *
    ((s q).correction χ.geo / (s q).correction 1))

structure Ready : Prop where
  charts (p : Nat.Primes) : Charts (s p)
  flat (g) : (s q).w g = 1
  normalized : LinearMap.det ((Real.sqrt q.val : ℂ) • fro A q) = 1
  first : First χ
  away (p : Nat.Primes) : p ≠ q → Unram p χ.geo
  support : Function.HasFiniteMulSupport (other s χ)
  arch : SameBlock χ

variable (A)

/-- Functional equations with ratios given by the epsilon rules, in
the cases in which we'll need these. -/
def RelativeFE {m : ℕ} (D : Dial q m) :=
  Plain A q →
    ∀ t : MapSet A, ∃ ω : ℂ, ω ≠ 0 ∧ Reflects A.euler.L ω ∧
      ∀ j, D.twist j ≠ 1 → Ready t (D.twist j) →
        Reflects (twisted A (D.twist j)).L (ω * ratio t (D.twist j))

variable {A}

lemma cargo (A p) : LinearMap.det (fro A p) = ((p.val : ℂ)^A.dim)⁻¹ :=
  determinant_geo A (auxPrime_ne (ratPlace p))

lemma charts (x : Seed A p) : Charts x := by
  refine ⟨?_,x.fw,x.open_kernel,x.wn,x.fn,x.read,x.exact_area⟩
  rw [cargo]
  exact inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero))

lemma separate (h : p ≠ q) : ¬ p.val ∣ q.val :=
  (Nat.prime_dvd_prime_iff_eq p.2 q.2).not.mpr (distinct h)

lemma parks (h : p ≠ q) : Unram p χ.geo :=
  MonoidHom.ext fun g => χ.geo_inertia (ratPlace p) (separate h) ⟨_,g.2,rfl⟩

lemma unload (p) : other s χ p = χ (slot A q p) := by
  unfold other slot pack
  split
  · simp
  · rename_i h
    have c : χ.geo (geom p) = χ p.val :=
      χ.geo_geomFrob (ratPlace p) (separate h)
    rw [(s p).unram (parks χ h), ←pow_add, ← (s p).amount, c, Nat.cast_pow, map_pow]
    apply phase_same
    rw [norm_pow,norm_chi χ ((ZMod.natCast_eq_zero_iff ..).not.mpr (separate (Ne.symm h))),one_pow]

lemma unfold_M : (∏ᶠ p, other s χ p) = χ (M A q) := by
  simp_rw [unload]
  exact (map_finprod (χ.toMonoidHom.comp (Nat.castRingHom _).toMonoidHom) (bays A q)).symm

lemma ready (hp : Plain A q) (h : χ ≠ 1) : Ready s χ := by
  refine ⟨fun _ => charts _, (s q).trivial hp, ?_,conductor_one χ h, fun _ => parks χ,
    ?_, same_block χ⟩
  · rw [LinearMap.det_smul, cargo, dim,pow_mul, ← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
    exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr q.2.ne_zero))
  · exact (bays A q).subset fun p n e =>
      n ((unload s χ p).trans (by rw [e,Nat.cast_one,map_one]))

lemma computation (hp : Plain A q) (h : χ ≠ 1) :
    ratio s χ = χ (M A q) * U χ ^ A.dim * sign A q := by
  rw [ratio, unfold_M, phase_mul,(s q).ram hp (ram_iff.mpr h),
    dim,pow_mul,gauss_sq,phase_same, ← mul_assoc]
  rw [norm_pow,unit h,one_pow]

variable {m : ℕ} [NeZero m] {D : Dial q m}

/-- The two inputs force continuation and bearings. -/
theorem phases (hp : Plain A q) (h : RelativeFE A D) :
    D.Valid A ∧ D.Reads A.dim (D.bearings A) := by
  let t : MapSet A := fun p => Classical.choice (seed_exists A p)
  obtain ⟨ω,nz,unt,tw⟩ := h hp t
  have useTw (j) (hj : j ≠ 0) := tw j (D.non hj) (ready _ _ hp (D.non hj))
  have mU := M_unit A q
  rw [← twisted_one A (q:=q.val)] at unt
  have a : ang ω = 0 := by
    rw [← unt.angle (lead_ne _ _ unt.can)]
    change theta A _ + theta A _ = _
    rw [theta_one A unt.can, add_zero]
  have v : D.Valid A := by
    intro j
    rcases eq_or_ne j 0 with rfl|hj
    · rw [D.twist_zero]
      exact unt.can
    exact (useTw j hj).can
  refine ⟨v, D.zero A v, fun {j} hj => ?_⟩
  have b := (useTw j hj).angle (lead_ne _ _ (v j))
  have c : ang (D.twist j (M A q)) = 0 :=
    ang_root (Nat.sub_pos_of_lt q.2.one_lt) (pow_chi _ mU)
  have m0 : D.twist j (M A q) ≠ 0 := ((isUnit_iff_ne_zero.mpr mU).map _).ne_zero
  have u : U (D.twist j) ≠ 0 := norm_ne_zero_iff.mp (by rw [unit (D.non hj)]; exact one_ne_zero)
  have pow := pow_ne_zero A.dim u
  rw [two_smul,Dial.bearings,theta,b,computation _ _ hp (D.non hj),←mul_assoc,←mul_assoc,
    ang_mul (mul_ne_zero (mul_ne_zero nz m0) pow) (sign_ne _ _),ang_mul (mul_ne_zero nz m0) pow,
    ang_mul nz m0,a,c,ang_pow u,sign_angle,zero_add,zero_add,add_zero]

theorem Semistable.phases (h : Semistable A q) (f : RelativeFE A D) :
    D.Valid A ∧ D.Reads A.dim (D.bearings A) :=
  Bearings.phases h.plain f

end BSD.P8.Bearings

end
end OAI.NumberTheory.BirchSwinnertonDyer
