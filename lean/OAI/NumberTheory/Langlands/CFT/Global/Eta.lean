module

public import OAI.NumberTheory.Langlands.RatComp
public import OAI.NumberTheory.Langlands.FinitePlace
public import OAI.NumberTheory.Langlands.AdeleLevel
public import OAI.NumberTheory.Langlands.ResRing
public import OAI.NumberTheory.Langlands.CFT.Global.Upper
import OAI.NumberTheory.Langlands.ProductFormula
import OAI.NumberTheory.Langlands.FinPlace.Valuation
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.CFT.Local.Frob
import OAI.NumberTheory.Langlands.FinPlace.Indices
import OAI.NumberTheory.Langlands.Place.Approximation
import OAI.NumberTheory.Langlands.TraceNormProperties
import OAI.NumberTheory.Langlands.AbsDegree

/-! Rational idèle classes have a unique positive finite-unit representative. -/

open OAI.NumberTheory.Langlands

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global.Rational

open _root_.NumberField Function

def infy : InfinitePlace ℚ := Classical.ofNonempty

def real : Idele ℚ →* ℝ :=
  ((infy.ratCompEquiv.toAlgEquiv.toAlgHom.toRingHom.toMonoidHom).comp
    (Units.coeHom _)).comp (Idele.eval infy.toPlace).toMonoidHom

theorem real_principal (a : ℚˣ) : real (Idele.principal ℚ a) = a.val := by
  have : infy.ratCompEquiv.toAlgEquiv.toAlgHom.toRingHom.comp
      (algebraMap ℚ infy.Comp) = Rat.castHom ℝ := Subsingleton.elim ..
  exact DFunLike.congr_fun this a.val

theorem real_finite (v : FinPlace ℚ) (x : v.Compˣ) :
    real (Idele.single v.toPlace x) = 1 := by
  change infy.ratCompEquiv (Idele.single v.toPlace x infy.toPlace).val = _
  rw [Idele.single_of_ne (by intro h; cases h), Units.val_one, map_one]

theorem mul_inv (x : Idele ℚ) : real x * real x⁻¹ = 1 := by rw [← map_mul]; simp

def normal : Subgroup (Idele ℚ) where
  carrier := {x | x ∈ Idele.level ∅ ∧ 0 < real x}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' h k := ⟨mul_mem h.1 k.1, by rw [map_mul]; exact mul_pos h.2 k.2⟩
  inv_mem' h := ⟨inv_mem h.1, (pos_of_mul_pos_right (by rw [mul_inv]; norm_num) (le_of_lt h.2))⟩

theorem normal_open : IsOpen (normal : Set (Idele ℚ)) := by
  have cr : Continuous real := infy.ratCompEquiv.continuous.comp
    (Units.continuous_val.comp (Idele.eval infy.toPlace).continuous)
  exact (Idele.isOpen_level _).inter (isOpen_lt continuous_const cr)

def quotient : normal →* IdeleClass ℚ :=
  (IdeleClass.mk ℚ).toMonoidHom.comp normal.subtype

theorem open_quotient : IsOpenMap quotient :=
  (IdeleClass.isOpenQuotientMap_mk ℚ).isOpenMap.comp normal_open.isOpenMap_subtype_val

theorem arch_one (x : normal) (hx : Idele.modulus ℚ x.val = 1) : real x.val = 1 := by
  have he := (Idele.hasProd_modulus x.val).tprod_eq
  rw [hx, tprod_eq_mulSingle infy.toPlace] at he
  · rw [← abs_of_pos x.property.2]
    exact (Real.norm_eq_abs _).symm.trans
      ((infy.norm_ratCompEquiv _).trans ((modulusUnits_eq_one_iff ..).mp he))
  · rintro (v | v) hv
    · exact (v.mem_ringUnits_iff_modulusUnits _).mp (x.property.1 _ (by simp))
    · exact (hv (congrArg _ (Subsingleton.elim ..))).elim

theorem injective_quotient : Injective quotient := by
  refine (injective_iff_map_eq_one _).mpr fun x hx => ?_
  obtain ⟨a,ha⟩ := (IdeleClass.mk_eq_one x.val).mp hx
  have h := arch_one x (by rw [← ha, Idele.modulus_principal])
  rw [← ha, real_principal] at h
  have : a = 1 := Units.ext (by change a.val = 1; exact_mod_cast h)
  rw [this, map_one] at ha
  exact Subtype.ext ha.symm

def prime (v : FinPlace ℚ) : ℚˣ :=
  Units.mk0 v.p.val (Nat.cast_ne_zero.mpr v.p.property.ne_zero)

def primeIdele (v : FinPlace ℚ) : Idele ℚ := Idele.principal ℚ (prime v)

theorem prime_val (v : FinPlace ℚ) (w : Place ℚ) : (primeIdele v w).val = v.p.val :=
  map_natCast (algebraMap ℚ w.Comp) _

theorem prime_ord (v : FinPlace ℚ) :
    ordInt (primeIdele v v.toPlace).val = 1 := by
  have h := coe_ordInt (primeIdele v v.toPlace).ne_zero
  rw [prime_val, v.ord_comp_p] at h
  simpa [prime_val] using h

theorem prime_unit {v w : FinPlace ℚ} (hne : v ≠ w) :
    primeIdele v w.toPlace ∈ w.toPlace.ringUnits := by
  have : Fact (w.p.val = w.p.val) := ⟨rfl⟩
  rw [w.mem_ringUnits, ← w.norm_ratCompEquiv w.p.val, prime_val, map_natCast]
  exact Padic.norm_natCast_eq_one_iff.mpr (Nat.coprime_primes v.p.property w.p.property |>.mpr
    (fun h => hne (FinPlace.p_injective (Subtype.ext h)))).symm

theorem normal_finite (v : FinPlace ℚ) (x : v.Compˣ) :
    Idele.single v.toPlace x * primeIdele v ^ (-ordInt x.val) ∈ normal := by
  constructor
  · rintro (w | w) -
    · change Idele.eval w.toPlace (_ * _) ∈ _
      rw [map_mul, map_zpow, Idele.eval_apply, Idele.eval_apply]
      rcases eq_or_ne v w with rfl | h
      · rw [Idele.single_same, v.mem_ringUnits_iff_ordInt, Units.val_mul,
          ordInt_mul x.ne_zero (Units.ne_zero _), Units.val_zpow_eq_zpow_val,
          ordInt_zpow, prime_ord]
        ring
      · rw [Idele.single_of_ne (fun he => h (Place.finite.inj he.symm)), one_mul]
        exact zpow_mem (prime_unit h) _
    · exact ⟨trivial,trivial⟩
  · rw [map_mul, real_finite, one_mul, primeIdele, ← map_zpow, real_principal,
      Units.val_zpow_eq_zpow_val]
    have h := v.p.property.pos
    change 0 < ((↑((v.p.val : ℚ) ^ _) : ℝ))
    positivity

theorem level_neg : Idele.principal ℚ (-1) ∈ Idele.level ∅ := by
  rintro (w | w) -
  · rw [w.mem_ringUnits, Idele.principal_apply_val]
    simp
  · exact ⟨trivial,trivial⟩

theorem level_infty (v : InfinitePlace ℚ) (x : v.Compˣ) :
    Idele.single v.toPlace x ∈ Idele.level ∅ :=
  (Idele.single_mem_level _).mpr (fun _ => ⟨trivial,trivial⟩)

theorem normal_neg {x : Idele ℚ} (hx : x ∈ Idele.level ∅) (hn : real x < 0) :
    x * Idele.principal ℚ (-1) ∈ normal :=
  ⟨mul_mem hx level_neg, by simpa [real_principal]⟩

theorem mk_normal {x : Idele ℚ} {a} (hx : x * Idele.principal ℚ a ∈ normal) :
    quotient ⟨_,hx⟩ = IdeleClass.mk ℚ x :=
  (map_mul (IdeleClass.mk ℚ) ..).trans (by simp)

theorem surjective_quotient : Surjective quotient := by
  have hc := quotient.range.isClosed_of_isOpen open_quotient.isOpen_range
  intro y
  obtain ⟨x,rfl⟩ := IdeleClass.mk_surjective ℚ y
  refine mem_of_closed_single hc ?_
  rintro (v | v)
  · have h := normal_finite v (x v.toPlace)
    rw [primeIdele, ← map_zpow] at h
    exact ⟨_,mk_normal h⟩
  · have h := level_infty v (x v.toPlace)
    rcases (left_ne_zero_of_mul (ne_zero_of_eq_one (mul_inv
      (Idele.single v.toPlace (x v.toPlace))))).lt_or_gt with hn|hp
    · exact ⟨_,mk_normal (normal_neg h hn)⟩
    · exact ⟨⟨_,h,hp⟩,rfl⟩

def rep : IdeleClass ℚ ≃* normal :=
  (MulEquiv.ofBijective quotient ⟨injective_quotient, surjective_quotient⟩).symm

theorem continuous_rep : Continuous rep := by
  rw [continuous_def]
  intro s hs
  rw [show rep ⁻¹' s = quotient '' s from (rep.symm.image_eq_preimage_symm s).symm]
  exact open_quotient _ hs

theorem value {x : IdeleClass ℚ} {y : Idele ℚ} (hy : y ∈ normal)
    (he : IdeleClass.mk ℚ y = x) :
    (rep x).val = y :=
  congrArg Subtype.val (rep.symm.injective ((rep.symm_apply_apply x).trans
    (show x = rep.symm ⟨_,hy⟩ from he.symm)))

theorem rep_finite (v : FinPlace ℚ) (x : v.Compˣ) :
    (rep (IdeleClass.single v.toPlace x)).val =
      Idele.single v.toPlace x * primeIdele v ^ (-ordInt x.val) := by
  apply value (normal_finite v x)
  simp [primeIdele]

theorem rep_infty_neg (v : InfinitePlace ℚ) :
    (rep (IdeleClass.single v.toPlace (-1))).val =
      Idele.single v.toPlace (-1) * Idele.principal ℚ (-1) := by
  have h : real (Idele.single v.toPlace (-1)) < 0 := by
    rw [show v = infy from Subsingleton.elim ..]
    change infy.ratCompEquiv (Idele.single infy.toPlace (-1) infy.toPlace).val < 0
    simp
  exact value (normal_neg (level_infty _ _) h) (by simp)

end OAI.NumberTheory.Langlands.CFT.Global.Rational

end
end

/-! Explicit mod ℓ character on rational idèle classes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global.Rational

open _root_.NumberField Function

variable (ℓ : Nat.Primes)

/-- The place at ℓ. -/
abbrev atPrime : FinPlace ℚ := FinPlace.ratEquiv.symm ℓ

def iso : ResRing (atPrime ℓ).Comp 1 ≃+* ZMod ℓ.val := by
  letI := Fintype.ofFinite (ResRing (atPrime ℓ).Comp 1)
  exact (ZMod.ringEquivOfPrime _ ℓ.property (by
    rw [← Nat.card_eq_fintype_card, ResRing.card, pow_one,
      FinPlace.resCard_comp, FinPlace.q_rat, FinPlace.p_ratEquiv_symm])).symm

def reduce : integers (atPrime ℓ).Comp →+* ZMod ℓ.val :=
  (iso ℓ).toRingHom.comp (integers.reduce _ _)

def coord (v : FinPlace ℚ) : normal →* integers v.Comp where
  toFun x := ⟨(x.val v.toPlace).val, (x.property.1 v.toPlace (by simp)).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def epsilon : IdeleClass ℚ →* (ZMod ℓ.val)ˣ :=
  (((reduce ℓ).toMonoidHom.comp (coord (atPrime ℓ))).comp
    ((invMonoidHom : normal →* normal).comp rep.toMonoidHom)).toHomUnits

open _root_.Filter Topology in
theorem locallyConstant : IsLocallyConstant (epsilon ℓ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  have hc : Continuous (fun x => coord (atPrime ℓ) (rep x)⁻¹) :=
    (Units.continuous_val.comp ((Idele.eval _).continuous.comp
      (continuous_subtype_val.comp continuous_rep.inv))).subtype_mk _
  intro x
  filter_upwards [(hc.tendsto x).eventually ((IsLocallyConstant.iff_eventually_eq _).mp
    (integers.isLocallyConstant_reduce _ 1) _)] with y hy
  exact Units.ext (congrArg (iso ℓ) hy)

theorem epsilon_val (x) :
    (epsilon ℓ x).val = reduce ℓ (coord (atPrime ℓ) (rep x)⁻¹) := rfl

theorem on_nat {x} {n : ℕ}
    (h : ((rep x).val⁻¹ (atPrime ℓ).toPlace).val = n) :
    (epsilon ℓ x).val = n := by
  have : coord (atPrime ℓ) (rep x)⁻¹ = n := by
    apply Subtype.ext
    exact h.trans (map_natCast (integers _).subtype n).symm
  rw [epsilon_val, this, map_natCast]

/-- Away from ℓ. Formulated for nonnegative valuation. -/
theorem epsilon_finite (v : FinPlace ℚ) (hv : v.p ≠ ℓ) (x : v.Compˣ)
    {m : ℕ} (hx : ordInt x.val = m) :
    (epsilon ℓ (IdeleClass.single v.toPlace x)).val = (v.p.val : ZMod _) ^ m := by
  have h : (atPrime ℓ).toPlace ≠ v.toPlace := by
    intro he
    exact hv (by rw [← Place.finite.inj he, FinPlace.p_ratEquiv_symm])
  rw [← Nat.cast_pow]
  apply on_nat
  change (Idele.eval (atPrime ℓ).toPlace _).val = _
  rw [rep_finite, hx, zpow_neg, zpow_natCast, map_inv, map_mul, map_inv,
    map_pow, Idele.eval_apply, Idele.eval_apply, Idele.single_of_ne h, one_mul, inv_inv,
    Units.val_pow_eq_pow_val, prime_val, Nat.cast_pow]

theorem epsilon_infty (v : InfinitePlace ℚ) :
    epsilon ℓ (IdeleClass.single v.toPlace (-1)) = -1 := by
  apply Units.ext
  rw [epsilon_val, Units.val_neg, Units.val_one, ← map_one (reduce ℓ), ← map_neg]
  congr 1
  apply Subtype.ext
  change (Idele.eval (atPrime ℓ).toPlace (rep _).val⁻¹).val = -1
  rw [rep_infty_neg, map_inv, map_mul, Idele.eval_apply, Idele.eval_apply,
    Idele.single_of_ne (by intro h; cases h), one_mul, Units.val_inv_eq_inv_val,
    Idele.principal_apply_val]
  simp

theorem surj (y : (ZMod ℓ.val)ˣ) :
    ∃ x ∈ (atPrime ℓ).toPlace.ringUnits,
      epsilon ℓ (IdeleClass.single (atPrime ℓ).toPlace x) = y := by
  let n := y.val.val
  have hy : (n : ZMod ℓ.val) = y.val := ZMod.natCast_zmod_val _
  have hn : ‖(n : (atPrime ℓ).Comp)‖ = 1 := by
    rw [← FinPlace.norm_ratCompEquiv _ ℓ.val, map_natCast, Padic.norm_natCast_eq_one_iff]
    refine ℓ.property.coprime_iff_not_dvd.mpr fun h => y.ne_zero ?_
    rw [← hy]; exact (ZMod.natCast_eq_zero_iff _ _).mpr h
  let x := Units.mk0 (n : (atPrime ℓ).Comp) (norm_ne_zero_iff.mp (by rw [hn]; simp))
  have hx := ((atPrime ℓ).mem_ringUnits x).mpr hn
  refine ⟨x⁻¹, inv_mem hx, Units.ext ((on_nat _ ?_).trans hy)⟩
  rw [rep_finite, ((atPrime ℓ).mem_ringUnits_iff_ordInt _).mp (inv_mem hx),
    neg_zero, zpow_zero, mul_one, map_inv, inv_inv, Idele.single_same]
  rfl

end OAI.NumberTheory.Langlands.CFT.Global.Rational

end
end

/-! Idèle class η-character. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global

open Analysis.Langlands

open Function _root_.Filter

variable {K : Type} [Field K] [NumberField K]

open _root_.NumberField

/-- No open subgroup sees only finitely many components, by weak approximation. -/
theorem weak (U : Subgroup (IdeleClass K)) (ho : IsOpen (U : Set (IdeleClass K)))
    (h : ∀ᶠ v in cofinite, ∀ y, IdeleClass.single v y ∈ U)
    (z : IdeleClass K) : z ∈ U := by
  classical
  obtain ⟨x,rfl⟩ := IdeleClass.mk_surjective K z
  let A (v : Place K) := {y : v.Compˣ | IdeleClass.single v (x v / y) ∈ U}
  have hA v : IsOpen (A v) := ho.preimage
    ((IdeleClass.single v).continuous.comp (continuous_const.div' continuous_id))
  let B (v : Place K) := Units.val '' (A v)
  have hB v : IsOpen (B v) := Units.isOpenEmbedding_val.isOpenMap _ (hA v)
  obtain ⟨s,hs,hne⟩ := ((eventually_outside h).and (eventually_finset_mem_atTop
    (Classical.ofNonempty : Place K))).exists
  let D : Set ((v : s) → v.1.Comp) := Set.univ.pi (fun v : s => B v.1)
  have od : IsOpen D := isOpen_set_pi (Set.finite_univ) (fun _ _ => hB _)
  have nd : D.Nonempty := by
    refine ⟨fun v => (x v.1).val, fun v _ => ⟨_, ?_, rfl⟩⟩
    simp [A]
  obtain ⟨_,ha,a,rfl⟩ := (Place.denseRange_pi _ Subtype.val_injective).inter_open_nonempty _ od nd
  have he (v) (hv : v ∈ s) : algebraMap K v.Comp a ∈ B v :=
    ha ⟨v,hv⟩ trivial
  have hn : a ≠ 0 := by
    rintro rfl
    obtain ⟨u,_,hu⟩ := he _ hne
    exact u.ne_zero (hu.trans (map_zero _))
  let y := Idele.principal K (Units.mk0 a hn)
  rw [← show IdeleClass.mk K (x / y) = IdeleClass.mk K x by simp [y]]
  refine mem_of_closed_single (U.isClosed_of_isOpen ho) fun v => ?_
  by_cases hv : v ∈ s
  · obtain ⟨u,hu,he'⟩ := he v hv
    have : u = y v := Units.ext he'
    subst u
    exact hu
  · exact hs v hv _

variable (K)

def eta (ℓ : Nat.Primes) : IdeleClass K →* (ZMod ℓ.val)ˣ :=
  (Rational.epsilon ℓ).comp (IdeleClass.norm (algebraMap ℚ K)).toMonoidHom

variable {K} {L : Type} [Field L] [NumberField L]

theorem eta_norm (f : K →+* L) (ℓ : Nat.Primes) (x : IdeleClass L) :
    eta K ℓ (IdeleClass.norm f x) = eta L ℓ x := by
  change Rational.epsilon ℓ (IdeleClass.norm _ _) = _
  rw [← IdeleClass.norm_comp, show f.comp (algebraMap ℚ K) = algebraMap ℚ L from Subsingleton.elim ..]
  rfl

theorem eta_map (f : K →+* L) (ℓ : Nat.Primes) (x : IdeleClass K) :
    eta L ℓ (IdeleClass.map f x) = eta K ℓ x ^ f.degree := by
  rw [← eta_norm f, IdeleClass.norm_map, map_pow]

theorem eta_finite (ℓ : Nat.Primes) (w : FinPlace K) (hw : w.p ≠ ℓ)
    (x : w.Compˣ) {m : ℕ} (hx : ordInt x.val = m) :
    (eta K ℓ (IdeleClass.single w.toPlace x)).val = (w.q : ZMod _) ^ m := by
  let v := w.restrict (algebraMap ℚ K)
  have hv : v.p ≠ ℓ := by rw [FinPlace.p_restrict]; exact hw
  have h : w.toPlace.restrict (algebraMap ℚ K) = v.toPlace := rfl
  have eq : v.p.val ^ (w.inertiaDeg ℚ) = w.q := by
    rw [← FinPlace.q_rat]
    exact FinPlace.q_pow_inertiaDeg rfl
  change (Rational.epsilon ℓ (IdeleClass.norm _ _)).val = _
  rw [IdeleClass.norm_single _ h, ← eq, Nat.cast_pow, ← pow_mul]
  apply Rational.epsilon_finite ℓ v hv
  rw [Local.ord_normUnits (Place.continuous_map ..), hx,
    FinPlace.resDegree_comp (K := ℚ) (w := w) (v := v) rfl, Nat.cast_mul]

theorem eta_infty (ℓ : Nat.Primes) (w : InfinitePlace K) (hd : absDegree w.Comp = 1) :
    eta K ℓ (IdeleClass.single w.toPlace (-1)) = -1 := by
  let v : InfinitePlace ℚ := w.comap (algebraMap ℚ K)
  have h : w.toPlace.restrict (algebraMap ℚ K) = v.toPlace := rfl
  let i := Place.map (algebraMap ℚ K) h
  let := normedAlgebraOfIsometry i (Place.isometry_map _ h)
  have de : i.degree = 1 :=
    Nat.eq_one_of_dvd_one ((dvd_mul_left _ _).trans
      (show absDegree v.Comp * i.degree ∣ 1 from
        ((absDegree_mul_finrank v.Comp w.Comp).trans hd).dvd))
  have he : i.normUnits (-1) = -1 := by
    have hm : Units.map i.toMonoidHom (-1) = -1 := Units.ext (by
      change i (-1) = -1; simp)
    rw [← hm, normUnits_map, de, pow_one]
  change Rational.epsilon ℓ (IdeleClass.norm _ _) = _
  rw [IdeleClass.norm_single _ h, he, Rational.epsilon_infty]

theorem eta_trivial (ℓ : Nat.Primes)
    (h : ∀ᶠ v : FinPlace K in cofinite, v.p ≠ ℓ ∧ (v.q : ZMod ℓ.val) = 1)
    (x : IdeleClass K) : eta K ℓ x = 1 := by
  have lc : IsLocallyConstant (eta K ℓ) :=
    (Rational.locallyConstant ℓ).comp_continuous (IdeleClass.norm _).continuous
  refine weak (eta K ℓ).ker (lc {1}) ?_ x
  rw [Place.eventually_iff_finite]
  filter_upwards [h] with v hv y
  have aux (z : v.Compˣ) (hz : 0 ≤ ordInt z.val) :
      IdeleClass.single v.toPlace z ∈ (eta K ℓ).ker := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    rw [eta_finite ℓ v hv.1 z (Int.toNat_of_nonneg hz).symm, hv.2, one_pow]
    rfl
  rcases le_total 0 (ordInt y.val) with h|h
  · exact aux y h
  · rw [← Subgroup.inv_mem_iff, ← map_inv]
    apply aux
    rw [← zpow_neg_one y, Units.val_zpow_eq_zpow_val, ordInt_zpow]
    linarith

theorem eta_surj (K : Type) [Field K] [NumberField K] [LocalFormation] :
    ∀ᶠ ℓ in cofinite, Surjective (eta K ℓ) := by
  classical
  obtain ⟨s,hs⟩ := (eventually_tail_norm (algebraMap ℚ K)).exists
  have inj : Injective (fun ℓ => (Rational.atPrime ℓ).toPlace) :=
    fun _ _ h => FinPlace.ratEquiv.symm.injective (Place.finite.inj h)
  filter_upwards [inj.tendsto_cofinite.eventually
    (show ∀ᶠ v in cofinite, v ∉ s by simp [eventually_cofinite])] with ℓ h y
  obtain ⟨x,hx,e⟩ := Rational.surj ℓ y
  have ht : Idele.single (Rational.atPrime ℓ).toPlace x ∈ tail s := by
    refine ⟨(Idele.single_mem_level _).mpr (fun _ => hx), fun v hv =>
      Idele.single_of_ne (ne_of_mem_of_not_mem hv h) _⟩
  obtain ⟨z,hz⟩ := hs (show IdeleClass.single _ x ∈ Tail s from ⟨_, ht, rfl⟩)
  exact ⟨z,(congrArg (Rational.epsilon ℓ) hz).trans e⟩

end OAI.NumberTheory.Langlands.CFT.Global
