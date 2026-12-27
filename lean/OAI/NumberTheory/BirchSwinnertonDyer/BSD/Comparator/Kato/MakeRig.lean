module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CubicShort
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Minimal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Pontoon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Fresh
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllTw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Turn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Rotor

/-!
# Supplying aligned frames

The period coordinates match by construction on the realization's
integral basis and exponentiating. The Kummer fixture can use any
point of nonzero log (exists by finite log kernel with log open, or
directly by the image containing p-power multiples); the local
Kummer predicate is exactly a division tower. Finally the support
and L-value rows follow from Euler polynomial comparison and modular
continuation of Dirichlet twists.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
open Common BSDSpec.Kato
open Nat (Primes)
open Cubic _root_.Matrix Matrix P6
open scoped Classical ComplexConjugate

section
variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {E : EC ℚ}
variable (j : Pontoon W E) (p : Primes)

def betti : Betti W p placesQ E.cofShape where
  two := E.card_shape
  J := E.luff
  alternating := E.luff_transpose
  unimodular := by rw [E.det_luff]; exact isUnit_one
  exp := wave' j
  speed := adjust' j
  speed_ne := adjust'_ne j
  isExp := wave'_spec j
  period := (gauge E ℂ).toAddMonoidHom.comp E.perZ.toAddMonoidHom
  injective := (gauge E ℂ).injective.comp E.perZ_injective
  lattice w := by
    rw [← (π' j).injective.eq_iff,map_zero,wave'_eq,← GS.mem_betti]
    constructor
    · rintro ⟨v,rfl⟩
      change (gauge E ℂ).symm (gauge E ℂ _) ∈ _
      rw [LinearEquiv.symm_apply_apply]
      exact (E.toBetti v).prop
    · intro h
      refine ⟨E.ofBetti ⟨_,h⟩,?_⟩
      change gauge E ℂ (E.perZ _) = w
      rw [GS.perZ_ofBetti]
      exact LinearEquiv.apply_symm_apply _ _
  torsion v n := (π' j).symm (E.tateCofEquiv p v n)
  formula v n := by
    let y i : ℤ := (PadicInt.toZModPow n (v i)).val
    have hy (i) : PadicInt.toZModPow n (v i) = y i := by simp [y]
    refine ⟨y,hy,(π' j).injective ?_⟩
    rw [natural',AddEquiv.apply_symm_apply,GS.tateCofEquiv_eval _ _ hy,wave'_eq]
    refine (E.emptyMotive.map_endpoint _ _).trans (congrArg _ ?_)
    apply (gauge E ℂ).injective
    rw [map_smul,LinearEquiv.apply_symm_apply,Nat.cast_pow,smul_eq_mul,div_eq_inv_mul]
    rfl
  ρ := E.cof.act p
  continuous i j := (E.cof.continuous_act p).matrix_elem i j
  action g v n := by
    apply (π' j).injective
    rw [natural',AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
    exact congrArg (fun t : E.Tp p => t n) (E.tateCofEquiv_act p g v).symm
  pairing g := E.luff_act p g

lemma period_eq (y) :
    (betti j p).period y = E.readingPeriod y :=
  gauge_apply E ℂ _

private lemma period_conj (y) :
    (betti j p).period (E.cof.conj *ᵥ y) = conj ((betti j p).period y) := by
  rw [period_eq,period_eq]
  exact readingPeriod_conj E y

section
open CRep
variable {K : Type} [Field K] [CharZero K]
variable (i : Qbar →+* AlgebraicClosure K)

/-- Choose a cocycle for the Kummer class, in Tate module coordinates. -/
def bind (x : E.pts K) : (E.cof.over p i).toCRep.Z1 :=
  (H1.mk_surjective (E.kummerCofZ p i x)).choose

lemma bind_mk (x : E.pts K) :
    H1.mk (bind (E := E) p i x) = E.kummerCofZ p i x :=
  (H1.mk_surjective _).choose_spec

private lemma division [DecidableEq K] [DecidableEq (AlgebraicClosure K)]
    (x : E.pts K) :
    ∃ d : ℕ → Points W (AlgebraicClosure K),
      d 0 = mapPoint (algebraMap K _) ((π' j).symm x) ∧
      ∀ n, p.val • d (n+1) = d n ∧
        ∀ g : Galois K, mapPoint g.toAlgHom.toRingHom (d n) - d n =
          mapPoint i ((betti j p).torsion (bind (E := E) p i x g) n) := by
  obtain ⟨t,z,s,a⟩ := (E.kummerCofZ_eq_mk_iff ..).mp (bind_mk p i x).symm
  refine ⟨fun n => (π' j).symm (t n), (π' j).injective ?_,fun n => ⟨?_,?_⟩⟩
  · rw [AddEquiv.apply_symm_apply,natural',AddEquiv.apply_symm_apply]
    exact z
  · rw [← map_nsmul]
    exact congrArg (π' j).symm (s n)
  · intro g
    apply (π' j).injective
    rw [map_sub,natural',natural',AddEquiv.apply_symm_apply]
    change _ = E.mapPts _ (π' j ((π' j).symm _))
    rw [AddEquiv.apply_symm_apply]
    exact (a g n).symm

end
end
open Cubic P6 Polynomial

section
variable (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic]
variable (m : ∀ q : Primes, ((W.baseChange ℚ).baseChange ℚ_[q]).IsMinimal ℤ_[q])

variable {E : EC ℚ} (j : Pontoon (W.baseChange ℚ) E)
include m j

lemma euler_eq (q : Primes) : euler W q = E.eulerPoly q := by
  apply Polynomial.map_injective (algebraMap ℤ ℂ) (FaithfulSMul.algebraMap_injective ℤ ℂ)
  rw [EC.map_eulerPoly]
  refine Eq.trans ?_ (Elliptic.point_inflate _ E.toAV j q W rfl m)
  unfold euler BSDSpec.Elliptic.pointPolynomial
  dsimp
  split <;> simp

private lemma good (q : Primes) : (W.baseChange (ZMod q)).Δ ≠ 0 ↔ E.degree q = 2 := by
  have top (a : ℤ) : (1 - C a * X).coeff 2 = 0 := by
    rw [coeff_sub,coeff_C_mul,coeff_one,coeff_X]
    simp
  have quad (a b : ℤ) : (1 - C a * X + C b * X^2).coeff 2 = b := by
    rw [coeff_add,top,coeff_C_mul,coeff_X_pow]
    simp
  have : (q.val : ℤ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  calc
    _ ↔ (euler W q).coeff 2 ≠ 0 := by
      unfold euler; dsimp; split
      · rw [quad]
        exact iff_of_true (by assumption) this
      · rw [top]
        exact iff_of_false (by assumption) (not_not.mpr rfl)
    _ ↔ _ := by rw [euler_eq W m j, EC.eulerPoly, quad, EC.detCoeff]; simp [q.prop.ne_zero]

lemma support_iff (p : Primes) (S : Finset Primes) :
    Support W p S ↔ E.Eligible p S := by
  unfold Support
  simp only [good W m j]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩
end

section
variable (A : EC ℚ) {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
variable (s : ℂ) (hs : 3/2 < s.re)

include hs

private theorem hue_nonzero : A.hue χ s ≠ 0 := by
  let x (q : Primes) := χ q.val / (q.val : ℂ)^s
  have pos (q : Primes) : 1 ≤ (q.val : ℝ) := by exact_mod_cast q.prop.one_lt.le
  have xb (q : Primes) : ‖x q‖ ≤ 1 / (q.val : ℝ)^s.re := by
    dsimp [x]
    rw [norm_div, Complex.norm_natCast_cpow_of_pos q.prop.pos]
    gcongr
    exact χ.norm_le_one _
  have xl (q : Primes) : q.val * ‖x q‖ ≤ (1 : ℝ) := by
    apply le_trans (mul_le_mul_of_nonneg_left (xb q) (by positivity))
    have := pos q
    rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact Real.self_le_rpow_of_one_le (pos q) (by linarith)
  have ha : Summable (fun q : Primes => A.ap q * x q) := by
    apply ((A.hasSum_hue χ hs).summable.subtype Nat.Prime).congr
    intro q
    simp only [Function.comp_apply,A.an_prime,x]
    ring
  have hb : Summable (fun q : Primes => A.detCoeff q * x q ^ 2) := by
    apply ((Real.summable_one_div_nat_rpow.mpr (show 1 < s.re by linarith)).subtype
      Nat.Prime).of_norm_bounded
    intro q
    apply le_trans _ (xb q)
    rw [norm_mul,norm_pow, sq,← mul_assoc]
    apply mul_le_of_le_one_left (norm_nonneg _)
    apply le_trans _ (xl q)
    gcongr
    unfold EC.detCoeff
    split <;> simp
  let D (q : Primes) := aeval (x q) (A.eulerPoly q)
  have summ : Summable (fun q : Primes => D q - 1) := by
    refine (hb.sub ha).congr fun q => ?_
    simp [D, EC.eulerPoly]
    ring
  have mult : Multipliable D := by
    simpa using Complex.multipliable_one_add_of_summable summ
  obtain ⟨z,hD⟩ := mult
  obtain ⟨w,hws,hwp⟩ := A.euler_tw χ hs
  rw [(A.hasSum_hue χ hs).unique hws]
  have : z * w = 1 := by
    refine (hD.mul hwp).unique ?_
    convert! hasProd_one (α := ℂ) using 1
    ext q
    change D q * (D q)⁻¹ = 1
    apply mul_inv_cancel₀
    have := A.aeval_eulerPoly_ne_zero q (x := q.val * x q)
      (by simpa using xl q)
    rwa [mul_div_cancel_left₀ _ (by exact_mod_cast q.prop.ne_zero)] at this
  exact right_ne_zero_of_mul (this ▸ one_ne_zero)

end

private lemma dirichlet (p : Primes) (n : ℕ) (χ : Deck p n →* ℂ) :
    ∃ d : ℕ, d ≠ 0 ∧ ∃ φ : DirichletCharacter ℂ d, ∀ q : Primes,
      φ q.val = if q = p then 0 else χ (reduce p n (κ p (ratPlace q).arithFrob)) := by
  let f := ZMod.castHom (pow_dvd_pow p.val (Nat.le_succ n)) (ZMod (p.val^n))
  let g := χ.comp (Units.map f.toMonoidHom)
  refine ⟨_,pow_ne_zero _ p.prop.ne_zero,MulChar.ofUnitHom g.toHomUnits,?_⟩
  intro q
  split
  · subst q
    apply MulChar.map_nonunit
    rw [ZMod.isUnit_iff_coprime]
    intro co
    exact p.prop.ne_one (Nat.eq_one_of_dvd_one (by
      simpa only [co] using Nat.dvd_gcd dvd_rfl
        (dvd_pow_self p.val (show n+1 ≠ 0 by omega))))
  rename_i ne
  let x := κ p (ratPlace q).arithFrob
  let y := reduce p (n+1) x
  have h (j) : (reduce p j x).val = q.val := by
    change PadicInt.toZModPow _ x.val = _
    rw [show x.val = q.val from P6.Brand.cyc_frob p q ne,map_natCast]
  rw [← h, MulChar.ofUnitHom_coe]
  change χ (Units.map _ y) = _
  refine congrArg χ (Units.ext ?_)
  change f y.val = (reduce p n x).val
  rw [show y.val = q.val from h _, map_natCast, h]

private lemma axes (A : EC ℚ) (e : ℤ) :
    ∃ y X, e = 1 ∨ e = -1 →
      A.Vane e y ∧ A.cof.conj *ᵥ X = (-e) • X ∧ y ⬝ᵥ (A.luff *ᵥ X) = 2 := by
  by_cases he : e = 1 ∨ e = -1
  swap
  · exact ⟨0,0,fun h => (he h).elim⟩
  obtain ⟨y,hy⟩ := A.exists_vane he
  obtain ⟨t,ht⟩ := hy.pair
  refine ⟨y,t + (-e) • (A.cof.conj *ᵥ t),fun _ => ⟨hy,?_,?_⟩⟩
  · rw [mulVec_add,mulVec_smul,mulVec_mulVec,P4.Coeff.conj_mul_conj,one_mulVec]
    rcases he with rfl|rfl <;> simp <;> abel
  rw [← EC.brace_int,A.brace_add_right,ht,A.brace_smul_right,neg_mul,
    ← A.brace_smul_left, ← hy.conj, A.brace_int_conj, ht]
  norm_num

variable (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic] (p : Primes)

variable {E : EC ℚ} (j : Pontoon (W.baseChange ℚ) E)

include j in

private theorem values (m : IsMinimal W) (n : ℕ) (χ : Deck p n →* ℂ) :
    ∃ F, Continues W χ F ∧
      E.twS {p} (fun q => χ (reduce p n (κ p (ratPlace q).arithFrob))) = F 1 := by
  obtain ⟨d,hd,φ,c⟩ := dirichlet p n χ
  have : NeZero d := ⟨hd⟩
  refine ⟨E.hue φ,⟨E.differentiable_hue φ,
    fun s hs => ⟨hue_nonzero _ φ s hs,?_⟩⟩,?_⟩
  · obtain ⟨z,hz,hp⟩ := E.euler_tw φ hs
    rw [(E.hasSum_hue φ hs).unique hz]
    convert! hp using 1
    ext q
    rw [c]
    split
    · simp [EC.eulerPoly]
    rename_i ne
    let x := κ p (ratPlace q).arithFrob
    have hx : x.val = q.val := P6.Brand.cyc_frob p q ne
    have u := hx ▸ x.isUnit
    rw [euler_eq W m j, atPrime, _root_.dite_eq_left u, show u.unit = x from Units.ext hx.symm]
    rfl
  exact E.twS_eq φ (by simpa using c) _ (fun _ _ => (E.differentiable_hue φ).analyticAt _)
    (fun _ => E.hasSum_hue φ)

private lemma sample : ∃ x : E.boundedOver ℚ_[p],
    E.readingOver ℚ_[p] (E.padicLogOver ℚ_[p] x) ≠ 0 := by
  let g := gauge E ℚ_[p]
  let G := E.bc (algebraMap ℚ ℚ_[p])
  obtain ⟨n,x,hx⟩ := (G.eventually_exists_padicLog p Padic.norm_p_lt_one (g.symm 1)).exists
  refine ⟨x,?_⟩
  change G.padicLog x = _ at hx
  rw [← gauge_apply]
  change g (G.padicLog x) ≠ 0
  rw [hx,map_nsmul,LinearEquiv.apply_symm_apply,nsmul_eq_mul,mul_one]
  exact_mod_cast pow_ne_zero _ p.prop.ne_zero

private theorem many_rigs' (m : IsMinimal W) :
    ∃ R : ∀ p, Rig E W p,
      (∀ p, (R p).model.speed = adjust' j) ∧
      (∀ p v n, (R p).model.torsion v n =
        (π' j).symm (E.tateCofEquiv p v n)) ∧
      ∀ p q, (R p).model.y = (R q).model.y ∧ (R p).model.X = (R q).model.X := by
  choose y w hw using axes E
  refine ⟨(fun p =>
    let i := (ratPlace p).prolong.toRingHom
    let x := (sample p (E := E)).choose
    { model := {
        betti j p with
        ζ := Hodge.zeta p
        positive := zeta_positive p
        sample := (π' j).symm x.val
        s := _
        nonzero := (sample p (E := E)).choose_spec
        limit := log'_spec j p Padic.norm_p_lt_one x
        v := bind (E := E) p i x.val
        division := division j p i x.val
        y := y
        X := w
        signs := ?_
        L := fun n χ => _
        value := values W p j m }
      matrix := rfl
      action := rfl
      periods := period_eq _ p
      vanes := fun e he => (hw e he).1
      x := x
      z := bind (E := E) p i x.val
      kummer := bind_mk p i x.val
      velocity := rfl
      cocycle := rfl
      support := support_iff W m j p
      euler := euler_eq W m j
      values := fun _ _ => rfl }),fun _ => rfl,fun _ _ _ => rfl,
       fun _ _ => ⟨rfl,rfl⟩⟩
  intro e he
  obtain ⟨a,b,c⟩ := hw e he
  refine ⟨?_,?_,c,a.prim⟩
  · rw [← period_conj,a.conj,map_zsmul,zsmul_eq_mul]
  · rw [← period_conj,b,map_zsmul,zsmul_eq_mul,Int.cast_neg]

public theorem many_rigs (m : IsMinimal W) :
    ∃ R : ∀ p, Rig (ec (W.baseChange ℚ)) W p,
      (∀ p, (R p).model.speed = adjust (W.baseChange ℚ)) ∧
      (∀ p v n, (R p).model.torsion v n =
        (π (W.baseChange ℚ)).symm ((ec (W.baseChange ℚ)).tateCofEquiv p v n)) ∧
      ∀ p q, (R p).model.y = (R q).model.y ∧ (R p).model.X = (R q).model.X := by
  simpa only [adjust'_refl,π'_refl] using
    many_rigs' W (E := ec (W.baseChange ℚ)) (CategoryTheory.Iso.refl _) m

public theorem hasModels : HasModels := by
  intro A h
  obtain ⟨c,m⟩ := Elliptic.exists_minimal A
  obtain ⟨W,r⟩ := Elliptic.integral_model (c • A) m
  refine ⟨c,W,r,?_,?_⟩
  · rw [r]
    infer_instance
  · unfold IsMinimal
    rw [r]
    exact m

open _root_.CategoryTheory CategoryTheory in
public theorem modelRig (A : EC ℚ) :
    ∃ W, ∀ p, Nonempty (Rig A W p) := by
  obtain ⟨V,h,⟨i⟩⟩ : ∃ (V : WeierstrassCurve ℚ) (_ : V.IsElliptic),
      Nonempty (A.toGS ≅ Cubic.grp V) := by
    obtain ⟨V,h,_s,i⟩ := A.exists_short; exact ⟨V,h,i⟩
  obtain ⟨c,U,eq,ell,m⟩ := hasModels V h
  let j : Pontoon (U.baseChange ℚ) A := Cubic.Change.iso c eq.symm ≪≫ i.symm
  obtain ⟨R,_⟩ := many_rigs' U j m
  exact ⟨U,fun p => ⟨R p⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
