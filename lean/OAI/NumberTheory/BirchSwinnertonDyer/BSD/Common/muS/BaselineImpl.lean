module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEulerKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactFin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.muS
open _root_.CategoryTheory CategoryTheory Function CRep
variable {S : Finset Nat.Primes} {n : ℕ} [NeZero n]
  (hn : SupportedOn S n) (r : Ref ℚ)


def classOf : sUnits ℚ S →+ (muS ℚ n hn).H 1 :=
  (muS ℚ n hn).h1Equiv.symm.toAddEquiv.toAddMonoidHom.comp (kummer ℚ n hn)

lemma surjective_classOf : Surjective (classOf hn) :=
  (muS ℚ n hn).h1Equiv.symm.surjective.comp (kummer_surjective _ n hn (principalOut_rat _))

lemma classOf_eq_zero (x) : classOf hn x = 0 ↔ ∃ y : sUnits ℚ S, n • y = x :=
  ((map_eq_zero_iff _ (muS ℚ n hn).h1Equiv.symm.injective).trans (kummer_eq_zero_iff ..))

def locFast (v : Place ℚ) :
    ((muS ℚ n hn).loc r v).H 1 ≃ₗ[ℤ] (muRep v.Completion n).H1 :=
  (h1Equiv _).trans (h1Congr (asIso (atPlace ℚ n hn r v)))

lemma loc_classOf (v : Place ℚ) (x) :
    locFast hn r v ((muS ℚ n hn).restH (GalS.loc S r v) 1 (classOf hn x)) =
    muRep.kummer v.Completion n (mapAddUnits ℚ v.Completion x) := by
  change (atPlace ℚ n hn r v).H1 (((muS ℚ n hn).res _).h1Equiv
    ((muS ℚ n hn).restH _ _ ((muS ℚ n hn).h1Equiv.symm _))) = _
  rw [h1Equiv_rest,LinearEquiv.apply_symm_apply]
  exact loc_kummer ..

private abbrev infinity : Place ℚ := .infinite ratInf

lemma eq_unit_or_neg (x : ℝ) (h : ‖x ^ n‖ = 1) : x = 1 ∨ x = -1 := by
  rw [norm_pow, Real.norm_eq_abs, ← one_pow n,
    pow_left_inj₀ (abs_nonneg _) zero_le_one (NeZero.ne _)] at h
  exact abs_eq (by norm_num) |>.mp h

private lemma real_pm (x : muRep ℝ n) (h : ∀ g, (muRep ℝ n).ρ g x = x) :
    muRep.val x = 1 ∨ muRep.val x = -1 := by
  obtain ⟨y,hy⟩ := IntermediateField.mem_bot.mp
    ((InfiniteGalois.mem_bot_iff_fixed (k := ℝ) (muRep.val x)).mpr fun g =>
      congrArg muRep.val (h g))
  have h₁ := muRep.pow_val x
  rw [← hy, ← map_pow, ← map_one (algebraMap ℝ (AlgebraicClosure ℝ)),
    (algebraMap ℝ (AlgebraicClosure ℝ)).injective.eq_iff] at h₁
  rw [← hy]
  rcases eq_unit_or_neg (n := n) y (by rw [h₁,norm_one]) with rfl|rfl <;> simp

lemma surjective_locInfiniteH_zero : Surjective ((muS ℚ n hn).locInfiniteH r 0) := by
  let M := muS ℚ n hn
  intro y
  let x := (M.loc r infinity).h0Equiv (y ratInf)
  let f := atPlace ℚ n hn r infinity
  have hp := real_pm (n := n) (f x) fun g => (f.comm _ _).symm.trans (congrArg f.hom (x.2 g))
  have h₁ : muRep.val (n := n) (K := ℚ) x = 1 ∨
      muRep.val (n := n) (K := ℚ) x = -1 := hp.imp
        (fun e => (r infinity).injective (e.trans (map_one (r infinity)).symm))
        (fun e => (r infinity).injective ((show r infinity (-1) = -1 by simp).trans e.symm).symm)
  have hx (g) : M.ρ g x = x := by
    obtain ⟨a,rfl⟩ := GalRam.proj_surjective ℚ S g
    apply muRep.ext (K := ℚ) (n := n)
    change a (muRep.val (n := n) (K := ℚ) x) = muRep.val (n := n) (K := ℚ) x
    rcases h₁ with e|e <;> simp [e]
  refine ⟨M.h0Equiv.symm ⟨x,hx⟩, funext fun v => ?_⟩
  rw [Subsingleton.elim v ratInf, locInfiniteH_apply]
  apply (M.res (GalS.loc S r infinity)).h0Equiv.injective
  rw [h0Equiv_rest, LinearEquiv.apply_symm_apply]
  rfl

def negOne : sUnits ℚ S :=
  ⟨Additive.ofMul (-1), mem_sUnits.mpr (by simp)⟩

private lemma negOne_ord (v : FPlace ℚ) : globalOrd v (negOne (S := S)) = 0 := by
  simpa using (globalOrd_eq v (negOne (S := S)) 0).mpr (by simp [negOne])

private lemma real_zero_of_nonneg (x : Additive ℝˣ) (h : 0 ≤ x.toMul.val) :
    muRep.kummer ℝ n x = 0 := by
  have hx := lt_of_le_of_ne h (Ne.symm x.toMul.ne_zero)
  exact (muRep.kummer_eq_zero_iff _).mpr
    ⟨Additive.ofMul (Units.mk0 (x.toMul.val ^ (n : ℝ)⁻¹) (by positivity)),
      Additive.toMul.injective (Units.ext (by
        simpa using Real.rpow_inv_natCast_pow h (NeZero.ne n)))⟩

private lemma sign_lift (y : (muS ℚ n hn).infiniteLocalH r 1) :
    ∃ s : sUnits ℚ S, (∀ v : FPlace ℚ, globalOrd v s = 0) ∧
      (muS ℚ n hn).locInfiniteH r 1 (classOf hn s) = y := by
  obtain ⟨x,hx⟩ := muRep.kummer_surjective ℝ n (locFast hn r infinity (y ratInf))
  obtain ⟨s,hs,h⟩ : ∃ s : sUnits ℚ S, (∀ v : FPlace ℚ, globalOrd v s = 0) ∧
      0 ≤ (x - mapAddUnits ℚ ℝ s).toMul.val := by
    rcases le_total 0 x.toMul.val with h|h
    · exact ⟨0, by simp, by simpa⟩
    · exact ⟨negOne, negOne_ord, by simpa [mapAddUnits_val,negOne,div_neg]⟩

  refine ⟨s,hs,funext fun v => ?_⟩
  rw [Subsingleton.elim v ratInf,locInfiniteH_apply]
  apply (locFast hn r infinity).injective
  have e := real_zero_of_nonneg (n := n) _ h
  rw [map_sub, sub_eq_zero] at e
  exact (loc_classOf hn r infinity s).trans (e.symm.trans hx)

lemma surjective_locInfiniteH_one : Surjective ((muS ℚ n hn).locInfiniteH r 1) := by
  intro y
  obtain ⟨s,-,hs⟩ := sign_lift hn r y
  exact ⟨_, hs⟩

private lemma norm_eq_one (x : Additive ℚˣ) (h : ∀ v : FPlace ℚ, globalOrd v x = 0) :
    ‖(mapAddUnits ℚ ℝ x).toMul.val‖ = 1 := by
  have e := Place.product_formula x.toMul.ne_zero
  rw [finprod_eq_single _ infinity] at e
  · exact (pow_left_inj₀ (norm_nonneg _) zero_le_one infinity.localDegree_pos.ne').mp
      (e.trans (one_pow _).symm)
  · rintro (v|v) hv
    · have eq := (globalOrd_eq v x 0).mp ((h v).trans (map_zero _).symm)
      rw [eq]
      simp
    · exact (hv (by rfl)).elim

private lemma classOf_zero_ord (x : sUnits ℚ S)
    (h₁ : ∀ v : FPlace ℚ, globalOrd v x = 0)
    (h₂ : (muS ℚ n hn).locInfiniteH r 1 (classOf hn x) = 0) :
    classOf hn x = 0 := by
  have h : muRep.kummer ℝ n (mapAddUnits ℚ ℝ x) = 0 := by
    have e := congrFun h₂ ratInf
    rw [locInfiniteH_apply] at e
    exact (loc_classOf hn r infinity x).symm.trans
      ((congrArg (locFast hn r infinity) e).trans (map_zero _))
  obtain ⟨y,hy⟩ := (muRep.kummer_eq_zero_iff _).mp h
  have ey := norm_eq_one x h₁
  rw [← hy, toMul_nsmul, Units.val_pow_eq_pow_val] at ey
  obtain ⟨z,hz⟩ : ∃ z : sUnits ℚ S, mapAddUnits ℚ ℝ z = y := by
    rcases eq_unit_or_neg _ ey with e|e
    · exact ⟨0, Additive.toMul.injective (Units.ext (by simp [e]))⟩

    · exact ⟨negOne, Additive.toMul.injective (Units.ext (by simp [e, negOne]))⟩
  rw [← hz, ← map_nsmul] at hy
  exact (classOf_eq_zero hn x).mpr ⟨z, Subtype.ext (Additive.toMul.injective (Units.ext
    ((algebraMap ℚ ℝ).injective (congrArg (fun a => a.toMul.val) hy))))⟩

lemma classOf_zero_dvd (x : sUnits ℚ S)
    (h₁ : ∀ v : FPlace ℚ, (n:ℤ) ∣ globalOrd v x)
    (h₂ : (muS ℚ n hn).locInfiniteH r 1 (classOf hn x) = 0) :
    classOf hn x = 0 := by
  obtain ⟨y,hy⟩ := principalOut_rat ∅ ((divisorOrd ℚ x).mapRange (· / (n:ℤ)) (by simp))
  have ey (v : FPlace ℚ) : globalOrd v y = globalOrd v x / n :=
    (hy v (by simp)).trans (by rw [Finsupp.mapRange_apply,divisorOrd_apply])
  let z : sUnits ℚ S := ⟨y,mem_sUnits_ord.mpr fun v hv => by
    rw [ey, mem_sUnits_ord.mp x.2 v hv, Int.zero_ediv]⟩
  have ez : classOf hn (x - n • z) = classOf hn x := by
    rw [map_sub, (classOf_eq_zero hn _).mpr ⟨z,rfl⟩, sub_zero]
  rw [← ez]
  apply classOf_zero_ord hn r
  · intro v
    change globalOrd v (x - n • y) = 0
    rw [map_sub,map_nsmul,ey,nsmul_eq_mul,Int.mul_ediv_cancel' (h₁ v), sub_self]
  · rw [ez,h₂]

def valuation (p : Nat.Primes) : (muS ℚ n hn).H 1 →+ ZMod n :=
  (classOf hn).liftOfSurjective (surjective_classOf hn)
    ⟨(Int.castAddHom _).comp ((globalOrd (ratPlace p)).comp (sUnits ℚ S).subtype), by
      intro x hx
      obtain ⟨y,rfl⟩ := (classOf_eq_zero hn x).mp hx
      rw [AddMonoidHom.mem_ker,map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]⟩

lemma valuation_classOf (p : Nat.Primes) (x : sUnits ℚ S) :
    valuation hn p (classOf hn x) = globalOrd (ratPlace p) x :=
  by
    rw [valuation, AddMonoidHom.liftOfSurjective, AddMonoidHom.liftOfRightInverse_comp_apply]
    rfl

lemma valuation_inj (x : (muS ℚ n hn).H 1)
    (h : ∀ p ∈ S, valuation hn p x = 0)
    (h₂ : (muS ℚ n hn).locInfiniteH r 1 x = 0) :
    x = 0 := by
  obtain ⟨y,rfl⟩ := surjective_classOf hn x
  refine classOf_zero_dvd hn r y (fun v => ?_) h₂
  by_cases hv : v.p ∈ S
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((valuation_classOf ..).symm.trans (h v.p hv))
  rw [mem_sUnits_ord.mp y.2 v hv]
  exact dvd_zero _

lemma valuation_surj (b : S → ZMod n) :
    ∃ x, (muS ℚ n hn).locInfiniteH r 1 x = 0 ∧ ∀ p : S, valuation hn p x = b p := by
  classical
  let d : Nat.Primes →₀ ℤ := Finsupp.onFinset S
    (fun p => if h : p ∈ S then (b ⟨p,h⟩).val else 0) (by aesop)
  obtain ⟨y,hy⟩ := principalOut_rat ∅ d
  have e (p) : globalOrd (ratPlace p) y =
      if h : p ∈ S then ((b ⟨p,h⟩).val : ℤ) else 0 := hy (ratPlace p) (by simp)
  let z : sUnits ℚ S := ⟨y,mem_sUnits_ord.mpr fun v hv => (e v.p).trans (_root_.dite_eq_right hv)⟩
  obtain ⟨s,hs,g⟩ := sign_lift hn r ((muS ℚ n hn).locInfiniteH r 1 (classOf hn z))
  refine ⟨classOf hn z - classOf hn s, by rw [map_sub,g,sub_self],fun p => ?_⟩
  rw [map_sub,valuation_classOf,valuation_classOf,hs]
  change (globalOrd (ratPlace p) y : ZMod n) - _ = _
  rw [e, _root_.dite_eq_left p.2]
  simp

attribute [local instance 1101] Pi.module
lemma card_ker_infinite :
    Nat.card ((muS ℚ n hn).locInfiniteH r 1).ker = n ^ S.card := by
  let f : ((muS ℚ n hn).locInfiniteH r 1).ker →+ (S → ZMod n) := {
    toFun := fun x p => valuation hn p x
    map_zero' := funext fun _ => map_zero _
    map_add' := fun _ _ => funext fun _ => map_add _ _ _
  }
  have h : Bijective f := by
    constructor
    · rw [injective_iff_map_eq_zero]
      exact fun x h => Subtype.ext (valuation_inj hn r _ (fun p hp => congrFun h ⟨p,hp⟩) x.2)
    · intro b
      obtain ⟨x,hx,h⟩ := valuation_surj hn r b
      exact ⟨⟨x,hx⟩,funext h⟩
  rw [Nat.card_congr (Equiv.ofBijective f h),Nat.card_fun]
  simp [Nat.card_eq_fintype_card,ZMod.card]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.muS
