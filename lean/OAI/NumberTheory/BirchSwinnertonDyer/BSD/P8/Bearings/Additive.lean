module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings.Theorem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Quad
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps

/-!
# Further relations at an additive prime

Order seven (e.g. q=29). The advance by a half-turn.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common

lemma Dial.at_nat {q : Nat.Primes} {m} [NeZero m] (D : Dial q m) (n : ℕ) :
    D.twist n = D.ψ ^ n := by
  rw [twist,ZMod.val_natCast]
  exact (pow_eq_pow_mod n (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq D.exactOrder))).symm

namespace Seven
variable {q : Nat.Primes}

abbrev Legendre (q : Nat.Primes) : DirichletCharacter ℤ q := quadraticChar (ZMod q)

abbrev η (q : Nat.Primes) : DirichletCharacter ℂ q :=
  (Legendre q).ringHomComp (Int.castRingHom ℂ)

variable (D : Dial q 7)

include D in
lemma quad_non : Legendre q ≠ 1 := by
  apply quadraticChar_ne_one
  rw [ZMod.ringChar_zmod_n]
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt q.2.one_lt) D.divides
  omega

include D in
lemma primitive : (Legendre q).IsPrimitive :=
  ((Nat.dvd_prime q.2).mp (Legendre q).conductor_dvd_level).resolve_left (fun e =>
    quad_non D (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr e))

lemma quad : η q ^ 2 = 1 := by
  have e : Legendre q ^ 2 = 1 := MulChar.ext fun x => by
    rw [MulChar.pow_apply_coe,MulChar.one_apply_coe,Legendre,quadraticChar_sq_one x.ne_zero]
  rw [η,MulChar.ringHomComp_pow,e,MulChar.ringHomComp_one]

include D in
lemma order : orderOf (η q) = 2 := by
  apply orderOf_eq_prime quad
  rw [η,MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α:=ℂ))]
  exact quad_non D

def doubled : Dial q 14 where
  ψ := η q * D.ψ^4
  exactOrder := by
    have e : orderOf (D.ψ^4) = 7 := by rw [orderOf_pow',D.exactOrder] <;> decide
    rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime]
    · rw [e,order D]
    · rw [e,order D]; decide
  large := by decide

lemma unit : D.ψ ^ 7 = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq D.exactOrder)

lemma square : (doubled D).ψ ^ 2 = D.ψ := by
  change (_ * _)^2=_
  rw [mul_pow,quad,← pow_mul,show 4*2=7+1 from rfl,pow_succ,unit,one_mul,one_mul]

lemma seven : (doubled D).ψ ^ 7 = η q := by
  change (_ * _)^7=_
  rw [mul_pow,pow_right_comm _ 4,unit,one_pow,mul_one,
    show 7=2*3+1 from rfl,pow_succ,pow_mul,quad,one_pow,one_mul]

variable {E T : EC ℚ}
attribute [local instance] padicComplex acAlg
open scoped TensorProduct

lemma twice (h : E.GeometricTwist T (Legendre q)) (χ : DirichletCharacter ℂ q) :
    twisted T.toAV χ = twisted E.toAV (η q * χ) := by
  symm
  funext p
  change twisted _ _ (ratPlace p) = twisted _ _ (ratPlace p)
  rw [factor_rep,factor_rep]
  obtain ⟨e,he⟩ := h.module (ell p)
  refine frobPoly_equiv true (.ofLinearEquiv (e.baseChange _ ℂ _ _) ?_) _
  intro g y
  induction y using _root_.TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul z y =>
    have eq : (η q * χ).geo g = ((Legendre q).geo g : ℂ) * χ.geo g := rfl
    rw [Representation.twist_apply,Representation.twist_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,eq,map_smul]
    rw [rep,rep,GS.ρVC_tmul, LinearEquiv.baseChange_tmul,
      LinearEquiv.baseChange_tmul,GS.ρVC_tmul,he,mul_comm _ (χ.geo g),mul_smul,
      Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,TensorProduct.tmul_smul]

private def teeth (x : ZMod 14) : ℤ := if x = 0 then 0 else x.val-7

private lemma teeth_center (x : ZMod 14) : center x = teeth x / (14:ℚ) := by
  rw [center,teeth]
  split <;> push_cast <;> ring

lemma relation (x : ZMod 14) (a : (ZMod 14)ˣ) :
    column (7+x) a + column x a = column (2*x) a := by
  have t : ∀ x, teeth (7+x) + teeth x = teeth (2*x) := by decide
  have j : ∀ a : (ZMod 14)ˣ, a.val * 7 = 7 := by decide
  rw [column,column,column,mul_add,j,mul_left_comm _ (2:ZMod 14),
    teeth_center,teeth_center,teeth_center,← add_div, ← Int.cast_add,t]

lemma shift (c : Conclusion E.toAV (doubled D))
    (h : E.GeometricTwist T (Legendre q)) (j : ZMod 7) :
    Can (twisted T.toAV (D.twist j)).L ∧
    D.bearings T.toAV j = D.bearings E.toAV (2*j) - D.bearings E.toAV j := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n : ZMod 7) = j := ⟨_,ZMod.natCast_zmod_val j⟩
  let x : ZMod 14 := ↑(2*n)
  have x₀ : (doubled D).twist x = D.twist n := by
    unfold x; rw [Dial.at_nat,Dial.at_nat,pow_mul,square]
  have x₂ : (doubled D).twist (2*x) = D.twist (2*n) := by
    rw [show 2*x = ↑(2*(2*n)) by unfold x; push_cast; rfl,
      Dial.at_nat,pow_mul,square]
    simpa using (D.at_nat (2*n)).symm
  have x₁ :
      twisted T.toAV (D.twist n) = twisted E.toAV ((doubled D).twist (7+x)) := by
    rw [show 7+x = ↑(7 + 2*n) by unfold x; push_cast; rfl,Dial.at_nat,
      Dial.at_nat,pow_add,seven,pow_mul,square,twice h]
  constructor
  · rw [x₁]; exact c.valid _
  · rw [Dial.bearings,Dial.bearings,Dial.bearings,theta,x₁,←x₂,←x₀,eq_sub_iff_add_eq]
    exact c.transfer _ _ _ (relation x)

lemma at29 : Nonempty (Dial ⟨29,by decide⟩ 7) :=
  dial_exists _ (by decide) (by decide)

lemma exists_quad (E : EC ℚ) (q : Nat.Primes) :
    ∃ T, E.GeometricTwist T (Legendre q) :=
  E.exists_twist _

/-- A new relation in the additive case. -/
theorem additive (good : E.degree q = 2)
    (h : E.GeometricTwist T (Legendre q)) :
    T.degree q = 0 ∧
    D.Valid E.toAV ∧ D.Valid T.toAV ∧
    (∀ j, D.bearings T.toAV j = D.bearings E.toAV (2*j) - D.bearings E.toAV j) ∧
    LinearIndependent ℚ
      ![D.bearings E.toAV 1, D.bearings E.toAV 2, D.bearings E.toAV 4] ∧
    D.bearings T.toAV 1 + D.bearings T.toAV 2 + D.bearings T.toAV 4 = 0 := by
  have c := phase_relations_good E D good
  have v := shift D (phase_relations_good E (doubled D) good) h
  refine ⟨h.ram (primitive D) dvd_rfl good, c.valid, fun j => (v j).1, fun j => (v j).2, ?_, ?_⟩
  · convert c.half_list ![1,2,4] (by rw [Nat.totient_prime (by decide)]) (by decide)
    funext i; fin_cases i <;> rfl
  · rw [(v _).2,(v _).2,(v _).2,mul_one,
      show 2*2=(4:ZMod 7) from rfl,show 2*4=(1:ZMod 7) from rfl]
    abel

end Seven
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings
