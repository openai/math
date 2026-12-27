module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Orbit

/-!
# Kato transport except for the period calculation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P6 Patch Brand CategoryTheory
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {A E : EC ℚ} {τ σ : Branch p} (T : Tilt A E τ σ)

include T in
lemma eligible {S} (h : A.Eligible p S) : E.Eligible p S :=
  ⟨h.mem,fun q hq => (T.away q (fun e => hq (e.symm ▸ h.mem))).1.trans (h.degree q hq)⟩

open Polynomial

private lemma poly {q} (hq : q ≠ p) {R : Type} [CommRing R] (x : R) :
    aeval (T.α (ratPlace q).arithFrob * x) (A.eulerPoly q) =
      aeval x (E.eulerPoly q) := by
  rcases T.alpha (ratPlace q).arithFrob with a|a <;>
    simp [eulerPoly,detCoeff,T.away q hq,a]
  split <;> simp

lemma map_fare (S) :
    T.f (A.fare p (wind τ) S) = E.fare p (wind σ) S := by
  let r := T.f.toAlgHom.toRingHom
  have hw (g) : r (wind τ g) = _ := T.wind_eq g
  change r _ = _
  rw [fare_def,fare_def,map_prod]
  refine Finset.prod_congr rfl (fun q hq => ?_)
  have hp := (Finset.mem_erase.mp hq).1
  rw [A.map_token_ring _ hp,hw,mul_left_comm,T.poly hp, token,E.eval₂_localPoly hp]

def pre (r : Λ p →+* ℂ) : Λ p →+* ℂ := r.comp T.f.toAlgHom.toRingHom

lemma pre_wind (r : Λ p →+* ℂ) (g) :
    T.pre r (wind τ g) = T.α g * r (wind σ g) := by
  change r (T.f _) = _
  rw [T.wind_eq,map_mul,map_intCast]

lemma test {j r} (h : Test p (wind σ) j r) : Test p (wind τ) j (T.pre r) := by
  cases h with
  | mk φ hc hf ψ he =>
    refine Test.mk (φ.comp T.f.toAlgHom) (hc.comp T.cont) ?_ ψ he
    apply (hf.union (hf.image Neg.neg)).subset
    rintro _ ⟨g,rfl⟩
    change φ (T.f _) ∈ _
    rw [T.wind_eq]
    rcases T.alpha g with a|a
    · rw [a,Int.cast_one,one_mul]
      exact Or.inl ⟨g,rfl⟩
    · rw [a,Int.cast_neg,Int.cast_one,neg_one_mul,map_neg]
      exact Or.inr ⟨_,⟨g,rfl⟩,rfl⟩

lemma tw (r : Λ p →+* ℂ) :
    A.twS {p} (fun q => T.pre r (wind τ (ratPlace q).arithFrob)) =
    E.twS {p} (fun q => r (wind σ (ratPlace q).arithFrob)) := by
  let fac (B : EC ℚ) (u : Primes → ℂ) (s : ℂ) (q : Primes) :=
    if q ∈ ({p} : Finset Primes) then 1 else
      (aeval (u q / (q.val:ℂ)^s) (B.eulerPoly q))⁻¹

  let u (q) := T.pre r (wind τ (ratPlace q).arithFrob)
  let v (q) := r (wind σ (ratPlace q).arithFrob)
  have same : fac A u = fac E v := by
    funext s q
    unfold fac u v
    split
    · rfl
    · rename_i h
      rw [T.pre_wind,mul_div_assoc,T.poly (by simpa using h)]
  have eqn : A.TwSContinues {p} u = E.TwSContinues {p} v := by
    funext F
    refine propext ⟨fun h => ⟨h.analytic,fun s hs => ?_⟩,fun h => ⟨h.analytic,fun s hs => ?_⟩⟩
    · change HasProd (fac E v s) _
      rw [← same]; exact h.euler _ hs
    · change HasProd (fac A u s) _
      rw [same]; exact h.euler _ hs
  classical
  let pick (P : (ℂ → ℂ) → Prop) := if h : ∃ F, P F then h.choose 1 else 0
  exact congrArg pick eqn

open _root_.Matrix Matrix

abbrev hom := T.f.toAlgHom.toRingHom
abbrev P := T.mat.castInt (Λ p)

lemma conjugate (g) :
    T.P * pushM T.hom (A.gear p (wind τ)) g = E.gear p (wind σ) g * T.P := by
  let i := algebraMap ℤ_[p] (Λ p)
  let X := T.mat.castInt ℤ_[p] * A.cof.act p g
  have xp : T.P = (T.mat.castInt ℤ_[p]).map i := by ext; simp [P]
  have w : pushC T.hom (wind τ) g = _ := T.wind_eq g
  rw [pushM_gear_ring (hf := T.f.commutes),gear_apply,gear_apply,w,xp, Matrix.mul_smul,
    Matrix.smul_mul,← Matrix.map_mul,← Matrix.map_mul,T.act,mul_comm,← smul_smul]
  rw [show ((T.α g : ℤ_[p]) • X).map i = (T.α g : Λ p) • X.map i by ext; simp]

def push (z : Γ → A.cofShape → Λ p) (g : Γ) :=
  T.P *ᵥ (T.f ∘ z g)

lemma rel {S} {z} (hz : Relative S (A.gear p (wind τ)) z) :
    Relative S (E.gear p (wind σ)) (T.push z) :=
  (hz.push (φ := T.hom) T.cont).wrap T.conjugate

lemma push_smul (c : Λ p) (z) :
    T.push (c • z) = T.f c • T.push z := by
  funext g
  change T.P *ᵥ rinse T.hom (c • z) g = _
  rw [rinse_smul,Pi.smul_apply,mulVec_smul]
  rfl

lemma push_mast (y) :
    T.push (A.mast y τ) = E.mast (T.mat *ᵥ y) σ := by
  have h : T.hom ∘ (fun i => (y i : Λ p)) = Int.cast ∘ y :=
    funext fun _ => map_intCast _ _
  funext g
  change T.P *ᵥ rinse T.hom (A.mast y τ) g = _
  rw [mast,rinse_post,h,post,mulVec_sub,act_eq,mulVec_mulVec,T.conjugate,
    ← mulVec_mulVec, show T.P *ᵥ (Int.cast ∘ y) = _ from T.mul_cast (Λ p) y]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt
