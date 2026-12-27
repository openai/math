module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Kato
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GeoMap

/-!
# Transport through a tilt of elliptic curves

Here a tilt is a geometric isogeny with signed Galois action,
together with a compatible map on Iwasawa algebras.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P6 Patch Brand CategoryTheory
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {A E : EC ℚ} {τ σ : Branch p}

structure Tilt (A E : EC ℚ) (τ σ : Branch p) where
  α : Γ →ₜ* ℤ
  u : A.HomOver E.toGS (AlgebraicClosure ℚ)
  law (g : Γ) : u.gal g = α g • u
  n : ℕ
  pos : 0 < n
  v : E.HomOver A.toGS (AlgebraicClosure ℚ)
  left : u ≫ v = n • 𝟙 _
  right : v ≫ u = n • 𝟙 _
  away (q : Primes) : q ≠ p →
    E.degree q = A.degree q ∧ E.ap q = α (ratPlace q).arithFrob * A.ap q
  f : Λ p ≃ₐ[ℤ_[p]] Λ p
  cont : Continuous f
  wind_eq (g) : f (wind τ g) = α g * wind σ g

namespace Tilt

variable (T : Tilt A E τ σ)
open _root_.Matrix Matrix

def mat : Matrix E.cofShape A.cofShape ℤ := T.u.geoMat
def rev : Matrix A.cofShape E.cofShape ℤ := T.v.geoMat


lemma alpha (g) : T.α g = 1 ∨ T.α g = -1 :=
  Int.isUnit_iff.mp ((Group.isUnit g).map T.α)

@[no_expose]
private def GM (A E : EC ℚ) :
    A.HomOver E.toGS (AlgebraicClosure ℚ) →+ Matrix E.cofShape A.cofShape ℤ :=
  .mk' _ GS.NatHom.add_geoMat

lemma rev_mat : T.rev * T.mat = T.n • (1 : Matrix _ _ ℤ) := by
  rw [rev,mat,← GS.NatHom.comp_geoMat,T.left]
  exact (map_nsmul (GM A A) ..).trans (congrArg (T.n • ·) GS.NatHom.id_geoMat)

lemma mat_rev : T.mat * T.rev = T.n • (1 : Matrix _ _ ℤ) := by
  rw [rev,mat,← GS.NatHom.comp_geoMat,T.right]
  exact (map_nsmul (GM E E) ..).trans (congrArg (T.n • ·) GS.NatHom.id_geoMat)

lemma act (g) :
    E.cof.act p g * T.mat.castInt ℤ_[p] =
      (T.α g : ℤ_[p]) • (T.mat.castInt ℤ_[p] * A.cof.act p g) := by
  rw [mat,T.u.act_geoMat,T.law]
  rw [show (T.α g • T.u).geoMat = T.α g • T.u.geoMat from map_zsmul (GM A E) ..,
    ← Matrix.smul_mul]
  congr 1
  ext
  simp

lemma sign_eq : T.α qbarConj * sign τ = sign σ := by
  have h := T.wind_eq qbarConj
  rw [wind_conj, wind_conj, map_intCast] at h
  have hz : sign τ = T.α qbarConj * sign σ := by
    have := congrArg PowerSeries.constantCoeff h
    rw [map_intCast,map_mul,map_intCast,map_intCast] at this
    exact_mod_cast this
  rw [hz]
  rcases T.alpha qbarConj with h|h <;> simp [h]

variable {y : A.cofShape → ℤ} {y' : E.cofShape → ℤ}

lemma eig (hy : A.Vane (sign τ) y) :
    E.cof.conj *ᵥ (T.mat *ᵥ y) = sign σ • (T.mat *ᵥ y) := by
  have c : E.cof.conj * T.mat = T.α qbarConj • (T.mat * A.cof.conj) := by
    have h := T.act qbarConj
    rw [E.cof.act_conj,A.cof.act_conj,← castInt_mul,← castInt_mul] at h
    ext i j
    apply Int.cast_injective (α := ℤ_[p])
    simpa [-castInt_mul] using congrArg (fun M => M i j) h
  rw [mulVec_mulVec,c,smul_mulVec,← mulVec_mulVec,hy.conj,mulVec_smul,smul_smul,T.sign_eq]

lemma vane (hn : T.n = 1) (hy : A.Vane (sign τ) y) :
    E.Vane (sign σ) (T.mat *ᵥ y) where
  sign := by
    rw [← T.sign_eq]
    rcases T.alpha qbarConj with h|h <;> rcases hy.sign with g|g <;> simp [h,g]
  conj := T.eig hy
  prim := by
    obtain ⟨w,hw⟩ := hy.prim
    exact ⟨w ᵥ* T.rev, by rw [← dotProduct_mulVec,mulVec_mulVec,T.rev_mat,hn,one_smul,
      one_mulVec,hw]⟩

structure Link (y : A.cofShape → ℤ) (y' : E.cofShape → ℤ) where
  vane : E.Vane (sign σ) y'
  w : A.cofShape → ℤ
  norm : A.brace y w = 1
  d : ℤ
  mul : T.mat *ᵥ y = d • y'

lemma exists_link (hy : A.Vane (sign τ) y) (hy' : E.Vane (sign σ) y') :
    Nonempty (T.Link y y') := by
  obtain ⟨w,hw⟩ := hy.pair
  obtain ⟨d,hd⟩ := hy'.spans (R := ℤ) (IsRegular.of_ne_zero (by decide))
    (x := T.mat *ᵥ y) (by
      rw [Int.cast_id,show E.cof.conj.castInt ℤ = E.cof.conj by ext; simp]
      exact T.eig hy)
  exact ⟨⟨hy',w,hw,d,by simpa using hd⟩⟩

variable (R : Type) [CommRing R]
local notation "↑[" x "]" => ((Int.cast : ℤ → R) ∘ x)

lemma mul_cast (x : A.cofShape → ℤ) :
    T.mat.castInt R *ᵥ ↑[x] = ↑[T.mat *ᵥ x] := by
  ext
  simp [mulVec,dotProduct]

namespace Link

variable {T} (L : T.Link y y')

/-- Second index of the isogeny on homology. -/
def k : ℤ := E.brace y' (T.mat *ᵥ L.w)

lemma mul_cast' :
    T.mat.castInt R *ᵥ ↑[y] = (L.d : R) • ↑[y'] := by
  rw [mul_cast,L.mul]
  ext
  simp

private lemma expand (x : A.cofShape → R) :
    x = A.brace x ↑[L.w] • ↑[y] + A.brace ↑[y] x • ↑[L.w] := by
  rw [← A.brace_triangle, show A.brace ↑[y] ↑[L.w] = 1 from
    (A.brace_cast ..).symm.trans (by rw [L.norm,Int.cast_one]), one_smul]

private lemma index :
    E.brace ↑[y'] (T.mat.castInt R *ᵥ ↑[L.w]) = ↑L.k := by
  rw [mul_cast]; exact (E.brace_cast ..).symm

lemma rule (x : A.cofShape → R) :
    E.brace ↑[y'] (T.mat.castInt R *ᵥ x) = ↑L.k * A.brace ↑[y] x := by
  conv_lhs => rw [L.expand R x]
  rw [mulVec_add,mulVec_smul,mulVec_smul,L.mul_cast' R,brace_add_right]
  simp only [brace_smul_right,L.index R,brace_self]
  ring

lemma both (x z : A.cofShape → R) :
    E.brace (T.mat.castInt R *ᵥ x) (T.mat.castInt R *ᵥ z) =
      ↑L.d * ↑L.k * A.brace x z := by
  rw [L.expand R x,L.expand R z]
  simp only [mulVec_add,mulVec_smul,L.mul_cast' R,brace_add_left,brace_add_right,
    brace_smul_left,brace_smul_right,brace_self]
  rw [E.brace_comm _ ↑[y'],L.index R,A.brace_comm ↑[L.w] ↑[y],
    show A.brace ↑[y] ↑[L.w] = 1 from (A.brace_cast ..).symm.trans (by rw [L.norm,Int.cast_one])]
  ring

lemma divides : L.d * L.k ∣ (T.n : ℤ)^2 := by
  obtain ⟨w',hw⟩ := L.vane.pair
  refine ⟨A.brace (T.rev *ᵥ y') (T.rev *ᵥ w'), ?_⟩
  have h := L.both ℤ (T.rev *ᵥ y') (T.rev *ᵥ w')
  rw [show T.mat.castInt ℤ = T.mat by ext; simp,mulVec_mulVec,mulVec_mulVec,T.mat_rev,
    smul_mulVec,smul_mulVec,one_mulVec,one_mulVec,← natCast_zsmul,
    ← natCast_zsmul w',brace_smul_left,brace_smul_right,hw,mul_one] at h
  simpa [sq] using h

lemma ne : L.d ≠ 0 ∧ L.k ≠ 0 :=
  mul_ne_zero_iff.mp (ne_zero_of_dvd_ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr T.pos.ne')) L.divides)

lemma unit (hn : T.n = 1) : IsUnit L.k := by
  have := L.divides
  rw [hn,Nat.cast_one,one_pow] at this
  exact isUnit_iff_dvd_one.mpr ((dvd_mul_left ..).trans this)

end Link
end Tilt
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
