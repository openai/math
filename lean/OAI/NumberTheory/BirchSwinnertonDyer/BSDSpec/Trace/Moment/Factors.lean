module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Loom
public import OAI.NumberTheory.BirchSwinnertonDyer.Reverse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Covariant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special

/-! # Applying the Schur construction -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open BSD BSD.Common Abelian Filter
open scoped TensorProduct

variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K

open Schur Sonar

variable (A B : AV K) (s : Mode)

def bulkRecipe : Recipe Bool where
  trace f := f false 1 * f true 1
  equivariant := fun σ _ => (map_mul σ _ _).symm

def pieceRecipe : Recipe Unit where
  trace f := split s (f () 1 * f () 1) (f () 2)
  equivariant := by intros; simp [split,map_ofNat]

def pair : Bool → AV K
  | false => A
  | true => B

variable [Places K]

def bulkData := localData (fun i => (pair A B i).toGS) bulkRecipe 2

def pieceData := localData (fun _ => A.toGS) (pieceRecipe s) 2

variable (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

omit [Places K] in
lemma bulk_realizes :
    Realizes (fun i => (pair A B i).spec) bulkRecipe 2 ℓ (bulk ℓ A B).dual := by
  apply realizes_dual (fun i => (pair A B i).toGS)
  · exact (.tprod (.letter false) (.letter true) :
      Word (fun i => (pair A B i).tateRep ℓ) _ _)
  · intro g; simp [bulkRecipe,pair,bulk]

omit [Places K] in
lemma piece_realizes :
    Realizes (fun _ => A.spec) (pieceRecipe s) 2 ℓ (piece ℓ A s).dual := by
  apply realizes_dual (fun _ => A.toGS)
  · obtain ⟨i,p,hip,_⟩ := half_slice (A.tateRep ℓ) s
    exact .summand (.tprod (.letter ()) (.letter ())) i p hip
  · intro g; simp [pieceRecipe,piece,half_char]

lemma bulk_global :
    Global (bulkData A B) ℓ 2 (bulk ℓ A B).dual (bulk ℓ A B) :=
  global_dual _ _ _ _ _ (bulk_realizes A B ℓ)

lemma piece_global :
    Global (pieceData A s) ℓ 2 (piece ℓ A s).dual (piece ℓ A s) :=
  global_dual _ _ _ _ _ (piece_realizes A s ℓ)

lemma ev_trace :
    ∀ᶠ v : FPlace K in cofinite, ∀ j : ℕ,
      tones A.spec.euler v.toPrime j = (A.tateRep ℓ).char (v.arithFrob ^ j) := by
  filter_upwards [A.eventually_goodAt,
    FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ)] with v hv hℓ j
  rw [← Rho.sum_roots_pow,A.roots_tateRep ℓ v hv hℓ.symm,tones,jet,
    reciprocalRoots,A.spec_euler_roots]

lemma ev_bulk :
    ∀ᶠ v : FPlace K in cofinite,
      (v.q : ℂ) * mixed A.spec B.spec v.toPrime = (bulk ℓ A B).char v.arithFrob := by
  filter_upwards [ev_trace A ℓ, ev_trace B ℓ] with v a b
  rw [mixed,show q v.toPrime = v.q from v.q_eq.symm,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr v.q_pos.ne'),a,b,pow_one]
  exact ((A.tateRep ℓ).char_tprod ..).symm

def pieceT (w : FinitePrime K) : ℂ :=
  split s (mixed A.spec A.spec w) (twice A.spec w)

lemma ev_piece :
    ∀ᶠ v : FPlace K in cofinite,
      (v.q : ℂ) * pieceT A s v.toPrime = (piece ℓ A s).char v.arithFrob := by
  filter_upwards [ev_trace A ℓ] with v a
  rw [pieceT,mixed,twice,show q v.toPrime = v.q from v.q_eq.symm,a,a,pow_one,piece,half_char]
  unfold split
  have : (v.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr v.q_pos.ne'
  field_simp

def pieceChar (p : Polar A) (g) :=
  split s (chi A.spec A.spec g) (-schar A.spec (p.dagger Ω) g)

theorem bulk_read :
    Rankin (bulkData A B) (chi A.spec B.spec) ∧
    ∀ d, A.spec.dim ≤ d → B.spec.dim ≤ d →
      Tells d (fun v => mixed A.spec B.spec v.toPrime) (chi A.spec B.spec) := by
  let j : Nat.Primes := ⟨2,Nat.prime_two⟩
  let := padicComplex j
  have h := bulk_global A B j
  rw [← bulk_meter j]
  refine ⟨rankin _ _ _ h, fun d ha hb =>
    tells _ _ _ _ ?_ h.pure h.semisimple (ev_bulk ..)⟩
  rw [A.spec_dim] at ha
  rw [B.spec_dim] at hb
  rw [bulk,Rho.dim_tprod,A.dim_tateRep,B.dim_tateRep,sq]
  gcongr

theorem piece_read (p : Polar A) :
    Rankin (pieceData A s) (pieceChar A s p) ∧
    ∀ d, A.spec.dim ≤ d →
      Tells d (fun v => pieceT A s v.toPrime) (pieceChar A s p) := by
  let j : Nat.Primes := ⟨2,Nat.prime_two⟩
  let := padicComplex j
  have h := piece_global A s j
  rw [show pieceChar A s p = _ from (funext (piece_meter j s p)).symm]
  refine ⟨rankin _ _ _ h, fun d ha =>
    tells _ _ _ _ ?_ h.pure h.semisimple (ev_piece ..)⟩
  rw [A.spec_dim] at ha
  refine (half_dim _ s).trans ?_
  rw [A.dim_tateRep,sq]
  gcongr

variable {A}

omit [NumberField K] [Places K] in
lemma pieceChar_diff (p : Polar A) (g) :
    pieceChar A .sym p g - pieceChar A .alt p g = -schar A.spec (p.dagger Ω) g :=
  split_sub ..

omit [Places K] in
lemma schar_indep (p p' : Polar A) :
    schar A.spec (p.dagger Ω) = schar A.spec (p'.dagger Ω) := by
  let j : Nat.Primes := ⟨2,Nat.prime_two⟩
  let := padicComplex j
  funext g
  rw [← neg_inj,← pieceChar_diff p,← pieceChar_diff p']
  unfold pieceChar
  simp only [← piece_meter j]

variable (A)

def sqFactors : FPlace K → Multiset ℂ := twisted (pieceData A s) (.triv _)

lemma ev_sq :
    ∀ᶠ v in cofinite, (sqFactors A .sym v).sum - (sqFactors A .alt v).sum =
      tones A.spec.euler v.toPrime 2 := by
  let j : Nat.Primes := ⟨2,Nat.prime_two⟩
  let := padicComplex j
  have h s : ∀ᶠ v in cofinite, (sqFactors A s v).sum = (piece j A s).char v.arithFrob := by
    filter_upwards [(piece_global A s j).agrees _ Rho.artin_triv] with v hv
    rw [sqFactors,hv,Rho.sum_roots]
    simp
  filter_upwards [h .sym, h .alt, ev_trace A j] with v a b t
  rw [a,b,t]
  simp only [piece,half_char,split_sub]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
