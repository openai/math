module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Letter
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Letter.Replay
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FixedField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Sonar.Postcard.Zeta.Zeta

/-!
# Successful delivery

Fill a table of characteristic polynomials modulo ℓ by good test
places, then lift positive spectra and apply the replay argument.
Meets the query prescription.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Trace Abelian BSD BSD.Common

variable {K : Type} [Field K] [NumberField K] [Places K]

local notation "F" => standard K

namespace Letter

open Polynomial

private theorem rational {P : ℂ[X]} (m : P.Monic)
    (rat : ∀ σ : ℂ →+* ℂ, P.roots.map σ = P.roots) :
    ∃ Q : ℚ[X], P = Q.map (algebraMap ℚ ℂ) := by
  suffices P ∈ Set.range (Polynomial.map (algebraMap ℚ ℂ)) by
    obtain ⟨Q,rfl⟩ := this
    exact ⟨Q,rfl⟩
  rw [← lifts_iff_set_range, lifts_iff_coeff_lifts]
  intro i
  refine fixed_aut _ (fun σ _ => ?_)
  have h : P.map σ.toRingHom = P :=
    monic_eq_of_roots (m.map _) m (((IsAlgClosed.splits _).roots_map _).trans (rat _))
  exact (coeff_map ..).symm.trans (congrArg (fun p => Polynomial.coeff p i) h)

private theorem central {G : Type} [Group G] {R : Type} [CommRing R]
    {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) R) (a b) (e : IsConj a b) :
    (ρ a).charpoly = (ρ b).charpoly := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp e
  rw [map_mul, Matrix.charpoly_mul_comm, ← map_mul, inv_mul_cancel_left]

private theorem red_trace {G : Type} [Group G] (U : Rho G) (a : G)
    {R : Type} [CommRing R] (f : R →+* ℂ) (hf : Function.Injective f)
    (ℓ : Nat.Primes) (r : R →+* ZMod ℓ) (P : R[X])
    (h : P.map f = (U.ρ a).charpoly) :
    ∃ b, f b = U.char a ∧ r b = -(P.map r).nextCoeff := by
  have m : P.Monic := by
    apply hf
    rw [← leadingCoeff_map_of_injective hf, map_one, h]
    exact LinearMap.charpoly_monic _
  refine ⟨-P.nextCoeff, ?_, ?_⟩
  · rw [map_neg, ← nextCoeff_map hf, h, ← U.sum_roots,
      (IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic (LinearMap.charpoly_monic _),
      neg_neg]
    rfl
  · rw [map_neg, nextCoeff_map_of_leadingCoeff_ne_zero r (by rw [m, map_one]; exact one_ne_zero)]

section

variable (v : FPlace K) (A : Points K)
  (L : Ext K) (ℓ : Nat.Primes) (t : Gal(L/K) → Polynomial (ZMod ℓ))

private structure Genuine : Prop where
  av : A.IsAV
  central (σ σ') : IsConj σ σ' → t σ = t σ'
  at_realization :
    ∃ x : Pack v A,
      (∀ w : GalAbs v.Completion, ∀ P : Polynomial ℤ,
        toC P = (x.U.ρ w).charpoly →
        P.map (Int.castRingHom _) = t (restr L (v.loc w))) ∧
      (∃ f : ℤ_[ℓ] →+* ℂ, Function.Injective f ∧
        ∀ w : GalAbs v.Completion, ∃ b, f b = x.U.char w ∧
          PadicInt.toZMod b = -(t (restr L (v.loc w))).nextCoeff)

private theorem genuine (av : A.IsAV)
    (S : Finset (FPlace K)) (safe : Safe F S A)
    (above : Above F S ℓ) (hne : ℓ ≠ v.p)
    (cover : Cover F S (matrixBound A.dim ℓ) L)
    (w : Gal(L/K) → FPlace K)
    (hw : ∀ σ, w σ ∉ S ∧ IsConj (geo F L (w σ)) σ)
    (R : Gal(L/K) → Polynomial ℤ)
    (right : ∀ σ, RightPoly F A (w σ) (R σ)) :
    Genuine v A L ℓ (fun σ => (R σ).map (Int.castRingHom _)) := by
  have ok := (town K).eulerOk av
  obtain ⟨alg⟩ := ok.algebra ℓ
  obtain ⟨H⟩ := ok.h1 ℓ
  obtain ⟨ρ,r⟩ := (town K).exists_mod av rfl S safe ℓ above L cover H
  have table : (fun σ => (R σ).map (Int.castRingHom _)) =
      fun σ => (ρ σ).charpoly := by
    ext1 σ
    have good := safe _ (hw σ).1
    have away : ℓ ≠ (w σ).p :=
      fun h => (hw σ).1 (above _ (congrArg Subtype.val h.symm))
    have e := right σ
    have c := ((town K).unram av _ good away H).2
    exact ((r _).2 _ (e.trans c.symm)).trans (central ρ _ _ (hw σ).2)
  rw [table]
  let x : Pack v A := ⟨ℓ,hne,H⟩
  refine ⟨av, central ρ, x, fun a => (r _).2, ?_⟩
  let f := (algebraMap ℚ_[ℓ] ℂ).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  have hf : Function.Injective f :=
    (algebraMap ℚ_[ℓ] ℂ).injective.comp (FaithfulSMul.algebraMap_injective _ _)
  refine ⟨f,hf,fun a => ?_⟩
  obtain ⟨P,h,e⟩ := (r (v.loc a)).1
  rw [← e]
  exact red_trace x.U a f hf ℓ _ P h

variable {v A L ℓ t} (h : Genuine v A L ℓ t)
include h

/-- The correct full positive spectrum fills a lift box. -/
private theorem Genuine.pos {j : ℕ} (hj : 0 < j)
    (a : GalAbs v.Completion) (ha : a ∈ localInertia v.Completion) :
    let w := phi v ^ j * a
    ∃ P, Box (2*A.dim) (v.q^j) P ∧
      P.map (Int.castRingHom _) = t (restr L (v.loc w)) ∧
      ∀ y : Pack v A, toC P = (y.U.ρ w).charpoly := by
  intro w
  obtain ⟨x,xred,-⟩ := h.at_realization
  let := x.alg
  have d : x.U.dim = 2*A.dim :=
    ((town K).counted h.av).shape.dimH1 _ x.H
  obtain ⟨-, rat, root⟩ := full h.av x x hj a ha
  have m := LinearMap.charpoly_monic (x.U.ρ w)
  obtain ⟨P,b,e⟩ := exists_box m ((LinearMap.charpoly_natDegree _).trans d).le
    (rational m rat) (fun z hz => (root z hz).1) (fun z hz => (root z hz).2)
  exact ⟨P,b,xred _ P e,fun y => e.trans
    (monic_eq_of_roots m (LinearMap.charpoly_monic _) (full h.av x y hj a ha).1)⟩

variable (big : Big (standard K) v A.dim ℓ)

include big

private theorem Genuine.lifts :
    pick (Lift F v L A.dim ℓ t) (Faithful v A L ℓ t) := by
  have entry (j : Fin (2*A.dim)) (i : imageI F v L) (a : GalAbs v.Completion)
      (ha : a ∈ localInertia v.Completion) (hi : send v L a = i) :
      ∃ P, (Box (2*A.dim) (v.q ^ (j.val+1)) P ∧
          P.map (Int.castRingHom _) = t (geo F L v ^ (j.val+1) * i)) ∧
        ∀ x : Pack v A, toC P = (x.U.ρ (phi v ^ (j.val+1) * a)).charpoly := by
    obtain ⟨P,b,r,e⟩ := h.pos (Nat.succ_pos j.val) a ha
    change _ = t (send v L (phi v ^ _ * a)) at r
    rw [map_mul, map_pow, send_phi, hi] at r
    exact ⟨P,⟨b,r⟩,e⟩
  constructor
  · have lift (j : Fin (2*A.dim)) (i : imageI F v L) :
        ∃ P, Box (2*A.dim) (v.q ^ (j.val+1)) P ∧
          P.map (Int.castRingHom _) = t (geo F L v ^ (j.val+1) * i) := by
      obtain ⟨a,ha,hi⟩ := (send_imageI v L).ge i.property
      obtain ⟨P,s,-⟩ := entry j i a ha hi
      exact ⟨P,s⟩
    exact ⟨fun j i => (lift j i).choose, fun j i => (lift j i).choose_spec⟩
  · intro D hd
    refine ⟨h.av,big,(town K).eulerOk h.av, ((town K).counted h.av).shape, ?_, ?_⟩
    · intro x j i a ha hi
      obtain ⟨P, ⟨b,r⟩, e⟩ := entry j i a ha hi
      have bp : 2*(1+v.q^(j.val+1))^(2*A.dim) < ℓ.val := by
        have q1 := v.one_lt_q.le
        refine lt_of_le_of_lt ?_ big.2.2
        gcongr
        exact j.isLt
      rw [box_eq bp (hd j i).1 b ((hd j i).2.trans r.symm)]
      exact e x
    · obtain ⟨x,-,f,hf,tr⟩ := h.at_realization
      refine ⟨f,hf,fun y a ha => ?_⟩
      rw [trace_indep h.av y x a ha]
      exact tr a

omit h big in
private theorem recover_eq {g : ℕ} {D} {P Q : Polynomial ℤ}
    (p : Recover F v L g D P) (q : Recover F v L g D Q) :
    toC P = toC Q := by
  have cards (R : Polynomial ℤ) (r : Recover F v L g D R) :
      (toC R).roots.card ≤ 2*g :=
    (card_roots' _).trans (natDegree_map_le.trans r.1.degree)
  have nz (R : Polynomial ℤ) (r : Recover F v L g D R) :
      ∀ z ∈ (toC R).roots, z ≠ 0 := by
    rintro z hz rfl
    have e := (mem_roots (r.1.monic.map _).ne_zero).mp hz
    rw [IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_map] at e
    exact r.2.1 (Int.cast_injective (e.trans Int.cast_zero.symm))
  apply monic_eq_of_roots (p.1.monic.map _) (q.1.monic.map _)
  apply BSD.P8.Sonar.Postcard.Zeta.eq_of_powers (nz P p) (nz Q q) _ (cards P p) (cards Q q)
  rintro (_|j) hj
  · simp at hj
  let i : Fin (2*g) := ⟨j,(Finset.mem_Icc.mp hj).2⟩
  exact (p.2.2 i).trans (q.2.2 i).symm

private theorem Genuine.done :
    finish F v L A.dim ℓ t (Correct F A v) := by
  refine ⟨h.central, (h.lifts big).1, fun D hd => ?_⟩
  have faithful := (h.lifts big).2 D hd
  obtain ⟨P,b,c,right⟩ := (town K).rightPoly_exists h.av rfl v
  have r := faithful.recover right b c
  refine ⟨⟨P,r⟩,fun Q q => ⟨stop v L, ?_⟩⟩
  exact faithful.read ((recover_eq q r).trans right)

end

private theorem exists_big (v : FPlace K) (g : ℕ) : ∃ ℓ, Big F v g ℓ := by
  obtain ⟨ℓ,b,p⟩ := Nat.exists_infinite_primes
    (2*g+2 + v.p.val + 2*(1+v.q^(2*g))^(2*g) + 1)
  have h : 2*g+2 < ℓ ∧ ℓ ≠ v.p.val ∧ 2*(1+v.q^(2*g))^(2*g) < ℓ := by omega
  exact ⟨⟨ℓ,p⟩, h.1,fun e => h.2.1 (congrArg Subtype.val e),h.2.2⟩

end Letter

open Letter

variable (K)

/-- Usage of good-query and class-hit results. -/
public theorem letterResult (stamp : StampResult F)
    (hits : ∀ S L, Clear F S L → ∀ σ, ∃ v ∉ S, IsConj (geo F L v) σ) :
    LetterResult F := by
  intro g S T θ y A range two cert av he safe err
  subst g
  intro v
  unfold query
  split_ifs with inside
  · refine ⟨exists_big v A.dim, fun ℓ big => ⟨above_exists S ℓ, ?_⟩⟩
    rintro S' ⟨ss,above⟩
    refine ⟨cover_exists _ _, fun L cover => ⟨?_,fun w hw => ?_⟩⟩
    · choose w huw using hits S' L cover.1
      exact ⟨w,huw⟩
    · apply stamp _ S T θ y A range two cert av rfl safe err w
        (fun σ hv => (hw σ).1 (ss hv))
      intro R hr
      have safe' : Safe F S' A := fun v hv => safe v (fun hv' => hv (ss hv'))
      exact (genuine v A L ℓ av S' safe' above big.2.1 cover w hw R hr).done big
  · apply stamp _ S T θ y A range two cert av rfl safe err _ (fun _ => inside)
    intro R hr
    exact good v ((town K).eulerOk av) ((town K).counted av).shape (safe v inside) (hr ())

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
