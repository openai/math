module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Ballast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Unram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LocalRep

/-!
# Matrix twists: local costs

An input polynomial tag describes each local Euler factor via the
rational action on inertia coinvariants. We match it to the cost of
local H² after twisting by a signal.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length

open Common CRep Function Patch Brand PowerSeries
open Nat (Primes)
open scoped PowerSeries.WithPiTopology TensorProduct

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable {R : Type} [CommRing R]

variable (O : Type) [CommRing O] [Algebra R O]

variable (ι R) in
private def flatPi : O ⊗[R] (ι → R) ≃ₗ[O] (ι → O) :=
  (IsBaseChange.pi (fun _ => Algebra.linearMap R O)
    (fun _ => IsBaseChange.linearMap ..)).equiv

private theorem flat_act (M : Matrix ι ι R) (x : O ⊗[R] (ι → R)) :
    flatPi ι R O ((actL R M).baseChange O x) =
      act ((algebraMap R O).mapMatrix M) (flatPi ι R O x) := by
  induction x with
  | add _ _ ih jh => rw [map_add,map_add,map_add,ih,jh, act_add]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, flatPi, IsBaseChange.equiv_tmul,IsBaseChange.equiv_tmul, act_smul]
    exact congrArg (a • ·) (funext ((algebraMap R O).map_mulVec M x))

end

variable {p q : Primes} {S : Finset Primes}
local notation "Z" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "R" => Λ p
local notation "F" => ℚ_[q]

/-- Spec of local Euler value b. The polynomial here is
already reversed, evaluated at the twist character on arithmetic Frobenius.
It has constant term 1, so vertical nondivisibility follows automatically. -/
structure Beacon (q : Primes) (ρ : RepMat Γ ι Z) (χ : Γ →* R) (b : R) where
  rep : P4.MatRep Z (GalAbs ℚ_[q]) ι
  action (g) : rep.act g = ρ ((ratPlace q).loc g)
  poly : Polynomial Z
  start : poly.coeff 0 = 1
  matches_poly :
    poly.map (algebraMap Z K) =
      ((q.val:K)⁻¹ • rep.V.ash (localFrob _)).charpoly.reverse
  value : b = poly.eval₂ PowerSeries.C (χ (ratPlace q).arithFrob)

variable {ρ : RepMat Γ ι (ℤ_[p])} {χ : Γ →* Λ p} {b : Λ p}

variable (h : Ready S (ocean ρ χ)) (B : Beacon q ρ χ b)

local notation "M" => localAt (roster h R) q
local notation "V" => B.rep.V

section
variable {O : Type} [CommRing O] [Algebra (Λ p) O] [Algebra ℚ_[p] O]
local notation "i" => algebraMap R O
local notation "j" => algebraMap K O
local notation "k" => algebraMap Z K

private theorem ocean_rep
    (sq : ∀ z : Z, j (k z) = i (C z)) (g : GalAbs F) :
    (i).mapMatrix (ocean ρ χ ((ratPlace q).loc g)) =
      i (χ ((ratPlace q).loc g)) • (j).mapMatrix ((k).mapMatrix (B.rep.act g)) := by
  rw [ocean,twistM_apply,pushM_apply,B.action]
  ext
  simp
  rw [← sq]
  rfl

private theorem through
    (sq : ∀ z : Z, j (k z) = i (C z)) :
    ∃ e : O ⊗[R] M ≃ₗ[O] O ⊗[K] V,
      ∀ g x, e (((M).ρ g).baseChange O x) =
        i (χ ((ratPlace q).loc g)) • ((V).ρ g).baseChange O (e x) := by
  let m : O ⊗[R] M ≃ₗ[O] (ι → O) := flatPi _ _ _
  let v : O ⊗[K] V ≃ₗ[O] (ι → O) := flatPi _ _ _
  let e := m.trans v.symm
  have eqa (x) : v (e x) = m x := v.apply_symm_apply _
  refine ⟨e, fun g x => ?_⟩
  have em : m (((M).ρ g).baseChange O x) =
      act ((i).mapMatrix (ocean ρ χ ((ratPlace q).loc g))) (m x) := flat_act _ _ _
  have ev : v (((V).ρ g).baseChange O (e x)) =
      act ((j).mapMatrix ((k).mapMatrix (B.rep.act g))) (v (e x)) := flat_act _ _ _
  apply v.injective
  rw [eqa,em,map_smul,ev,eqa,ocean_rep B sq,smul_act]

include B in
private theorem beacon_eval
    (sq : ∀ z : Z, j (k z) = i (C z)) :
    i b = Polynomial.aeval (i (χ (ratPlace q).arithFrob))
      (((q.val:K)⁻¹ • (V).ash (localFrob _)).charpoly.reverse) := by
  nth_rw 1 [B.value]
  rw [← B.matches_poly, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂,
    show (j).comp k = (i).comp C from RingHom.ext sq]

end

variable (v : Ideal (Λ p)) [v.IsPrime] (hh : v.height = 1)
local notation "T" => v.primeCompl
local notation "O" => Localization T

include hh

theorem vertical_compl (hv : (p.val:R) ∈ v) {x : R}
    (hn : ¬ (p.val:R) ∣ x) : x ∈ T := by
  change x ∉ v
  rwa [vertical_slot p v hh hv, Ideal.mem_span_singleton]

include B in
theorem local_token (s : Signal χ) (hne : q ≠ p) :
    gauge T ((M).H 2) = toll T b := by
  have uq := off_unit_lift hne
  by_cases hv : (p.val:R) ∈ v
  · apply vertical_cost uq
    · exact (s.vertical ρ h hne T (fun hz => hz v.zero_mem)
        (fun _ ha => vertical_compl v hh hv ha)).2
    · rw [B.value]
      exact vertical_compl v hh hv ((s.rich q hne).eval₂_of_coeff
        (show IsUnit (B.poly.coeff 0) by rw [B.start]; exact isUnit_one))
  have u : ∀ y : nonZeroDivisors Z, IsUnit (((algebraMap R O).comp C) y.val) :=
    fun y => IsLocalization.map_units O
      (⟨_,horizontal_half p v hv (nonZeroDivisors.ne_zero y.property)⟩ : T)
  let := (IsLocalization.lift u : K →+* O).toAlgebra
  have sq (z : Z) : algebraMap K O (algebraMap Z K z) = algebraMap R O (C z) :=
    IsLocalization.lift_eq u z
  obtain ⟨e,he⟩ := through h B sq
  have := dvr_slot v hh
  refine horizontal_cost uq T («V» := V) (Nat.cast_ne_zero.mpr q.prop.ne_zero)
    e (fun g hg x => ?_) _ (he (localFrob F)) (beacon_eval B sq)
  refine (he g x).trans ?_
  rw [s.quiet q hne ((ratPlace q).loc g) ⟨g,hg,rfl⟩, map_one,one_smul]

private theorem clear_sight (s : Signal χ)
    (ax : ∃ g : Γ, ∃ a : Z, a ≠ 0 ∧ (ocean ρ χ g - 1).det = C a) :
    ∃ g : Γ, (ocean ρ χ g - 1).det ∈ T := by
  by_cases hv : (p.val:R) ∈ v
  · obtain ⟨r,ne⟩ := exists_ne p
    have h := vertical_compl v hh hv (s.reg ρ r ne isUnit_one)
    rw [map_one,one_smul] at h
    exact ⟨_,h⟩
  obtain ⟨g,a,ha,e⟩ := ax
  exact ⟨g,e.symm ▸ horizontal_half p v hv ha⟩

omit hh in
private theorem diff_bij {A : RepMat Γ ι R} (ha : Ready S A)
    {g : Γ} (hg : (A g - 1).det ∈ T) :
    Bijective (localized T (diff (roster ha R) (GalS.proj ℚ S g))) := by
  have d : diff (roster ha R) (GalS.proj ℚ S g) = actL R (A g - 1) := by
    rw [map_sub,show actL R (1 : Matrix ι ι R) = LinearMap.id from
      LinearMap.ext (fun _ => one_act _)]
    rfl
  rw [d]
  exact localized_matrix T (fun hz => hz v.zero_mem) _ hg

theorem sight (s : Signal χ)
    (ax : ∃ g : Γ, ∃ a : Z, a ≠ 0 ∧ (ocean ρ χ g - 1).det = C a) :
    ∃ g, Bijective (localized T (diff (roster h R) g)) := by
  obtain ⟨g,hg⟩ := clear_sight v hh s ax
  exact ⟨_,diff_bij v h hg⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length
