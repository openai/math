module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Goals
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Roster
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Vertical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Horizon
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree

/-!
# Unramified local comparison for universal twist

The Frobenius difference on inertia H¹ (even with ramified
coefficients) is invertible at the vertical prime. Vertical
localization is injective there (inertia-constant coefficients).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length

open Nat (Primes)
open Common Patch Function Brand PowerSeries
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable {R : Type} [CommRing R] (T : Submonoid R)

theorem localized_matrix [IsDomain R] (ne : (0:R) ∉ T) (M : Matrix ι ι R)
    (h : M.det ∈ T) : Bijective (localized T (actL R M)) := by
  constructor
  · refine localized_inj T (fun x y e => smul_right_injective _
      (show M.det ≠ 0 from fun hz => ne (hz ▸ h)) ?_)
    have a := congrArg (act M.adjugate) (show act M x = act M y from e)
    rw [← mul_act,← mul_act,Matrix.adjugate_mul,smul_act,smul_act,one_act,one_act] at a
    exact a
  · exact localized_surj T (fun y => ⟨_,h, act M.adjugate y, by
      change act _ _ = _
      rw [← mul_act,Matrix.mul_adjugate,smul_act,one_act]⟩)

end

local notation "Z" => ℤ_[p]
local notation "R" => Λ p

/-- Properties of the twist used away from p. -/
structure Signal (χ : Γ →* Λ p) : Prop where
  quiet (q : Primes) (hne : q ≠ p) : ∀ g ∈ (ratPlace q).inertia, χ g = 1
  rich (q : Primes) (hne : q ≠ p) : Rich p (χ (ratPlace q).arithFrob)

/-- Vertical regularity for a linear pencil determinant at a rich value. -/
theorem richDet {a : R} (h : Rich p a)
    (A B : Matrix ι ι Z) (u : IsUnit A.det) :
    ¬ (p.val : R) ∣ (C.mapMatrix A + a • C.mapMatrix B).det := by
  let M : Matrix ι ι (Polynomial Z) :=
    Polynomial.C.mapMatrix A + (Polynomial.X : Polynomial Z) • Polynomial.C.mapMatrix B
  have hz : IsUnit (M.det.coeff 0) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change IsUnit ((Polynomial.evalRingHom 0) M.det)
    have : (Polynomial.evalRingHom 0).mapMatrix M = A := by ext; simp [M]
    rwa [RingHom.map_det,this]
  have e : (Polynomial.eval₂RingHom C a).mapMatrix M =
      C.mapMatrix A + a • C.mapMatrix B := by ext; simp [M]; exact mul_comm _ _
  rw [← e, ← RingHom.map_det]
  exact h.eval₂_of_coeff hz

theorem Signal.reg {χ : Γ →* R} (h : Signal χ)
    (ρ : RepMat Γ ι Z) (q : Primes) (hne : q ≠ p) {b : Z} (hb : IsUnit b) :
    ¬ (p.val : R) ∣
      (twistM χ (pushM C ρ) (ratPlace q).arithFrob - C b • 1).det := by
  rw [twistM_apply,pushM_apply,sub_eq_neg_add]
  have : -(C b • (1 : Matrix ι ι R)) = C.mapMatrix ((-b) • 1) := by
    ext i j : 1; by_cases e : i = j <;> simp [e]
  rw [this]
  apply richDet (h.rich q hne)
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  exact hb.neg.pow _

variable {q : Primes} {S : Finset Primes}
abbrev ocean (ρ : RepMat Γ ι Z) (χ : Γ →* R) :=
  twistM χ (pushM C ρ)

private lemma retract {a : R} (ha : ¬ (p.val : R) ∣ a) :
    ∃ f : R →ₗ[Z] R, ∀ b, f (a*b) = b := by
  have := Tight.complete Z Z
  have h : map (IsLocalRing.residue Z) a ≠ 0 := by
    rw [← map_natCast (C («R»:=Z)) p.val,C_dvd] at ha
    simpa [PowerSeries.ext_iff, IsLocalRing.residue_eq_zero_iff,
      PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] using ha
  exact ⟨{ toFun := fun b => b /ʷ a
           map_add' := fun _ _ => add_weierstrassDiv ..
           map_smul' := fun _ _ => smul_weierstrassDiv .. }, fun b =>
    (IsWeierstrassDivision.unique h (r := 0) ⟨by simp,by simp⟩).1.symm⟩

private lemma off_unit (hne : q ≠ p) : IsUnit (q.val : Z) :=
  PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
    ((Nat.coprime_primes p.2 q.2).mpr (fun e => hne (Subtype.ext e.symm))))

lemma off_unit_lift (hne : q ≠ p) : IsUnit (q.val : R) := by
  simpa using (off_unit hne).map PowerSeries.C

namespace Signal

variable {χ : Γ →* Λ p} (s : Signal χ)
    (ρ : RepMat Γ ι (ℤ_[p])) (h : Ready S (ocean ρ χ))
    (hne : q ≠ p)
include s hne

open Inertia (weir)
abbrev here : CRep (Λ p) (GalAbs ℚ_[q]) := localAt (roster h R) q
local notation "M" => here (q := q) ρ h
local notation "F" => ℚ_[q]

lemma vertical (T : Submonoid R) (ne : (0:R) ∉ T)
    (hd : ∀ a : R, ¬ (p.val : R) ∣ a → a ∈ T) :
    Bijective (localized T (weir M)) := by
  suffices a : Surjective (localized T (weir M)) from
    ⟨OrzechProperty.injective_of_surjective_endomorphism _ a,a⟩
  apply weir_surjective
  have hc := hd _ (s.reg ρ q hne (off_unit hne))
  rw [map_natCast] at hc
  have d : (M).ρ (localFrob F) - (q.val:R) • LinearMap.id =
      actL R (ocean ρ χ (ratPlace q).arithFrob - (q.val:R) • 1) := by
    rw [map_sub,map_smul]
    rw [show actL R (1 : Matrix ι ι R) = LinearMap.id from LinearMap.ext (fun _ => one_act _)]
    rfl
  rw [d]
  exact (localized_matrix T ne _ hc).2

private lemma keeps (f : R →ₗ[Z] R) {y : M} (hy : y ∈ (M).soot) :
    f ∘ y ∈ (M).soot := by
  refine Submodule.iSup_induction (motive := fun y : M => f ∘ y ∈ (M).soot) _ hy ?_ ?_ ?_
  · rintro ⟨g,hg⟩ _ ⟨x,rfl⟩
    let D := (ratPlace q).loc g
    have eq : (M).ρ g = actL R (C.mapMatrix (ρ D)) := by
      change actL _ (ocean ρ χ D) = _
      rw [ocean, twistM_apply,pushM_apply,s.quiet q hne D ⟨g,hg,rfl⟩,one_smul]
      rfl
    convert! (M).mem_soot hg (f ∘ x) using 1
    change f ∘ ((M).ρ g x - x) = _
    rw [eq]
    funext i
    simp [act_eq, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by
      rw [show C = algebraMap Z R from rfl, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  · convert! (M).soot.zero_mem; exact funext fun i => map_zero f
  · intro x y hx hy
    rw [show (f ∘ (x+y) : M) = f ∘ x + f ∘ y from funext fun _ => map_add f _ _]
    exact add_mem hx hy

lemma injective : Injective (weir M) := by
  let T : Submonoid R := {
    carrier := {a | ¬ (p.val : R) ∣ a}
    one_mem' := (vertical_prime p).not_dvd_one
    mul_mem' := fun h k e => k (((vertical_prime p).dvd_or_dvd e).resolve_left h) }
  rw [injective_iff_map_eq_zero]
  intro x hx
  have e : shift T x = shift T 0 :=
    (s.vertical ρ h hne T (fun h => h (dvd_zero _)) (fun _ => id)).1
      (by rw [shifted,shifted,hx,map_zero (weir _)])
  obtain ⟨⟨a,ha⟩,ea⟩ := IsLocalizedModule.exists_of_eq (S := T) e
  obtain ⟨y,rfl⟩ := (M).soot.mkQ_surjective x
  change a • (M).soot.mkQ y = a • (0 : sootQ M) at ea
  rw [smul_zero, ← map_smul] at ea
  obtain ⟨f,hf⟩ := retract ha
  have k := s.keeps ρ h hne f ((Submodule.Quotient.mk_eq_zero _).mp ea)
  rw [show (f ∘ (a • y) : M) = y from funext fun _ => hf _] at k
  exact (Submodule.Quotient.mk_eq_zero _).mpr k

open CRep

private theorem vanish (z : (M).Z1) :
    ∃ x, ∀ g ∈ localInertia F, z g = (M).ρ g x - x := by
  have hz : H1.mk ((M).restZ1 (Inertia.incl q) z) = 0 := by
    obtain ⟨c,e⟩ := (M).h1Equiv.surjective (H1.mk z)
    rw [← restH1_mk, ← e, ← h1Equiv_rest,
      Inertia.rest_zero M (off_unit_lift hne) (s.injective ρ h hne), map_zero]
  obtain ⟨x,hx⟩ := (H1.mk_eq_zero_iff _).mp hz
  exact ⟨x,fun g hg => congrArg (fun z : (Inertia.res M).Z1 => z ⟨g,hg⟩) hx.symm⟩

omit hne in
theorem unram : FullyUnram p (roster h R) :=
  fun _ ne => s.vanish ρ h ne

end Signal

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length
