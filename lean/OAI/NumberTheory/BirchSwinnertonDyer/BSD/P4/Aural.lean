module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Springlet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Marking
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.SRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.AmbientMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Slice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CategoryTheory Common
open scoped _root_.Matrix
namespace Coeff

variable {X : Coeff} {S : Finset Nat.Primes} {p : Nat.Primes}

lemma Small.of_good (hp : p ∈ S) (h : ∀ q ∉ S, X.GoodAt q) : X.Small S p := by
  intro q hq σ hσ
  obtain ⟨τ,hτ,rfl⟩ := hσ
  refine LinearMap.ext fun _ => ?_
  change (X.atPrime q.p p).act τ *ᵥ _ = _
  rw [(h q.p hq).unram (fun e => hq (e ▸ hp)) hτ, Matrix.one_mulVec]
  rfl

end Coeff

namespace Marking

variable {Y : Primary} (B : Marking Y) (p : Nat.Primes)

/-- Test a rational cocycle by the differential of the Betti lift. -/
def Hears (z : GalAbs ℚ → Y.obj.ι → ℚ_[p]) : Prop :=
  ∀ g, B.ι.hom.matrix.castInt ℚ_[p] *ᵥ z g =
    (B.E.obj.matRep p).rational.act g *ᵥ (fun i => (B.lift i : ℚ_[p])) - (fun i => (B.lift i : ℚ_[p]))

def aural : (B.E.obj.archRep p).Amb ratInf.loc 0 :=
  ⟨⟨fun _ i => B.lift i,continuous_const⟩,
    fun _ _ => (Coeff.invariant_cast B.lift B.conj_lift _).symm⟩

lemma aural_apply (x : Fin 1 → GalAbs ℚ) (i : B.E.obj.ι) :
    (B.aural p).1 x i = B.lift i := rfl

lemma aural_cycle :
    ((B.E.obj.archRep p).ambient ratInf.loc).d 0 (0+1) (B.aural p) = 0 := by
  erw [CRep.ambient_d]
  refine Subtype.ext (ContinuousMap.ext fun x => ?_)
  change Simplex.δ (B.aural p).1 x = 0
  simp [Simplex.δ, Fin.sum_univ_two, aural]

end Marking

namespace Springlet

lemma exists_sigma (p : Nat.Primes) :
    ∃ r : C(GalAbs ℚ, GalAbs ℚ_[p]), r 1 = 1 ∧
      ∀ g h, r (g * (ratPlace p).loc h) = r g * h :=
  exists_slice _ (ratPlace p).loc_injective

variable {p : Nat.Primes}

def sigma (p : Nat.Primes) := (exists_sigma p).choose

lemma sigma_mul (g : GalAbs ℚ) (h : GalAbs ℚ_[p]) :
    sigma p (g * (ratPlace p).loc h) = sigma p g * h :=
  (exists_sigma p).choose_spec.2 _ _

lemma sigma_one : sigma p 1 = 1 :=
  (exists_sigma p).choose_spec.1

lemma sigma_loc (h : GalAbs ℚ_[p]) : sigma p ((ratPlace p).loc h) = h := by
  simpa [sigma_one] using sigma_mul 1 h


variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : LocalRep p ι} (s : Springlet X)

def ta (g : GalAbs ℚ) : s.E.toCRep :=
  s.E.toCRep.ρ (sigma p g)⁻¹ s.lift

lemma continuous_ta : Continuous s.ta :=
  CRep.continuous_ρ (sigma p).continuous.inv continuous_const

lemma ta_mul (g : GalAbs ℚ) (h : GalAbs ℚ_[p]) :
    s.ta (g * (ratPlace p).loc h) = s.E.toCRep.ρ h⁻¹ (s.ta g) := by
  rw [ta,sigma_mul,mul_inv_rev,map_mul]
  rfl

lemma ta_eq (g) : s.ta g = Sum.elim (s.z (sigma p g)⁻¹) (fun _ => 1) := by
  rw [ta,sub_eq_iff_eq_add.mp (s.diff _),inj_apply]
  funext i
  cases i <;> simp [lift]

lemma ta_last (g) : s.ta g (.inr ()) = 1 := by rw [ta_eq]; rfl

def aural : X.toCRep.Amb (ratPlace p).loc 1 :=
  ⟨⟨fun x => s.z (sigma p (x 1))⁻¹ - s.z (sigma p (x 0))⁻¹,
     Continuous.sub
        (s.z.continuous.comp (((sigma p).continuous.comp (continuous_apply (1 : Fin 2))).inv))
        (s.z.continuous.comp (((sigma p).continuous.comp (continuous_apply (0 : Fin 2))).inv))⟩, by
    intro x h
    dsimp only [ContinuousMap.coe_mk]
    erw [sigma_mul (x 1) h, sigma_mul (x 0) h, mul_inv_rev, mul_inv_rev,
      s.z.mul, s.z.mul, map_sub]
    abel⟩

lemma aural_apply (x : Fin 2 → GalAbs ℚ) (i : ι) :
    s.aural.1 x i = s.ta (x 1) (.inl i) - s.ta (x 0) (.inl i) := by
  rw [ta_eq,ta_eq]; rfl

lemma aural_ta (x : Fin 2 → GalAbs ℚ) :
    s.inj.hom (s.aural.1 x) = s.ta (x 1) - s.ta (x 0) := by
  rw [inj_apply]
  funext i
  rcases i with i | ⟨⟩
  · exact s.aural_apply ..
  · simp [ta_eq]

lemma res_aural (x : Fin 1 → GalAbs ℚ_[p]) :
    ((X.toCRep.ambientRes (ratPlace p).loc).f 1 s.aural : X.toCRep.Cochain 1) x = s.z (x 0) := by
  change s.z (sigma p ((ratPlace p).loc ((x 0)⁻¹ * 1)))⁻¹ -
    s.z (sigma p ((ratPlace p).loc 1))⁻¹ = _
  rw [sigma_loc,sigma_loc,mul_one,inv_inv,inv_one,s.z.one,sub_zero]

end Springlet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
