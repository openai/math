module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.CohomPlaces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PassBK
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gear

import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Cyclotomic splitting fields and cocycles for the Kato period law bridge
-/

set_option autoImplicit false
set_option maxHeartbeats 30000

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open BSDSpec.Kato Common P6.Patch
open Nat (Primes)
open scoped LocalNorm PowerSeries.WithPiTopology

namespace Compass

open Hodge

variable (p : Primes) (n : ℕ)

/-! ### Explicit splitting port -/

open IntermediateField

def tide : Port p where
  toIntermediateField := ℚ_[p]⟮zeta p n⟯
  finiteDimensional := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  isGalois := by
    refine isGalois_iff.mpr ⟨inferInstance, normal_iff_forall_map_le'.mpr fun g => ?_⟩
    rw [adjoin_map, Set.image_singleton, adjoin_simple_le_iff]
    change g _ ∈ _
    rw [cycMod_spec g (zeta_primitive p n).pow_eq_one]
    exact pow_mem (mem_adjoin_simple_self ℚ_[p] (zeta p n)) _

/-- Deck quotient. -/
def index : BSDSpec.Kato.Γ →* Deck p n :=
  (reduce p n).comp (cyc ℚ p)

lemma index_eq (g) : index p n g = reduce p n (κ p g) := rfl

lemma tide_range : (tide p n).cove.range = ℚ_[p]⟮zeta p n⟯ := by
  ext x
  exact ⟨fun ⟨y,h⟩ => h ▸ y.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩

lemma index_loc_of_fix (g : GalAbs ℚ_[p]) (h : g (zeta p n) = zeta p n) :
    index p n (placesQ.loc p g) = 1 := by
  rw [index, MonoidHom.comp_apply,
    ← cyc_restrict p g _ (placesQ.ι p) (fun x => (placesQ.restriction p g x).symm)]
  apply Units.ext
  change PadicInt.toZModPow n _ = 1
  rw [cyc_toZModPow]
  simpa using ((cycMod_unique_nat g (zeta_primitive p n) 1).mpr (by rwa [pow_one]))

lemma index_res (g : GalAbs (tide p n)) :
    index p n ((tide p n).res g) = 1 := by
  rw [Port.res_eq]
  exact index_loc_of_fix p n _ ((tide p n).fix g ⟨_,mem_adjoin_simple_self ℚ_[p] (zeta p n)⟩)

/-! ### Reading a ratio in the local field -/

variable {p n}

/-- Prescribed dual exponential values. -/
def target (b : ℤ_[p]) (d : Deck p n → Qbar) (a : Deck p n) : Closure p :=
  algebraMap ℚ_[p] _ b * placesQ.ι p (d a)

section ratio

variable {W : WeierstrassCurve ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : Frame W p placesQ ι} {v : ι → ℤ}
variable {d : Deck p n → Qbar}
variable (h : Ratio F v n d)
include h

lemma act_target (b : ℤ_[p]) (g : GalAbs ℚ_[p]) (a : Deck p n) :
    g (target b d a) = target b d (index p n (placesQ.loc p g) * a) := by
  rw [target, map_mul, g.commutes, ← placesQ.restriction, h.covariance, target, index_eq]

lemma target_mem (b : ℤ_[p]) (a : Deck p n) : target b d a ∈ (tide p n).toIntermediateField := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (tide p n).toIntermediateField, mem_fixedField_iff]
  intro g hg
  rw [act_target h, index_loc_of_fix, one_mul]
  exact (IntermediateField.mem_fixingSubgroup_iff ..).mp hg _ (mem_adjoin_simple_self ℚ_[p] (zeta p n))

/-- A component of the prescription transported by g. -/
def Balanced (F : Frame W p placesQ ι) (v : ι → ℤ) (b : ℤ_[p])
    (j : Warp p) (χ : Deck p n →* ℂ) (e : ℤ) (D : Deck p n → Closure p) : Prop :=
  ∀ g : GalAbs ℚ_[p],
    F.period (F.y e) * (∑ a, χ a * j.iso (g (D a))) =
      j.base ((F.pair (F.y e) v * b : ℤ_[p])) * F.L n χ *
        (χ (index p n (placesQ.loc p g)))⁻¹

omit h in
lemma iso_target (b : ℤ_[p]) (j : Warp p) (a : Deck p n) :
    j.iso (target b d a) = j.base b * placesQ.ιInf (d a) := by
  rw [target, map_mul]
  exact congrArg _ (j.compat _)

lemma balanced_target (b : ℤ_[p]) (j : Warp p) (χ : Deck p n →* ℂ) (e : ℤ)
    (he : χ (-1) = e) :
    Balanced F v b j χ e (target b d) := by
  intro g
  simp_rw [act_target h, iso_target]
  let r := index p n (placesQ.loc p g)
  rw [← Equiv.sum_comp (Equiv.mulLeft r⁻¹)]
  change F.period (F.y e) * ∑ a, χ (r⁻¹ * a) * (j.base b * placesQ.ιInf (d (r * (r⁻¹ * a)))) = _
  simp_rw [mul_inv_cancel_left, map_mul]
  push_cast
  simp_rw [χ.map_inv, mul_mul_mul_comm (χ r)⁻¹ (χ _) (j.base b)]
  rw [← Finset.mul_sum, mul_left_comm, h.fourier χ e he, map_mul j.base, map_intCast]
  dsimp [r]
  ring

omit h in
private lemma dual_injective {G : Type} [CommGroup G] [Fintype G] (f g : G → ℂ)
    (hf : ∀ χ : G →* ℂ, (∑ a, χ a * f a) = ∑ a, χ a * g a) : f = g := by
  have inj : Function.Injective (fun a : G => (MonoidHom.eval a : (G →* ℂ) →* ℂ)) := by
    intro a b hab
    exact (CommGroup.forall_apply_eq_apply_iff G (M := ℂ)).mp (fun φ =>
      Units.ext (DFunLike.congr_fun hab ((Units.coeHom ℂ).comp φ)))
  have lin := (linearIndependent_monoidHom (G →* ℂ) ℂ).comp _ inj
  funext a
  refine sub_eq_zero.mp (Fintype.linearIndependent_iff.mp lin (fun x => f x - g x) ?_ a)
  funext χ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change ∑ x, (f x - g x) * χ x = 0
  simp_rw [mul_comm _ (χ _), mul_sub, Finset.sum_sub_distrib, hf χ, sub_self]

omit h in
lemma period_ne (e : ℤ) (he : e = 1 ∨ e = -1) : F.period (F.y e) ≠ 0 := by
  rw [Ne, ← map_zero F.period, F.injective.eq_iff]
  intro hz
  obtain ⟨w,hw⟩ := (F.signs e he).2.2.2
  simp [hz] at hw

/-- All components uniquely prescribe the readouts, by Fourier uniqueness already
at identity. -/
lemma eq_target (b : ℤ_[p]) (j : Warp p) (D : Deck p n → Closure p)
    (bal : ∀ χ : Deck p n →* ℂ, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ χ (-1) = e ∧
      Balanced F v b j χ e D) :
    D = target b d := by
  have : j.iso ∘ D = j.iso ∘ target b d := by
    apply dual_injective
    intro χ
    obtain ⟨e,he,hχ,eq⟩ := bal χ
    exact mul_left_cancel₀ (period_ne (F := F) e he)
      ((eq 1).trans (balanced_target h b j χ e hχ 1).symm)
  exact funext fun a => j.iso.injective (congrFun this a)

end ratio

/-! ### Local cocycles on taking each label -/

variable (T : Tower p)

abbrev twist : BSDSpec.Kato.Γ →* T.Ω :=
  (Units.coeHom _).comp (T.ψ.comp (cyc ℚ p))

lemma evalLabel_twist (g : GalAbs (tide p n)) :
    T.evalLabel n (twist T ((tide p n).res g)) = 1 := by
  rw [twist]
  change T.evalLabel n (T.ψ _).val = 1
  rw [T.evalLabel_ψ]
  exact congrArg (fun a => MonoidAlgebra.single a (1 : ℤ_[p])) (index_res p n g)

/-- Label extraction as a continuous additive function. -/
def pick (a : Deck p n) : T.Ω →+ ℚ_[p] where
  toFun x := (T.evalLabel n x).coeff a
  map_zero' := by simp
  map_add' := by simp

lemma continuous_pick (a : Deck p n) : Continuous (pick T a) :=
  continuous_subtype_val.comp (T.continuous_evalLabel n a)

lemma pick_mul (a : Deck p n) (g : GalAbs (tide p n)) (t : ℤ_[p]) (x : T.Ω) :
    pick T a ((twist T ((tide p n).res g) * algebraMap ℤ_[p] _ t) * x) =
      t * pick T a x := by
  simp only [pick, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_mul, map_mul, evalLabel_twist, one_mul, AlgHom.commutes, ← Algebra.smul_def]
  simp

variable {E : EC ℚ} {z : BSDSpec.Kato.Γ → E.cofShape → T.Ω}

/-- Presentation by label cocycles. -/
def Chart (z : BSDSpec.Kato.Γ → E.cofShape → T.Ω)
    (w : Deck p n → E.wire (tide p n)) : Prop :=
  ∀ a g i, w a g i = pick T a (z ((tide p n).res g) i)

open scoped _root_.Matrix

lemma exists_chart (law : Law (E.gear p (twist T)) z) (cont : Continuous z) (n : ℕ) :
    ∃ w : Deck p n → E.wire (tide p n), Chart T z w := by
  let V := (E.cof.over p (tide p n).emb).V
  refine ⟨fun a => CRep.Z1.mk (M := V)
    (fun g => pick T a ∘ z ((tide p n).res g)) ?_ ?_, fun a g i => rfl⟩
  · exact continuous_pi fun i =>
      (continuous_pick T a).comp ((continuous_apply i).comp (cont.comp (Port.res _).continuous))
  · intro g h
    let G := (tide p n).res
    change _ = (pick T a ∘ z (G g)) + ((E.cof.act p (G g)).map
      (algebraMap ℤ_[p] ℚ_[p])) *ᵥ (pick T a ∘ z (G h))
    rw [map_mul, law, act_eq, E.gear_apply]
    funext i
    simp only [Function.comp_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, map_add, map_sum, pick_mul]
    rfl

variable {T} {w : Deck p n → E.wire (tide p n)}

lemma Chart.eq (c : Chart T z w) (a : Deck p n) (g) :
    label placesQ T z n a ((tide p n).cove.iota g) = w a g := by
  funext i
  rw [c a g i, Port.res_eq]
  rfl

lemma Chart.presentation (c : Chart T z w) (j : Warp p) (χ : Deck p n →* ℂ)
    (f : T.Ω → ℂ)
    (hf : ∀ x, f x = ∑ a, χ a * j.base ((T.evalLabel n x).coeff a))
    (g i) :
    f (z ((tide p n).res g) i) = ∑ a, χ a * j.base (w a g i) := by
  rw [hf]
  exact Finset.sum_congr rfl fun a _ => by rw [c a g i]; rfl

def readings (w : Deck p n → E.wire (tide p n)) (a : Deck p n) : Closure p :=
  E.bdReading (tide p n) (w a)

variable {W : WeierstrassCurve ℤ} (F : Frame W p placesQ E.cofShape)

/-- In label coordinates and for a compatible complex character specialization,
the branch test prescription amounts to `Balanced` for the label readouts. -/
lemma Chart.pass_iff (c : Chart T z w) (j : Warp p) (χ : Deck p n →* ℂ)
    (f : T.Ω → ℂ)
    (hf : ∀ x, f x = ∑ a, χ a * j.base ((T.evalLabel n x).coeff a))
    (ν : GalAbs ℚ →* ℂ) (hν : ∀ g, ν g = χ (index p n g))
    (hperiod : ∀ y, F.period y = E.readingPeriod y)
    (v : E.cofShape → ℤ) (b : ℤ_[p]) (e : ℤ) :
    E.Pass (F.y e) j ν (fun g => f ∘ z g)
        (j.base ((F.pair (F.y e) v * b : ℤ_[p])) * F.L n χ) ↔
      Balanced F v b j χ e (readings w) := by
  have sees := Port.sees_of_res (K := tide p n) ν
    (fun g => by rw [hν, index_res, map_one])
  rw [EC.pass_bk_iff (c.presentation j χ f hf) _ sees]
  simp_rw [hν, ← hperiod]
  rfl

end Compass
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
