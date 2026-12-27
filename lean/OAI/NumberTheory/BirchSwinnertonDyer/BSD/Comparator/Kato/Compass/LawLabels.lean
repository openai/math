module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Compass.LawLocal
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.FontaineActual
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Fontaine.FontaineUnique

/-!
# From identity-label period law to all labels

Witness-level covariance, conjugating the exact period identity.
No use of uniqueness or detection of the dual exponential here.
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
open scoped _root_.Matrix

variable (p : Primes) (n : ℕ)

/-! ### Deck substitutions from the local Galois group -/

/-- Local Deck quotient. -/
def idx : GalAbs ℚ_[p] →* Deck p n :=
  (index p n).comp (placesQ.loc p).toMonoidHom

private lemma onto_reduce : Function.Surjective (reduce p n) := by
  intro a
  cases subsingleton_or_nontrivial (ZMod (p.val^n))
  · exact ⟨1, Units.ext (Subsingleton.elim _ _)⟩
  let f := PadicInt.toZModPow (p := p) n
  have := IsLocalHom.of_surjective f (ZMod.ringHom_surjective f)
  obtain ⟨x,h⟩ := ZMod.ringHom_surjective f a
  have ux : IsUnit x := isUnit_of_map_unit f x (h.symm ▸ a.isUnit)
  exact ⟨ux.unit, Units.ext h⟩

lemma idx_eq (g) : idx p n g = reduce p n (cyc ℚ_[p] p g) := by
  rw [cyc_restrict p g _ (placesQ.ι p) (fun x => (placesQ.restriction p g x).symm)]
  rfl

lemma idx_surjective : Function.Surjective (idx p n) := by
  intro a
  obtain ⟨x,rfl⟩ := onto_reduce p n a
  obtain ⟨g,-,rfl⟩ := cyc_surjective_localInertia p x
  exact ⟨g, idx_eq ..⟩

lemma idx_one_iff (g : GalAbs ℚ_[p]) : idx p n g = 1 ↔ g (zeta p n) = zeta p n := by
  refine ⟨fun h => ?_, index_loc_of_fix p n g⟩
  rw [idx_eq] at h
  have h := congrArg Units.val h
  change PadicInt.toZModPow n _ = 1 at h
  rw [cyc_toZModPow] at h
  simpa using ((cycMod_unique_nat g (zeta_primitive p n) 1).mp (by simpa using h))

/-! ### Through the untwisted label specialization -/

variable {p n}

lemma pick_twist (T : Tower p) (a : Deck p n) (g : GalAbs ℚ_[p]) (t : ℤ_[p]) (x : T.Ω) :
    pick T a ((twist T (placesQ.loc p g) * algebraMap ℤ_[p] _ t) * x) =
      t * pick T ((idx p n g)⁻¹ * a) x := by
  simp only [pick, AddMonoidHom.coe_mk, ZeroHom.coe_mk, twist,
    MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply]
  rw [mul_assoc, map_mul, map_mul, T.evalLabel_ψ, AlgHom.commutes, ← Algebra.smul_def,
    MonoidAlgebra.coeff_single_mul_apply, one_mul, MonoidAlgebra.coeff_smul]
  simp [idx,index]

open BSDSpec

variable (E : EC ℚ) (B : BSDSpec.Fontaine p (zeta p))

private lemma compose_gal (g h) (x) : B.gal g (B.gal h x) = B.gal (g*h) x := by
  obtain ⟨i⟩ := (B.uniqueness (fontaine p)).1
  apply i.e.injective
  rw [i.gal, i.gal, i.gal]
  let y : BDR p := i.e x
  exact (mul_smul g h y).symm

private lemma gal_scalar (g x) : B.gal g (B.scalar x) = B.scalar x := by
  simp only [BSDSpec.Fontaine.scalar, RingHom.comp_apply, B.gal_ι, AlgEquiv.commutes]

private lemma scalar_plus (x) : B.scalar x ∈ B.plus := B.ι_plus _

private def drift (g : GalAbs ℚ_[p]) :
    (E.cofShape → B.D) →+ (E.cofShape → B.D) where
  toFun := diagonal placesQ (E.cof.act p) B g
  map_zero' := by
    have : ⇑(B.gal g) ∘ (0 : E.cofShape → B.D) = 0 := funext fun _ => map_zero _
    simp [diagonal, this]
  map_add' x y := by
    have : ⇑(B.gal g) ∘ (x+y) = (B.gal g ∘ x) + (B.gal g ∘ y) := funext fun _ => map_add _ _ _
    rw [diagonal, this, Matrix.mulVec_add]; rfl

private lemma drift_def (g x) :
    drift E B g x =
      ((E.cof.act p (placesQ.loc p g)).map (fun c => B.scalar c)) *ᵥ (B.gal g ∘ x) := rfl

private lemma drift_plus (g) {x} (hx : ∀ i, x i ∈ B.plus) (i) : drift E B g x i ∈ B.plus := by
  simp only [drift_def, Matrix.mulVec, dotProduct]
  exact B.plus.sum_mem (fun j _ => B.plus.mul_mem (scalar_plus ..) (B.gal_plus g _ (hx j)))

private lemma drift_smul (g) (r : B.D) (x) :
    drift E B g (r • x) = B.gal g r • drift E B g x := by
  rw [drift_def, drift_def, ← Matrix.mulVec_smul]
  exact congrArg _ (funext fun _ => map_mul _ _ _)

private lemma drift_mul (g h x) :
    drift E B g (drift E B h x) = drift E B (g*h) x := by
  let M := fun g => (E.cof.act p (placesQ.loc p g)).map (fun c => B.scalar c)
  have q : B.gal g ∘ (M h *ᵥ (B.gal h ∘ x)) =
      M h *ᵥ (B.gal (g*h) ∘ x) := by
    funext i
    simp [Matrix.mulVec, dotProduct, M, gal_scalar, compose_gal]
  rw [drift_def, drift_def, drift_def, q, Matrix.mulVec_mulVec, map_mul, map_mul]
  refine congrArg (· *ᵥ _) ?_
  ext
  simp [Matrix.mul_apply,M]

variable (T : Tower p) (z : BSDSpec.Kato.Γ → E.cofShape → T.Ω)

private def col (a : Deck p n) (g : GalAbs ℚ_[p]) : E.cofShape → B.D :=
  B.scalar ∘ label placesQ T z n a g

variable {E T z}
variable (law : Law (E.gear p (twist T)) z)
include law

private lemma col_mul (a : Deck p n) (g h) :
    col E B T z a (g*h) = col E B T z a g +
      drift E B g (col E B T z ((idx p n g)⁻¹ * a) h) := by
  funext i
  have here (a : Deck p n) (g) (i) :
      col E B T z a g i = B.scalar (pick T a (z (placesQ.loc p g) i)) := rfl
  rw [here, map_mul, law, act_eq, E.gear_apply, drift_def]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, map_add, map_sum, pick_twist, Function.comp_apply,
    here, gal_scalar, map_mul]
  rfl

omit law

/-! ### Conjugating Read -/

variable {J : Matrix E.cofShape E.cofShape ℤ}
variable {v : Galois ℚ_[p] → E.cofShape → ℤ_[p]} {s : ℚ_[p]}
variable (pin : Pin placesQ (κ p) (E.cof.act p) J (zeta p) v s)

private lemma log_eq (g h k) (e : h * g = g * k) : pin.log h = pin.log k := by
  apply tendsto_nhds_unique (pin.log_spec h)
  have w := congrArg ((cyc ℚ p).comp (placesQ.loc p).toMonoidHom) e
  rw [map_mul, map_mul, mul_comm] at w

  have q : κ p ((placesQ.loc p) h) = κ p ((placesQ.loc p) k) := mul_left_cancel w
  rw [q]
  exact pin.log_spec k

include law

lemma read_idx (d : Closure p) (g : GalAbs ℚ_[p])
    (r : pin.Read n (label placesQ T z n 1) d) :
    pin.Read n (label placesQ T z n (idx p n g)) (g d) := by
  obtain ⟨b,hb,r⟩ := r
  let a := idx p n g
  refine ⟨drift E pin.B g b - col E pin.B T z a g,
    fun i => pin.B.plus.sub_mem (drift_plus E pin.B g hb i) (scalar_plus pin.B _), ?_⟩
  intro h hh
  rw [← idx_one_iff] at hh
  let k := g⁻¹ * h * g
  have hk : k (zeta p n) = zeta p n :=
    (idx_one_iff p n k).mp (by simp [k, hh])
  have e : h * g = g * k := by simp [k, mul_assoc]
  have q : col E pin.B T z 1 k =
      pin.B.scalar (pin.log k) • (pin.B.ι d • pin.ω) + (drift E pin.B k b - b) :=
    funext (r k hk)
  have inv : drift E pin.B g pin.ω = pin.ω := pin.inv_ω g
  have both := congrArg (col E pin.B T z a) e
  rw [col_mul _ law, col_mul _ law, hh, inv_one, one_mul,
    show (idx p n g)⁻¹ * a = 1 from inv_mul_cancel _, q] at both
  rw [map_add, map_sub, drift_smul, drift_smul, drift_mul,
    inv, gal_scalar, pin.B.gal_ι, ← log_eq pin g h k e] at both
  suffices col E pin.B T z a h =
    pin.B.scalar (pin.log h) • (pin.B.ι (g d) • pin.ω) +
    (drift E pin.B h (drift E pin.B g b - col E pin.B T z a g) -
     (drift E pin.B g b - col E pin.B T z a g)) from congrFun this
  rw [eq_sub_of_add_eq both, map_sub, drift_mul, e]
  abel

lemma all_labels
    {W : WeierstrassCurve ℤ} {F : Frame W p placesQ E.cofShape}
    {y : E.cofShape → ℤ} {d : Deck p n → Qbar} {b : ℤ_[p]}
    (ratio : Ratio F y n d)
    (read : pin.Read n (label placesQ T z n 1) (target b d 1)) (a : Deck p n) :
    pin.Read n (label placesQ T z n a) (target b d a) := by
  obtain ⟨g,rfl⟩ := idx_surjective p n a
  have h := read_idx law pin _ g read
  rw [act_target ratio, mul_one] at h
  exact h

end Compass
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
