module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.FiniteAlgebra
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.HodgeDetectors
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import Mathlib.RingTheory.Jacobson.Ring

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Period lower bounds from nonzero de Rham epimorphisms
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport HodgeMetric GrowthBounds
open scoped Matrix.Norms.Elementwise
open OAI.NumberTheory.Transcendence.Groups (FI)

lemma checkpoint (H : Hall) : ∃ x : H.Mark, Cheap (fun a : H.A => (H.eval x a)⁻¹) := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal H.A
  let F := H.A ⧸ I
  let := Ideal.Quotient.field I
  have : Module.Finite H.E F := finite_of_finite_type_of_isJacobsonRing ..
  have : FiniteDimensional ℚ F := Module.Finite.trans H.E F
  obtain ⟨price,s,m,f⟩ := packed_of_finiteType F
  have := farm_refill F
  let j : F →ₐ[H.E] ℂ := IsAlgClosed.lift
  let q := Ideal.Quotient.mkₐ H.E I
  obtain ⟨x,hx⟩ := H.surjective (Sol.equivAlgHom.symm (j.comp q))
  refine ⟨x, Cheap.intro ?_⟩
  start_ticket
  intro r a ha
  change WithinBound r ((H.loc x) a)⁻¹ _
  rw [hx]
  change WithinBound r (j (q a))⁻¹ _
  rw [← map_inv₀]
  exact (farm_sale j.toRingHom).run ((farm_sale q.toRingHom).run ha).inv

private lemma press {k n : Type} [Fintype n] {M : Matrix k n ℂ} {A : Matrix n n ℂ}
    {i : k} {j : n} {z : ℂ} (h : (M * A) i j = z) (hz : z ≠ 0)
    {r : ℕ} {t : GrowthTerm}
    (light : WithinBound ⟨r,.two⟩ (‖z⁻¹‖ * ∑ l, ‖M i l‖) t) :
    1 ≤ 2 ^ (t.eval r) * ‖A‖ := by
  calc
    1 = ‖z⁻¹‖ * ‖(M * A) i j‖ := by rw [h, ← norm_mul,inv_mul_cancel₀ hz,norm_one]
    _ ≤ (‖z⁻¹‖ * ∑ l, ‖M i l‖) * ‖A‖ := by
      rw [mul_assoc,Finset.sum_mul, Matrix.mul_apply]
      gcongr
      apply (norm_sum_le ..).trans
      apply Finset.sum_le_sum
      intro l _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left A.norm_entry_le_entrywise_sup_norm (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans light.abs_le) (norm_nonneg _)

variable {S : Hall} {k : Type} [Fintype k] [DecidableEq k] [Nonempty k] {X : Panel 2 S k}

private lemma peak {n : Type} [Fintype n] [DecidableEq n] {Y : Panel 2 S n} (s : S.Mark)
    (p : Y.Map X) (hp : p.Epi) : ∃ i j, S.eval s (p.dR i j) ≠ 0 := by
  by_contra! h
  have hz : p.dR.map (S.eval s) = 0 := Matrix.ext h
  have hb : p.β.map (algebraMap ℚ ℂ) = 0 := by
    rw [← Matrix.mul_one (p.β.map _), ← (Y.P s).val_inv, ← Matrix.mul_assoc,
      ← p.comm,hz,Matrix.mul_zero,Matrix.zero_mul]
  have b : p.β = 0 := Matrix.ext fun i j => (algebraMap ℚ ℂ).injective (by
    simpa using congrArg (fun M => M i j) hb)
  obtain ⟨x,hx⟩ := hp 1
  rw [b,zero_mulVec] at hx
  exact zero_ne_one hx

private lemma peakPaid (s : S.Mark) (cheap : Cheap (fun a : S.A => (S.eval s a)⁻¹)) {q t : GrowthTerm} :
    BoundExists fun u => ∀ {r : ℕ} {n : FI} {Y : Panel 2 S n} (p : Y.Map X), p.Epi →
      WithinBound ⟨r,.two⟩ (Fintype.card n) q → WithinBound ⟨r,.two⟩ (p.β,p.dR) t →
      1 ≤ 2 ^ u.eval r * ‖(Y.P s).val‖ := by
  start_ticket
  intro r n Y p hp hc ha
  obtain ⟨i,j,hz⟩ := peak s p hp
  have eq := congrArg ((X.P s).inv * ·) (p.comm s).symm
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_val, Matrix.one_mul] at eq
  apply press (congrArg (fun M => M i j) eq) hz
  apply WithinBound.mul (cheap.run (ha.snd.entry i j)).norm
  apply WithinBound.sumAll hc
  intro l
  apply WithinBound.norm
  apply WithinBound.entry
  exact WithinBound.matMul .fixed .fixed
    (WithinBound.mat fun _ _ => BoundedScalars.rat.run (ha.fst.entry _ _))

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι] {B : BoundaryPair E ι} [Tangent.Current] {b : NearbyMark B}

theorem audit {n : ℕ → FI} {V : ∀ m, PeriodVariation B (n m)} {c : ∀ m, BoundaryVariation b (V m)}
    {j : Pass S B.D} (p : ∀ m, ((c m).panel.pull j).Map X) (hp : ∀ m, (p m).Epi)
    (pr : VariationBounds (n:=n) V) {t : GrowthTerm} (h : ∀ m, WithinBound ⟨m,.two⟩ ((p m).β,(p m).dR) t) :
    Audited c := by
  obtain ⟨s,hc⟩ := checkpoint S
  obtain ⟨q,cost⟩ := pr
  obtain ⟨u,g⟩ := peakPaid (X:=X) (q:=q) (t:=t) s hc
  refine ⟨j.lift s,u, fun m _ => ?_⟩
  have e : (c m).P (j.lift s) = ((c m).panel.pull j).P s := rfl
  rw [e]
  exact g (n:=n m) (p m) (hp m) (cost m).fst (h m)
