module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.High
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Pigeon
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundEval
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SurjSections
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-!
# Degree-zero lines on curves over finite fields and their algebraic extensions
-/

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k]
  (f : X ⟶ Sp k) [IsProjective f] (hd : Order.krullDim X = 1)
include hd

public theorem exists_generated_of_degree :
    ∃ b : ℤ, ∀ L : X.Line, b ≤ L.degree f → L.GloballyGenerated := by
  have := IsProjective.isProper f
  obtain ⟨H, h⟩ := IsProjective.exists_isAmple f
  have pos := h.degree_pos f hd
  obtain ⟨b, hb⟩ := exists_acyclic_of_degree hd.le f
  obtain ⟨c, _, hc⟩ := (h.polarized f).regular_generated
  refine ⟨b + c * H.degree f, fun L hL => ?_⟩
  have hr : L.toMod.Regular H (-c) := by
    intro n hn
    rw [← toMod_mul]
    apply hb
    rw [degree_mul f hd.le, degree_zpow f hd.le]
    have e := mul_le_mul_of_nonneg_right hn pos.le
    rw [neg_mul] at e
    omega
  apply ModSh.Generated.globallyGenerated
  simpa only [zpow_zero, ModSh.twist_one] using hc L.fp hr 0 (by omega)

public theorem exists_high_degree (b : ℤ) :
    ∃ H : X.Line, b ≤ H.degree f := by
  have := IsProjective.isProper f
  obtain ⟨H, h⟩ := IsProjective.exists_isAmple f
  have pos := h.degree_pos f hd
  refine ⟨H ^ b.toNat, ?_⟩
  rw [degree_pow f hd.le]
  exact (Int.self_le_toNat _).trans (le_mul_of_one_le_right (by simp) (by omega))

public theorem torsion_of_degree_zero [OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FFAlg k]
    {L : X.Line} (hl : L.degree f = 0) : IsOfFinAddOrder (X.pic L) := by
  have := IsProjective.isProper f
  obtain ⟨b, hb⟩ := exists_generated_of_degree f hd
  obtain ⟨H, h⟩ := exists_high_degree f hd b
  apply torsion_of_generated f (H := H)
  intro n
  apply hb
  rwa [degree_mul f hd.le, degree_zpow f hd.le, hl, mul_zero, zero_add]

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry.Scheme.Pic

open OAI.NumberTheory.Transcendence LineBundle

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k]
  (f : X ⟶ Sp k) [IsProjective f] (hd : Order.krullDim X = 1)
include hd

public theorem torsion_of_degree_zero [OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FFAlg k]
    {a : X.Pic} (ha : a.degree f = 0) : IsOfFinAddOrder a := by
  rw [← X.pic_rep a]
  exact LineBundle.torsion_of_degree_zero f hd ha

public theorem finite_degree [Finite k] (d : ℤ) :
    Set.Finite {a : X.Pic | a.degree f = d} := by
  have := IsProjective.isProper f
  obtain ⟨b, hb⟩ := exists_generated_of_degree f hd
  obtain ⟨A, h⟩ := exists_high_degree f hd (b - d)
  obtain ⟨H, t⟩ := exists_high_degree f hd (b + (A.degree f + d))
  apply ((finite_pull_generated f H (𝟙 X)).image (· - X.pic A)).subset
  intro a ha
  change a.rep.degree f = d at ha
  refine ⟨_, ⟨A * a.rep, hb _ ?_, hb _ ?_, rfl⟩, ?_⟩
  · rw [degree_mul f hd.le, ha]
    omega
  · rw [degree_div f hd.le, degree_mul f hd.le, ha]
    omega
  · simp [X.pic_mul, X.pic_rep]

end AlgebraicGeometry.Scheme.Pic
