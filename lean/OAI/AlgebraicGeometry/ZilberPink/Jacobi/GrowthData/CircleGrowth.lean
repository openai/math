module

import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.CircleBounds

/-!
# Mild air along the circle

* Getting into the interior affine chart `L.V`;
* mildness there using polynomial control
  on the deformation parameter and its inverse.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData

open OAI.NumberTheory.Transcendence Analytic Geo AG Set Filter _root_.Topology

open Groups Pink PurePeriod Matrix
open scoped Plot PointedDomain Matrix.Norms.Operator Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s} {sng : JacobiPresentation s J S B}
  {k : GeometricPeriods B} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

variable (r : Scene E sng k)

variable {Y : Type} [SACoord Y] {b : Y → ℝ}

omit [DomainLaws] [PureDomainLaws] in
lemma Mild.away {W : AffineChart E} {p : Y → W.Pt} (m : Mild W.H b p)
    {t : W.A} (a : W.Away t) (ne : ∀ y, p y t ≠ 0)
    (inv : Soft ⊤ b (fun y => (p y t)⁻¹)) :
    ∃ q : Y → a.U.Pt, Mild a.U.H b q ∧ ∀ y, a.loc.pt (q y) = p y := by
  have h y : p y ∈ range a.loc.pt := by rw [a.range_pt]; exact ne y
  choose q e using h
  let := a.loc.ψ.toAlgebra
  have := a.inlet.away
  have both (u : a.U.A) :
      SA univ (fun y => q y u) ∧ Soft ⊤ b (fun y => q y u) := by
    obtain ⟨n,v,k⟩ := IsLocalization.Away.surj t u
    have eq : (fun y => q y u) = fun y => p y v * ((p y t)⁻¹)^n := by
      ext1 y
      rw [inv_pow,← div_eq_mul_inv,eq_div_iff (pow_ne_zero _ (ne y)),← e y]
      have l := congrArg (q y) k
      rw [map_mul,map_pow] at l
      exact l
    rw [eq]
    exact ⟨(air_iff.mp m.sa v).mul ((air_iff.mp m.sa t).inv.pow _),
      (m.val v).mul (inv.pow _)⟩
  exact ⟨q,mild (air_iff.mpr fun u => (both u).1) (fun u => (both u).2),e⟩

variable {p : Y → r.X.Pt}

lemma dial_le (p) : dial r p ≤ 1 := by
  have e : reach r p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀
    (one_le_two.trans (pressure_two _ p)))
  unfold dial
  linarith

lemma dial_soft_inv (m : Mild r.X.H b p) : Soft ⊤ b (fun y => (dial r (p y))⁻¹) := by
  simp only [dial,reach,inv_div,div_inv_eq_mul]
  exact (Soft.const _).mul (m.press.pow _)

lemma wind (bpos : ∀ y, 2 ≤ b y) (m : Mild r.X.H b p)
    {q : Y → ℂ} (d : ∀ y, ‖q y‖ = dial r (p y)) (sq : SA univ q) :
    ∃ v, Mild r.L.V.H b v ∧ ∀ y,
      r.L.openPart.loc.pt (v y) = silk r (p y) (p y ∘ r.w,q y) := by
  let t (y) := (p y ∘ r.w,q y)
  have h y : t y ∈ room r (p y) := by
    unfold t
    rw [room_pair,d,dist_self]
    exact ⟨reach_pos .., by unfold dial; linarith [reach_pos r (p y)]⟩
  have ne y : q y ≠ 0 := norm_pos_iff.mp ((d y).symm ▸ dial_pos ..)
  let u y := silk r (p y) (t y)
  have mu : Mild r.L.W.H b u := by
    refine ⟨(silk_sa r).comp (m.sa.prod_mk ((pole_sa r).fst.comp m.sa |>.prod_mk sq)),
      ((Soft.const (1:ℝ)).add (m.transport r.v).bar.norm).of_le (.of_forall fun y => ?_)⟩
    exact (norm_le_norm_sub_add _ (bar r.L.W.H (r.v.pt (p y)))).trans (add_le_add
      ((dist_eq_norm ..).symm.le.trans (room_norm r (h y)).le) le_rfl)
  have eq y i : u y (r.L.z i) = q y ^ k.rate i * p y (r.w i) :=
    congrFun (room_clear r (h y)).1.1 i
  refine mu.away _ (fun y => ?_) ?_
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => by
      rw [eq]
      exact mul_ne_zero (pow_ne_zero _ (ne y)) ((r.side _).unit _ hi)
  have vq : Soft ⊤ b (fun y => (q y)⁻¹) :=
    (dial_soft_inv r m).of_le (.of_forall fun y => by rw [norm_inv,d])
  let g : Coefficients.Growth Y := ⟨b,bpos⟩
  simp_rw [map_prod,← Finset.prod_inv_distrib,eq,mul_inv,← inv_pow]
  refine (Coefficients.Growth.bound_iff_soft (g := g)).mp (Coefficients.Growth.prod fun i hi =>
    Coefficients.Growth.bound_iff_soft.mpr ((vq.pow _).mul ?_))
  obtain ⟨a,e⟩ := r.unit i hi
  rw [← e]
  exact (m.val ↑a⁻¹).congr (.of_forall fun y => (Units.coe_map_inv ((p y).toRingHom.toMonoidHom) a).symm.trans
    (Units.val_inv_eq_inv_val _))
