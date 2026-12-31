module

public import OAI.NumberTheory.Langlands.LocalBasic
public import OAI.NumberTheory.Langlands.PrimeLie
public import OAI.NumberTheory.Langlands.MotionProjection
import OAI.NumberTheory.Langlands.FinPlace.Residue
public import OAI.NumberTheory.Langlands.SU2.Poisson
public import OAI.NumberTheory.Langlands.SU2.Matrix

/-!
# Some corollaries of local presentation laws
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open WeilDegree _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {v : FinPlace F} (P : Prolong K ι v)

section
variable [StabProjection K]

/-- In particular, the time log(q) slice is the preimage of the arithmetic
Frobenius coset under `P.toWeil`. P2 fc:main:cover, last sentence.
Already follows from `StabProjection`. -/
theorem Prolong.toWeil_degree (z) (n : ℤ) :
    LocalWeil.degree _ (P.toWeil z) = .ofAdd n ↔ (P.time z).toAdd = n * Real.log v.q := by
  have hp : 0 < Real.log v.q := Place.finite_period_pos v
  rw [← P.ntime_toWeil, LocalWeil.ntime_apply_na, FinPlace.resCard_comp]
  simp [mul_left_inj' hp.ne']
  rfl

end

/-- In particular, `LocalArc` covers conjugation in Z_F. -/
theorem LocalArc.exists_conjugating {v w : Place F}
    (P : Prolong K ι v) (Q : Prolong K ι w)
    (z : ZF K ι) (hz : ZF.subtype K ι z • Q.pt = P.pt) :
    ∃ b : LocalArc P Q,
      b.a.f = .auto ((ZF.gal K ι z)⁻¹) ∧
      ∀ y, b.a.map y = z * y * z⁻¹ := by
  let a : MotionArc K ι ι := ⟨.auto ((ZF.gal K ι z)⁻¹), z.2, by
    rw [ClosureHom.auto_comp, map_inv, ZF.galMap_gal, ClosureHom.comp_assoc,
      show TimeGroup.gal K (ZF.subtype K ι z) = GalCompact.gal K z.2 from rfl,
      ← ClosureHom.auto_mul, inv_mul_cancel, ClosureHom.auto_one, ClosureHom.comp_id]⟩
  obtain ⟨b,hb⟩ := LocalArc.exists_carries (P := P) (Q := Q) a
    (PlacePt.mem_transport _ hz)
  refine ⟨b, hb ▸ rfl, fun y => ?_⟩
  rw [hb]
  ext
  · simp
  · simp [a]

variable [FullLocal K] [FullLocalBasic K]

/-- Good primes at any fixed Lie level kill inertia and SU(2).
P2 fc:contact:good. -/
theorem eventually_trivial_locFin [PrimeDistribution K]
    {G : Type*} [Group G] [TopologicalSpace G] [IsLie G] (f : ZF K ι →ₜ* G) :
    ∀ᶠ v : FinPlace F in cofinite, ∀ P : Prolong K ι v, ∀ w ∈ inertia P.W, ∀ u,
      f (P.locFin (w,u)) = 1 := by
  filter_upwards [eventually_goodAt_ZF f] with v hv P w hw u
  have hd := P.locFin_mem (w,u)
  have ht : (P.locFin (w,u)).1.toAdd = 0 := by
    rw [P.time_locFin, LocalWeil.ntime_apply_na, P.degree_proj]
    simp [show deg w = 0 from hw]
  generalize P.locFin (w,u) = z at *
  obtain ⟨t,k⟩ := z
  cases ht
  exact hv _ P.place _ hd

open _root_.NumberField LocalWeil

/-- The subgroup over a field extension corresponds to the subgroup in
the local Weil group (independent of any negative-sheet ambiguity). -/
theorem LocalArc.locInf_mem_range
    {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
    {v : InfinitePlace F} {P : Prolong K ι v}
    {w : InfinitePlace E} {Q : Prolong K ι' w}
    (b : LocalArc P Q) (x) :
    (⟨P.locInf x,P.locInf_mem x⟩ : P.D) ∈ Set.range b.map ↔
      x ∈ Set.range (LocalWeil.map b.g b.continuous) := by
  have h : P.toGal ⟨P.locInf x,P.locInf_mem x⟩ = toGalois _ x :=
    P.galMap_loc_injective ((P.galMap_toGal _).trans (P.gal_locInf x))
  rw [b.mem_range_map_iff_toGal, h]
  change _ ↔ _ ∈ (LocalWeil.map _ _).toMonoidHom.range
  rw [LocalWeil.range_map]
  rfl

namespace SU2

open Matrix

/-- Determinant writing of the Poisson density as in P2 fc:contact:local. -/
theorem poisson_eq_det (r : ℝ) (u : SU2) :
    (poisson r u : ℂ) = (1 - (r : ℂ) • mat u).det⁻¹ := by
  have e : (1 - (r : ℂ) • mat u).det =
      1 - (r : ℂ) * (mat u).trace + (r : ℂ)^2 * (mat u).det := by
    simp [det_fin_two, trace_fin_two]
    ring
  rw [poisson, e, trace_mat, det_mat]
  push_cast
  ring

end OAI.NumberTheory.Langlands.SU2
