module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Subdivide
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnData
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-! Two-sign packets. Adapting ReturnBounds.Net. -/

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds Real HodgeBounds ReturnBounds

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {z w : ℂ} {k η : ℝ}

-- Transport a family of packets into ℂ.
omit [FiniteDimensional ℚ E] in
private lemma move {L : Type} [Field L] [NumberField L] [Algebra E L]
    (y : L) {δ r : ℝ} (pos : 0 < δ)
    (pack : Bool → Set (L →+* ℂ))
    (mass : ∀ i, δ ≤ (pack i).ncard / (Module.finrank ℚ L : ℝ))
    (hits : ∀ i : Bool, ∀ f ∈ pack i,
      f.comp (algebraMap E L) = algebraMap E ℂ ∧ dist (f y) (if i then -z else z) ≤ r)
    (cost : 1 + Arith.height y ≤ δ * k ^ (1-η)) :
    OppositeSupply E z k η r := by
  obtain ⟨f,hf⟩ : (pack false).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => by
    simpa [h] using pos.trans_le (mass false)
  let j : L →ₐ[E] ℂ := ⟨f, RingHom.congr_fun (hits _ f hf).1⟩
  let K := j.fieldRange.restrictScalars ℚ
  let e : L ≃ₐ[ℚ] K := j.equivFieldRange.restrictScalars ℚ
  have : FiniteDimensional ℚ K := e.toLinearEquiv.finiteDimensional
  have : NumberField K := {}
  let l : Leaf Bool :=
    { D := K
      P := fun i => {g | g.comp e.toAlgHom.toRingHom ∈ pack i}
      δ := δ
      pos := pos
      mass := fun i => (mass i).trans (by
        rw [e.toLinearEquiv.finrank_eq]
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [Nat.cast_le]
        refine Set.ncard_le_ncard_of_injOn (fun g => g.comp e.symm.toAlgHom.toRingHom) ?_ ?_
        · intro g hg
          change (g.comp _).comp _ ∈ pack i
          exact Set.mem_of_eq_of_mem (RingHom.ext fun _ =>
            congrArg g (e.symm_apply_apply _)) hg
        · intro g _ h _ heq
          ext x
          obtain ⟨u,rfl⟩ := e.symm.surjective x
          exact RingHom.congr_fun heq u) }
  refine ⟨l,j y,hf,(fun x hx => j.fieldRange.algebraMap_mem ⟨x,hx⟩),?_,
    (e y).property, ?_, (Arith.height_map j y).symm ▸ cost⟩
  · intro i p x
    have g := (hits i (p.aut.toRingHom.comp j.toRingHom) p.has).1
    have a : p.aut (j (algebraMap E L x)) = x := RingHom.congr_fun g x
    rwa [j.commutes] at a
  · intro i p
    exact (hits i (p.aut.toRingHom.comp j.toRingHom) p.has).2

open Polynomial

public theorem twoSided {K D H ρ : ℝ}
    (accept : z = w ∨ z = w⁻¹)
    (gap : exp (-D) ≤ ‖w‖) (one : 1 ≤ D) (slack : 8*D ≤ K)
    (hH : 1 ≤ H) (pos : 0 < ρ)
    (hp : Packets (omega (ray w) (2*K)) H ρ)
    (field : Complex.I ∈ E)
    (pay : 8 * Module.finrank ℚ E * H ≤ ρ * k ^ (1-η)) :
    OppositeSupply E z k η (exp (-(K/2))) := by
  have : NumberField E := {}
  let b : E := ⟨blue,E.mul_mem (by simp) field⟩
  let x : Fin 1 → Polynomial E := fun _ => X^2 + C b
  have deg : sheetDegree E x = 2 :=
    (sheetDegree_change _ _ (fun _ => b) 1 one_ne_zero
      (by intro i; rw [one_smul]; exact add_comm ..)).trans (sheetDegree_sq E)
  obtain ⟨s,g,-⟩ := hp E (Polynomial E) x (by simp [deg]) 1 one_ne_zero
  let S := fun i : Bool => {t : Polynomial E →+* ℂ | dist (t X) (if i then -w else w) < exp (-K)}
  let pack := fun i => s.packet (algebraMap E ℂ) (S i)
  have field_pos : 0 < (Module.finrank ℚ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  let δ := (ρ / 2) / (Module.finrank ℚ E : ℝ)
  have pd : 0 < δ := by unfold δ; positivity
  have mass (i) : δ ≤ (pack i).ncard / (Module.finrank ℚ s.L : ℝ) := by
    have e : ray (if i then -w else w) = ray w := by funext; cases i <;> simp [ray]
    have h := g.count (algebraMap E ℂ) (S i)
      (by rw [←e]; exact request_sq b rfl _ _)
    rw [deg,Nat.cast_ofNat] at h
    rw [← Module.finrank_mul_finrank ℚ E s.L, Nat.cast_mul,mul_comm,
      ← div_div]
    exact div_le_div_of_nonneg_right h field_pos.le
  let y := s.point X
  have cost : 1 + Arith.height y ≤ δ * k ^ (1-η) := by
    refine le_trans (b:=4*H) ?_ ?_
    · have l := (Arith.height_le_affineHeight (Set.finite_range (s.point ∘ x)) 0)
      have h := Arith.height_sub_le (s.point (x 0)) (algebraMap E s.L b)
      have e : s.point (x 0) - algebraMap E s.L b = y^2 := by
        rw [← s.point.commutes]; simp [x,y]
      rw [e,Arith.height_pow,Nat.cast_ofNat,Arith.height_map (algebraMap E s.L),
        ← Arith.height_map (algebraMap E ℂ)] at h
      rw [Function.comp_apply] at l
      have hb : Arith.height ((algebraMap E ℂ) b) ≤ 2 := cost_blue.height
      linarith only [l,h,g.height,hb,hH,Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    · rw [show δ = ρ / (2 * Module.finrank ℚ E) from div_div ..,
        div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact (le_of_eq (by ring)).trans pay
  have hits (i : Bool) (f) (hf : f ∈ pack i) :
      dist (f y) (if i then -w else w) < exp (-K) := hf.2
  rcases accept with rfl|rfl
  · exact move y pd pack mass (fun i f hf => ⟨hf.1,
      (hits i f hf).le.trans (exp_le_exp.mpr (by linarith only [one,slack]))⟩) cost
  refine move y⁻¹ pd pack mass ?_ (by rwa [Arith.height_inv])
  refine fun i f hf => ⟨hf.1, ?_⟩
  rw [map_inv₀, show (if i then -w⁻¹ else w⁻¹) = (if i then -w else w)⁻¹ by cases i <;> simp]
  exact (back_inv (b:=D) (by linarith only [one,slack]) (by linarith only [one,slack])
    (by cases i <;> simpa) (hits i f hf)).le

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
