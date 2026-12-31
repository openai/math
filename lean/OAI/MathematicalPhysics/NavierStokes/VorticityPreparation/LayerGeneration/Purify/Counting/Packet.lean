module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.SpectralReadings
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.BoundsAndIdentities
public import OAI.Analysis.VectorCalculus.Basic
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Packets

Unpack the local gauge into an explicit genuine packet on the low
mode set: coefficients paid for in the sum norm; residual controlled
in sup to the full cap expense. Use finite-dimensionality (here
target `C3`) and separation.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Purify.Counting

open VortexLayer.Spec Filter Metric Set
open scoped Topology FastVector RealInnerProductSpace

variable {p : TierBudgets} {w : Weight}
variable {A B : ℝ} {s : Set R2} {f : R2 → C3}

/-! ## The compact convex packet set -/

def poly (S : Finset R2) (a : R2 → C3) (x) := ∑ k ∈ S, plane2 k x • a k

def debit (w : Weight) (a : R2 → C3) :=
  ∑ k ∈ w.low, ‖a k‖ * Real.exp (w.cost k)

structure Packet (w : Weight) (a : R2 → C3) (A : ℝ) : Prop where
  bound : ∀ k, ‖a k‖ ≤ A
  cost : debit w a ≤ A

def Packed (w : Weight) {s : Set R2} (f : s → C3) (A : ℝ) : Prop :=
  ∃ a, Packet w a A ∧
    ∀ x, ‖f x - poly w.low a x‖ ≤ A * Real.exp (-w.cap)

private theorem box_compact {I : Type} :
    IsCompact {a : I → C3 | ∀ i, ‖a i‖ ≤ A} := by
  simp_rw [← mem_closedBall_zero_iff]
  exact isCompact_pi_infinite (fun _ => isCompact_closedBall ..)

theorem packet_compact : IsCompact {a | Packet w a A} := by
  have h : Continuous (debit w) := by unfold debit; fun_prop
  have he : {a | Packet w a A} = {a | ∀ k, ‖a k‖ ≤ A} ∩ {a | debit w a ≤ A} :=
    Set.ext fun _ => ⟨fun h => ⟨h.bound, h.cost⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [he]
  exact box_compact.inter_right (isClosed_le h continuous_const)

theorem packed_compact : IsCompact {g : s → C3 | Packed w g A} := by
  let v (p : (R2 → C3) × (s → C3)) (x) := p.2 x + poly w.low p.1 x
  have he : {g : s → C3 | Packed w g A} =
      v '' ({a | Packet w a A} ×ˢ {g | ∀ x, ‖g x‖ ≤ A * Real.exp (-w.cap)}) := by
    ext g
    constructor
    · rintro ⟨a, h, h'⟩
      exact ⟨(a, fun x => g x - poly w.low a x), ⟨h, h'⟩, funext fun _ => sub_add_cancel ..⟩
    · rintro ⟨⟨a, r⟩, ⟨h, h'⟩, rfl⟩
      exact ⟨a, h, fun x => by simpa [v] using h' x⟩
  rw [he]
  exact (packet_compact.prod box_compact).image (by unfold v poly; fun_prop)

theorem packet_zero (w : Weight) (h : 0 ≤ A) : Packet w 0 A :=
  ⟨fun _ => by simpa, by simpa [debit]⟩

theorem Packet.add {a b} (ha : Packet w a A) (hb : Packet w b B) :
    Packet w (a + b) (A + B) := by
  refine ⟨fun k => (norm_add_le ..).trans (add_le_add (ha.bound _) (hb.bound _)),
    le_trans ?_ (add_le_add ha.cost hb.cost)⟩
  rw [debit, debit, debit, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le ..) (by positivity)

theorem Packet.smul {a} (ha : Packet w a A) {c : ℝ} (hc : 0 ≤ c) :
    Packet w (c • a) (c * A) := by
  refine ⟨fun k => ?_, le_trans ?_ (mul_le_mul_of_nonneg_left ha.cost hc)⟩
  · rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    gcongr
    exact ha.bound k
  · simp [debit, norm_smul, abs_of_nonneg hc, Finset.mul_sum, mul_assoc]

theorem poly_add (S a b x) : poly S (a + b) x = poly S a x + poly S b x := by
  simp [poly, smul_add, Finset.sum_add_distrib]

theorem poly_smul (S a x) (c : ℝ) : poly S (c • a) x = c • poly S a x := by
  simp [poly, Finset.smul_sum, smul_comm _ c]

variable {g h : s → C3}

theorem Packed.tiny (ha : 0 ≤ A) (h : ∀ x, ‖g x‖ ≤ A * Real.exp (-w.cap)) :
    Packed w g A := ⟨0, packet_zero w ha, fun x => by simpa [poly] using h x⟩

theorem Packed.add (hg : Packed w g A) (hh : Packed w h B) : Packed w (g + h) (A + B) := by
  obtain ⟨a, ha, hg⟩ := hg
  obtain ⟨b, hb, hh⟩ := hh
  refine ⟨_, ha.add hb, fun x => ?_⟩
  rw [Pi.add_apply, poly_add, add_sub_add_comm, add_mul]
  exact (norm_add_le ..).trans (add_le_add (hg x) (hh x))

theorem Packed.smul (hg : Packed w g A) {c : ℝ} (hc : 0 ≤ c) :
    Packed w (c • g) (c * A) := by
  obtain ⟨a, ha, hg⟩ := hg
  refine ⟨_, ha.smul hc, fun x => ?_⟩
  rw [Pi.smul_apply, poly_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg x) hc

theorem packed_convex : Convex ℝ {g : s → C3 | Packed w g A} := by
  intro g hg h hh a b ha hb he
  have hm := (Packed.smul hg ha).add (Packed.smul hh hb)
  rwa [← add_mul, he, one_mul] at hm

/-! ## Containment of atoms; separation -/

theorem pay_iff {c : ℝ} :
    A * Real.exp c ≤ B ↔ A ≤ B * Real.exp (-c) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]

theorem packed_plane {k v} (hk : k ∈ w.low) (hv : ‖v‖ ≤ A * Real.exp (-w.cost k)) :
    Packed w (fun x : s => plane2 k x • v) A := by
  classical
  have hc := pay_iff.mpr hv
  have ha := (le_mul_of_one_le_right (norm_nonneg v)
    (Real.one_le_exp (w.cost_nonneg k))).trans hc
  have h0 := (norm_nonneg _).trans ha
  refine ⟨fun l => if l = k then v else 0, ⟨?_, ?_⟩, ?_⟩
  · intro l
    split <;> simp [ha, h0]
  · simpa [debit, apply_ite, ite_mul, hk] using hc
  · intro
    simp [poly, smul_ite, hk]
    positivity

theorem plane_norm (k x) : ‖plane2 k x‖ = 1 := by simp [plane2]

private theorem wave_split (k φ x) : (wave k φ x : ℂ) =
    plane2 k x * (Complex.exp (Complex.I * φ) / 2) +
    plane2 (-k) x * (Complex.exp (Complex.I * (-φ : ℝ)) / 2) := by
  rw [wave, Complex.ofReal_cos, Complex.cos, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  simp [plane2, ← Complex.exp_add, mul_comm _ Complex.I, mul_add, add_comm]

theorem packed_atom (hf : Atom w A f) : Packed w (fun x : s => f x) A := by
  have ha := hf.nonneg
  refine hf.low_cases ?_ ?_
  · exact fun _ h => Packed.tiny ha fun x => h _
  intro k hk φ u hu
  have he (t : ℝ) : ‖(Complex.exp (Complex.I * t) / 2) • u‖ ≤
      (A / 2) * Real.exp (-w.cost k) := by
    simp [norm_smul, div_mul_eq_mul_div, inv_mul_eq_div]
    gcongr
  have he' := he (-φ)
  rw [← w.cost_neg k] at he'
  have hp := (packed_plane (s := s) hk (he φ)).add (packed_plane (Weight.neg_mem hk) he')
  rw [add_halves] at hp
  apply Eq.mp (congrArg (Packed w · A) _) hp
  funext x
  rw [Pi.add_apply, smul_smul, smul_smul, ← add_smul, ← wave_split, Complex.coe_smul]

/-- Continuous linear tests in product topology involve only finitely many points. -/
private theorem finite_support {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (J → E) →L[ℝ] ℝ) :
    ∃ (s : Finset J) (D : J → E →L[ℝ] ℝ), ∀ v, ∑ j : s, D j (v j) = L v := by
  classical
  have h : L ⁻¹' Iio 1 ∈ 𝓝 (0 : J → E) :=
    L.continuous.continuousAt (gt_mem_nhds (by simp))
  rw [nhds_pi, Filter.mem_pi'] at h
  obtain ⟨s, t, ht, h⟩ := h
  have hz (v) (hv : ∀ j ∈ s, v j = (0 : E)) : L v = 0 := by
    by_contra hne
    have key : L ((L v)⁻¹ • v) < 1 := by
      apply h
      intro j hj
      rw [Pi.smul_apply, hv j hj, smul_zero]
      exact mem_of_mem_nhds (ht j)
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne] at key
    exact lt_irrefl _ key
  refine ⟨s, fun j => L.comp (ContinuousLinearMap.single ℝ (fun _ => E) j), fun v => ?_⟩
  refine (s.sum_attach (fun j => L (Pi.single j (v j)))).trans ?_
  rw [← map_sum, ← sub_eq_zero, ← map_sub]
  exact hz _ fun j hj => by simp [Pi.single_apply, hj]

/-- Realize a gauge bound with no loss to the budget. Otherwise a continuous
functional is bounded on packets of that budget (in particular on atoms),
yet larger on our field. This contradicts the gauge test. -/
theorem packed (hf : BoundOn w s f A) : Packed w (fun x : s => f x) A := by
  rcases hf.nonneg.eq_or_lt with ha | ha
  · refine Packed.tiny hf.nonneg fun x => (hf.norm_le x).trans ?_
    rw [← ha, zero_mul]
  by_contra h
  obtain ⟨L, u, hL, hu⟩ := geometric_hahn_banach_closed_point packed_convex packed_compact.isClosed
    (show (fun x : s => f x) ∉ {g | Packed w g A} from h)
  have hz : 0 < u := by
    rw [← map_zero L]
    exact hL _ (Packed.tiny ha.le fun _ => by simp; positivity)
  obtain ⟨t, D, hD⟩ := finite_support L
  apply hu.not_ge
  rw [← hD]
  refine (SheetBound.test hf (fun j : t => j) (fun j => D j) (u / A) (by positivity) ?_).trans_eq
    (div_mul_cancel₀ _ ha.ne')
  intro B g hg
  rw [hD (fun x => g x)]
  rcases hg.nonneg.eq_or_lt with rfl | hb
  · have : (fun x : s => g x) = 0 := funext fun x => norm_le_zero_iff.mp (hg.norm_le x)
    rw [this, map_zero, mul_zero]
  · have hp := (packed_atom (s := s) hg).smul (div_pos ha hb).le
    rw [div_mul_cancel₀ _ hb.ne'] at hp
    have hq := hL _ hp
    rw [map_smul, smul_eq_mul] at hq
    rw [div_mul_eq_mul_div, ← div_div_eq_mul_div, le_div_iff₀' (by positivity)]
    exact hq.le

/-! ## Packet tools -/

theorem complex_bound {I : Type} {q : Gauge I} {f : I → R3} :
    q.Bounds (fun x => ofRealVec ℂ (f x)) A ↔ q.Bounds f A := by
  constructor
  · intro h
    refine (h.map_one (reVec ℂ) ?_).congr (fun _ => by simp)
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    simpa only [one_mul] using norm_reVec_le x
  · exact fun h => h.map_one _ norm_ofRealVec_le_one

theorem Packet.tail {a} (hp : Packet w a A) {s : Finset R2} (hs : s ⊆ w.low)
    {t} (h : ∀ k ∈ s, t ≤ w.cost k) :
    ∑ k ∈ s, ‖a k‖ ≤ A * Real.exp (-t) := by
  rw [← pay_iff, Finset.sum_mul]
  refine le_trans ?_ hp.cost
  unfold debit
  exact le_trans (Finset.sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h k hk)) (norm_nonneg _))
    (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity)

theorem Packet.total {a} (hp : Packet w a A) {s : Finset R2} (hs : s ⊆ w.low) :
    ∑ k ∈ s, ‖a k‖ ≤ A := by
  simpa using hp.tail hs (fun k _ => w.cost_nonneg k)

theorem sieve {m X f keep err} (hf : Bound w m X f A) (hw : Nice p w)
    (ha : A ≤ p.E ^ 50)
    {t} (ht : t ≤ w.cap) (h : ∀ k ∈ w.low, w.cost k < t → keep k)
    (he : 2 * A ≤ err * Real.exp t) :
    Sieve p m X f keep err := by
  classical
  obtain ⟨a, hp, hr⟩ := packed (f := fun z => ofRealVec ℂ (plot m X f z))
    (complex_bound.mpr hf)
  let s := w.low.filter keep
  have hs : s ⊆ w.low := Finset.filter_subset ..
  refine ⟨s, a, fun k hk => ⟨hw.lattice (hs hk), (Finset.mem_filter.mp hk).2⟩,
    (hp.total hs).trans ha, ?_⟩
  intro z hz
  let v := ofRealVec ℂ (plot m X f z)
  have hr' : ‖v - poly w.low a z‖ ≤ A * Real.exp (-t) :=
    (hr ⟨z, hz⟩).trans (mul_le_mul_of_nonneg_left (by gcongr) hf.nonneg)
  have hc : ‖poly w.low a z - poly s a z‖ ≤ A * Real.exp (-t) := by
    rw [poly, poly, ← Finset.sum_sdiff_eq_sub hs]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul, plane_norm, one_mul]
    apply hp.tail Finset.sdiff_subset
    intro k hk
    obtain ⟨hk, hk'⟩ := Finset.mem_sdiff.mp hk
    exact le_of_not_gt fun hl => hk' (Finset.mem_filter.mpr ⟨hk, h k hk hl⟩)
  refine ((norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add hr' hc)).trans ?_
  rwa [← add_mul, ← two_mul, pay_iff, neg_neg]

theorem bounds_series {I : Type} {s : Finset I} {k : I → R2} {a : I → C3}
    (h : ∑ i ∈ s, ‖a i‖ * Real.exp (w.cost (k i)) ≤ A)
    (hr : ∀ x, ‖f x - ∑ i ∈ s, plane2 (k i) x • a i‖ ≤ B * Real.exp (-w.cap)) :
    (Hor w).Bounds f (B + 2 * A) := by
  have hs := (Hor w).sum (fun i (_ : i ∈ s) => hor_exp w (k i) (a i))
  rw [← Finset.mul_sum] at hs
  exact (((Atom.tiny hr).bounds.add hs).congr (fun _ => sub_add_cancel ..)).mono
    (by gcongr)

end VorticityPreparation.LayerGeneration.Purify.Counting

end

end OAI.MathematicalPhysics.NavierStokes
