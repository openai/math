module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.Calibrate
import OAI.Analysis.AsymptoticField.Piola

/-!
# Beacon masks

Paper III RI.h.2. Along a material patch supplying cylinder samples,
we form plane dyads; localized using proxy positions, they read the
radial-axial test matrix up to small error. Calibrate for exact
singular measurements in the **actual** chart.

Symmetric dyad in the plane, made trace-free by orthogonalizing
the two factors after projection. Where radial and axial directions
already lie close to that plane, the dyad changes little.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Moments
open Analysis.AsymptoticField Set
open scoped FastCol FastMatrix FastVJet Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Blade
open PressureFeedback Slot Ports Matrix

/-! ### The plane blade -/

def stress (d : AsymptoticVector3) : Submodule 𝓡 AsymptoticMatrix3 where
  carrier := {M | M.IsSymm ∧ M.trace = 0 ∧ M *ᵥ d = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro _ _ ⟨hs, ht, hp⟩ ⟨hs', ht', hp'⟩
    simp [hs.add hs', ht, ht', add_mulVec, hp, hp']
  smul_mem' := by
    rintro c _ ⟨hs, ht, hp⟩
    simp [hs.smul c, ht, smul_mulVec, hp]

def ortho (p : AsymptoticVector3 × AsymptoticVector3) : AsymptoticVector3 :=
  (p.1 ⬝ᵥ p.1) • p.2 - (p.1 ⬝ᵥ p.2) • p.1

def blade (p : AsymptoticVector3 × AsymptoticVector3) : AsymptoticMatrix3 :=
  (2⁻¹ : 𝓡) • (vecMulVec p.1 (ortho p) + vecMulVec (ortho p) p.1)

theorem blade_mem {d : AsymptoticVector3} {p} (ha : p.1 ⬝ᵥ d = 0) (hb : p.2 ⬝ᵥ d = 0) :
    blade p ∈ stress d := by
  have hv : ortho p ⬝ᵥ d = 0 := by simp [ortho, sub_dotProduct, ha, hb]
  have hz : p.1 ⬝ᵥ ortho p = 0 := by simp [ortho, mul_comm]
  apply Submodule.smul_mem
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.IsSymm, add_comm]
  · rw [trace_add, trace_vecMulVec, trace_vecMulVec, hz, dotProduct_comm, hz, add_zero]
  · simp [add_mulVec, vecMulVec_mulVec, ha, hv]

theorem blade_regular : Regular blade := by
  unfold blade ortho; fun_prop

variable {p : AsymptoticVector3 × AsymptoticVector3} {d : AsymptoticVector3} {a : Cyl}

theorem blade_jet (hp : ‖p‖ ≤ 1) : JetBound (steps 1) blade p 1 := by
  have h := JetBound.id (P := steps 1) hp (fun _ => id)
  have k : JetBound (steps 1) ortho p 1 :=
    (((h.fst.dot h.fst).smul h.snd).sub ((h.fst.dot h.snd).smul h.fst)).mono (by simp)
  exact ((JetBound.const _).smul ((h.fst.vecMulVec k).add (k.vecMulVec h.fst))).mono
    (by simp [norm_ofNat_col])

def proj (e d : AsymptoticVector3) := e - (d ⬝ᵥ e) • d

def ideal (a : Cyl) : AsymptoticVector3 × AsymptoticVector3 := (asymptoticUnitVec 2, a.radial)

def pair (a : Cyl) (d : AsymptoticVector3) := (proj (asymptoticUnitVec 2) d, proj a.radial d)

def Axis (d : AsymptoticVector3) := d = 0 ∨ d ⬝ᵥ d = 1

theorem Axis.norm (hd : Axis d) : ‖d‖ ≤ 1 := by
  rcases hd with rfl | hd
  · simp
  have h := norm_dotProduct_self d
  rw [hd, norm_one] at h
  nlinarith

theorem Axis.side (hd : Axis d) (e) : proj e d ⬝ᵥ d = 0 := by
  rcases hd with rfl | hd
  · simp
  rw [proj, sub_dotProduct, smul_dotProduct, hd, smul_eq_mul, mul_one, dotProduct_comm, sub_self]

theorem Axis.stress (hd : Axis d) (a) : blade (pair a d) ∈ stress d :=
  blade_mem (hd.side _) (hd.side _)

theorem pair_regular (a) : Regular (pair a) := by unfold pair proj; fun_prop

theorem Axis.pair_jet (hd : Axis d) (a) : JetBound (steps 1) (pair a) d 1 := by
  have k {e} (he : ‖e‖ ≤ 1) : JetBound (steps 1) (proj e) d 1 := by
    have h := JetBound.id (P := steps 1) hd.norm (fun _ => id)
    exact ((JetBound.const _).sub ((h.dot (.const _)).smul h)).mono (by simpa)
  exact ((k (norm_asymptoticUnitVec 2).le).prod (k a.norm_radial.le)).mono (max_self _).le

theorem Axis.jet (hd : Axis d) (a) :
    JetBound (steps 1) (fun y => blade (pair a y)) d 1 :=
  (blade_jet (hd.pair_jet a).norm).comp (hd.pair_jet a).map

theorem norm_ideal (a) : ‖ideal a‖ ≤ 1 :=
  max_le (norm_asymptoticUnitVec 2).le a.norm_radial.le

theorem Axis.error (hd : Axis d) {δ : ℝ} (ha : ‖d 2‖ ≤ δ)
    (hb : ‖d ⬝ᵥ a.radial‖ ≤ δ) : ‖pair a d - ideal a‖ ≤ δ := by
  have k {e} (he : ‖d ⬝ᵥ e‖ ≤ δ) : ‖proj e d - e‖ ≤ δ := by
    rw [proj, sub_sub_cancel_left, norm_neg]
    exact um_smul_right he hd.norm
  exact max_le (k (by simpa [asymptoticUnitVec])) (k hb)

/-! ### Contraction against a normalized Jacobian -/

theorem colon_vec (M : AsymptoticMatrix3) (u v) :
    colon M (vecMulVec u v) = u ⬝ᵥ (M *ᵥ v) := by
  simp [colon_apply, dotProduct, mulVec, Finset.mul_sum, mul_left_comm, vecMulVec_apply]

theorem norm_colon (M U : AsymptoticMatrix3) : ‖colon M U‖ ≤ ‖M‖ * ‖U‖ := by
  apply (norm_trace_ultra (M * Uᵀ)).trans
  simpa using (norm_matMul_le M Uᵀ)

variable [HarmCol] {n : ℕ} {x : AsymptoticVector3}

open Classical in
def matrix (x : AsymptoticVector3) : CJ n →ₗ[𝓡] AsymptoticMatrix3 :=
  if hx : x ≠ 0 then
    { toFun := fun j => jacobianWithin univ (VJet.couter j) x
      map_add' j k := by
        rw [funext (VJet.couter_add j k)]
        exact jacobianWithin_add (VJet.cjet_couter j hx).reg.diff (VJet.cjet_couter k hx).reg.diff
      map_smul' c j := by
        rw [funext (VJet.couter_smul c j)]
        exact jacobianWithin_smul_left _ c }
  else 0

theorem matrix_eq (hx : x ≠ 0) (j : CJ n) :
    matrix x j = jacobianWithin univ (VJet.couter j) x := by
  rw [matrix, dite_eq_left hx]; rfl

theorem matrix_jet (hx : 1 ≤ ‖x‖) {j : CJ n} (hj : ‖j‖ ≤ 1) :
    JetBound (steps 1) (fun y => matrix y j) x 1 := by
  refine ((jet_exterior hj hx).jacobianWithin_of_asymptoticUnitVec_mem
    fun i => (norm_asymptoticUnitVec i).le).congr ?_
  filter_upwards [compl_singleton_mem_nhds (norm_pos_iff.mp (one_pos.trans_le hx))]
    with y hy using matrix_eq hy j

theorem matrix_reg (j : CJ n) : RegularOn (fun y => matrix y j) {0}ᶜ :=
  ((VJet.regularOn_jacobianWithin_couter n).comp ((RegularOn.const j).prod .id)
    (fun _ hx => hx)).congr fun _ hx => matrix_eq hx j

theorem sensor (a : Cyl) (j : CJ n) :
    colon (matrix a.point j) (blade (ideal a)) = mixedField a j := by
  let M := jacobianWithin univ (VJet.couter j) a.point
  have hs : M.IsSymm := by
    rw [← axial_eq_zero, ← ccurl_eq_axial]
    exact VJet.ccurl_couter j a.point_ne
  have he : a.radial ⬝ᵥ (M *ᵥ (ideal a).1) = (ideal a).1 ⬝ᵥ (M *ᵥ a.radial) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm]
  have ho : ortho (ideal a) = a.radial := by
    simp [ideal, ortho, asymptoticUnitVec, Cyl.radial, sample]
  rw [blade, ho, matrix_eq a.point_ne, map_smul, map_add, colon_vec, colon_vec, he,
    ← two_mul, smul_eq_mul, inv_mul_cancel_left₀ (by norm_num)]
  simp [ideal, asymptoticUnitVec, mixedField]

theorem error {δ} (hδ : δ < 1) {j : CJ n} (hj : ‖j‖ ≤ 1) (hx : ‖x - a.point‖ ≤ δ)
    (hp : ‖p‖ ≤ 1) (he : ‖p - ideal a‖ ≤ δ) :
    ‖colon (matrix x j) (blade p) - mixedField a j‖ ≤ δ := by
  have hn := um_eq a.norm_point (hx.trans_lt hδ)
  have hm : ‖matrix x j - matrix a.point j‖ ≤ δ := by
    rw [matrix_eq (norm_pos_iff.mp (one_pos.trans_le hn.ge)), matrix_eq a.point_ne]
    refine (VJet.lip_jacobianWithin_couter_unit j hn a.norm_point).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hj).trans hx
  have hi := norm_ideal a
  have hb : ‖blade p - blade (ideal a)‖ ≤ δ :=
    ((blade_regular.mono (subset_univ _)).lip_on_unit_ball (fun _ => blade_jet) hi hp).trans he
  rw [← sensor, ← sub_add_sub_cancel _ (colon (matrix x j) (blade (ideal a))),
    ← map_sub, ← LinearMap.sub_apply, ← map_sub]
  apply um_add
  · exact (norm_colon ..).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (matrix_jet hn.ge hj).norm).trans hb)
  · exact (norm_colon ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (blade_jet hi).norm).trans hm)

/-! ### Testing in normalized coordinates -/

variable [Params] {Y : Profile}

def view (Y : Profile) (q : TX) := position q.1 (Y q)

/-- The bilinear measurement in calibration. Covariate stress on labels,
paired against the singular Jacobian at the placement with density. -/
def test (Y : Profile) : Test Jet AsymptoticMatrix3 :=
  fun q => density Y q • colon.comp (matrix (view Y q))

theorem scale (j : Jet) {t} (hx : position t x ≠ 0) :
    matrix (position t x) (Slot.rStar⁻¹ • Nscl • j) =
      jacobianWithin univ (Slot.singFieldR t j) x := by
  rw [map_smul, matrix_eq hx, funext (sing_eq j t)]
  simpa only [position, sub_eq_neg_add, smul_add] using
    (jacobianWithin_on_affine (VJet.couter (Nscl • j))
      (Slot.rStar⁻¹ • -Slot.center t) Slot.rStar⁻¹ (x := x)).symm

def request (b : Jet) : Requisition Jet := fun _ => Slot.rStar • address b

omit [HarmCol] in
theorem request_norm [FarApart] {b j} (hb : ‖b‖ ≤ 1) (hj : ‖j‖ ≤ 1) (t) :
    ‖request b t j‖ ≤ 1 := by
  rw [request, LinearMap.smul_apply, norm_smul]
  exact ProductBound.le_one (by trop []) (norm_nonneg _) ((address_bound b hj).trans hb)

/-- Realizing an address (scaled by cavity radius) on normalized Jacobians amounts
to calibration against the physical singular test. -/
theorem calibrates {b u t}
    (h : ∀ j, Reads (test Y) (request b) u t j)
    (hne : ∀ x, u (t, x) ≠ 0 → view Y (t, x) ≠ 0) :
    Calibrated Y t b (fun x => u (t, x)) := by
  have he j x :
      density Y (t, x) * colon (jacobianWithin univ (Slot.singFieldR t j) (Y (t, x))) (u (t, x)) =
      hit (test Y) (Slot.rStar⁻¹ • Nscl • j) u (t, x) := by
    rcases eq_or_ne (u (t, x)) 0 with hu | hu
    · rw [hit, hu, map_zero, map_zero, mul_zero]
    rw [← scale j (hne x hu)]
    rfl
  refine ⟨fun j => ?_, fun j => ?_⟩
  · simp_rw [he]; exact (h _).1
  · simp_rw [he]
    refine (h _).2.trans ?_
    rw [request, LinearMap.smul_apply, map_smul, smul_inv_smul₀ Slot.rStar_pos.ne', address_nscl]

end Blade

/-! ### Patch prices for the blade -/

open PressureFeedback Slot Ports Blade

variable {B A : ℝ} {I : Set 𝓡} {w : 𝓡 → ℝ}
  {s Ω : Set AsymptoticVector3} {t : 𝓡} {x : AsymptoticVector3}

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {X₀ : ℕ → Type} [Model X X₀] {f : TX → X}

theorem Budget.slow (h : Film I w False s f A) : Slow I w s univ A f where
  reg := h.reg
  paid t ht x hx := dial_paid (h.pay (t, x) ⟨ht, hx⟩)
  space t ht x hx i := by
    have hd := (h.pay (t, x) ⟨ht, hx⟩).derive (v := (0, asymptoticUnitVec i))
      (.inl ⟨rfl, (norm_asymptoticUnitVec i).le⟩)
    exact ⟨hd.jet, (hd.derive rfl).jet, False.elim⟩

variable [ModelVectorSpace X X₀]

theorem Slow.pay (h : Slow I w s Ω A f) (ht : t ∈ I) (hx : x ∈ Ω) :
    Pay (dial False (w t) s) f (t, x) A := by
  have hd := h.paid t ht x hx
  have ha := hd.jet.nonneg
  refine Charge.push (.single hd.jet hd.dot) ?_
  rintro ⟨τ, v⟩ (⟨rfl, hv⟩ | ⟨⟨⟩, _⟩)
  rw [funext (dirDerivWithin_eq_sum_asymptoticUnitVec_right univ v f)]
  refine .sum ha fun i _ => ?_
  have hi := h.space t ht x hx i
  exact ((Charge.const _).smul (.single hi.jet hi.dot)).mono
    (mul_le_of_le_one_left ha ((norm_le_pi_norm v i).trans hv))

theorem Budget.lip (h : Film I w False s f A) (ho : IsOpen I)
    (ht : t ∈ I) (x y) : ‖f (t, y) - f (t, x)‖ ≤ ‖y - x‖ * A :=
  spatial_lip h.reg (ho.prod isOpen_univ)
    (fun _ _ => ⟨⟨ht, trivial⟩, fun i => (h.slow.space t ht _ trivial i).jet.norm⟩)

end

def domain (I : Set 𝓡) (χ : AsymptoticVector3 → 𝓡) := I ×ˢ Function.support χ

namespace Patch

variable [Params] {χ : AsymptoticVector3 → 𝓡} {Y Y₀ d : Profile}
variable (h : Patch B I w s χ Y Y₀ d)
include h

theorem guard : Guard (I ×ˢ univ) (domain I χ) (fun q => χ q.2) :=
  ⟨h.open_time.prod isOpen_univ, h.regular_cut.after RegularOn.id.snd, fun _ hp hg => ⟨hp.1, hg.ne'⟩⟩

theorem small (ht : t ∈ I) : (dial False (w t) s).Tiny (bill B)⁻¹ :=
  dial_tiny (by trop [h.gt]) (h.width t ht).2 h.tiny

theorem normal {q} (hq : q ∈ domain I χ) : Axis (d q) :=
  h.unit _ hq.1 _ hq.2

theorem clears {q} (hq : q ∈ domain I χ) : view Y q ≠ 0 :=
  norm_pos_iff.mp (one_pos.trans_le (h.clear _ hq.1 _ hq.2))

theorem blade_price (a) :
    Budget (domain I χ) (fun q => dial False (w q.1) s)
      (fun q => blade (pair a (d q))) (B ^ 2) := by
  refine ⟨blade_regular.after ((pair_regular a).after h.axis.reg), ?_⟩
  rintro ⟨t, x⟩ hq
  exact ((h.axis.pay hq.1 hq.2).after (h.small hq.1) ((h.normal hq).jet a) one_pos h.gt.le
    (by trop [h.gt])).mono (by simp)

theorem lump {f : TX → 𝓡} (hr : RegularOn f (domain I χ))
    (hz : ∀ q : TX, χ q.2 ≤ 3 / 4 → f q = 0)
    (hp : ∀ t ∈ I, ∀ x, χ x ≠ 0 →
      Pay (tick False (w t)) (fun u => f (u, x)) t (B ^ 10000)) :
    Lump B I w False f := by
  have h0 {x} (hx : χ x = 0) (t) : f (t, x) = 0 :=
    hz _ (hx.trans_le (by norm_num))
  refine ⟨h.guard.glue hr (fun q _ => hz q), fun t _ x hx =>
    h0 (by_contra fun hn => hx.not_ge (h.compact hn)) t, fun t ht x => ?_⟩
  rcases eq_or_ne (χ x) 0 with he | he
  · exact Charge.zero (Filter.Eventually.of_forall (h0 he)) (by trop [h.gt])
  exact hp t ht x he

theorem reg_density : RegularOn (density Y) (domain I χ) :=
  (h.reg.jacobianWithin_slice (h.open_time.prod
    (isOpen_ne_fun (continuousOn_univ.mp h.regular_cut.ni.continuousOn)
      continuous_const))).det

theorem tested [HarmCol] [FarApart] {j : Jet} {u} (hj : ‖j‖ ≤ 1)
    (hu : Film I w False s u (B ^ 100)) (hz : ∀ q : TX, χ q.2 ≤ 3 / 4 → u q = 0) :
    Lump B I w False (hit (test Y) j u) := by
  have hr := (matrix_reg j).comp (regular_position.after (RegularOn.id.fst.prod h.reg))
    (fun q hq => h.clears hq)
  have hur := hu.reg.mono (prod_mono_right (subset_univ (Function.support χ)))
  refine h.lump ?_ (fun q he => by rw [hit, hz q he, map_zero]) ?_
  · exact h.reg_density.mul ((hr.matMul hur.transpose).trace)
  intro t ht x hx
  have hb := h.gt
  have hp := position_clock h.toConditions ht ((h.time t ht x hx).clock rfl)
  have hm := hp.after (h.tick_tiny ht) (matrix_jet (h.clear t ht x hx) hj) one_pos
    (by trop [hb]) (by trop [hb])
  have hv := hu.clock ht x h.zero
  have hd := (h.jac t ht x hx).clock rfl
  change Pay _ (fun r => density Y (r, x) * ∑ i,
    Blade.matrix (view Y (r, x)) j i ⬝ᵥ u (r, x) i) _ _
  exact (hd.mul (.sum (mul_nonneg hm.nonneg hv.nonneg) fun i _ =>
    (hm.apply i).dotProduct (hv.apply i))).mono (by trop [hb])

/-- The density is rougher than our weights in space; this doesn't matter
for integration. For a mass lower bound we use the width of the weight alone. -/
theorem weight_mass {v : TX → 𝓡} (hv : Film I w False s v (B ^ 90))
    (hz : ∀ q : TX, χ q.2 ≤ 3 / 4 → v q = 0)
    (hp : ∀ q, 0 ≤ v q) (hh : ∀ t ∈ I, ∃ x, v (t, x) = 1) :
    Mass B I w False (fun q => density Y q * v q) := by
  have hb := h.gt
  have he {q : TX} (hq : v q ≠ 0) : χ q.2 ≠ 0 :=
    fun hn => hq (hz q (hn.trans_le (by norm_num)))
  refine Lump.mass ?_ hb ?_ ?_
  · exact h.lump (h.reg_density.mul (hv.reg.mono (prod_mono_right (subset_univ _))))
      (fun q hq => by rw [hz q hq, mul_zero]) fun t ht x hx =>
      (((h.jac t ht x hx).clock rfl).mul (hv.clock ht x h.zero)).mono (by trop [hb])
  · intro t ht x
    rcases eq_or_ne (v (t, x)) 0 with hx | hx
    · simp [hx]
    exact mul_nonneg (h.lower_density t ht x (he hx)).1.le (hp _)
  · intro t ht
    obtain ⟨x, hx⟩ := hh t ht
    refine ⟨x, fun y hy => ?_⟩
    have hn := um_eq ((congrArg _ hx).trans norm_one)
      ((hv.lip h.open_time ht x y).trans_lt (by trop [hb, hy]))
    rw [norm_mul, hn, mul_one]
    exact le_trans (by trop [hb])
      (h.lower_density t ht y (he (norm_pos_iff.mp (one_pos.trans_eq hn.symm)))).2

end Patch

variable [Params]

/-! ### The raw stress masks -/

/-- All data for this patch with a window chosen. -/
structure Rig (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (s : Set AsymptoticVector3)
    (χ : AsymptoticVector3 → 𝓡) (Y Y₀ d : Profile) where
  δ : ℝ
  cut : AsymptoticVector3 → 𝓡
  patch : Patch B I w s χ Y Y₀ d
  win : Window B δ cut
  close : ∀ q ∈ domain I χ, ‖view Y q - view Y₀ q‖ ≤ δ
  hit : ∀ t ∈ I, ∀ a : Cyl, ∃ x, χ x = 1 ∧
    ‖view Y₀ (t, x) - a.point‖ < δ ∧ ‖pair a (d (t, x)) - ideal a‖ < δ

variable {χ : AsymptoticVector3 → 𝓡} {Y Y₀ d : Profile}

theorem Patch.rig (h : Patch B I w s χ Y Y₀ d) : Nonempty (Rig B I w s χ Y Y₀ d) := by
  obtain ⟨ε, he, hc⟩ := h.close
  obtain ⟨ε', he', hh⟩ := h.hits
  obtain ⟨δ, cut, hl, hw⟩ := window h.gt (max_lt he he')
  obtain ⟨hl, hl'⟩ := max_lt_iff.mp hl
  refine ⟨δ, cut, h, hw, ?_, ?_⟩
  · intro q hq
    refine le_trans ?_ hl.le
    rw [norm_sub_rev, view, view, position_sub, norm_smul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.mpr Slot.rStar_pos.ne'), mul_comm]
    exact hc _ hq.1 _ hq.2
  · intro t ht a
    obtain ⟨x, hx, hp, hd, hv⟩ := hh t ht a.1 a.2
    have ha : Axis (d (t, x)) := h.unit t ht x (hx.symm ▸ one_ne_zero)
    exact ⟨x, hx, hp.trans_lt hl', (ha.error hv hd).trans_lt hl'⟩

namespace Rig

variable (r : Rig B I w s χ Y Y₀ d)

/-- Window around a cylinder sample: patch marker, proxy position, mutual orientation. -/
def shade (a : Cyl) (q : TX) :=
  gate (χ q.2) * r.cut (view Y₀ q - a.point) *
    (r.cut (pair a (d q) - ideal a).1 * r.cut (pair a (d q) - ideal a).2)

def weight (a : Cyl) (q : TX) := density Y q * r.shade a q

def raw (a : Cyl) (q : TX) := r.shade a q • blade (pair a (d q))

theorem zero (a q) (hq : χ q.2 ≤ 3 / 4) : r.shade a q = 0 := by
  rw [shade, gate_zero hq, zero_mul, zero_mul]

theorem raw_zero (a q) (hq : χ q.2 ≤ 3 / 4) : r.raw a q = 0 := by
  rw [raw, r.zero a q hq, zero_smul]

theorem shape (a : Cyl) {q : TX} (ht : q.1 ∈ I) : r.raw a q ∈ stress (d q) := by
  rcases eq_or_ne (χ q.2) 0 with hx | hx
  · rw [r.raw_zero a q (hx.trans_le (by norm_num))]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ ((r.patch.normal ⟨ht, hx⟩).stress a)

theorem observes {a q} (ht : q.1 ∈ I) (hv : r.shade a q ≠ 0) :
    q ∈ domain I χ ∧ ‖view Y q - a.point‖ ≤ r.δ ∧
    ‖pair a (d q) - ideal a‖ ≤ r.δ := by
  have hq : q ∈ domain I χ :=
    ⟨ht, fun hn => hv (r.zero a q ((show χ q.2 = 0 from hn).trans_le (by norm_num)))⟩
  simp only [shade, ne_eq, mul_eq_zero, not_or] at hv
  obtain ⟨⟨_, hz⟩, h1, h2⟩ := hv
  refine ⟨hq, ?_, max_le (r.win.size h1) (r.win.size h2)⟩
  exact um_trans (r.close q hq) (r.win.size hz)

theorem shade_reg (a) : RegularOn (r.shade a) (domain I χ) :=
  let hc := r.patch.regular_cut.after (S := domain I χ) RegularOn.id.snd
  let hv := regular_position.after (RegularOn.id.fst.prod r.patch.proxy.reg)
  let hp := ((pair_regular a).after r.patch.axis.reg).sub (.const (ideal a))
  let h := r.win.reg
  ((regular_gate.after hc).mul (h.after (hv.sub (.const _)))).mul
    ((h.after hp.fst).mul (h.after hp.snd))

include r in
theorem gate_pay {t x} (ht : t ∈ I) :
    Pay (dial False (w t) s) (fun q => gate (χ q.2)) (t, x) (B ^ 6) := by
  have hb := r.patch.gt
  have hi : (bill B)⁻¹ ≤ 1 := by trop [hb]
  have hu : (dial False (w t) s).Unit :=
    dial_unit ((r.patch.width t ht).2.trans hi) (fun _ hv => le_trans (r.patch.tiny hv) hi)
  have hc : Pay (dial False (w t) s) (fun q => χ q.2) (t, x) (B ^ 3) := by
    refine ((hu.centered (x := (t, x))).snd.after_shift (r.patch.small ht) (r.patch.jet_cut x)
      ?_ ?_ ?_).mono ?_
    all_goals trop [hb]
  exact (hc.after (r.patch.small ht) (jet_gate _) one_pos (by trop [hb]) (by trop [hb])).mono
    (by trop [hb])

variable [FarApart]

theorem shade_film (a) :
    Film I w False s (r.shade a) (B ^ 90) := by
  have hb := r.patch.gt
  refine r.patch.guard.budget (by trop [hb]) ⟨r.shade_reg a, ?_⟩ (fun q _ => r.zero a q)
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  let P := dial False (w t) s
  have hp := position_pay r.patch.toConditions ht (r.patch.proxy.pay ht hx)
  have hz : Pay P (fun q => view Y₀ q - a.point) (t, x) (B ^ 2) :=
    (hp.sub (.const _)).mono (max_le le_rfl (by rw [a.norm_point]; trop [hb]))
  have ha : Pay P (fun q => pair a (d q) - ideal a) (t, x) (B ^ 2) := by
    have hj := (r.patch.normal (q := (t, x)) ⟨ht, hx⟩).pair_jet a
    exact (((r.patch.axis.pay ht hx).after (r.patch.small ht) hj one_pos hb.le (by trop [hb])).sub
      (.const _)).mono (max_le (by simp) ((norm_ideal a).trans (by trop [hb])))
  have hc {f} (hf : Pay P f (t, x) (B ^ 2)) :
      Pay P (fun q => r.cut (f q)) (t, x) (B ^ 6) := by
    refine (hf.after (r.patch.small ht) (r.win.jetNorm _) r.win.pos ?_ ?_).mono ?_
    all_goals trop [hb, r.win.lower, r.win.lt]
  exact (((r.gate_pay ht).mul (hc hz)).mul ((hc ha.fst).mul (hc ha.snd))).mono (by trop [hb])

theorem raw_film (a) : Film I w False s (r.raw a) (B ^ 100) :=
  r.patch.guard.budget (by trop [r.patch.gt])
    ((((r.shade_film a).shrink (prod_mono_right (subset_univ _))).smul
      (r.patch.blade_price a)).mono (by trop [r.patch.gt]))
    (fun q _ => r.raw_zero a q)

theorem mass (a) : Mass B I w False (r.weight a) := by
  refine r.patch.weight_mass (r.shade_film a) (r.zero a) (fun q => mul_nonneg
    (mul_nonneg (gate_nonneg _) (r.win.nonneg _))
    (mul_nonneg (r.win.nonneg _) (r.win.nonneg _))) ?_
  intro t ht
  obtain ⟨x, hx, hz, hp⟩ := r.hit t ht a
  obtain ⟨h1, h2⟩ := max_lt_iff.mp hp
  refine ⟨x, ?_⟩
  rw [shade, gate_one (hx.ge.trans' (by norm_num)), r.win.one hz, r.win.one h1, r.win.one h2]
  simp

variable [HarmCol]

omit [FarApart] in
theorem error {j : Jet} (hj : ‖j‖ ≤ 1) (a) {q : TX} (ht : q.1 ∈ I) :
    ‖Moments.hit (test Y) j (r.raw a) q - mixedField a j • r.weight a q‖ ≤
      r.δ * ‖r.weight a q‖ := by
  let z := colon (matrix (view Y q) j) (blade (pair a (d q)))
  have he : Moments.hit (test Y) j (r.raw a) q = z * r.weight a q := by
    change density Y q * colon (matrix (view Y q) j) (r.raw a q) = _
    rw [raw, map_smul, smul_eq_mul, ← mul_assoc]
    exact mul_comm _ z
  rw [he, smul_eq_mul, ← sub_mul, norm_mul]
  rcases eq_or_ne (r.weight a q) 0 with hw | hw
  · simp [hw]
  obtain ⟨hq, hz, hp⟩ := r.observes ht (right_ne_zero_of_mul hw)
  exact mul_le_mul_of_nonneg_right
    (Blade.error r.win.lt hj hz ((r.patch.normal hq).pair_jet a).norm hp) (norm_nonneg _)

open ColCoords in
theorem column (a) : Column B I w False s (test Y) ColCoords.unit
    (fun i => mixedField a (ColCoords.unit i))
    r.δ (r.raw a) (r.weight a) where
  profile := (r.raw_film a).mono (by trop [r.patch.gt])
  mass := r.mass a
  test i := r.patch.tested (ColCoords.norm_unit i) (r.raw_film a) (r.raw_zero a)
  error i _ ht _ := r.error (ColCoords.norm_unit i) a ht

end Rig

/-! ### Calibration -/

open ColCoords in
theorem mask [FarApart] [HarmTheory] [HarmFrame] [HarmShift] [HarmCol]
    (h : Patch B I w s χ Y Y₀ d) (b : Jet) (hb : ‖b‖ ≤ 1) :
    ∃ U, Mask B I w s χ Y d b U := by
  obtain ⟨r⟩ := h.rig
  obtain ⟨a, hm⟩ := frame_mixed Slot.highPort
  obtain ⟨F, hf⟩ := calibrate h.toPrices (fun j => ⟨_, ColCoords.sum_coord j⟩) hm
    r.win.pos.le r.win.lt (fun i => r.column (a i))
  let U := F (request b)
  have hs {q : TX} (ht : q.1 ∈ I) : U q ∈ stress (d q) := by
    obtain ⟨c, hc⟩ := hf.shape (request b) q
    rw [show U q = _ from hc]
    exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (r.shape _ ht)
  have hz {q : TX} (hu : U q ≠ 0) : 3 / 4 ≤ χ q.2 := by
    by_contra! hx
    obtain ⟨c, hc⟩ := hf.shape (request b) q
    exact hu (hc.trans (by simp [r.raw_zero _ q hx.le]))
  refine ⟨U, ?_, fun _ _ _ => hz, fun t ht x => (hs (q := (t, x)) ht).1,
    fun t ht x => (hs (q := (t, x)) ht).2.1, fun t ht x => (hs (q := (t, x)) ht).2.2, ?_⟩
  · refine ((hf.film (request b) zero_le_one ?_).mono (by trop [h.gt])).slow
    intro i
    exact (Budget.const _).mono (request_norm hb (ColCoords.norm_unit i) 0)
  · intro t ht
    exact calibrates (hf.reads (request b) t ht) fun x hx =>
      h.clears ⟨ht, (lt_of_lt_of_le (by norm_num) (hz hx)).ne'⟩

omit [Scale] [Params] in
theorem beaconAPI [HarmTheory] [HarmFrame] [HarmShift] [HarmCol] :
    BeaconAPI where
  mask h := mask h

end PressureFeedback.Moments

end

end OAI.MathematicalPhysics.NavierStokes
