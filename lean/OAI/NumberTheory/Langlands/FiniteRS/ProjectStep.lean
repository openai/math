module

public import OAI.NumberTheory.Langlands.FiniteRS.RowPlus
public import OAI.NumberTheory.Langlands.FiniteRS.Boxes
public import OAI.RepresentationTheory.Langlands.Mirabolic.Compact
import OAI.NumberTheory.Langlands.MGL.BinaryTop

/-! # The last column in the Whittaker projection identity -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS

open RepresentationTheory.Langlands
open _root_.MeasureTheory Filter MGL
open scoped _root_.Topology NNReal ENNReal

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K]
  {n : ℕ} [IsUltrametricDist K]

variable {ψ : AddCharacter K}

def probe (ψ : AddCharacter K) (B : Boxes K n) (i : ℕ) (y : Fin n → K) : ℂ :=
  ∫ x in B.col i, ψ ((y - eLast n K) ⬝ᵥ x) ∂vec ψ

omit [IsUltrametricDist K] in
lemma probe_fft (B : Boxes K n) (i) (y) :
    probe ψ B i y =
      ψ.fourierVec ((B.col i : Set (Fin n → K)).indicator (fun _ => 1)) (y - eLast n K) := by
  rw [probe, ← integral_indicator (B.open_col i).measurableSet,
    AddCharacter.fourierVec, AddCharacter.fourierVecWith]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Set.indicator, mul_ite, mul_one, mul_zero, dotProduct_comm x]

lemma probe_integral [Fourier K] (hψ : ψ ≠ 1) (B : Boxes K n) (i) :
    ∫ y, probe ψ B i y ∂vec ψ = 1 := by
  simp_rw [probe_fft]
  rw [integral_sub_right_eq_self]
  have e := congrFun (inversion hψ (.indicator (B.open_col i) (B.compact i) 1)) 0
  rw [AddCharacter.fourierVec, Fourier.haar_inv hψ, AddCharacter.fourierVecWith,
    Set.indicator_of_mem (show 0 ∈ (B.col i : Set (Fin n → K)) from (B.col i).zero_mem)] at e
  simpa using e

lemma probe_ne (B : Boxes K n) (i) (y) (hy : probe ψ B i y ≠ 0) {x} (hx : x ∈ B.col i) :
    (ψ ((y - eLast n K) ⬝ᵥ x) : ℂ) = 1 := by
  let f (z) : ℂ := ψ ((y - eLast n K) ⬝ᵥ z)
  have eq := (measurePreserving_add_left (vec ψ) x).setIntegral_preimage_emb
    (Homeomorph.addLeft x).measurableEmbedding f (B.col i)
  have pre : (x+·) ⁻¹' (B.col i : Set (Fin n → K)) = B.col i :=
    Set.ext fun _ => (B.col i).add_mem_cancel_left hx
  have add z : f (x+z) = f x * f z := by simp [f, div_mul_div_comm]
  simp_rw [pre, add, integral_const_mul] at eq
  exact mul_right_cancel₀ hy (eq.trans (one_mul _).symm)

lemma probe_support (hψ : ψ ≠ 1) (B : Boxes K n) {s} (hs : s ∈ 𝓝 (eLast n K)) :
    ∀ᶠ i in atTop, ∀ y, probe ψ B i y ≠ 0 → y ∈ s := by
  obtain ⟨a,ha⟩ : ∃ a, (ψ a : ℂ) ≠ 1 := by
    by_contra! h
    apply hψ
    ext x
    exact h x
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  filter_upwards [B.big (isCompact_closedBall 0 (‖a‖/r))] with i hi y hy
  apply hball
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
  intro j
  by_contra! h
  let z := (y - eLast n K) j
  have nz := norm_pos_iff.mp (hr.trans h)
  have hx : Pi.single j (a/z) ∈ B.col i := by
    apply hi
    rw [mem_closedBall_zero_iff, Pi.norm_single, norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hr h.le
  have e := probe_ne B i y hy hx
  rw [dotProduct_single, mul_div_cancel₀ _ nz] at e
  exact ha e

lemma probe_meas [Fourier K] (hψ : ψ ≠ 1) (B : Boxes K n) (i) :
    Measurable (probe ψ B i) := by
  rw [show probe ψ B i = _ from funext (probe_fft B i)]
  exact (sb_hat hψ (.indicator (B.open_col i) (B.compact i) 1)).lc.continuous.measurable.comp
    (measurable_id.sub_const _)

lemma row_probe [Jacobian K] [Fourier K] (hψ : ψ ≠ 1)
    (B : Boxes K (n+1)) {s} (hs : s ∈ 𝓝 (1 : MGL (n+1) K)) :
    ∀ᶠ i in atTop, ∀ (f : MGL (n+1) K → ℂ), Measurable f → LeftInv f →
      (∀ k ∈ s, ∀ g, f (g*k) = f g) →
      ∫ g, probe ψ B i (lastRow g) * f g ∂plus (dQ ψ) =
      ∫ h, f (embedUL (Nat.le_succ n) h) ∂plus (dQ ψ) := by
  obtain ⟨t,ht⟩ := exists_localRow (K:=K) (n:=n+1)
  obtain ⟨S,hsub,o,e⟩ := mem_nhds_iff.mp (ht.ok.and (ht.tends.eventually
    (eventually_mem_set.mpr hs)))
  filter_upwards [probe_support hψ B (o.mem_nhds e)] with i hi f hf hil hir
  have hz y : y ∉ S → probe ψ B i y = 0 := not_imp_comm.mp (hi y)
  rw [row_factor ψ (f:=fun g => probe ψ B i (lastRow g) * f g) ht.meas o.measurableSet (fun _ hy => (hsub hy).1)
    (((probe_meas hψ B i).comp continuous_lastRow.measurable).mul hf) ?_
    (probe ψ B i) (fun h => f (embedUL (Nat.le_succ n) h))
    (by intros; simp only [hz _ ‹_›, zero_mul]) hz,
    probe_integral hψ, one_mul]
  · intro y hy h
    rw [hir _ (hsub hy).2,
      lastRow_mul_of_mem_mirab (embedUL_mem_mirab _ _ (by omega)), (hsub hy).1.1]
  · intro u hu g
    simp only [lastRow_mul_of_mem_unip hu, hil hu]

section
omit [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K]

structure Wave (ψ : AddCharacter K) (V : MGL n K → ℂ) : Prop where
  wh : ψ.IsWhittaker V
  sm : ∀ᶠ k in 𝓝 1, ∀ g, V (g*k) = V g

lemma Wave.translate_lc {V : MGL n K → ℂ} (h : Wave ψ V) :
    IsLocallyConstant (fun g h => V (h*g)) := by
  refine (IsLocallyConstant.iff_eventually_eq ..).mpr fun g => ?_
  have t : Tendsto (fun x => g⁻¹*x) (𝓝 g) (𝓝 1) := by
    simpa only [inv_mul_cancel] using
      (show Continuous (fun x => g⁻¹*x) by fun_prop).tendsto g
  filter_upwards [t.eventually h.sm] with x hx
  funext y
  simpa only [mul_assoc, mul_inv_cancel_left] using hx (y*g)

lemma Wave.cont {V : MGL n K → ℂ} (h : Wave ψ V) : Continuous V := by
  have c : Continuous (fun g => V (1*g)) := (continuous_apply 1).comp h.translate_lc.continuous
  simpa using c

def chop (V : MGL (n+1) K → ℂ) := fun h => V (embedUL (Nat.le_succ n) h)

lemma Wave.chop {V : MGL (n+1) K → ℂ} (h : Wave ψ V) : Wave ψ (chop V) := by
  constructor
  · intro u g
    simp only [FiniteRS.chop, map_mul]
    rw [h.wh.eq ((embedUL_mem_unip ..).mpr u.prop), simpleSum_embedUL]
    rfl
  · have t := (continuous_embedUL (Nat.le_succ n)).tendsto (1 : MGL n K)
    rw [map_one] at t
    filter_upwards [t.eventually h.sm] with k hk g
    simp only [FiniteRS.chop, map_mul, hk]

lemma support_chop {V : MGL (n+1) K → ℂ} (h : Mirabolic.HasSupport V) :
    Mirabolic.HasSupport (chop V) := by
  obtain ⟨C,hc,e⟩ := h
  refine ⟨_, ((isClosed_mirab (R:=K) (n:=n+1)).isClosedEmbedding_subtypeVal.isCompact_preimage
    hc).image continuous_mirabProj, fun g hg => ?_⟩
  obtain ⟨u,x,hx,eq⟩ := e _ hg
  let v : mirab (n+1) K := ⟨u.val, unip_le_mirab u.prop⟩
  let w := v⁻¹ * mirabLift g
  have m : w.val = x := by
    change u.val⁻¹ * (embedUL (Nat.le_succ n) g) = _
    rw [eq, inv_mul_cancel_left]
  refine ⟨⟨mirabProj v, (mirab_mem_unip_iff _).mp u.prop⟩, mirabProj w,
    ⟨w, show w.val ∈ C from m.symm ▸ hx, rfl⟩, ?_⟩
  change g = mirabProj v * mirabProj (v⁻¹ * mirabLift g)
  rw [← map_mul, mul_inv_cancel_left, mirabProj_mirabLift]

end

lemma row_two [Jacobian K] [Fourier K] (hψ : ψ ≠ 1)
    {V Z : MGL (n+1) K → ℂ} (hV : Wave ψ V) (hZ : Wave ψ⁻¹ Z)
    (B : Boxes K (n+1)) {C : Set (MGL (n+1) K)} (hc : IsCompact C) :
    ∀ᶠ i in atTop, ∀ v ∈ C,
      ∫ g, probe ψ B i (lastRow g) * (V (g * v) * Z g) ∂plus (dQ ψ) =
      ∫ h, V (embedUL (Nat.le_succ n) h * v) * chop Z h ∂plus (dQ ψ) := by
  have h : ∀ᶠ k in 𝓝 1, ∀ v ∈ C, ∀ g, V (g*k*v) = V (g*v) := by
    apply hc.eventually_forall_of_forall_eventually
    intro x _
    have t := (show Continuous (fun p : MGL (n+1) K × _ => p.2⁻¹*p.1*p.2)
        by fun_prop).tendsto (1,x)
    simp only [mul_one, inv_mul_cancel] at t
    filter_upwards [t.eventually hV.sm] with p hp g
    simpa only [mul_assoc, mul_inv_cancel_left] using hp (g*p.2)
  filter_upwards [row_probe hψ B (show {k | _} ∈ 𝓝 1 from h.and hZ.sm)] with i hi v hv
  refine hi (fun g => V (g*v) * Z g)
    ((hV.cont.comp (continuous_id.mul continuous_const)).mul hZ.cont).measurable ?_ ?_
  · exact fun u hu => (hV.wh.right v).mul_inv hZ.wh ⟨u,hu⟩
  · intro k hk g
    rw [hk.1 v hv, hk.2]

omit [IsUltrametricDist K] in
lemma wave_integrable {V Z : MGL n K → ℂ}
    (hV : Wave ψ V) (hZ : Wave ψ⁻¹ Z)
    (hc : Mirabolic.HasSupport V) (v : MGL n K) :
    Integrable (fun g => V (g*v) * Z g) (plus (dQ ψ)) := by
  rw [integrable_plus]
  obtain ⟨C,hC,e⟩ := hc
  apply (dQ_measure ψ).integrable (f := fun g => nu n g * (V (g*v) * Z g))
    ((continuous_nu _).mul ((hV.cont.comp (continuous_id.mul continuous_const)).mul hZ.cont))
    _ (hC.image (continuous_id.mul (continuous_const (y := v⁻¹))))
  · intro g hg
    have nz : V (g*v) ≠ 0 := by
      intro he
      exact hg (by dsimp only; rw [he, zero_mul, mul_zero])
    obtain ⟨u,x,hx,eq⟩ := e _ nz
    exact ⟨_, u.prop, x*v⁻¹, ⟨x,hx,rfl⟩, by dsimp only; rw [← mul_assoc, ← eq, mul_inv_cancel_right]⟩
  · intro u hu g
    have eq : detNorm u = 1 := by
      change uvol (det u) = 1
      rw [det_of_mem_unip hu, map_one]
    have vol : nu n (u*g) = nu n g := by rw [nu_apply, map_mul, eq, one_mul, nu_apply]
    dsimp only
    rw [vol]
    exact congrArg (nu n g * ·) ((hV.wh.right v).mul_inv hZ.wh ⟨u,hu⟩ g)
end OAI.NumberTheory.Langlands.FiniteRS
