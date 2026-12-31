module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIGeometryDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreJump

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Broad planes

Elementary geometry of the twistor charts.

* Orthogonal and symplectic maps.
* From one centered chart to another. Centered expression of the reflected leg.
* `BroadTube`: nearness to either broad plane. Intersection estimates, used in
  disjointness arguments.

Also here, cap partition tools and Wigner covariance.
Cf ADS qpack, in particular the two-width case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false
noncomputable section
@[expose] public section

open ZoomCalc KSpin Matrix
open scoped ComplexConjugate

variable [Zoom]

/-! ## Spin operations used here -/

theorem pairZ_eq_re (z w : Sp) :
    pairZ z w = (star (asSpin z) ⬝ᵥ asSpin w).re := by
  simp [pairZ_pi, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four, asSpin]
  abel

theorem kOrth_phase (θ : K) : KOrth (phase θ) := by
  intro z w
  rw [pairZ_eq_re, pairZ_eq_re, asSpin_phase, asSpin_phase, star_smul, smul_dotProduct,
    dotProduct_smul, ← mul_smul, ← starRingEnd_apply, KC.conj_phase,
    ← KC.phase_add, neg_add_cancel, KC.phase_zero, one_smul]

theorem kOrth_flip : KOrth KSpin.flip := by
  intro z w
  simp [pairZ_pi, Fin.sum_univ_four, KSpin.flip]

theorem asSpin_spK (z : Sp) :
    asSpin (spK z) = arr2 (-KC.I * asSpin z 1) (KC.I * asSpin z 0) := by
  have : psigma (Pi.single 2 1) = pauli 2 := by
    simp [psigma, Fin.sum_univ_three, Pi.single_apply]
  rw [spK, spSigma, asSpin_asReal, this]
  funext i
  fin_cases i <;> simp [mulVec, pauli, mat2, dotProduct, Fin.sum_univ_two]

theorem spK_eq (z : Sp) :
    spK z = arr4 (z 3) (-z 2) (-z 1) (z 0) := by
  rw [← asReal_asSpin (spK z), asSpin_spK]
  simp [asReal, asSpin]

theorem kOrth_spK : KOrth spK := by
  intro z w
  simp [pairZ_pi, Fin.sum_univ_four, spK_eq]
  abel

theorem spK_spK (z : Sp) : spK (spK z) = z := by
  funext i
  fin_cases i <;> simp [spK_eq]

theorem pairZ_spK_left (z w : Sp) :
    pairZ (spK z) w = pairZ z (spK w) := by
  rw [← kOrth_spK z (spK w), spK_spK]

theorem flip_spK (z : Sp) :
    KSpin.flip (spK z) = -spK (KSpin.flip z) := by
  funext i
  fin_cases i <;> simp [spK_eq, KSpin.flip]

theorem spK_phase (θ : K) (z : Sp) :
    spK (phase θ z) = phase θ (spK z) := by
  apply asSpin_injective
  rw [asSpin_spK, asSpin_phase, asSpin_phase, asSpin_spK]
  funext i
  fin_cases i <;> simp <;> rw [mul_left_comm]

theorem spK_flip (z : Sp) :
    spK (KSpin.flip z) = phase (-(K.pi/2)) (antip z) := by
  apply asSpin_injective
  funext i
  fin_cases i <;> simp [asSpin_spK, ← KC.conj_phase]

theorem kOrth_antip : KOrth antip := by
  intro z w
  rw [← kOrth_phase (-(K.pi/2)), ← spK_flip, ← spK_flip, kOrth_spK, kOrth_flip]

/-! ## Canonical maps -/

theorem kOrth_twRot (q : K) : KOrth (twRot q) := kOrth_phaseRot _
theorem kSympl_twRot (q : K) : KSympl (twRot q) := kSympl_phaseRot _

theorem twRot_zero (Z : Zond) : twRot 0 Z = Z := by simp [twRot]

theorem twRot_add (q q' : K) (Z : Zond) :
    twRot (q+q') Z = twRot q (twRot q' Z) := by
  change phaseRot ((q+q')/2) Z = _
  rw [add_div]
  exact phaseRot_add ..

theorem kOrth_twPhase (θ : K) : KOrth (twPhase θ) := by
  intro Z W
  simp only [twPhase, pairZ_prod, kOrth_phase θ _ _]

theorem kSympl_twPhase (θ : K) : KSympl (twPhase θ) := by
  intro Z W
  simp only [twPhase, psPair, kOrth_phase θ _ _]

theorem twPhase_zero (Z : Zond) : twPhase 0 Z = Z := by simp [twPhase]

theorem twPhase_add (θ θ' : K) (Z : Zond) :
    twPhase (θ+θ') Z = twPhase θ (twPhase θ' Z) :=
  Prod.ext (phase_add ..) (phase_add ..)

theorem kOrth_twFlip : KOrth twFlip := by
  intro Z W
  simp only [twFlip, pairZ_prod, kOrth_flip _ _]

theorem kSympl_twFlip : KSympl twFlip := by
  intro Z W
  simp only [twFlip, psPair, kOrth_flip _ _]

theorem twFlip_twFlip (Z : Zond) : twFlip (twFlip Z) = Z :=
  Prod.ext (flip_flip _) (flip_flip _)

theorem twFlip_twPhase (θ : K) (Z : Zond) :
    twFlip (twPhase θ Z) = twPhase (-θ) (twFlip Z) :=
  Prod.ext (flip_phase ..) (flip_phase ..)

theorem kOrth_twWall : KOrth twWall := by
  intro Z W
  unfold twWall
  rw [pairZ_smul_left, pairZ_smul_right, ← mul_assoc, ← mul_inv, ← pow_two,
    K.sq_sqrt zero_le_two]
  simp only [pairZ_prod, pairZ_add_left, pairZ_sub_left, pairZ_add_right, pairZ_sub_right,
    kOrth_spK _ _]
  rw [pairZ_spK_left Z.2, pairZ_spK_left Z.1]
  ring

theorem kSympl_twWall : KSympl twWall := by
  apply kOrth_twWall.kSympl_iff.mpr
  intro Z
  simp only [twWall, map_smul, psJ_apply, kOrth_spK.linear.map_neg, sub_neg_eq_add,
    neg_sub]
  rw [sub_eq_add_neg, add_comm (-Z.2)]

private theorem pair_wall (Z W : Zond) :
    pairZ (twCenter Z) W = pairZ Z (twWall W) := by
  simp only [twCenter, twWall, pairZ_smul_left, pairZ_smul_right]
  congr 1
  simp only [pairZ_prod, pairZ_sub_left, pairZ_add_left, pairZ_add_right, pairZ_sub_right,
    pairZ_spK_left]
  abel

theorem twCenter_twWall (Z : Zond) : twCenter (twWall Z) = Z :=
  pairZ_left_ext fun W => by rw [pair_wall, kOrth_twWall]

theorem twWall_twCenter (Z : Zond) : twWall (twCenter Z) = Z := by
  obtain ⟨Z, rfl⟩ := kOrth_twWall.bijective.2 Z
  rw [twCenter_twWall]

theorem kOrth_twCenter : KOrth twCenter :=
  fun Z W => by rw [← kOrth_twWall, twWall_twCenter, twWall_twCenter]

theorem kSympl_twCenter : KSympl twCenter :=
  fun Z W => by rw [← kSympl_twWall, twWall_twCenter, twWall_twCenter]

theorem kOrth_twMove (q : K) : KOrth (twMove q) :=
  kOrth_twWall.comp (kOrth_twRot q)

theorem kSympl_twMove (q : K) : KSympl (twMove q) :=
  kSympl_twWall.comp (kSympl_twRot q)

theorem kOrth_twUnmove (q : K) : KOrth (twUnmove q) :=
  (kOrth_twRot _).comp kOrth_twCenter

theorem kSympl_twUnmove (q : K) : KSympl (twUnmove q) :=
  (kSympl_twRot _).comp kSympl_twCenter

theorem twUnmove_twMove_eq_twRot (q q' : K) (Z : Zond) :
    twUnmove q (twMove q' Z) = twRot (q'-q) Z := by
  simp only [twUnmove, twMove, Function.comp_apply, twCenter_twWall]
  rw [← twRot_add, add_comm, sub_eq_add_neg]

theorem twUnmove_twMove (q : K) (Z : Zond) : twUnmove q (twMove q Z) = Z := by
  rw [twUnmove_twMove_eq_twRot, sub_self, twRot_zero]

theorem twMove_twUnmove (q : K) (Z : Zond) : twMove q (twUnmove q Z) = Z :=
  (kOrth_twUnmove q).bijective.1 (twUnmove_twMove q _)

theorem twChart_eq {u : K} (hu : 0 ≤ u) (q : K) (Z : Zond) :
    twChart q u Z = twMove q ((K.sqrt u)⁻¹ • Z.1, K.sqrt u • Z.2) := by
  have he : (K.sqrt u)⁻¹*u = K.sqrt u := by
    rcases hu.eq_or_lt with h|h
    · rw [← h, K.sqrt_zero, mul_zero]
    rw [inv_mul_eq_iff_eq_mul₀ (K.sqrt_pos.mpr h).ne', ← sq, K.sq_sqrt hu]
  rw [twChart, twLoc, ← (kOrth_twMove q).linear.map_smul]
  congr 1
  exact Prod.ext rfl (by simp [smul_smul, he])

theorem kSympl_twChart {u : K} (hu : 0 < u) (q : K) : KSympl (twChart q u) := by
  intro Z W
  have h := (K.sqrt_pos.mpr hu).ne'
  rw [twChart_eq hu.le, twChart_eq hu.le, kSympl_twMove]
  simp only [psPair, pairZ_smul_left, pairZ_smul_right]
  rw [inv_mul_cancel_left₀ h, mul_inv_cancel_left₀ h]

/-! ## Phase and reflection -/

theorem twPhase_twWall (θ : K) (Z : Zond) :
    twPhase θ (twWall Z) = twWall (twPhase θ Z) := by
  rw [twWall, twWall, (kOrth_twPhase θ).linear.map_smul]
  simp only [twPhase, (kOrth_phase θ).linear.map_add, (kOrth_phase θ).linear.map_sub,
    spK_phase]

theorem twPhase_twMove (θ q : K) (Z : Zond) :
    twPhase θ (twMove q Z) = twMove q (twPhase θ Z) := by
  simp only [twMove, Function.comp_apply, twPhase_twWall]
  congr 1
  exact ((kOrth_twPhase θ).phaseRot (kSympl_twPhase θ) _ _).symm

theorem twPhase_twUnmove (θ q : K) (Z : Zond) :
    twPhase θ (twUnmove q Z) = twUnmove q (twPhase θ Z) := by
  apply (kOrth_twMove q).bijective.1
  rw [← twPhase_twMove, twMove_twUnmove, twMove_twUnmove]

theorem twFlip_twWall (Z : Zond) :
    twFlip (twWall Z) =
      twWall (-spK (KSpin.flip Z.2), spK (KSpin.flip Z.1)) := by
  rw [twWall, twWall, kOrth_twFlip.linear.map_smul]
  simp only [twFlip, kOrth_flip.linear.map_add, kOrth_flip.linear.map_sub, flip_spK,
    kOrth_spK.linear.map_neg, spK_spK, sub_neg_eq_add]
  rw [add_comm (KSpin.flip Z.1), add_comm (KSpin.flip Z.2)]

theorem twMove_eq_twRot (q : K) (Z : Zond) :
    twMove q Z = twRot q (twWall Z) :=
  (kOrth_twWall.phaseRot kSympl_twWall _ _).symm

theorem twFlip_twMove (q : K) (Z : Zond) :
    twFlip (twMove q Z) =
      twMove q (-spK (KSpin.flip Z.2), spK (KSpin.flip Z.1)) := by
  rw [twMove_eq_twRot, twMove_eq_twRot, ← twFlip_twWall]
  exact (kOrth_twFlip.phaseRot kSympl_twFlip _ _).symm

theorem twUnmove_twFlip (q : K) (Z : Zond) :
    twUnmove q (twFlip Z) =
      (-spK (KSpin.flip (twUnmove q Z).2), spK (KSpin.flip (twUnmove q Z).1)) := by
  apply (kOrth_twMove q).bijective.1
  rw [twMove_twUnmove, ← twFlip_twMove, twMove_twUnmove]

/-! ## Across -/

variable {q q' : K} {p r s : ℝ}

theorem Across.priceNonneg (ha : Across r q q') : 0 ≤ r :=
  not_lt.mp fun h => ha ((Price.sin _).high h)

theorem Across.low_sin_half (ha : Across r q q') :
    Low r (K.sin ((q-q')/2)) := by
  intro h
  apply ha
  have c := Price.cos ((q-q')/2)
  rw [← add_halves (q-q'), K.sin_add, mul_comm (K.cos _)]
  have g := h.mul_price c
  rw [add_zero] at g
  exact g.add g

theorem Across.low_cos_half (ha : Across r q q') :
    Low r (K.cos ((q-q')/2)) := by
  intro h
  apply ha
  have c := Price.sin ((q-q')/2)
  rw [← add_halves (q-q'), K.sin_add, mul_comm (K.sin _)]
  have g := h.mul_price c
  rw [add_zero] at g
  exact g.add g

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

private theorem undo_smul {a : K} {x : A}
    (ha : Low p a) (hx : Price r (a • x)) : Price (r-p) x := by
  rw [sub_eq_neg_add]
  simpa only [inv_smul_smul₀ ha.ne_zero] using ha.inv.smul hx

theorem KOrth.low_iff {f : A → A} (hf : KOrth f) {x : A} :
    Low p (f x) ↔ Low p x := by
  simp only [Low, High, hf.price_iff]

end

/-! ## Tubes -/

/-- Price-p tube about the given broad plane in wall phase space.
`b = false` is ordinary, `true` reflected. No longitudinal restriction.
Centered coordinates via `twUnmove`. -/
def BroadTube (q : K) (b : Bool) (p : ℝ) (Z : Zond) : Prop :=
  Price p (if b then (twUnmove q Z).1 else (twUnmove q Z).2)

namespace BroadTube

variable {Z W : Zond} {b b' : Bool}

theorem mono (h : BroadTube q b p Z) (hpr : r ≤ p) :
    BroadTube q b r Z :=
  Price.mono h hpr

theorem of_price (h : Price p Z) : BroadTube q b p Z := by
  have g := (kOrth_twUnmove q).price_iff.mpr h
  cases b
  · exact g.2
  · exact g.1

theorem add (h : BroadTube q b p Z) (k : BroadTube q b p W) :
    BroadTube q b p (Z+W) := by
  rw [BroadTube, (kOrth_twUnmove q).linear.map_add]
  cases b <;> exact Price.add h k

theorem sub (h : BroadTube q b p Z) (k : BroadTube q b p W) :
    BroadTube q b p (Z-W) := by
  rw [BroadTube, (kOrth_twUnmove q).linear.map_sub]
  cases b <;> exact Price.sub h k

theorem neg (h : BroadTube q b p Z) : BroadTube q b p (-Z) := by
  simpa only [zero_sub] using sub (of_price Price.zero) h

theorem smul (h : BroadTube q b p Z) {a : K} (ha : Price r a) :
    BroadTube q b (r+p) (a • Z) := by
  rw [BroadTube, (kOrth_twUnmove q).linear.map_smul]
  cases b <;> exact ha.smul h

theorem scale (h : BroadTube q b p Z) {a : K} (ha : Price 0 a) :
    BroadTube q b p (a • Z) :=
  (zero_add p) ▸ h.smul ha

theorem phase (h : BroadTube q b p Z) (θ : K) :
    BroadTube q b p (twPhase θ Z) := by
  rw [BroadTube, ← twPhase_twUnmove]
  cases b <;> exact (kOrth_phase θ).price_iff.mpr h

theorem flip (h : BroadTube q b p Z) :
    BroadTube q (!b) p (twFlip Z) := by
  rw [BroadTube, twUnmove_twFlip]
  have h' := kOrth_spK.price_iff.mpr (kOrth_flip.price_iff.mpr h)
  cases b
  · exact h'.neg
  · exact h'

/-- Opposite broad planes are transverse. -/
theorem opp (h : BroadTube q b p Z) (k : BroadTube q (!b) p Z) :
    Price p Z := by
  apply (kOrth_twUnmove q).price_iff.mp
  cases b
  · exact ⟨k, h⟩
  · exact ⟨h, k⟩

/-- Opposite broad planes are orthogonal. -/
theorem price_pairZ (h : BroadTube q b p Z) (k : BroadTube q (!b) p W)
    (hZ : Price s Z) (hW : Price s W) :
    Price (p+s) (pairZ Z W) := by
  rw [← kOrth_twUnmove q, pairZ_prod]
  have z := (kOrth_twUnmove q).price_iff.mpr hZ
  have w := (kOrth_twUnmove q).price_iff.mpr hW
  cases b
  · rw [pairZ_comm]
    exact (Price.pairZ k z.1).add (Price.pairZ h w.2)
  · rw [pairZ_comm (twUnmove q Z).2]
    exact (Price.pairZ h w.1).add (Price.pairZ k z.2)

private theorem across₀ (h : BroadTube q false p Z) (k : BroadTube q' b p Z)
    (ha : Across r q q') : Price (p-r) Z := by
  obtain ⟨Z, rfl⟩ := (kOrth_twMove q).bijective.2 Z
  change Price p (twUnmove q (twMove q Z)).2 at h
  rw [twUnmove_twMove] at h
  rw [BroadTube, twUnmove_twMove_eq_twRot] at k
  apply (kOrth_twMove q).price_iff.mpr
  refine ⟨?_, h.mono (sub_le_self _ ha.priceNonneg)⟩
  let s := K.sin ((q-q')/2)
  let c := K.cos ((q-q')/2)
  cases b
  · change Price p (s • Z.1 + c • Z.2) at k
    have cp : Price p (c • Z.2) := zero_add p ▸ (Price.cos _).smul h
    apply undo_smul ha.low_sin_half
    simpa only [add_sub_cancel_right] using k.sub cp
  · change Price p (c • Z.1 - s • Z.2) at k
    have sp : Price p (s • Z.2) := zero_add p ▸ (Price.sin _).smul h
    apply undo_smul ha.low_cos_half
    simpa only [sub_add_cancel] using k.add sp

/-- Transversality quantifies that a twistor cannot be broad in two
separated charts unless it is small. -/
theorem across (h : BroadTube q b p Z) (k : BroadTube q' b' p Z)
    (ha : Across r q q') : Price (p-r) Z := by
  cases b
  · exact across₀ h k ha
  · exact kOrth_twFlip.price_iff.mp (across₀ h.flip k.flip ha)

end BroadTube

/-! ## Estimates for the chart map -/

variable {u : K} {U : ℝ} {Z : Zond}

theorem broadTube_twChart (hu : 0 ≤ u) (hu' : ExactPrice U u) (hZ : Price p Z.2) (q : K) :
    BroadTube q false (U/2 + p) (twChart q u Z) := by
  rw [twChart_eq hu, BroadTube, twUnmove_twMove]
  exact (hu'.sqrt hu).price.smul hZ

theorem low_twChart (hu : 0 ≤ u) (hu' : ExactPrice U u) (hZ : Low p Z.1) (q : K) :
    Low (p - U/2) (twChart q u Z) := by
  rw [twChart_eq hu, (kOrth_twMove q).low_iff, sub_eq_neg_add]
  intro h
  exact (hu'.sqrt hu).inv.low.smul hZ h.fst

theorem price_twChart (hu : 0 ≤ u) (hu' : ExactPrice U u) (hU : 0 ≤ U)
    (hZ : Price p Z) (q : K) : Price (p - U/2) (twChart q u Z) := by
  rw [twChart_eq hu, (kOrth_twMove q).price_iff, sub_eq_neg_add]
  have g := hu'.sqrt hu
  exact ⟨g.inv.price.smul hZ.1,
    (g.price.mono (neg_le_self (div_nonneg hU zero_le_two))).smul hZ.2⟩

end

/-!
## Cutting into caps

Used in Wigner support arguments. Cf. ADS qpack (disjointness and near-lobe
reduction). An annular profile has Wigner transform at *midpoints*, which need
not be annular. Cut the profile first, by a smooth finite partition so that a
signed coordinate is positive and bounded from below. Thus for each piece the
diagonal Wigner transform also has a lower bound in its position support.

Furthermore for each piece we can split any other profile (e.g. a bra) further
into near and far: the near part will satisfy a similar annulus bound for the
*cross* Wigner, and the far part will force separation (in position or
phase-space). Only longitudinal separation matters for this split.

These cuts preserve neither parity nor helicity; used internally after invoking
relevant symmetries, not decomposition into separately admissible cell states.

Main entry point: `exists_cap_sum`. For the near/far version see `Cap.ket` and
`Cap.close`.
-/

section
open ZoomCalc Finset

/-- Choice of signed coordinate. -/
public abbrev Cap := Lex (Fin 4 × Bool)

namespace Cap

variable [Zoom]

/-- Scaled signed coordinate. -/
private def level (e : Cap) (p : ℝ) : Sp →ₗ[K] K :=
  let s := mon (-(2*p))
  (if (ofLex e).2 then -s else s) • LinearMap.proj (ofLex e).1

variable {p : ℝ}

private theorem high_level (e : Cap) {z : Sp} (hz : High (2*p) z) :
    High 0 (level e p z) := by
  have hs : Price (-(2*p))
      (if (ofLex e).2 then -mon (-(2*p)) else mon (-(2*p))) := by
    split
    · exact (Price.mon _).neg
    · exact Price.mon _
  rw [← neg_add_cancel (2*p)]
  exact hs.mul_high (hz.apply (ofLex e).1)

private theorem low_of_level (e : Cap) {z : Sp} (hz : 1 ≤ level e p z) :
    Low (2*p) z := by
  intro h
  have := (high_level e h).abs_lt ExactPrice.one.low
  rw [abs_one] at this
  exact (hz.trans (le_abs_self _)).not_gt this

private theorem exists_level (hp : 0 < p) {z : Sp} (hz : Low p z) :
    ∃ e, 3 ≤ level e p z := by
  by_contra! h
  apply hz
  have hz' : Price (2*p) z := by
    intro i
    have a : mon (-(2*p)) * z i ≤ 3 := (h (toLex (i, false))).le
    have b : -mon (-(2*p)) * z i ≤ 3 := (h (toLex (i, true))).le
    rw [neg_mul] at b
    have c := (Price.ofNat 3).of_abs_le <|
      (abs_le'.mpr ⟨a, b⟩).trans (le_abs_self _)
    simpa only [add_zero, ← mul_assoc, ← mon_add, add_neg_cancel, mon_zero, one_mul]
      using (Price.mon (2*p)).mul c
  exact hz'.high (by rw [two_mul]; exact lt_add_of_pos_right _ hp)

private def flag (e : Cap) (p : ℝ) (b : K) (z : Sp) : K :=
  K.smoothTransition (level e p z - b)

private structure Window (p : ℝ) (f : Sp → K) : Prop where
  lifts : Lifts f
  hol : ∀ z, Hol f (disc (2*p) z)
  price : Price 0 f

private theorem window_flag [ElemTheory] (e : Cap) (p : ℝ) (b : K) :
    Window p (flag e p b) := by
  refine ⟨((LiftsOn.id.linear (level e p)).sub (.const b)).smoothTransition,
    fun z => ?_, fun z => Price.smoothTransition _⟩
  apply (hol_smoothTransition (level e p z - b)).comp
    ((Hol.id.linear (level e p)).sub (.const b))
  intro w hw
  have h := high_level e hw
  rwa [disc, Set.mem_ofPred, sub_sub_sub_cancel_right, ← map_sub]

private theorem Window.one_sub {f : Sp → K} (h : Window p f) :
    Window p (fun z => 1 - f z) :=
  ⟨(LiftsOn.const _).sub h.lifts, fun z => (Hol.const _).sub (h.hol z),
   fun z => Price.one.sub (h.price z)⟩

private theorem Window.mul {f g : Sp → K} (h : Window p f) (k : Window p g) :
    Window p (fun z => f z * g z) :=
  ⟨h.lifts.mul k.lifts, fun z => (h.hol z).mul (k.hol z),
   fun z => by simpa only [zero_add] using (h.price z).mul (k.price z)⟩

private theorem Window.band {f : Sp → K} (h : Window p f) {x : WallOsc}
    (hp : 0 < p) (hx : Band p x) : Band (2*p) (fun z => f z • x z) := by
  have ht : p ≤ 2*p := by rw [two_mul]; exact le_add_of_nonneg_right hp.le
  have h' := hx.mono ht ht
  refine ⟨h.lifts.smul hx.lifts, fun z hz => h'.support z (fun e => ?_),
    fun z => (h.hol z).smul (h'.hol z)⟩
  exact hz (by rw [e, smul_zero])

private def weight (e : Cap) (p : ℝ) (z : Sp) : K :=
  flag e p 2 z * ∏ j : Cap with j < e, (1 - flag j p 2 z)

private theorem window_weight [ElemTheory] (e : Cap) (p : ℝ) :
    Window p (weight e p) := by
  have g (s : Finset Cap) : Window p (fun z => ∏ j ∈ s, (1 - flag j p 2 z)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [prod_empty]
      exact ⟨.const _, fun _ => .const _, fun _ => Price.one⟩
    | insert j s hj ih =>
      simp only [prod_insert hj]
      exact (window_flag j p 2).one_sub.mul ih
  exact (window_flag e p 2).mul (g _)

/-- Piece corresponding to one cap. -/
public def ket (e : Cap) (p : ℝ) (x : WallOsc) : WallOsc :=
  fun z => weight e p z • x z

/-- Keep the part near the cap. -/
public def close (e : Cap) (p : ℝ) (y : WallOsc) : WallOsc :=
  fun z => flag e p 0 z • y z

variable {x y : WallOsc}

public theorem sum_ket (hp : 0 < p) (hx : ∀ z, x z ≠ 0 → Low p z) :
    ∑ e, ket e p x = x := by
  funext z
  rw [Finset.sum_apply]
  unfold ket
  rw [← sum_smul]
  by_cases hz : x z = 0
  · rw [hz, smul_zero]
  obtain ⟨e, he⟩ := exists_level hp (hx z hz)
  have he' : flag e p 2 z = 1 :=
    K.smoothTransition.one_of_one_le (le_sub_iff_add_le.mpr (by norm_num; exact he))
  have hprod : ∏ j, (1 - flag j p 2 z) = 0 :=
    prod_eq_zero (mem_univ e) (sub_eq_zero.mpr he'.symm)
  rw [prod_one_sub_ordered] at hprod
  have hw : ∑ e, weight e p z = 1 := (sub_eq_zero.mp hprod).symm
  rw [hw, one_smul]

public theorem band_ket [ElemTheory] (e : Cap) (hp : 0 < p) (hx : Band p x) :
    Band (2*p) (ket e p x) :=
  (window_weight e p).band hp hx

public theorem band_close [ElemTheory] (e : Cap) (hp : 0 < p) (hy : Band p y) :
    Band (2*p) (close e p y) :=
  (window_flag e p 0).band hp hy

public theorem price_ket [ElemTheory] (e : Cap) (p : ℝ) {b} (hx : Price b x) :
    Price b (ket e p x) := fun z => by
  rw [← zero_add b]
  exact ((window_weight e p).price z).smul (hx z)

public theorem price_close [ElemTheory] (e : Cap) (p : ℝ) {b} (hy : Price b y) :
    Price b (close e p y) := fun z => by
  rw [← zero_add b]
  exact ((window_flag e p 0).price z).smul (hy z)

private theorem ket_support (e : Cap) {z : Sp} (hx : ket e p x z ≠ 0) :
    2 ≤ level e p z := by
  by_contra! h
  have : flag e p 2 z = 0 := K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le)
  exact hx (by rw [ket, weight, this, zero_mul, zero_smul])

private theorem close_support (e : Cap) {z : Sp} (hy : close e p y z ≠ 0) :
    0 ≤ level e p z := by
  by_contra! h
  have : flag e p 0 z = 0 := K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le)
  exact hy (by rw [close, this, zero_smul])

private theorem far_support (e : Cap) {z : Sp} (hy : (y - close e p y) z ≠ 0) :
    level e p z ≤ 1 := by
  by_contra! h
  have : flag e p 0 z = 1 := K.smoothTransition.one_of_one_le (by rw [sub_zero]; exact h.le)
  exact hy (by rw [Pi.sub_apply, close, this, one_smul, sub_self])

public theorem low_sub_far (e : Cap) {z w : Sp}
    (hx : ket e p x z ≠ 0) (hy : (y - close e p y) w ≠ 0) : Low (2*p) (z-w) := by
  apply low_of_level e
  rw [map_sub]
  exact (show (1 : K) ≤ 2 - 1 by norm_num).trans
    (sub_le_sub (ket_support e hx) (far_support e hy))

variable {Z W : Zond}

/-- Nonvanishing forces the position to be a midpoint. -/
private theorem kwig_mid (h : kwig x y Z ≠ 0) :
    ∃ h, x (Z.1 + h) ≠ 0 ∧ y (Z.1 - h) ≠ 0 := by
  by_contra! h'
  have eq : (fun t => kip (y (Z.1 - (1/2 : K) • t)) (x (Z.1 + (1/2 : K) • t))) =
      fun _ => 0 := by
    funext t
    by_cases ht : x (Z.1 + (1/2 : K) • t) = 0
    · rw [ht, kip_zero_right]
    · rw [h' _ ht, kip_zero_left]
  exact h (by rw [kwig, eq, fourierZ_zero, smul_zero])

private theorem kwig_ket_support (e : Cap) (h : kwig (ket e p x) (ket e p y) Z ≠ 0) :
    2 ≤ level e p Z.1 := by
  obtain ⟨a, hx, hy⟩ := kwig_mid h
  have hx' := ket_support e hx
  have hy' := ket_support e hy
  rw [map_add] at hx'
  rw [map_sub] at hy'
  linarith only [hx', hy']

public theorem low_kwig_ket (e : Cap) (h : kwig (ket e p x) (ket e p y) Z ≠ 0) :
    Low (2*p) Z.1 :=
  low_of_level e (one_le_two.trans (kwig_ket_support e h))

public theorem low_kwig_close (e : Cap)
    (h : kwig (ket e p x) (close e p y) Z ≠ 0) : Low (2*p) Z.1 := by
  obtain ⟨a, hx, hy⟩ := kwig_mid h
  have hx' := ket_support e hx
  have hy' := close_support e hy
  rw [map_add] at hx'
  rw [map_sub] at hy'
  exact low_of_level e (by linarith only [hx', hy'])

public theorem low_kwig_sub_far (e : Cap)
    (h : kwig (ket e p x) (ket e p x) Z ≠ 0)
    (k : kwig (y - close e p y) (y - close e p y) W ≠ 0) :
    Low (2*p) (Z.1-W.1) := by
  obtain ⟨a, hw, hw'⟩ := kwig_mid k
  have l := far_support e hw
  have r := far_support e hw'
  rw [map_add] at l
  rw [map_sub] at r
  apply low_of_level e
  rw [map_sub]
  linarith only [l, r, kwig_ket_support e h]

end Cap

/-- Unilateral cap partition of an annular packet. -/
public theorem exists_cap_sum [Zoom] [ElemTheory] {p : ℝ} {x : WallOsc}
    (hp : 0 < p) (hx : Band p x) (ann : ∀ z, x z ≠ 0 → Low p z) :
    ∃ a : Cap → WallOsc,
      (∑ e, a e) = x ∧
      (∀ e, Band (2*p) (a e)) ∧
      (∀ e Z, kwig (a e) (a e) Z ≠ 0 → Low (2*p) Z.1) :=
  ⟨_, Cap.sum_ket hp ann, fun e => Cap.band_ket e hp hx, fun e _ => Cap.low_kwig_ket e⟩

end

/-! ## Covariance -/

@[expose] public section

open ZoomCalc

variable [Zoom]

namespace KOrth
variable {X R B S : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X]
  [Cart X] [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
  [Reps B S] [Arcs B]
variable {f : X → X}

theorem band_comp [Zero B] {p q : ℝ} {x : X → B}
    (hf : KOrth f) (hx : PhaseBand p q x) :
    PhaseBand p q (x ∘ f) :=
  hx.precomp hf.equiv.toLinearMap (fun _ => hf.price_iff.mp) (fun _ => hf.price_iff.mpr)

theorem soft_comp [Zero B] {x : X → B} (hf : KOrth f) (hx : SoftZ x) : SoftZ (x ∘ f) :=
  let ⟨_,h⟩ := hx
  (hf.band_comp h).softZ

variable [AddCommGroup B] [Module K B] [Prices B] [Cart B] [AddCommGroup S]
  [Module ℝ S] [RepsCart B S]
  {x y : X → B}

theorem knorm2_comp [IntegrationTheory] [LinChangeTheory]
    (hf : KOrth f) (hx : SoftZ x) : knorm2 (x ∘ f) = knorm2 x :=
  congrArg K.sqrt (hf.integralZ_comp (hx.bilinear hx pairZLinear).integrableZ)

variable [Module KC B] [UnitaryCart B]

theorem kip2_comp [IntegrationTheory] [LinChangeTheory]
    (hf : KOrth f) (hx : SoftZ x) (hy : SoftZ y) :
    kip2 (x ∘ f) (y ∘ f) = kip2 x y :=
  hf.integralZ_comp (hx.bilinear hy kipLinear).integrableZ

variable [IsScalarTower K KC B]

theorem kwig_comp [PhaseTheory] (hf : KOrth f) (hx : SoftZ x) (hy : SoftZ y) (v : X × X) :
    kwig (x ∘ f) (y ∘ f) v = kwig x y (f v.1, f v.2) := by
  refine (hx.kwig_comp_linearEquiv hy hf.equiv v).trans ?_
  rw [kAbsDet_of_orth (e := hf.equiv) hf, kAdj_eq (e := hf.equiv) hf,
    inv_one, one_smul, LinearEquiv.symm_symm]
  rfl

end KOrth

variable {x y : WallOsc} {u : K}

theorem soft_wsqueeze (hx : SoftZ x) (hu : 0 < u) : SoftZ (wsqueeze u x) :=
  (hx.dilate (K.sqrt_pos.mpr hu).ne').const_smul u

variable [PhaseTheory]

theorem kwig_wflip (hx : SoftZ x) (hy : SoftZ y) (Z : Zond) :
    kwig (wflip x) (wflip y) Z = kwig x y (twFlip Z) :=
  kOrth_flip.kwig_comp hx hy _

theorem kwig_wsqueeze (hx : SoftZ x) (hy : SoftZ y) (hu : 0 < u) (Z : Zond) :
    kwig (wsqueeze u x) (wsqueeze u y) ((K.sqrt u)⁻¹ • Z.1, K.sqrt u • Z.2)
      = kwig x y Z := by
  have hs := (K.sqrt_pos.mpr hu).ne'
  let e := LinearEquiv.smulOfNeZero K Sp (K.sqrt u) hs
  have hadj : kAdj e = e := LinearEquiv.ext fun z =>
    pairZ_left_ext fun w => by
      rw [pairZ_kAdj_left]
      change pairZ z (K.sqrt u • w) = pairZ (K.sqrt u • z) w
      rw [pairZ_smul_left, pairZ_smul_right]
  have hd : kAbsDet e = u^2 := by
    have dim : Module.finrank K Sp = 4 := by
      change Module.finrank K (Fin 4 → K) = _
      rw [Module.finrank_pi, Fintype.card_fin]
    rw [kAbsDet_end, show e.toLinearMap = K.sqrt u • LinearMap.id from rfl,
      LinearMap.det_smul, LinearMap.det_id, mul_one, dim, show 4 = 2*2 from rfl, pow_mul,
      K.sq_sqrt hu.le, abs_of_nonneg (sq_nonneg u)]
  change kwig (u • fun z => x (e z)) (u • fun z => y (e z)) (e.symm Z.1, e Z.2) = _
  rw [kwig_real_left, kwig_real_right, Pi.smul_apply, Pi.smul_apply,
    hx.kwig_comp_linearEquiv hy, hd, hadj, smul_smul, ← sq, smul_inv_smul₀ (pow_ne_zero _ hu.ne')]
  rw [e.apply_symm_apply, e.symm_apply_apply]

variable [RotateTheory] [ElemTheory]

theorem kwig_wtime (hx : SoftZ x) (hy : SoftZ y) (q : K) (Z : Zond) :
    kwig (wtime q x) (wtime q y) (twRot q Z) = kwig x y Z := by
  rw [wtime, wtime, kwig_smul_left, kwig_smul_right, smul_smul, KC.conj_phase, ← KC.phase_add,
    add_neg_cancel, KC.phase_zero, one_smul, kJump_eq]
  exact hx.kwig_kRotate hy ⟨kOrth_twRot q,kSympl_twRot q⟩ Z

theorem kwig_winst (hx : SoftZ x) (hy : SoftZ y) (q : K) (hu : 0 < u) (Z : Zond) :
    kwig (winst q u x) (winst q u y) (twChart q u Z) = kwig x y Z := by
  have fx := soft_wsqueeze hx hu
  have fy := soft_wsqueeze hy hu
  rw [winst, winst, twChart_eq hu.le, twMove, Function.comp_apply, kJump_eq,
    (fx.wtime q).kwig_kRotate (fy.wtime q) ⟨kOrth_twWall,kSympl_twWall⟩,
    kwig_wtime fx fy, kwig_wsqueeze hx hy hu]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
