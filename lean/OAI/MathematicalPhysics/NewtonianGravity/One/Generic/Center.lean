module

public import OAI.MathematicalPhysics.NewtonianGravity.One.ModeDefs
import OAI.MathematicalPhysics.NewtonianGravity.One.Generic.Test
import OAI.MathematicalPhysics.NewtonianGravity.One.ModeNC
import OAI.MathematicalPhysics.NewtonianGravity.One.Cone
import OAI.MathematicalPhysics.NewtonianGravity.One.Clear

/-!
# Central frames

Paper I §§ZA.3, ZB.4. Choose symplectic frames suitable at the central
base visit (**both halves**). Proves `CenterSpec`:

* Require clearance tests after all period words (a countable family).
* Choose a frame with the Baire principle as in the manuscript; make it
  NC (openness, which is an input here).
* Then choose again, fixing the first column: transvections let us move
  the second within the isotropy hyperplane. We get density and
  room for a further short transversal movement.
* We also get slope independence at the center (distinct first targets);
  see the slope calculation below.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Generic

open Filter Function NC RowEnd Symp
open scoped FastNormed FastBox FastBoxCLM FastCoord ContDiff Topology

variable {p P : ℕ}

/-! ## Frame tests -/

variable {F : RowEnd p} {c : ℝ} {W : RowEnd p → Prop}

private theorem inv_iff (B : V p →L[ℝ] V p) :
    B.det ≠ 0 ↔ B.IsInvertible := by
  rw [← isUnit_iff_ne_zero, ContinuousLinearMap.det, ← LinearMap.isUnit_iff_isUnit_det,
    Module.End.isUnit_iff]
  exact ⟨fun h => ⟨(LinearEquiv.ofBijective B.toLinearMap h).toContinuousLinearEquiv, rfl⟩,
    fun h => h.bijective⟩

private theorem minor (hF : F.Multiplies c) (hc : c ≠ 0) :
    Test W (fun B => (F*B).topLeft.IsInvertible) := by
  simp only [← inv_iff]
  apply nonzero
  · have h : ContDiff ℝ ω (fun B => (F * B).topLeft) :=
      contDiff_topLeft.comp (ContinuousLinearMap.compL ℝ (Row p) _ _ F).contDiff
    exact contDiff_iff_contDiffAt.mpr fun _ => (AnalyticAt.ngDet h.contDiffAt.analyticAt).contDiffAt
  let D : RowEnd p := SiteRow.scale 1 c
  have hi : F * F.inverse = 1 := (hF.isInvertible hc).self_comp_inverse
  refine ⟨F.inverse * D, symplectic_iff_multiplies.mpr ?_, (inv_iff _).mpr ?_⟩
  · simpa only [one_mul, inv_mul_cancel₀ hc] using (hF.inverse hc).mul (multiplies_scale 1 c)
  · rw [← mul_assoc, hi, one_mul]
    refine ⟨ContinuousLinearEquiv.refl _ _, ?_⟩
    exact ContinuousLinearMap.ext fun x => (one_smul ℝ x).symm

section

variable [NeZero p]

private theorem leading (hp : 2 ≤ p) (hF : F.Multiplies c) (hc : c ≠ 0)
    (hpos : ∀ B, W B → 0 < (F (B.col 0)).1 0) :
    Test W (fun B => (F*B).Leading) := by
  simp only [leading_iff]
  refine .and (.forced hpos) (.and ?_ (minor hF hc))
  refine (pair hp (hF.isInvertible hc).bijective.2 (gap_pair (distinct hp))).congr fun _ _ => ?_
  rw [mul_comm ((SiteRow.gap _) (F ((col _ 1)))) ((SiteRow.gap _) (F (col _ 0)))]
  rfl

variable {A : Type} [Finite A] {M : HalfModes p P A} {m : Mass (SplitIx p)}

private theorem frame (hp : 2 ≤ p) (hm : m.Pos) (hv : M.Valid m)
    (hF : F.Multiplies c) (hc : c ≠ 0)
    (hW : ∀ B, W B → M.Positive m (F (B.col 0))) :
    Test W (fun B => M.Frame m (F*B)) := by
  have hl := leading hp (hv.base_symplectic.inverse.multiplies.mul hF)
    (mul_ne_zero one_ne_zero hc) (fun B h => (hW B h).leading)
  have ht : Test W (fun B => ∀ (n : ℕ) (w : Fin n → A) (a : A),
      M.Tests m a (M.cycle n (M.prodChi w) * (F * B))) := by
    refine .forall' fun n => .forall' fun w => .forall' fun a => .forall' fun i => ?_
    have hi := (hv.multiplies_pre hm a i.castSucc).mul
      ((hv.multiplies_cycle n (M.prodChi w)).mul hF)
    have hne := mul_ne_zero (pow_ne_zero i.castSucc.val (hv.gain_pos a).multiplier_pos.ne')
      (mul_ne_zero (hv.prodChi_pos w).ne' hc)
    have hg := good (W := W) (M.route i) hm (hv.duration_pos a i) hp (hi.isInvertible hne).bijective.2
    simp only [mul_apply_eq_comp] at hg
    simp only [col_mul]
    exact hg (fun B h => (hW B h).src w a i) (fun B h => (hW B h).dst w a i)
  simp only [mul_assoc] at hl
  exact (hl.and ht).congr fun _ _ => ⟨fun h => ⟨h.1, h.2 _⟩, fun h => ⟨h.leading, @h.tests⟩⟩

end

/-! ## Picking and moving frames -/

private theorem Test.pick {G : RowEnd p → Prop} (t : Test W G)
    (hW : IsOpen {B | W B}) (hG : IsOpen {B | G B})
    (h : ∃ B, B.Symplectic ∧ W B) :
    ∃ B, B.Symplectic ∧ NCConst B ∧ W B ∧ G B := by
  have := closed (p := p)
  obtain ⟨C, hC, hc⟩ := h
  obtain ⟨B, ht, hw⟩ := (dense_of_mem_residual t.global').exists_mem_open
    (hW.preimage continuous_subtype_val) ⟨⟨C, hC⟩, hc⟩
  have hf := mem_closure_iff_frequently.mp (Symplectic.mem_closure_nc B.prop)
  obtain ⟨_, ⟨hs, hn⟩, hw, hg⟩ := (hf.and_eventually ((hW.inter hG).mem_nhds ⟨hw, ht hw⟩)).exists
  exact ⟨_, hs, hn, hw, hg⟩

section

variable [NeZero p] {B : RowEnd p} {U : Set (Row p)}

private theorem affine {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (b e : X) :
    ContDiff ℝ ω (fun t : ℝ => b + t • e) ∧ b + (0:ℝ) • e = b :=
  ⟨contDiff_const.add (contDiff_id.smul_const e), by rw [zero_smul, add_zero]⟩

private theorem affine_zero {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (b e : X) :
    Tendsto (fun t : ℝ => b + t • e) (𝓝 0) (𝓝 b) := by
  simpa only [zero_smul, add_zero] using (affine b e).1.continuous.tendsto 0

/-- NC directions orthogonal to the first column and transverse to the second
are dense in the orthogonal of the first. -/
private theorem direction (hp : 2 ≤ p) (hs : B.Symplectic) (hn : NCConst B)
    (hU : IsOpen U) (h : ∃ v ∈ U, Ω p (B.col 0) v = 0) :
    ∃ v ∈ U, Ω p (B.col 0) v = 0 ∧ Ω p (B.col 1) v ≠ 0 ∧ NCConst v := by
  have hv (i j) : Ω p (B.col i) (B (vert j)) = if j = i then 1 else 0 :=
    (hs _ _).trans (omega_hv _ _)
  have hw : ∃ w ∈ U, Ω p (B.col 0) w = 0 ∧ Ω p (B.col 1) w ≠ 0 := by
    obtain ⟨w, hw, hw'⟩ := h
    by_cases he : Ω p (B.col 1) w = 0
    · have ht : Tendsto (fun t : ℝ => w + t • B (vert 1)) (𝓝[>] 0) (𝓝 w) :=
        tendsto_nhdsWithin_of_tendsto_nhds (affine_zero ..)
      obtain ⟨t, ht, ht'⟩ := ((ht.eventually (hU.mem_nhds hw)).and self_mem_nhdsWithin).exists
      refine ⟨_, ht, ?_, ?_⟩
      · simp [hw', hv, (distinct hp).symm]
      · simpa [he, hv] using (show 0 < t from ht').ne'
    · exact ⟨w, hw, hw', he⟩
  obtain ⟨w, hw, hw', he⟩ := hw
  let V := U ∩ {w | Ω p (B.col 1) w ≠ 0}
  have hV : IsOpen V := hU.inter (isOpen_ne_fun (Ω p (B.col 1)).continuous continuous_const)
  let proj z := z - Ω p (B.col 0) z • B (vert 0)
  have hc : Continuous proj := by unfold proj; fun_prop
  have hp : proj w = w := by simp [proj, hw']
  obtain ⟨z, hnz, hz⟩ := (dense_ncConst (Row p)).exists_mem_open (hV.preimage hc)
    ⟨w, show proj w ∈ V from hp.symm ▸ show w ∈ V from ⟨hw, he⟩⟩
  refine ⟨_, hz.1, ?_, hz.2, ?_⟩
  · simp [proj, hv]
  · change NCConst z at hnz
    unfold proj
    nc

private theorem line (hp : 2 ≤ p) (hs : B.Symplectic) (hn : NCConst B)
    (hU : IsOpen U) (h : ∃ v ∈ U, Ω p (B.col 0) v = 0) :
    ∃ E : RowEnd p, NCConst E ∧ E.col 0 = 0 ∧ Ω p (B.col 0) (E.col 1) = 0 ∧
      (∃ t : ℝ, t • E.col 1 ∈ U) ∧
      ∀ t : ℝ, (B + t • E).Symplectic := by
  obtain ⟨v, hu, ho, ht, hv⟩ := direction hp hs hn hU h
  have ho' : Ω p v (B.col 0) = 0 := by rw [isSymp.skew, ho, neg_zero]
  have ht' : Ω p v (B.col 1) ≠ 0 := by rw [isSymp.skew]; exact neg_ne_zero.mpr ht
  refine ⟨shearLin (Ω p) v * B, by nc, ?_, ?_, ⟨(Ω p v (B.col 1))⁻¹, ?_⟩, fun t => ?_⟩
  · rw [col_mul, shearLin_apply, ho', zero_smul]
  · rw [col_mul, shearLin_apply, map_smul, ho, smul_zero]
  · rwa [col_mul, shearLin_apply, inv_smul_smul₀ ht']
  · have h : Symplectic (transv (Ω p) v t) := isSymp.skew.preserves_transv _ _
    have he : transv (Ω p) v t * B = B + t • (shearLin (Ω p) v * B) :=
      ContinuousLinearMap.ext fun _ => rfl
    exact he ▸ h.mul hs

variable {G : RowEnd p → Prop}

private theorem Test.move {W₀ : Row p → Prop} (t : Test (fun B => W₀ (B.col 0)) G)
    (hG : IsOpen {B | G B}) (hp : 2 ≤ p) (hs : B.Symplectic) (hn : NCConst B)
    (hw : W₀ (B.col 0)) (hg : G B)
    (hU : IsOpen U) (h : ∃ v ∈ U, Ω p (B.col 0) v = 0) :
    ∃ C, C.Symplectic ∧ NCConst C ∧ G C ∧ C.col 0 = B.col 0 ∧ C.col 1 ∈ U := by
  have ho := hU.preimage (continuous_const (y := B.col 1) |>.add continuous_id')
  obtain ⟨y, hy, he⟩ := h
  have hex : ∃ v ∈ ((fun v => B.col 1 + v) ⁻¹' U), Ω p (B.col 0) v = 0 := by
    refine ⟨y - B.col 1, by simpa using hy, ?_⟩
    rw [map_sub, he, hs.multiplies.omega_col_col, sub_zero]
  obtain ⟨E, hE, he, -, ⟨z, hz⟩, hsym⟩ := line hp hs hn ho hex
  let c (s : ℝ) := B + s • E
  obtain ⟨hc, hc0⟩ : ContDiff ℝ ω c ∧ c 0 = B := affine B E
  have he s : (c s).col 0 = B.col 0 := by
    change B.col 0 + s • E.col 0 = _
    rw [he, smul_zero, add_zero]
  have hd : Dense {s | G (c s)} := by
    apply dense_of_mem_residual
    have hw' s : W₀ ((c s).col 0) := he s ▸ hw
    exact (t.path hc (hw' 0) (hc0.symm ▸ hg)).mono fun _ h => h (hw' _)
  have hu := hU.preimage ((continuous_col 1).comp hc.continuous)
  obtain ⟨s, hs, hs'⟩ := hd.exists_mem_open hu ⟨z, hz⟩
  obtain ⟨s, hsn, hs, hs'⟩ := (dense_ncConst ℝ).exists_mem_open
    ((hG.preimage hc.continuous).inter hu) ⟨s, hs, hs'⟩
  change NCConst s at hsn
  exact ⟨c s, hsym s, by unfold c; nc, hs, he s, hs'⟩

private theorem transverse (hG : IsOpen {B | G B}) (hp : 2 ≤ p) (hs : B.Symplectic)
    (hn : NCConst B) (hg : G B)
    (D : Row p →L[ℝ] ℝ) (hD : ∃ v, Ω p (B.col 0) v = 0 ∧ D v ≠ 0) :
    ∃ E : RowEnd p, NCConst E ∧ E.col 0 = 0 ∧ Ω p (B.col 0) (E.col 1) = 0 ∧ D (E.col 1) ≠ 0 ∧
      ∀ u : ℝ, |u| ≤ 1 → (B + u • E).Symplectic ∧ G (B + u • E) := by
  obtain ⟨v, hv, hd⟩ := hD
  obtain ⟨E, hE, he, he', ⟨z, hz⟩, hsym⟩ :=
    line hp hs hn (isOpen_ne_fun D.continuous continuous_const) ⟨v, hd, hv⟩
  have ht := affine_zero B E
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp (ht (hG.mem_nhds hg))
  obtain ⟨s, hsn, hs, hs'⟩ := (dense_ncConst ℝ).exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hε)
  change NCConst s at hsn
  refine ⟨s • E, by nc, ?_, ?_, ?_, fun u hu => ?_⟩
  · change s • E.col 0 = _
    rw [he, smul_zero]
  · change Ω p _ (s • E.col 1) = _
    rw [map_smul, he', smul_zero]
  · change D (z • E.col 1) ≠ 0 at hz
    change D (s • E.col 1) ≠ 0
    rw [map_smul, smul_eq_mul] at hz ⊢
    exact mul_ne_zero hs.ne' (right_ne_zero_of_mul hz)
  · rw [smul_smul]
    refine ⟨hsym _, heps (a := u*s) ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hs]
    exact (mul_le_of_le_one_left hs.le hu).trans_lt hs'

end

/-!
## Slope independence at the center

Compare Paper I §ZB.4. Direct bracket calculation in site coordinates.
In a first leg to target i with the good tests (so both longitudinal
velocities are nonzero), we have a functional of the second column:
slope difference between departure and arrival rays. Its kernel is
given by `turn = 0`: compare gap times relative velocity across the
two columns. This description does not depend on duration, or on
whether we use forward or reversed time.

`dual i` below is a direction coming from this functional by symplectic
duality (for `turn`, up to sign). Thus it is in the constrained hyperplane,
and does not change the slope difference for i. At a distinct target j it
changes the slope difference provided `cross i j` doesn't vanish; here
we're using the nonzero off-diagonal entry of the kinetic matrix on gaps.
-/

namespace Slope

open SiteRow

variable (m : Mass (SplitIx p))
local notation "μ" => Y.joined m none

private def coeff (i j : Fin p) : ℝ :=
  (μ none)⁻¹ + if i = j then (μ (some i))⁻¹ else 0

private def rel (i : Fin p) : Row p →L[ℝ] ℝ :=
  vel μ (some i) - vel μ none

private def turn (i : Fin p) (r y : Row p) : ℝ :=
  r.1 i * rel m i y - y.1 i * rel m i r

private def dual (i : Fin p) (r : Row p) : Row p :=
  (WithLp.toLp 2 (fun j => r.1 i * coeff m i j),
   EuclideanSpace.single i (rel m i r))

private def cross (i j : Fin p) (r : Row p) : ℝ :=
  r.1 i * rel m j r - r.1 j * rel m i r

private theorem rel_sum (i) (x : Row p) :
    rel m i x = ∑ j, coeff m i j * x.2 j := by
  simp [rel, vel_apply, mom_some, mom_none, coeff, add_mul, Finset.sum_add_distrib, ite_mul,
    ← Finset.mul_sum, add_comm]

private theorem rel_single (i j) (q a) :
    rel m i (q, EuclideanSpace.single j a) = coeff m i j * a := by
  simp [rel_sum, mul_ite]

private theorem orth (i) (r : Row p) : Ω p r (dual m i r) = 0 := by
  rw [Ω, omega_apply, dual, EuclideanSpace.inner_single_right, sub_eq_zero, PiLp.inner_apply]
  rw [mul_comm]
  simp [rel_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem turn_rev (i) (r y : Row p) :
    turn m i (rev r) (rev y) = -turn m i r y := by
  simp [turn, rev_apply, rel_sum]
  ring

private theorem hit (i j) (r : Row p) :
    turn m i r (dual m j r) = coeff m i j * cross m i j r := by
  have he : coeff m j i = coeff m i j := by
    by_cases h : i = j
    · rw [h]
    · simp [coeff, h, Ne.symm h]
  rw [turn, dual, rel_single, cross]
  simp only [he]
  ring

variable {m} {i j : Fin p} {r : Row p}

private theorem coeff_ne (hm : m.Pos) (i j) : coeff m i j ≠ 0 :=
  (add_pos_of_pos_of_nonneg (inv_pos.mpr (Y.joined_pos hm _ _))
    (ite_nonneg (inv_nonneg.mpr (Y.joined_pos hm _ _).le) le_rfl)).ne'

private theorem cd_cross (m : Mass (SplitIx p)) (i j) : ContDiff ℝ ω (cross m i j) := by
  have hf (i) : ContDiff ℝ ω (fun r : Row p => r.1 i) :=
    (EuclideanSpace.proj i : V p →L[ℝ] ℝ).contDiff.comp contDiff_fst
  exact ((hf i).mul (rel m j).contDiff).sub ((hf j).mul (rel m i).contDiff)

private theorem test [NeZero p] (hm : m.Pos) (hne : i ≠ j) :
    Test W (fun B => cross m i j (B.col 0) ≠ 0) := by
  apply unary (F := 1) surjective_id (cd_cross ..) (by simp [cross])
  exact ⟨(EuclideanSpace.single i 1, EuclideanSpace.single i 1),
    by simp [cross, rel_single, hne.symm, coeff_ne hm]⟩

private theorem slope_iff (hm : m.Pos) (l : Leg p) (hs : l.src = none)
    {t : ℝ} {s} (hg : l.GoodTest m t r s) (y : Row p) :
    l.slopeDiff m t r y = 0 ↔ turn m l.leaf r y = 0 := by
  have hd : l.dst = some l.leaf := by
    rcases l with ⟨_, _|_⟩
    · rfl
    · contradiction
  have e z : l.splitVS m t z = l.recoil m * (l.endVS t z + rel m l.leaf z) := by
    rw [Leg.splitVS_apply, hs, hd]
    rfl
  have he : l.splitVS m t y * l.endVS t r - l.endVS t y * l.splitVS m t r =
      (l.recoil m * (l.sign / t)) * turn m l.leaf r y := by
    rw [e, e, Leg.endVS_apply, Leg.endVS_apply, turn]
    ring
  change (_ : ℝ)⁻¹ * l.splitVS m t y - _⁻¹ * l.endVS t y = _ ↔ _
  rw [sub_eq_zero, inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff (hg.splitVS_ne hm) hg.endVS_ne,
    ← sub_eq_zero, he, mul_eq_zero, or_iff_right]
  exact mul_ne_zero (l.recoil_pos hm).ne' (div_ne_zero l.sign_ne hg.time_pos.ne')

variable [NeZero p] [NeZero P] {A : Type} {M N : HalfModes p P A} {B : RowEnd p}

private theorem first (hm : m.Pos) (hv : M.Valid m) (hb : M.Frame m B) (a : A) (y : Row p) :
    M.slope m a (B.col 0) y = 0 ↔ turn m (M.route 0).leaf (B.col 0) y = 0 := by
  have hs := hv.round.start
  rw [Route.station, ← Fin.castSucc_zero, Fin.lastCases_castSucc] at hs
  have ht := hb.tests (n := 0) (fun _ => a) a 0
  rw [Fin.castSucc_zero, HalfModes.pre_zero, HalfModes.prodChi_zero,
    hv.cycle_zero, one_mul] at ht
  exact slope_iff hm (M.route 0) hs ht y

omit [NeZero p] in
private theorem solve {f g : Row p →L[ℝ] ℝ} (hm : m.Pos) (he : cross m i j r ≠ 0)
    (hf : ∀ y, f y = 0 ↔ turn m i r y = 0) (hg : ∀ y, g y = 0 ↔ turn m j r y = 0)
    (x z : ℝ) :
    ∃ y, Ω p r y = 0 ∧ f y = x ∧ g y = z := by
  have he' : cross m j i r ≠ 0 := by rwa [cross, ← neg_sub, neg_ne_zero]
  have hi : f (dual m i r) = 0 := by simp [hf, hit, cross]
  have hj : g (dual m j r) = 0 := by simp [hg, hit, cross]
  have h₁ : f (dual m j r) ≠ 0 := by simp [hf, hit, he, coeff_ne hm]
  have h₂ : g (dual m i r) ≠ 0 := by simp [hg, hit, he', coeff_ne hm]
  refine ⟨(x / f (dual m j r)) • dual m j r + (z / g (dual m i r)) • dual m i r, ?_⟩
  simp [orth, hi, hj, h₁, h₂]

private theorem slopes (hm : m.Pos) (hv : M.Valid m) (hv' : N.Valid m)
    (hb : M.Frame m B) (hb' : N.Frame m (rev * B))
    (he : cross m (M.route 0).leaf (N.route 0).leaf (B.col 0) ≠ 0)
    (a b : A) (x z : ℝ) :
    ∃ y, Ω p (B.col 0) y = 0 ∧ M.slope m a (B.col 0) y = x ∧
      N.slope m b (rev (B.col 0)) (rev y) = z := by
  refine solve (g := (N.slope m b (rev (B.col 0))).comp rev) hm he (first hm hv hb a) ?_ x z
  intro y
  have h := first hm hv' hb' b (rev y)
  rw [col_mul, turn_rev, neg_eq_zero] at h
  exact h

end Slope

/-! ## The central frame lemma -/

open SiteCone SiteRow

public theorem centerSpec : CenterSpec := by
  intro p P _ _ hp m hm A _ _ M N hv hv' hne ho ho'

  -- An open set for the leading column, with all necessary positivities.
  have ht : Tendsto rev (𝓝 (anchor p)) (𝓝 (anchor p)) := by
    have h := rev.continuous.tendsto (anchor p)
    rwa [show rev (anchor p) = anchor p by simp [rev_apply, anchor]] at h
  obtain ⟨U, hu, huOpen, ha⟩ := mem_nhds_iff.mp
    ((hv.eventually_positive hm).and (ht.eventually (hv'.eventually_positive hm)))
  have hstart : ∃ B : RowEnd p, B.Symplectic ∧ B.col 0 ∈ U := by
    have hne : anchor p ≠ 0 := by
      intro e
      have hb := bright_anchor (p := p) 0
      rw [e] at hb
      exact lt_irrefl _ hb
    obtain ⟨B, hs, he⟩ := column hne
    exact ⟨B, hs, he.symm ▸ ha⟩

  -- On this open set the frames, with slope condition, are generic.
  let G (B : RowEnd p) := M.Frame m B ∧ N.Frame m (rev * B)
  have hg : Test (fun B => B.col 0 ∈ U) G := by
    refine .and ?_ (frame hp hm hv' multiplies_rev (by norm_num) (fun B h => (hu h).2))
    simpa only [one_mul] using frame hp hm hv symplectic_one.multiplies one_ne_zero
      (fun B (h : B.col 0 ∈ U) => (hu h).1)
  have hopen : IsOpen {B | G B} := ho.inter (ho'.preimage (continuous_const.mul continuous_id))
  obtain ⟨B, hs, hn, hw, hb, he⟩ := (hg.and (Slope.test hm hne)).pick
    (huOpen.preimage (continuous_col _))
    (hopen.inter (isOpen_ne_fun ((Slope.cd_cross ..).continuous.comp (continuous_col 0))
      continuous_const)) hstart
  refine ⟨B.col 0, by nc, ?_, Slope.slopes hm hv hv' hb.1 hb.2 he⟩

  -- Move with the first column fixed. This gives the required room.
  intro V hV hh
  obtain ⟨C, hCs, hCn, hC, he, hCV⟩ := hg.move hopen hp hs hn hw hb hV hh
  refine ⟨C, ⟨hCs, hC.1, hC.2⟩, hCn, he, hCV, ?_⟩
  rw [← he]
  intro D hD
  obtain ⟨E, h₁, h₂, h₃, h₄, h⟩ := transverse hopen hp hCs hCn hC D hD
  refine ⟨E, h₁, h₂, h₃, h₄, fun u hu => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h u hu
  exact ⟨h₁, h₂, h₃⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Generic
