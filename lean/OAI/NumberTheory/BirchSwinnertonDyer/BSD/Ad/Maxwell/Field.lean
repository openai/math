module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Maxwell.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.Constructions

/-!
# Probe fields

Internal API for the final Maxwell phase bound.
Route estimates specialize to decomposing the joint fractional field of
many wires as a unitary rotation of the original, plus low entropy and
tiny terms. We deal pointwise with respect to the frame first and get
compact uniformity only at the very end; thus no need for it through the
orbit argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

namespace Maxwell

open Filter Info
open scoped _root_.Matrix Topology

variable {I α : Type} [Fintype I] [Fintype α]
variable {N : ℕ}

section

variable (q : (α → ℝ) →ₗ[ℝ] ℂ)

def simpleProbe {b : α → Band} (x : Labels b) := q (Labels.frac b x)

lemma simple_bound {b : α → Band} (x : Labels b) :
    ‖simpleProbe q x‖ ≤ queryConst q := by
  refine (query_le ..).trans (mul_le_of_le_one_right (queryConst_nonneg q) ?_)
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (Labels.frac_nonneg _ _ _)]
  exact (Labels.frac_lt_one _ _ _).le

abbrev bottom (α : Type) (R : ℕ) : α → Band := fun _ ↦ Band.bottom R

lemma simple_extract (R : ℕ) (x : Wide α N) :
    ‖simpleProbe q x - simpleProbe q (Labels.extract (bottom α R) _ x)‖ ≤
      queryConst q * (2 ^ R : ℝ)⁻¹ := by
  rw [simpleProbe, simpleProbe, ← map_sub]
  refine (query_le ..).trans (mul_le_mul_of_nonneg_left ?_ (queryConst_nonneg q))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  obtain ⟨h,h'⟩ := Band.symm_frac_precision (x i) R
  exact abs_le.mpr ⟨(neg_nonpos.mpr (by positivity)).trans h, h'.le⟩

lemma simple_tiny {R k : ℕ} (hR : 32*k ≤ R) (hk : queryConst q ≤ k) (x : Wide α N) :
    ‖simpleProbe q x - simpleProbe q (Labels.extract (bottom α R) _ x)‖ ≤
      Real.exp (-2*k) := by
  have e : queryConst q ≤ Real.exp k :=
    hk.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have d := neg_pow_le_exp (by positivity : (0:ℤ) ≤ R)
  simp at d
  apply (simple_extract ..).trans
  apply (mul_le_mul e d (by positivity) (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  have h : 32*(k:ℝ) ≤ R := by exact_mod_cast hR
  linarith

variable [DecidableEq α]

def probe (s : Matrix α α ℝ) {b : α → Band} (x : Labels b) :=
  q (s⁻¹ *ᵥ Labels.frac b x)

lemma probe_one {b : α → Band} (x : Labels b) : probe q 1 x = simpleProbe q x := by
  simp [probe,simpleProbe]

lemma inv_cont {s : Matrix α α ℝ} (h : s.det ≠ 0) : ContinuousAt Inv.inv s :=
  continuousAt_matrix_inv _ (Ring.inverse_eq_inv' (G₀ := ℝ) ▸ continuousAt_inv₀ h)

/-- Equicontinuity over bands and labels. -/
lemma probe_cont {s : Matrix α α ℝ} (h : s.det ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝 s, ∀ N (x : Wide α N), ‖probe q t x - probe q s x‖ ≤ ε := by
  have hc : ContinuousAt
      (fun t ↦ queryConst q * (op (t⁻¹-s⁻¹) * scale α)) s :=
    continuousAt_const.mul ((continuous_op.continuousAt.comp'
      ((inv_cont h).sub continuousAt_const)).mul continuousAt_const)
  filter_upwards [hc.eventually (gt_mem_nhds (by simpa using he))] with t ht
  intro N x
  apply le_trans _ ht.le
  rw [probe, probe, ← map_sub, ← Matrix.sub_mulVec]
  exact (query_size ..).trans (mul_le_mul_of_nonneg_left
    ((size_mulVec ..).trans (mul_le_mul_of_nonneg_left (size_frac x) (op_nonneg _)))
    (queryConst_nonneg q))

end

variable [DecidableEq α]

structure Frame (B : ℝ) (s : Matrix α α ℝ) : Prop where
  abs_det : |s.det| = 1
  small : op s ≤ B
  small_inv : op s⁻¹ ≤ B

variable {q : (α → ℝ) →ₗ[ℝ] ℂ} {s : Matrix α α ℝ} {B : ℝ}

lemma Frame.nonneg (h : Frame B s) : 0 ≤ B := (op_nonneg _).trans h.small

lemma Frame.det (h : Frame B s) : s.det ≠ 0 := abs_ne_zero.mp (h.abs_det ▸ one_ne_zero)

lemma frames_on {S : Set (Matrix α α ℝ)} (hc : IsCompact S)
    (h : ∀ s ∈ S, |s.det| = 1) :
    ∃ B, 0 ≤ B ∧ ∀ s ∈ S, Frame B s := by
  have hc' : ContinuousOn (fun s ↦ max (op s) (op s⁻¹)) S := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    exact (continuous_op.continuousAt.max (continuous_op.continuousAt.comp'
      (inv_cont (abs_ne_zero.mp (h s hs ▸ one_ne_zero)))))
  obtain ⟨B,hB⟩ := hc.bddAbove_image hc'
  refine ⟨max B 0,le_max_right ..,fun s hs ↦ ?_⟩
  have h' : max (op s) (op s⁻¹) ≤ max B 0 :=
    (hB ⟨s,hs,rfl⟩).trans (le_max_left ..)
  exact ⟨h s hs,(le_max_left ..).trans h',(le_max_right ..).trans h'⟩

variable [DecidableEq I]

abbrev bulk (I : Type) [DecidableEq I] (s : Matrix α α ℝ) :=
  multiBlock (fun _ : I ↦ s)

lemma bulk_op (s : Matrix α α ℝ) : op (bulk I s) ≤ op s :=
  op_multi (op_nonneg s) fun _ ↦ le_rfl

lemma bulk_inv (hs : s.det ≠ 0) : (bulk I s)⁻¹ = bulk I s⁻¹ :=
  inv_multiBlock fun _ ↦ hs

lemma bulk_frame (h : Frame B s) : Frame B (bulk I s) := by
  refine ⟨?_,(bulk_op s).trans h.small,?_⟩
  · simp [bulk,det_multiBlock,abs_pow,h.abs_det]
  · rw [bulk_inv h.det]; exact (bulk_op _).trans h.small_inv

variable {u : Matrix (I × α) (I × α) ℝ}

lemma bulk_rot_det (h : Frame B s) (hu : Allowed q u) :
    |(bulk I s * u).det| = 1 := by
  rw [Matrix.det_mul,abs_mul,(bulk_frame h).abs_det,hu.abs_det,one_mul]

lemma bulk_rot_op (h : Frame B s) (hu : Allowed q u) :
    op (bulk I s * u) ≤ B :=
  (op_mul ..).trans ((mul_le_of_le_one_right (op_nonneg _) (op_ortho hu.ortho)).trans
    (bulk_frame h).small)

section
variable (q)

def plain (x : Wide (I × α) N) := query q (frac x)

def field (s : Matrix α α ℝ) (x : Wide (I × α) N) :=
  query q (bulk I s⁻¹ *ᵥ frac x)

omit [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α] in
lemma plain_pack (x : I → Wide α N) (i : I) :
    plain q (Labels.pack _ x) i = simpleProbe q (x i) := rfl

lemma field_pack (s : Matrix α α ℝ) (x : I → Wide α N) (i : I) :
    field q s (Labels.pack _ x) i = probe q s (x i) := by
  unfold field probe
  rw [query_apply]
  exact congrArg q (funext fun a ↦ multiBlock_mulVec
    (fun _ ↦ s⁻¹) (frac (Labels.pack _ x)) (i,a))

/-- Uniform constants, for carry field size, tiny field size and carry field entropy. -/
def carrySize (B : ℝ) := queryConst q * (B * ((B+3)*scale α))
def tinySize (B : ℝ) := queryConst q * (B * (2 * scale α))
def carryBits (α : Type) [Fintype α] (B : ℝ) := (B+6)*Fintype.card α

omit [DecidableEq α] in
lemma carrySize_nonneg (hB : 0 ≤ B) : 0 ≤ carrySize q B :=
  mul_nonneg (queryConst_nonneg q) (mul_nonneg hB (mul_nonneg (by positivity) (scale_nonneg _)))

omit [DecidableEq α] in
lemma tinySize_nonneg (hB : 0 ≤ B) : 0 ≤ tinySize q B :=
  mul_nonneg (queryConst_nonneg q) (mul_nonneg hB (mul_nonneg (by positivity) (scale_nonneg _)))

omit [DecidableEq α] in
lemma carryBits_nonneg (hB : 0 ≤ B) : 0 ≤ carryBits α B := by unfold carryBits; positivity

end

variable {g : Matrix (I × α) (I × α) ℝ} {f : Equiv.Perm (Wide (I × α) N)}
variable {ε : ℝ}

open scoped Matrix.Norms.L2Operator in
lemma op_route (hs : Frame B s) (hu : Allowed q u)
    (hg : op (g - bulk I s * u) ≤ ε) (he : ε ≤ 1) : op g ≤ B+1 := by
  rw [← add_sub_cancel (bulk I s * u) g]
  exact (norm_add_le ..).trans (add_le_add (bulk_rot_op hs hu) (hg.trans he))

variable {P : Type} [Finite P] [Nonempty P]

/-- Joint field decomposition after routing. -/
lemma Route.field (h : Route f g N 0 ε) (hs : Frame B s) (hu : Allowed q u)
    (hg : op (g - bulk I s * u) ≤ ε) (he : ε ≤ 1) (d : P → Wide (I × α) N) :
    ∃ (G : Matrix I I ℂ) (c t : Wide (I × α) N × P → I → ℂ),
      Gᴴ*G = 1 ∧
      (∀ p, field q s (send f d p) = G *ᵥ plain q p.1 + c p + t p) ∧
      (∀ p, l2 (c p) ≤ carrySize q B * scale I) ∧
      (∀ p, l2 (t p) ≤ tinySize q B * scale I * ε) ∧
      given c base ≤ carryBits α B * Fintype.card I := by
  obtain ⟨G,hG,hG'⟩ := hu.compatible
  obtain ⟨r,e,rEq,rSize,eSize,rBits⟩ := h.carry (op_route hs hu hg he) he d
  let e' (p) := (g - bulk I s * u) *ᵥ frac p.1 + e p
  have rEq' (p) :
      frac (send f d p) = bulk I s *ᵥ (u *ᵥ frac p.1) + r p + e' p := by
    rw [rEq]
    unfold e'
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    abel
  let L (x : I × α → ℝ) := query q (bulk I s⁻¹ *ᵥ x)
  have hL {x} {z} (hx : size x ≤ z) : l2 (L x) ≤ queryConst q * (B * z) :=
    (l2_query ..).trans (mul_le_mul_of_nonneg_left ((size_mulVec ..).trans
      (mul_le_mul ((bulk_op _).trans hs.small_inv) hx (size_nonneg _) hs.nonneg))
      (queryConst_nonneg q))
  refine ⟨G, fun p ↦ L (r p), fun p ↦ L (e' p), hG, ?_, ?_, ?_, ?_⟩
  · intro p
    have i : bulk I s⁻¹ * bulk I s = 1 := by
      rw [← bulk_inv hs.det]
      exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (bulk_frame hs).det)
    rw [Maxwell.field,rEq',Matrix.mulVec_add,Matrix.mulVec_add,
      Matrix.mulVec_mulVec,i,Matrix.one_mulVec,map_add,map_add,hG']
    rfl
  · intro p
    exact (hL (rSize p)).trans_eq (by rw [scale_prod,carrySize]; ring)
  · intro p
    refine (hL ((size_add ..).trans (add_le_add
      ((size_mulVec ..).trans (mul_le_mul hg (size_frac _) (size_nonneg _)
        ((op_nonneg _).trans hg))) (eSize p)))).trans_eq ?_
    rw [scale_prod,tinySize]; ring
  · exact ((Determines.comp r L).given_le base).trans
      (rBits.trans_eq (by rw [Fintype.card_prod,Nat.cast_mul,carryBits]; ring))

variable {X Ω : Type} [Finite Ω]
variable {w : Ω → I → ℂ}

/-- Covariance bounded by identity. -/
def White (w : Ω → I → ℂ) : Prop :=
  ∀ v : I → ℂ, avg (fun p ↦ ‖w p ⬝ᵥ v‖^2) ≤ l2 v ^ 2

structure Balanced (w : Ω → I → ℂ) : Prop where
  white : White w
  small : ∀ p i, ‖w p i‖ ≤ 1
  flip : ∃ e : Ω ≃ Ω, ∀ p i, w (e p) i = -w p i

omit [Finite Ω] in
lemma White.rotate (hw : White w) {G : Matrix I I ℂ} (hG : Gᴴ*G = 1) :
    White (fun p ↦ w p ᵥ* G) := by
  intro v
  simpa only [Matrix.dotProduct_mulVec, Matrix.l2_mulVec_of_iso hG] using hw (G *ᵥ v)

omit [DecidableEq I]

lemma White.energy (hw : White w) :
    avg (fun p ↦ ∑ i, ‖w p i‖^2) ≤ Fintype.card I := by
  classical
  have h (i) : avg (fun p ↦ ‖w p i‖^2) ≤ 1 := by
    simpa using hw (Pi.single i 1)
  rw [avg_sum]
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ h i)

/-- Exponent corresponding to a vector of queries and joint frequencies. -/
def testField (w : Ω → I → ℂ) (c : X → I → ℂ) : X → Ω → ℂ :=
  fun x p ↦ w p ⬝ᵥ c x

omit [Finite Ω]

lemma testField_split (w : Ω → I → ℂ)
    {a b c t : X → I → ℂ} {G : Matrix I I ℂ}
    (h : ∀ x, a x = G *ᵥ b x + c x + t x) :
    testField w a = testField (fun p ↦ w p ᵥ* G) b + testField w c + testField w t := by
  funext x p
  simp [testField,h,Matrix.dotProduct_mulVec]

lemma testField_sum (w : Ω → I → ℂ) (c : X → I → ℂ) :
    testField w c = ∑ i, fun x p ↦ w p i * c x i := by
  ext
  simp [testField,dotProduct]

variable [Finite X] [Nonempty X]

lemma testField_given (w : Ω → I → ℂ) (c : X → I → ℂ) {A : Type} (z : X → A) :
    given (testField w c) z ≤ given c z :=
  (Determines.comp c (fun v p ↦ w p ⬝ᵥ v)).given_le z

lemma White.drift (hw : White w) {c : X → I → ℂ}
    (hc : ∀ x, l2 (c x) ≤ B * scale I) :
    avg (fun x ↦ avg (fun p ↦ ‖testField w c x p‖^2)) ≤ B^2 * Fintype.card I := by
  rw [← scale_sq, ← mul_pow]
  exact avg_le fun x ↦ (hw (c x)).trans (pow_le_pow_left₀ (l2_nonneg _) (hc x) _)

lemma White.dither_drift (hw : White w) {p : X → ℂ}
    (h : ∀ x, ‖p x‖ ≤ B) :
    avg (fun x : I → X ↦ avg (fun g ↦ ‖∑ i, w g i * p (x i)‖^2)) ≤
      B^2 * Fintype.card I := by
  apply avg_le
  intro x
  apply (hw (p ∘ x)).trans
  rw [l2_sq]
  rw [mul_comm]
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦
    pow_le_pow_left₀ (norm_nonneg _) (h (x i)) 2)

end Maxwell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
