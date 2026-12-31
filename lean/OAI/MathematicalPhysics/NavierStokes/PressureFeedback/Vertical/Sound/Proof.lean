module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Sound.LoadingRRStabilityTest
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Proof
import OAI.Analysis.AsymptoticField.MultiPCF


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Vertical.Sound

open Analysis.AsymptoticField Set PressureFeedback Principal Relay
open scoped FastCol Matrix Matrix.Norms.Elementwise Principal.Fast

set_option autoImplicit false
variable [Scale]

/-! ## Wavelength errors -/

namespace Mist
variable {f : Ang → 𝓒}

def erase (j : Index) (f : Ang → 𝓒) (θ : Ang) : 𝓒 :=
  intervalIntegral 0 1 (fun z => f (θ + Pi.single j z))

private lemma axis_ni (hf : NearlyInternal f) (j : Index) (θ : Ang) :
    NearlyInternalOn (fun z => f (θ + Pi.single j z)) (uIcc 0 1) :=
  hf.comp ((NearlyInternalOn.const _).add (NearlyInternalOn.id.pi_single j)) (mapsTo_univ ..)

private lemma erase_comm (i j : Index) (hf : NearlyInternal f) (θ : Ang) :
    erase i (erase j f) θ = erase j (erase i f) θ := by
  unfold erase
  rw [intervalIntegral_swap]
  · simp only [add_right_comm θ (Pi.single i _)]
  · exact hf.comp (.add (.add (.const _) (NearlyInternalOn.id.fst.pi_single i))
      (NearlyInternalOn.id.snd.pi_single j)) (mapsTo_univ ..)

variable [Params] {h d : ℝ}

/-- The condition on a witness of Mist. -/
private def Witness (h d : ℝ) (f : Ang → 𝓒) (u : Index → Ang → 𝓒) : Prop :=
  (∀ i, NearlyInternal (u i) ∧ (∀ θ, erase i (u i) θ = 0) ∧
    (∀ θ, ‖u i θ‖ ≤ d / ‖FinalInsertion.Master.pitch i‖)) ∧
  (∀ θ, ‖f θ - ∑ i, u i θ‖ ≤ h * d)

private lemma Witness.averaged {u} (w : Witness h d f u) (hf : NearlyInternal f) (j : Index) :
    Witness h d (erase j f) (fun i => erase j (u i)) := by
  refine ⟨fun i => ⟨?_, fun θ => ?_, fun θ => ?_⟩, fun θ => ?_⟩
  · exact NearlyInternalOn.intervalIntegral_const ((w.1 i).1.comp (NearlyInternalOn.id.fst.add
      (NearlyInternalOn.id.snd.pi_single j)) (mapsTo_univ ..))
  · rw [erase_comm i j (w.1 i).1, erase]
    simp [(w.1 i).2.1]
  · exact norm_intervalIntegral_le_unit (axis_ni (w.1 i).1 j θ) (fun _ _ => (w.1 i).2.2 _)
  · have n := axis_ni hf j θ
    have p (i) (_ : i ∈ Finset.univ) := axis_ni (w.1 i).1 j θ
    have p' := NearlyInternalOn.sum p
    unfold Mist.erase
    rw [← intervalIntegral_sum p, ← intervalIntegral_sub n p']
    exact norm_intervalIntegral_le_unit (n.sub p') (fun _ _ => w.2 _)

lemma average (m : Mist h d f) (hf : NearlyInternal f) (j) : Mist h d (erase j f) := by
  obtain ⟨_, w⟩ := m
  exact ⟨_, Witness.averaged w hf j⟩

private lemma eliminate (m : Mist h d f) (hf : NearlyInternal f)
    (s : Finset Index) (es : ∀ i ∈ s, erase i f = f) :
    ∃ u, Witness h d f u ∧ ∀ i ∈ s, ∀ θ, u i θ = 0 := by
  induction s using Finset.induction_on with
  | empty => exact m.imp fun _ w => ⟨w, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨u, w, k⟩ := ih (fun i hi => es i (Finset.mem_insert_of_mem hi))
    rw [← es j (Finset.mem_insert_self ..)]
    refine ⟨_, w.averaged hf j, fun i hi θ => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (w.1 i).2.1 θ
    · simp [erase, k i hi]

lemma bound (m : Mist h d f) (hf : NearlyInternal f) {B : ℝ} (le : h * d ≤ B)
    (price : ∀ i, d / ‖FinalInsertion.Master.pitch i‖ ≤ B ∨
      ∀ θ z, f (θ + Pi.single i z) = f θ) (θ) :
    ‖f θ‖ ≤ B := by
  obtain ⟨u, w, k⟩ := eliminate m hf {i | ¬ d / ‖FinalInsertion.Master.pitch i‖ ≤ B} (by
    intro i hi
    funext η
    simp [erase, (price i).resolve_left (Finset.mem_filter.mp hi).2])
  have z := (w.2 θ).trans le
  apply um_transfer _ (w.2 θ) le
  have nn := (norm_nonneg _).trans z
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg nn fun i hi => ?_
  by_cases p : d / ‖FinalInsertion.Master.pitch i‖ ≤ B
  · exact ((w.1 i).2.2 θ).trans p
  · rwa [k i (Finset.mem_filter.mpr ⟨hi, p⟩), norm_zero]

private lemma conjugate (m : Mist h d f) :
    Mist h d (fun θ => star (f θ)) := by
  obtain ⟨u, v, k⟩ := m
  refine ⟨fun i θ => star (u i θ), fun i =>
    ⟨(v i).1.star, fun θ => ?_, fun θ => (norm_star _).le.trans ((v i).2.2 θ)⟩, fun θ => ?_⟩
  · rw [intervalIntegral_star (axis_ni (v i).1 i θ), (v i).2.1, star_zero]
  · rw [← star_sum, ← star_sub, norm_star]
    exact k θ

end Mist

section

/-! ## Reflection -/

variable [param : Params] {e : Ship} {g : Deck} {m ξ : 𝓡} {x : AsymptoticVector3} {a : Sheet}

private def bar : C3 →L[𝓡] C3 := (starL' 𝓡).toContinuousLinearMap

private def mirror (a : Sheet) : Sheet := fun t θ => star (a t θ)

private lemma Signal.reflected (h : Signal g x (-m) a) : Signal g x m (mirror a) where
  ni := h.ni.clm bar
  reg t ht := (h.reg t ht).clm bar
  jet := by
    obtain ⟨C, j⟩ := h.jet
    exact ⟨_, fun t ht θ => (j t ht θ).clm bar⟩
  periodic i t ht θ := congrArg star (h.periodic i t ht θ)
  mode t ht θ z := by rw [mirror, mirror, h.mode t ht, star_smul, star_cchar, neg_neg]
  quiet l t ht θ η := congrArg star (h.quiet l t ht θ η)

private lemma mirror_derivative {f : Ang → C3} (h : Regular f) (j) (θ) :
    D e x (-ξ) j (fun θ => star (f θ)) θ = star (D e x ξ j f θ) := by
  have cd_eq (i) :
      dirDerivWithin univ i (fun θ => star (f θ)) θ = star (dirDerivWithin univ i f θ) :=
    (h.cdr uniqueDiffOn_univ (mem_univ θ)).dirDerivWithin_clm bar _
  simp only [D, star_add, star_sum, star_smul, star_trivial, star_mul', star_cI,
    star_ofReal, neg_mul, map_neg, mul_neg, cd_eq]

omit param in
private lemma star_mat (M : AsymptoticMatrix3) (v : C3) :
    star (cMat M *ᵥ v) = cMat M *ᵥ star v := by
  funext i
  rw [Pi.star_apply]
  change star (∑ j, (M i j : 𝓒) * v j) = ∑ j, (M i j : 𝓒) * star (v j)
  simp only [star_sum, star_mul', star_ofReal]

variable (d : Trip g) {t : 𝓡}

private lemma Signal.dispatch (h : Signal g x m a) (ht : t ∈ g.span) (θ) :
    NearlyInternalOn (fun s => d.δ t s • a s θ) (uIcc g.start t) := by
  rw [uIcc_of_le ht.1]
  exact (d.δ_ni.comp ((NearlyInternalOn.const t).prod NearlyInternalOn.id) (fun _ hs => hs.2)).smul
    (h.ni.comp (NearlyInternalOn.id.prod (.const θ)) (fun _ hs => ⟨⟨hs.1, hs.2.trans ht.2⟩, trivial⟩))

omit param in
private lemma unmirror {b : ℝ} (h : Soft g d.w (mirror a) b) : Soft g d.w a b := by
  intro t ht θ
  rw [← star_star (a t θ)]
  exact (norm_star_vec_le _).trans (h t ht θ)

private lemma mirror_error (h : Signal g x m a) (q) (ht : t ∈ g.span) (θ) :
    error g x d.δ (mirror a) (mirror q) t θ = star (error g x d.δ a q t θ) := by
  have c := intervalIntegral_clm (h.dispatch d ht θ) bar
  simp only [map_smul] at c
  dsimp only [error, mirror]
  rw [star_add, star_add, star_mat, star_mat]
  exact congrArg (fun v => _ + _ *ᵥ v) c

public lemma Stable.neg {h} (s : Stable e g x m d.δ d.w h) :
    Stable e g x (-m) d.δ d.w h := by
  intro ξ p a q ha hq b hb small flaws
  refine And.imp (unmirror d) (unmirror d) <|
    s (-ξ) (by rwa [norm_neg]) ha.reflected hq.reflected b hb ?_ ?_
  · intro t ht θ
    rw [mirror_error d ha _ ht]
    exact (norm_star_vec_le _).trans (small t ht θ)
  · intro t ht
    unfold mirror
    dsimp only
    obtain ⟨A, Q⟩ := flaws t ht
    simp only [mirror_derivative (ha.reg t ht), mirror_derivative (hq.reg t ht),
      Pi.star_apply, ← star_sum, ← star_sub, norm_neg]
    exact ⟨A.conjugate, fun i j => (Q i j).conjugate⟩

/-! ## Bootstrapping -/

/-- It suffices to improve provisional bounds. Each use gets room E=[811.9]. -/
lemma bootstrap [Separated param] {q : Sheet} {b E : ℝ}
    (ha : Signal g x m a) (hq : Signal g x m q)
    (hb : 0 ≤ b) (scale : E = ShearAmplifier.cap 811.9)
    (step : ∀ X, 0 ≤ X → b ≤ X / E^100 →
      Soft g d.w a X → Soft g d.w q X →
      Soft g d.w a (X / E) ∧ Soft g d.w q (X / E)) :
    Soft g d.w a (ShearAmplifier.cap 811.93 * b) ∧ Soft g d.w q (ShearAmplifier.cap 811.93 * b) := by
  let f (y : g.span × Ang) := max ‖a y.1 y.2‖ ‖q y.1 y.2‖
  have via (B : ℝ) : Soft g d.w a B ∧ Soft g d.w q B ↔
      ∀ y, f y ≤ B * d.weight.w y.1 :=
    ⟨fun h y => max_le (h.1 _ y.1.2 _) (h.2 _ y.1.2 _),
     fun k => ⟨fun t ht θ => (le_max_left ..).trans (k (⟨t, ht⟩, θ)),
       fun t ht θ => (le_max_right ..).trans (k (⟨t, ht⟩, θ))⟩⟩
  refine (via _).mpr <| absorb _ _ (fun y => y.1.2) ?_ (δ := E⁻¹)
    ⟨by trop [scale], by trop [scale]⟩ (by trop [hb]) ?_
  · obtain ⟨A, h⟩ := ha.jet
    obtain ⟨Q, k⟩ := hq.jet
    exact ⟨max A Q, fun y => max_le_max (h _ y.1.2 y.2).norm (k _ y.1.2 y.2).norm⟩
  · intro X le past y
    obtain ⟨u, v⟩ := (via _).mpr past
    rw [← mul_assoc, ← div_eq_inv_mul]
    exact (via _).mp (step X (by trop [hb, le]) (by trop [hb, le, scale]) u v) y

/-! ## Off-lane stability

Here the angular errors harmlessly average away. Since the frequency is
vertical, the vertical component of velocity and horizontal components
of the gradient are small. Thus, measure the horizontal velocity through
its Gram quadratic form: the horizontal block of B is tiny, so even the
history term does little work.
-/

namespace Blank
section
omit param

attribute [local trop_rule] norm_cMat

/-- Gram coercivity; use reality of F, not just complex invertibility. -/
private lemma energy {F : AsymptoticMatrix3} (det : F.det = 1) (a : C3) :
    ‖a‖ ^ 2 ≤ ‖F‖ ^ 4 * ‖star a ⬝ᵥ cMat (Fᵀ * F) *ᵥ a‖ := by
  rw [map_mul, cMat_transpose, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← star_mat]
  have k : 1 ≤ ‖(cMat F).det‖ := by rw [det_cMat, det, map_one, norm_one]
  have u := norm_le_mulVec k (norm_cMat F).le a
  have l (v : C3) : ‖v‖ ^ 2 ≤ ‖star v ⬝ᵥ v‖ := by
    rw [← star_dot_norm]
    exact norm_cre_le _
  trop [u, l (cMat F *ᵥ a)]

private lemma horizontal {E X : ℝ} {F : AsymptoticMatrix3} {a : C3}
    (room : 1 < E) (det : F.det = 1) (norm : ‖F‖ ≤ E)
    (rough : ‖a‖ ≤ X) (vertical : ‖a 2‖ ≤ X / E^100)
    (drive : ∀ i, i ≠ 2 → ‖(cMat (Fᵀ * F) *ᵥ a) i‖ ≤ X / E^90) :
    ‖a‖ ≤ X / E^10 := by
  have small : ‖star a ⬝ᵥ cMat (Fᵀ * F) *ᵥ a‖ ≤ X^2 / E^90 := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by trop [room, rough])
    intro i _
    rw [Pi.star_apply, norm_mul, norm_star]
    by_cases hi : i = 2
    · subst i
      trop [vertical, rough, room, norm, norm_le_pi_norm (cMat (Fᵀ * F) *ᵥ a) 2]
    · trop [drive i hi, rough, room, norm_le_pi_norm a i]
  trop [energy det a, norm, small, room, rough]

private lemma block {B : AsymptoticMatrix3} (skew : Bᵀ = -B) {i j : Fin 3} (hi : i ≠ 2) (hj : j ≠ 2) :
    ‖B i j‖ ≤ ‖B 0 1‖ := by
  have entry i j : B i j = -B j i := congrArg (fun M : AsymptoticMatrix3 => M j i) skew
  rcases eq_or_ne i j with rfl | ne
  · rw [neg_eq_self.mp (entry i i).symm, norm_zero]
    exact norm_nonneg _
  · rcases show (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) from by omega with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [entry, norm_neg]

/-- Suppression of the memory term in horizontal rows. -/
private lemma memory {E X : ℝ} {B : AsymptoticMatrix3} (r : 1 < E)
    (norm : ‖B‖ ≤ E) (skew : Bᵀ = -B) (tiny : ‖B 0 1‖ ≤ (E^100)⁻¹)
    {v : C3} (u : ∀ i, ‖v i‖ ≤ X) (w : ‖v 2‖ ≤ X / E^100)
    {i} (hi : i ≠ 2) :
    ‖(cMat B *ᵥ v) i‖ ≤ X / E^90 := by
  unfold Matrix.mulVec dotProduct
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by trop [r, u i])
  intro j _
  change ‖(B i j : 𝓒) * v j‖ ≤ _
  rcases eq_or_ne j 2 with rfl | ne
  · have h : ‖B i 2‖ ≤ E := (Matrix.norm_entry_le_entrywise_sup_norm B).trans norm
    trop [r, h, w, u i]
  · trop [block skew hi ne, tiny, r, u j]

variable {F B : AsymptoticMatrix3} {a q v : C3} {E X : ℝ}

private lemma velocity (r : 1 < E)
    (det : F.det = 1) (f : ‖F‖ ≤ E)
    (skew : Bᵀ = -B) (b : ‖B‖ ≤ E) (tiny : ‖B 0 1‖ ≤ (E^100)⁻¹)
    (ra : ‖a‖ ≤ X) (rv : ‖v‖ ≤ X)
    (za : ‖a 2‖ ≤ X / E^100) (zv : ‖v 2‖ ≤ X / E^100)
    (horizontal_q : ∀ i, i ≠ 2 → ‖q i‖ ≤ X / E^100)
    (err : ‖cMat (Fᵀ * F) *ᵥ a + q + cMat B *ᵥ v‖ ≤ X / E^100) :
    ‖a‖ ≤ X / E^10 := by
  apply horizontal r det f ra za
  intro i hi
  have m := memory r b skew tiny (fun i => (norm_le_pi_norm _ i).trans rv) zv hi
  have e := (norm_le_pi_norm _ i).trans err
  rw [← add_sub_cancel_right ((cMat _ *ᵥ a) i) (q i),
    ← add_sub_cancel_right (_ + _) ((cMat B *ᵥ v) i)]
  rw [Pi.add_apply, Pi.add_apply] at e
  trop [m, e, r, ra, horizontal_q i hi]

private lemma gradient (r : 1 < E) (hx : 0 ≤ X)
    (f : ‖F‖ ≤ E) (b : ‖B‖ ≤ E)
    (ra : ‖a‖ ≤ X / E^10) (rv : ‖v‖ ≤ X / E^10)
    (err : ‖cMat (Fᵀ * F) *ᵥ a + q + cMat B *ᵥ v‖ ≤ X / E^100) :
    ‖q‖ ≤ X / E := by
  rw [← add_sub_cancel_left (cMat (Fᵀ * F) *ᵥ a) q,
    ← add_sub_cancel_right (_ + _) (cMat B *ᵥ v)]
  trop [err, f, b, r, hx, ra, rv]

end

private lemma mist_flat {z : 𝓒} {b : ℝ} (h : 0 < ‖ξ‖)
    (k : Mist ‖ξ‖ b (fun _ => cI * ξ * z)) :
    ‖z‖ ≤ b := by
  have t := k.bound (NearlyInternalOn.const _) le_rfl (fun i => .inr fun _ _ => rfl) 0
  rw [norm_mul, norm_mul, norm_cI, one_mul, norm_algebraMap, norm_one, mul_one] at t
  exact le_of_mul_le_mul_left t h

private lemma div_flat {a : Ang → C3} {b : ℝ} (h : 0 < ‖ξ‖) (qa : ∀ θ η, a θ = a η)
    (k : Mist ‖ξ‖ b (fun θ => ∑ j, D e x ξ j a θ j)) (θ) : ‖a θ 2‖ ≤ b := by
  rw [show a = fun _ => a θ from funext (qa · θ)] at k
  refine mist_flat h ?_
  simpa [D, dirDerivWithin_const, asymptoticUnitVec,
    Pi.single_apply, apply_ite (algebraMap 𝓡 𝓒), ite_apply] using k

private lemma curl_flat {q : Ang → C3} {b : ℝ} (h : 0 < ‖ξ‖) (qq : ∀ θ η, q θ = q η)
    (k : ∀ i j, Mist ‖ξ‖ b (fun θ => D e x ξ i q θ j - D e x ξ j q θ i))
    (θ) {j} (hj : j ≠ 2) : ‖q θ j‖ ≤ b := by
  rw [show q = fun _ => q θ from funext (qq · θ)] at k
  refine mist_flat h ?_
  simpa [D, dirDerivWithin_const, asymptoticUnitVec, hj] using k 2 j

omit param in
private def delay (d : Trip g) (a : Sheet) (t : 𝓡) (θ : Ang) :=
  intervalIntegral g.start t (fun s => d.δ t s • a s θ)

private lemma delay_le (sig : Signal g x m a) (ht : t ∈ g.span) (θ) (i) {A : ℝ}
    (bound : ∀ s ∈ g.span, ‖a s θ i‖ ≤ A * d.w s) :
    ‖delay d a t θ i‖ ≤ A * d.w t := by
  have nn : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (bound t ht)) (d.pos t ht)
  have n := sig.dispatch d ht θ
  rw [delay, ← intervalIntegral_eval n]
  refine norm_intervalIntegral_le_short (n.apply i) (d.short t ht) ?_
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  rw [Pi.smul_apply]
  have mem : s ∈ g.span := ⟨hs.1, hs.2.trans ht.2⟩
  trop [nn, bound s mem, d.cost hs.2, d.mono mem ht hs.2, d.pos s mem]

private lemma delay_soft (sig : Signal g x m a) {A}
    (b : Soft g d.w a A) :
    Soft g d.w (delay d a) A :=
  fun t ht θ => (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (b t ht θ))).mpr
    fun i => delay_le d sig ht θ i fun s hs => (norm_le_pi_norm _ _).trans (b s hs θ)

/-- Off-lane stability: no carrier angles, so horizontal coercivity suffices. -/
public lemma stable [Separated param] (s : Blank g x) :
    Stable e g x m d.δ d.w 0 := by
  intro ξ h a q ha hq b hb err flaws
  rw [max_eq_right (norm_nonneg ξ)] at h flaws
  let E := ShearAmplifier.cap 811.9
  have r : 1 < E := by unfold E; trop
  have le : ShearAmplifier.cap 811.8 ≤ E := by unfold E; trop
  have tiny : (ShearAmplifier.cap 813)⁻¹ ≤ (E^100)⁻¹ := by unfold E; trop
  refine bootstrap d ha hq hb (E := E) rfl fun X hx bX ax _ => ?_
  have cost t (ht : t ∈ g.span) : b * d.w t ≤ X * d.w t / E^100 := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right bX (d.pos t ht).le
  have va t (ht : t ∈ g.span) θ : ‖a t θ 2‖ ≤ b * d.w t :=
    div_flat h (ha.quiet s.off t ht) (flaws t ht).1 θ
  have imp : Soft g d.w a (X / E^10) := by
    intro t ht θ
    obtain ⟨det, f, skew, k, u⟩ := s.frame t ht (fix θ)
    rw [← mul_div_right_comm]
    exact velocity r det (f.trans le) skew (k.trans le) (u.trans tiny)
      (ax t ht θ) (delay_soft d ha ax t ht θ) ((va t ht θ).trans (cost t ht))
      ((delay_le d ha ht θ 2 (fun _ hs => va _ hs θ)).trans (cost t ht))
      (fun i hi => (curl_flat h (hq.quiet s.off t ht) (flaws t ht).2 θ hi).trans (cost t ht))
      ((err t ht θ).trans (cost t ht))

  constructor
  · exact fun t ht θ => (imp t ht θ).trans <| by trop [d.pos t ht, hx, r]
  · intro t ht θ
    obtain ⟨_, f, _, k, _⟩ := s.frame t ht (fix θ)
    rw [← mul_div_right_comm]
    refine gradient r (mul_nonneg hx (d.pos t ht).le) (f.trans le) (k.trans le)
      ?_ ?_ ((err t ht θ).trans (cost t ht))
    · rw [mul_div_right_comm]; exact imp t ht θ
    · rw [mul_div_right_comm]; exact delay_soft d ha imp t ht θ

end Blank
end

/-! ## Principal stability -/

open Wrapper Realm

variable [param : Params]
  {g : Deck} {R : Realm g.span Index} {d : Trip g}
  {r : ℕ → ℝ} {c : Chart R} {s : Stack R}
  {e : Ship} {x : AsymptoticVector3} {m ξ : 𝓡} {floor : ℝ}

/-- Constraint error payable at individual wavelengths. -/
structure Small (m : 𝓡) (h b : ℝ) (f : Ang → 𝓒) : Prop where
  mist : Mist h b f
  flat : m = 0 → ∀ θ z, f (θ + Pi.single probe z) = f θ

namespace Small

lemma erase {h b f} (k : Small m h b f) (n : NearlyInternal f) (i) :
    Small m h b (Mist.erase i f) where
  mist := k.mist.average n i
  flat hm θ z := intervalIntegral_congr fun _ _ => by rw [add_right_comm, k.flat hm]

lemma cut {h b} {t} {a : R.A}
    (k : Small m h b (fun θ => R.eval t θ a)) (q) :
    Small m h b (fun θ => R.eval t θ (R.cut q a)) := by
  refine (R.isCut q).walk
    (fun L => Small m h b (fun θ => R.eval t θ (L a))) k ?_
  intro i _ M N h _ avg
  have eq : (fun θ => R.eval t θ (N a)) = Mist.erase i (fun θ => R.eval t θ (M a)) := by
    funext θ
    rw [avg a t θ]
    simp only [axis, ← Pi.single_smul, smul_eq_mul, mul_one, Mist.erase]
  rw [eq]
  exact h.erase (R.regular_eval _ _).ni _

end Small

/-! ## Paying for the Mist -/

namespace Loaded

variable (h : Loaded d e x m ξ floor c s)
include h

section
variable {b : ℝ} (hb : 0 ≤ b) {t} {a : R.A}
  (k : Small m (max floor ‖ξ‖) b (fun θ => R.eval t θ a))
include hb k

lemma part {q} (hq : q ∈ c.active) :
    R.At t (R.part c.b q a) (c.freq q * c.E^25 * b) := by
  have u := k.cut (q+1)
  have p : R.At t (R.cut (q+1) a) (c.freq q * c.E^25 * b) := by
    refine u.mist.bound (R.regular_eval _ _).ni
      (by trop [h.ready.basic, h.floor_le, h.ready.low hq, hb]) ?_
    intro i
    by_cases hi : R.lev i ≤ q
    · by_cases e : i ≠ probe ∨ m ≠ 0
      · left
        rw [div_eq_mul_inv, mul_comm b]
        exact mul_le_mul_of_nonneg_right (h.mist hq i hi e).2 hb
      · right
        push Not at e
        rw [e.1]
        exact u.flat e.2
    · right
      exact fun θ z => R.free_cut _ _ _ _ _ fun j hj => by
        have : j ≠ i := fun eq => hi (eq ▸ Nat.le_of_lt_succ hj)
        simp [this]
  have pq := R.at_cut p q
  rw [R.cut_cut, min_eq_left (by omega)] at pq
  rw [Realm.part]
  split
  · exact p
  · exact p.sub pq

/-- H absorbs the angle-dependent cost because each detail pays its own
physical frequency denominator. -/
lemma absorb (i) :
    R.At t (c.H i a) (c.E^27 * b) := by
  rw [Chart.H_apply]
  apply At.sum (by trop [hb, h.ready.room])
  intro q hq
  have s := c.slot hq
  rw [← h.ready.H_part s i a]
  have q' := h.ready.active s
  exact (h.ready.part_bound s (h.part hb k q') i).mono
    (by trop [h.ready.basic, h.ready.low q', hb])

end

/-! ## Repair -/

section
variable {t} {a : Vec R.A} {X b : ℝ} (ha : ∀ i, R.At t (a i) X)
  (hb : 0 ≤ b) (pay : b ≤ X / c.E^100)
include ha hb pay

lemma blow (k : Small m (max floor ‖ξ‖) b (fun θ => R.eval t θ (div c.D a))) (i) :
    R.At t (a i - c.blow c.main a i) (X / c.E^21) := by
  rw [h.ready.blow_id, sub_sub_cancel, ← sub_sub_self (c.H i (div c.D a)) (c.H i _)]
  refine At.sub ((h.absorb hb k i).mono (by trop [h.ready.room, hb, pay, (ha i).nonneg])) ?_
  rw [div_apply, div_apply, map_sum, map_sum, ← Finset.sum_sub_distrib]
  exact At.sum (by trop [h.ready.room, (ha i).nonneg]) fun j _ => h.ready.H_delta (ha j) j i

lemma draw
    (k : ∀ j i, Small m (max floor ‖ξ‖) b (fun θ => R.eval t θ (c.D j (a i) - c.D i (a j))))
    (i) : R.At t (a i - c.draw c.main a i) (X / c.E^21) := by
  rw [h.ready.draw_id, sub_sub_cancel]
  refine At.sum (by trop [h.ready.room, (ha i).nonneg]) fun j _ => ?_
  rw [← sub_sub_self (c.H j (c.D j (a i) - c.D i (a j))) (c.H j _)]
  refine At.sub ((h.absorb hb (k j i) j).mono (by trop [h.ready.room, hb, pay, (ha i).nonneg])) ?_
  rw [map_sub, map_sub, sub_sub_sub_comm]
  exact (h.ready.H_delta (ha i) j j).sub (h.ready.H_delta (ha j) i j)

end

variable {v z : Vec R.A} {X : ℝ}

lemma restore (path : d.tube ∈ R.tubes) (hx : 0 ≤ X)
    (eq : d.weight.Cost ((s.N R.n).act v + z) (X / c.E^20))
    {v' z'} (sol : c.p.Sol v') (grad : c.p.Grad z')
    (dv : d.weight.Cost (v - v') (X / c.E^21))
    (dz : d.weight.Cost (z - z') (X / c.E^21)) :
    d.weight.Cost v (X / c.E) ∧ d.weight.Cost z (X / c.E) := by
  have r := h.ready.room
  have fee := h.ready.fee
  have cheap : c.p.C ^ 2 ≤ c.E :=
    le_trans (pow_le_pow_right₀ h.ready.price.le (by decide)) fee
  have node := h.stage.nodes _ ⟨h.ready.valid.b_lt.le, le_rfl⟩
  have eq' : d.weight.Cost ((s.N R.n).act v' + z') (X / c.E^20) := by
    have D := node.cost_act h.ready.price path dv
    have k := eq.sub ((D.mono ?_).add (dz.mono ?_))
    · rw [map_sub, sub_add_sub_comm ((s.N R.n).act v), sub_sub_cancel] at k
      exact k
    · trop [r, hx, cheap]
    · trop [r, hx]
  obtain ⟨small, little⟩ :=
    c.p.rr h.stage path h.rr _ _ _ ⟨sol, grad, rfl⟩ _ eq'

  have le : X / c.E^21 ≤ X / c.E := by trop [r, hx]
  have pay : c.p.price * (X / c.E^20) ≤ X / c.E := by
    exact (mul_le_mul_of_nonneg_right fee (by trop [r, hx])).trans (by trop [r, hx])
  rw [← sub_add_cancel v v', ← sub_add_cancel z z']
  exact ⟨(dv.mono le).add (small.mono pay), (dz.mono le).add (little.mono pay)⟩

variable {a q : Sheet} {b : ℝ}

section

omit h param in
lemma primitive (path : d.tube ∈ R.tubes) (va : Reports d v a)
    {t} (ht : t ∈ g.span) (θ) :
    R.ve (d.tube.path t) θ (vec R.P v) =
      intervalIntegral g.start t (fun u => d.δ t u • a u θ) := by
  rw [R.ve_prim path ht]
  refine intervalIntegral_congr fun u hu => ?_
  have uspan := Tube.mem (T := d.tube) ht (Tube.past ht hu)
  dsimp only [Trip.tube]
  rw [va u uspan, mul_one, algebraMap_smul]

omit h param in
private lemma replace_coeff {G G' B B' : Mat 𝓒} {u w p : C3} {L X D : ℝ}
    (hu : ‖u‖ ≤ X) (hp : ‖p‖ ≤ X)
    (err : ‖G *ᵥ u + w + B *ᵥ p‖ ≤ D)
    (near : ‖G - G'‖ ≤ L ∧ ‖B - B'‖ ≤ L)
    (pay : L * X ≤ D) :
    ‖G' *ᵥ u + B' *ᵥ p + w‖ ≤ D := by
  rw [add_right_comm, show G' *ᵥ u + w + B' *ᵥ p =
    (G *ᵥ u + w + B *ᵥ p) - ((G - G') *ᵥ u + (B - B') *ᵥ p) by
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec]; abel]
  trop [hu, hp, err, near, pay]

lemma defect [Separated param] (path : d.tube ∈ R.tubes)
    (pay : b ≤ X / c.E^100)
    (va : Reports d v a) (zq : Reports d z q)
    (err : Soft g d.w (error g x d.δ a q) b)
    (bv : d.weight.Cost v X) :
    d.weight.Cost ((s.N R.n).act v + z) (X / c.E^20) := by
  intro t ht θ
  rw [Frame.act_apply, map_add, map_add, ve_mulVec, ve_mulVec]
  refine replace_coeff (bv t ht θ) (bv.prim path t ht θ) ?_ (h.near t ht θ) ?_
  · rw [primitive path va ht]
    dsimp only [Trip.weight, Trip.tube]
    rw [va t ht, zq t ht]
    refine (err t ht θ).trans ?_
    trop [d.pos t ht, bv.nonneg, pay, h.ready.room]
  · trop [d.weight.pos t ht, bv.nonneg, h.cost]

end

/-! ## From test assumptions to improvement -/

omit h param in
lemma cost_iff :
    d.weight.Cost v X ↔ ∀ t ∈ g.span, ∀ i, R.At (d.clip t) (v i) (X * d.w t) := by
  constructor
  · exact fun b t ht i θ =>
      (norm_le_pi_norm (R.ve (d.clip t) θ v) i).trans (b t ht θ)
  · exact fun u t ht θ => (pi_norm_le_iff_of_nonneg (u t ht 0).nonneg).mpr
      (fun i => u t ht i θ)

lemma repairs (tr : Terrain d r R)
    (hb : 0 ≤ b) (pay : b ≤ X / c.E^100)
    (ha : Signal g x m a) (hq : Signal g x m q)
    (va : Reports d v a) (zq : Reports d z q)
    (bv : d.weight.Cost v X) (bz : d.weight.Cost z X)
    (errors : ∀ t ∈ g.span,
      let thin := Mist (max floor ‖ξ‖) (b * d.w t)
      thin (fun θ => ∑ j, D e x ξ j (a t) θ j) ∧
      ∀ i j, thin (fun θ => D e x ξ i (q t) θ j - D e x ξ j (q t) θ i)) :
    d.weight.Cost (v - c.blow c.main v) (X / c.E^21) ∧
    d.weight.Cost (z - c.draw c.main z) (X / c.E^21) := by
  have P t (ht : t ∈ g.span) := (d.pos t ht).le
  have B t ht := mul_nonneg hb (P t ht)
  have p t (ht : t ∈ g.span) : b * d.w t ≤ X * d.w t / c.E^100 := by
    rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right pay (P t ht)
  rw [cost_iff, cost_iff]
  constructor <;> intro t ht i <;> rw [← mul_div_right_comm]
  · refine h.blow (cost_iff.mp bv t ht) (B t ht) (p t ht) ?_ _
    simp only [div_apply, map_sum, va.derivative ha ht tr h]
    exact ⟨(errors t ht).1, fun hm θ z => by simp only [ha.D_probe hm ht]⟩
  · refine h.draw (cost_iff.mp bz t ht) (B t ht) (p t ht) ?_ _
    intro j k
    simp only [map_sub, zq.derivative hq ht tr h]
    exact ⟨(errors t ht).2 j k, fun hm θ z => by simp only [hq.D_probe hm ht]⟩

end Loaded

public theorem Trip.stability [Separated param]
    (d : Trip g) {e x m h}
    (load : ∀ ξ, 0 < max h ‖ξ‖ → ∃ r R, Terrain d r R ∧
      ∃ (c : Chart R) (s : Stack R), Loaded d e x m ξ h c s) :
    Stable e g x m d.δ d.w h := by
  intro ξ carrier a q ha hq b hb err flaws
  obtain ⟨r, R, tr, c, s, h⟩ := load ξ carrier
  obtain ⟨v, va⟩ := ha.reports tr
  obtain ⟨z, zq⟩ := hq.reports tr
  have path : d.tube ∈ R.tubes := by rw [tr.tube]; exact rfl
  refine bootstrap d ha hq hb h.cost ?_
  intro X hx pay
  simp only [← va.cost, ← zq.cost]
  intro bv bz
  obtain ⟨dv, dz⟩ := h.repairs tr hb pay ha hq va zq bv bz flaws
  have comm i := (h.ready.main_preserves i).main
  exact h.restore path hx (h.defect path pay va zq err bv)
    ((h.ready.sol _).mpr (c.div_blow _ comm v))
    ((h.ready.grad _).mpr (c.closed_draw _ comm z)) dv dz

end PressureFeedback.Vertical.Sound

end

end OAI.MathematicalPhysics.NavierStokes
