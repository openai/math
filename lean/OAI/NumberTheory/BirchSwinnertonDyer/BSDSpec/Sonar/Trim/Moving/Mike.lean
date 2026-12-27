module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving.Net
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.API

/-!
# The kernel as a query; deterministic bounds on discarded nuclear mass
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving

open Set MeasureTheory Filter Choir
open scoped Topology

variable {P : Profile} {J : ℝ} {q : Pitch} {B y : ℝ}

theorem scale_nonneg : 0 ≤ scale J q := by unfold scale; positivity

theorem Range.scale_le (H : Range P J q) :
    scale J q * Real.sqrt q.D ≤ Real.sqrt (8*J) := by
  unfold scale
  by_cases hz : N J q = 0
  · simp [hz]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have := H.sp.j_pos
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 8*J)]
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (by rw [Real.sqrt_le_one]; norm_num : Real.sqrt (2/3) ≤ 1)).trans
    (Real.sqrt_le_sqrt (H.lower (Nat.pos_of_ne_zero hz)))

/-- Each pole contributes a rank-at-most-one matrix. -/
theorem rank_wave (P : Profile) (J : ℝ) (q : Pitch) (z c : ℂ) :
    (array J q (fun u => c * K P q u z)).rank ≤ 1 := by
  let x (i : Fin (N J q)) :=
    scale J q * (c * K P q (pos J q i.val) z)
  let v (j : Fin (N J q)) :=
    Complex.exp (z * ↑(-j.val * J/q.w))
  suffices array J q (fun u => c * K P q u z) = Matrix.vecMulVec x v by
    rw [this]
    apply Matrix.rank_vecMulVec_le
  ext i j : 2
  have s : pos J q (i.val - (j.val : ℤ)) = pos J q i.val + (-j.val * J/q.w) := by
    unfold pos
    push_cast
    ring
  rw [Matrix.vecMulVec_apply,array,Matrix.of_apply,s,K_shift,Complex.ofReal_add,mul_add,
    Complex.exp_add]
  unfold x v
  rw [K_shift _ (pos J q i.val)]
  ring

lemma rank_mic (z : ℂ) : (mic P J q B y z).rank ≤ 1 := by
  unfold mic
  split
  · apply rank_wave
  · simp

private lemma mic_zero (H : q.Valid) (hb : 1 ≤ B) {z : ℂ} (hz : z ∉ W q B y) :
    mic P J q B y z = 0 := by
  unfold mic
  split
  next hl =>
    have e : q.tent B (z-Complex.I*y) = 0 := by
      by_contra hn
      apply hz
      obtain ⟨a,b⟩ := (taper_tent H hb _ (by rwa [re_move])).2.1 hn
      rw [re_move] at a
      exact ⟨⟨a,hl⟩,by simpa using b⟩
    ext i j : 2
    simp [array,e]
  · rfl

def Clear (P : Profile) (J C : ℝ) : Prop :=
  ∀ {q}, Range P J q → ∀ {B y}, 1 ≤ B →
  ∀ i j, Test (W q B y) (C/q.D) (C/q.D*q.L) fun z => mic P J q B y z i j

theorem clear (P : Profile) (J : ℝ) : ∃ C, 1 ≤ C ∧ Clear P J C := by
  obtain ⟨c,hc,h⟩ := tapered_regular P
  refine ⟨max (c * Real.sqrt (8*J)) 1, le_max_right .., fun {q} H {B y} hb i j => ?_⟩
  have := H.valid.D_pos
  have := H.valid.L_pos
  have hn : ‖(scale J q : ℂ)‖ * (c / Real.sqrt q.D) ≤ max (c * Real.sqrt (8*J)) 1 / q.D := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg scale_nonneg, le_div_iff₀ H.valid.D_pos]
    refine le_max_of_le_left ?_
    grw [← H.scale_le]
    apply le_of_eq
    field_simp
    rw [Real.sq_sqrt H.valid.D_pos.le]
  specialize h H.valid B hb _ (H.test_pos i j)
  refine ⟨fun z hz => ?_, fun z => ?_, fun z w hz hw => ?_⟩
  · rw [mic_zero H.valid hb hz]
    rfl
  · by_cases hz : z.re ≤ 0
    · simp only [mic, hz, _root_.ite_true, array, Matrix.of_apply]
      rw [norm_mul]
      exact le_trans (mul_le_mul_of_nonneg_left
        (h (z - Complex.I*y) (by rwa [re_move])).1 (norm_nonneg _)) hn
    · simp only [mic,hz,_root_.ite_false,Matrix.zero_apply,norm_zero]
      positivity
  · simp only [mic,hz,hw,_root_.ite_true,array,Matrix.of_apply,← mul_sub]
    rw [norm_mul]
    grw [(h (z - Complex.I*y) (by rwa [re_move])).2 (w-Complex.I*y) (by rwa [re_move]),
      sub_sub_sub_cancel_right, ← mul_assoc, ← mul_assoc, hn]

theorem queries (P : Profile) (J : ℝ) (q : Pitch) (B y : ℝ)
    (hs : Spacing P J) (hq : q.Valid) (hb : 1 ≤ B) (i j) :
    Query (W q B y) (fun z => mic P J q B y z i j) :=
  let ⟨_,_,h⟩ := clear P J
  ⟨_,_,h ⟨hs,hq⟩ hb i j⟩
theorem finite_box {ρ : ℂ → ℂ} (hc : Cloud ρ) :
    (W q B y ∩ Function.support ρ).Finite := by
  obtain ⟨S,h⟩ := hc.capture (B/q.L + q.w) y y
  refine S.finite_toSet.subset ?_
  rintro z ⟨⟨⟨l,r⟩,i⟩,hz⟩
  refine h y ⟨le_rfl,le_rfl⟩ z hz ?_
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · rwa [re_move,abs_of_nonpos r,neg_le]
  · simpa using i

def target (P : Profile) (J : ℝ) (q : Pitch) (B y : ℝ) (ρ : ℂ → ℂ) :=
  array J q (fun u => Choir.read P q ρ (q.tent B) u y)

/-- Matrix series from coordinate convergence. -/
private lemma fill {n : ℕ} {f : ℂ → Sq n} {A : Sq n}
    (h : ∀ i j, HasSum (fun z => f z i j) (A i j)) :
    HasSum f A :=
  (Pi.hasSum (X := fun _ => Fin n → ℂ)).mpr fun i => Pi.hasSum.mpr (h i)

theorem target_eq {ρ : ℂ → ℂ} (hc : Cloud ρ) (hv : q.Valid) (hb : 1 ≤ B) :
    (∑' z, ρ z • mic P J q B y z) = target P J q B y ρ := by
  apply HasSum.tsum_eq
  refine fill fun i j => ?_
  apply HasSum.congr_fun ((read_hasSum P hc (taper_tent hv hb) _ y).mul_left (scale J q : ℂ))
  intro z
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hz : ρ z = 0
  · simp [cut,term,hz]

  simp only [mic, ite_eq_left (hc.left z hz), array, Matrix.of_apply, cut, term]
  ring

/-- Relative to the exact tapered matrix, observation errors give rank ≤ r plus
nuclear O(e), with constant independent even of y. -/
theorem Receives.blurs {ρ : ℂ → ℂ} {r e C : ℝ} {A : Sq (N J q)}
    (h : Receives P J q B y ρ r e A) (hg : Cloud ρ)
    (H : Range P J q) (hb : 1 ≤ B)
    (hc : Clear P J C) (hC : 1 ≤ C) :
    Blurs (A - target P J q B y ρ) r (2*C*e) := by
  obtain ⟨v,b,o,fit,t⟩ := h
  have pos : 0 ≤ C / q.D := div_nonneg (by linarith) H.valid.D_pos.le
  have g := fit.blurs (finite_box hg) pos (le_mul_of_one_le_right pos
    (by linarith [H.valid.L])) rank_mic (hc H hb)
  rw [target_eq hg H.valid hb] at g
  let R := observe o (mic P J q B y)
  rw [← sub_add_sub_cancel A R]
  refine ((blurs_of_nuclear le_rfl).add g).mono (by simp) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left t (by linarith))
  rw [mul_add (2*C)]
  exact add_le_add (le_mul_of_one_le_left (nuclear_nonneg _) (by linarith))
    (le_of_eq (by ring))


variable (P J q B y) (ρ : ℂ → ℂ)

/-- Matrix of discarded contribution at a single pole. -/
def scrap (z : ℂ) :=
  array J q (fun u => term P q ρ u y z - cut P q ρ (q.tent B) u y z)

theorem rank_scrap (z : ℂ) : (scrap P J q B y ρ z).rank ≤ 1 := by
  unfold scrap cut term
  simp only [← mul_assoc, ← sub_mul]
  apply rank_wave

private lemma term_anti {u : ℝ} {z : ℂ} (hc : Cloud ρ) (hu : q.L ≤ u) :
    ‖term P q ρ u y z‖ ≤ ‖term P q ρ q.L y z‖ := by
  by_cases hz : ρ z = 0
  · simp [term,hz]
  unfold term
  rw [K_shift P u,K_shift P q.L]
  simp only [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,re_move]
  grw [mul_le_mul_of_nonpos_left hu (hc.left z hz)]

theorem nuclear_scrap (z : ℂ) (H : Range P J q) (hb : 1 ≤ B) (hc : Cloud ρ) :
    nuclear (scrap P J q B y ρ z) ≤
      scale J q * ((1-q.tent B (z-Complex.I*y)) * ‖term P q ρ q.L y z‖) := by
  have h : 0 ≤ 1-q.tent B (z-Complex.I*y) := sub_nonneg.mpr (tent_mem _).2
  have hs : 0 ≤ scale J q := scale_nonneg
  refine nuclear_of_rank_one (rank_scrap ..) (by positivity) ?_
  intro i j
  rw [scrap,array,Matrix.of_apply,norm_mul,norm_discard P hc (taper_tent H.valid hb),
    Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg hs]
  gcongr
  exact term_anti _ _ _ _ hc (H.test_pos i j).1

variable {P J q B} {I : Type} [Fintype I] (X : I → Voice)

def targets (H : Range P J q) (hb : 1 ≤ B) : (I → ℂ) →ₗ[ℂ] Sq (N J q) :=
  IsLinearMap.mk' (fun a => target P J q B y (mix X a))
    (array_linear H (fun u _ => read_linear P X (taper_tent H.valid hb) u y))

theorem sum_scrap (a : I → ℂ) (H : Range P J q) (hb : 1 ≤ B) :
    HasSum (scrap P J q B y (mix X a)) (models X y H a - targets y X H hb a) := by
  refine fill fun i j => ?_
  exact ((Z_hasSum P q X a H.valid (H.test_pos i j) y).mul_left _).sub
    ((read_hasSum P (mix_cloud X a) (taper_tent H.valid hb) _ y).mul_left _)
    |>.congr_fun fun _ => mul_sub ..

theorem tail_nuclear (a : I → ℂ) (H : Range P J q) (hb : 1 ≤ B)
    {A : ℝ} (h : ∀ S : Finset ℂ,
      ∑ z ∈ S, (1-q.tent B (z-Complex.I*y)) * ‖term P q (mix X a) q.L y z‖ ≤ A) :
    nuclear (models X y H a - targets y X H hb a) ≤ scale J q * A := by
  refine le_of_tendsto' ((continuous_nuclear.tendsto _).comp (sum_scrap y X a H hb)) ?_
  intro S
  refine (nuclear_sum S _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (h S) scale_nonneg))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => nuclear_scrap _ _ _ _ _ _ _ H hb (mix_cloud ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving
