module

public import OAI.NumberTheory.Langlands.ED.Code.Shift
public import OAI.NumberTheory.Langlands.ED.Code.Infinite

/-!
# Generation by a shifted square pencil

Auxiliary algebra for TP elliptic marks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion

variable [Phases] [Division] [TorsionData] [PhaseLaws] [TorsionLaws] [UnaryLaws]

private lemma bars_relation (s : P) :
    ∃ c : K0, ∃ r ∈ unary 1, thetaBar s * thetaBar (-s) = thetaFn * r + c • thetaX := by
  have hm : thetaBar s * thetaBar (-s) ∈ code 2 0 := by
    have h := code_add_mul (theta_shift s) (theta_shift (-s))
    rw [add_neg_cancel, one_add_one_eq_two] at h
    convert h using 1
    funext x
    change thetaBar s x * thetaBar (-s) x = thetaFn (x+s) * thetaFn (x+(-s))
    rw [thetaBar, thetaBar, phase_neg_left, div_mul_div_comm, mul_inv_cancel₀ (phase_ne _ _),
      div_one]
  let c := (thetaBar s * thetaBar (-s)) 0 / thetaX 0
  have hx : thetaX ∈ code 2 0 := by rw [code_no_twist]; exact TorsionLaws.thetaX_mem
  have hz : thetaX 0 ≠ 0 :=
    (TorsionLaws.nonvanishing _).resolve_left
      (not_not.mpr ((TorsionLaws.zero_iff _).mpr period_zero))
  obtain ⟨r, ⟨hr, e⟩, -⟩ :=
    code_div (sub_mem hm ((code _ _).smul_mem c hx)) (t := fun _ : Unit => 0)
      (Function.injective_of_subsingleton _) (fun _ => by
        rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hz, sub_self])
  refine ⟨c, r, ?_, ?_⟩
  · norm_num [code_no_twist] at hr
    simpa only [Int.cast_one] using TorsionLaws.tower 1 hr
  · rw [mul_comm thetaFn, ← sub_eq_iff_eq_add]
    funext x
    simpa using e x

variable [InfiniteLaws]

private lemma first_generate {q : ℚ} (hq : 3 < q) {f} (hf : f ∈ unary q) :
    ∃ g ∈ unary (q - 1), ∃ h ∈ unary (q - 2), f = thetaFn * g + thetaX * h := by
  obtain ⟨b, hb⟩ := exists_ne (0 : DeckMod)
  obtain ⟨s, rfl⟩ := red_surjective b
  have hs : red 0 ≠ red s := by simpa using hb.symm
  have hs' : red 0 ≠ red (-s) := by symm; simpa using hb
  obtain ⟨u,hu,v,hv,rfl⟩ := thetaBar_generate hs (by linarith) hf
  obtain ⟨U,hU,V,hV,rfl⟩ := thetaBar_generate hs' (by linarith) hv
  obtain ⟨c,r,hr,e⟩ := bars_relation s
  have h (r : P → K0) (hr : r ∈ unary 1) := unary_mul hr hV
  rw [show 1+(q-1-1)=q-1 by ring] at h
  refine ⟨u + thetaBar s * U + r * V, add_mem (add_mem hu ?_) (h _ hr), c • V, ?_, ?_⟩
  · convert unary_mul (thetaBar_mem _) hU using 2
    ring
  · apply Submodule.smul_mem
    rwa [show q-2=q-1-1 by ring]
  · have h0 : thetaBar 0 = thetaFn := by funext; simp [thetaBar]
    rw [h0, mul_add, ← mul_assoc (thetaBar s) (thetaBar _), e, add_mul,
      smul_mul_assoc, mul_smul_comm c]
    ring

lemma sq_generate {q : ℚ} (hq : 4 < q) {f} (hf : f ∈ unary q) :
    ∃ g ∈ unary (q - 2), ∃ h ∈ unary (q - 2), f = thetaFn^2 * g + thetaX * h := by
  obtain ⟨u,hu,v,hv,rfl⟩ := first_generate (by linarith) hf
  obtain ⟨U,hU,V,hV,rfl⟩ := first_generate (by linarith) hu
  refine ⟨U, ?_, thetaFn * V + v, add_mem ?_ hv, by ring⟩
  · rwa [show q-2=q-1-1 by ring]
  · rw [show q-2=1+(q-1-2) by ring]
    exact unary_mul unary_theta hV

section
omit [Division] [TorsionData] [TorsionLaws] [UnaryLaws] [InfiniteLaws]

lemma ushift_mul (q r : ℚ) (a : P) (f g) :
    ushift (q+r) a (f*g) = ushift q a f * ushift r a g := by
  funext
  simp only [ushift_apply, Rat.cast_add, add_mul, phase_add_left, Pi.mul_apply, div_mul_div_comm]

lemma ushift_undo (q : ℚ) (a : P) (f) :
    ushift q a (ushift q (-a) f) = f := by
  funext
  simp only [ushift_apply, add_neg_cancel_right, mul_neg, phase_neg_left, phase_add_right,
    phase_rat_mul_self, inv_one, mul_one, div_inv_eq_mul]
  exact mul_div_cancel_right₀ _ (phase_ne _ _)

end

lemma sq_generate_shift (a : P) {q : ℚ} (hq : 4 < q) {f} (hf : f ∈ unary q) :
    ∃ g ∈ unary (q - 2), ∃ h ∈ unary (q - 2),
      f = ushift 2 a (thetaFn^2) * g + ushift 2 a thetaX * h := by
  obtain ⟨g,hg,h,hh,e⟩ := sq_generate hq (unary_shift hf (-a))
  refine ⟨_, unary_shift hg a, _, unary_shift hh a, ?_⟩
  rw [← ushift_mul, ← ushift_mul, add_sub_cancel, ← map_add, ← e, ushift_undo]

end OAI.NumberTheory.Langlands.ED.Code
