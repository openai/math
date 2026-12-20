module
public import OAI.NumberTheory.BSD.C05.Gauss.Frame
public import OAI.NumberTheory.BSD.C05.Frame.Quad
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
Frame parameter geometry. Rigidity of symmetric biquadratics with positivity
on the null cone and vanishing on half-orthogonal parameter pairs.
-/
noncomputable section
namespace OAI.NumberTheory.BSD.GFrame

variable {ι : Type*} [Fintype ι]

@[expose] public section

/-- Split form on frame parameters. -/
def J (s t : Pair ι) : ℝ :=
  s.1 ⬝ᵥ t.1 - s.2 ⬝ᵥ t.2

/-- All parameters on the second block, positive diagonal null parameters on the first. -/
def Allowed (b : Bool) (s : Pair ι) : Prop :=
  b = true ∨ s.1 = s.2

/-- The target pairing discrepancy. On allowed pairs this expression applies both
on and across blocks (second block parameter κ=1; first block only tests the null
family, where the second term disappears). -/
def gram (α : ℝ) (s t : Pair ι) : ℝ :=
  α * (J s t ^ 2 + J s s * J t t / 2)

theorem J_comm (s t : Pair ι) : J s t = J t s := by
  unfold J
  rw [dotProduct_comm, dotProduct_comm s.2]

def Jbilin : Pair ι →ₗ[ℝ] Pair ι →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ J
    (by intros; simp [J, add_dotProduct]; ring)
    (by intros; simp [J, smul_dotProduct, mul_sub])
    (by intros; simp [J, dotProduct_add]; ring)
    (by intros; simp [J, dotProduct_smul, mul_sub])

theorem Jbilin_apply (s t : Pair ι) : Jbilin s t = J s t := rfl

theorem J_diag (x y : ι → ℝ) : J (x,x) (y,y) = 0 := by
  simp [J]

theorem gram_comm (α : ℝ) (s t : Pair ι) : gram α s t = gram α t s := by
  unfold gram
  rw [J_comm, mul_comm (J s s)]

theorem gram_quad (α : ℝ) (s : Pair ι) : Quad (gram α s) :=
  ((Quad.sq (Jbilin s)).add (((Quad.diag Jbilin).const_mul _).div_const _)).const_mul α

/-- Mixed polarization from four diagonal evaluations. -/
def mixedRead (H : Pair ι → Pair ι → ℝ) (s t : Pair ι) : ℝ :=
  (H (s+t) (s+t) + H (s-t) (s-t)
    - H (s+t) (s-t) - H (s-t) (s+t)) / 16

theorem mixedRead_Gram_general (u v : ℝ) (s t : Pair ι) :
    mixedRead (fun s t => u * J s t ^ 2 + v * J s s * J t t) s t =
      (u / 2 + v) * J s t ^ 2 + u / 2 * J s s * J t t := by
  unfold mixedRead
  simp only [← Jbilin_apply, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [show Jbilin t s = Jbilin s t from J_comm t s]
  ring

theorem mixedRead_gram (α : ℝ) (s t : Pair ι) :
    mixedRead (gram α) s t = gram α s t := by
  unfold gram mixedRead
  have h := mixedRead_Gram_general α (α/2) s t
  unfold mixedRead at h
  linear_combination h

omit [Fintype ι] in section

theorem Allowed.true (s : Pair ι) : Allowed true s := Or.inl rfl
theorem Allowed.diag (b) (x : ι → ℝ) : Allowed b (x,x) := Or.inr rfl

variable {b : Bool} {s t : Pair ι}

theorem Allowed.add (hs : Allowed b s) (ht : Allowed b t) : Allowed b (s+t) :=
  hs.elim Or.inl fun e => ht.elim Or.inl fun f => Or.inr <| congrArg₂ (· + ·) e f

theorem Allowed.sub (hs : Allowed b s) (ht : Allowed b t) : Allowed b (s-t) :=
  hs.elim Or.inl fun e => ht.elim Or.inl fun f => Or.inr <| congrArg₂ (· - ·) e f

theorem Allowed.smul (hs : Allowed b s) (c : ℝ) : Allowed b (c • s) :=
  hs.elim Or.inl fun e => Or.inr <| congrArg (c • ·) e

end

theorem Allowed.null {s t : Pair ι} (hs : Allowed false s) (ht : Allowed false t) :
    J s t = 0 := by
  simp [Allowed] at hs ht
  simp [J, hs, ht]

end

namespace Rigidity

private theorem shift
    {E : Type*} [AddCommGroup E] [Module ℝ E] {q : E → ℝ}
    (hq : Quad q) (pos : ∀ x, 0 ≤ q x) (x y : E) (hy : q y = 0) (c : ℝ) :
    q (x + c • y) = q x := by
  have hh : q (x+y) - q x = 0 := by
    by_contra hn
    have := pos (x + ((-1 - q x) / (q (x+y) - q x)) • y)
    rw [hq.line, hy, sub_zero, smul_eq_mul, div_mul_cancel₀ _ hn, smul_zero] at this
    linarith
  rw [hq.line, hy, sub_zero, hh]
  simp

private def mirror (s : Pair ι) : Pair ι := (s.1, -s.2)

private theorem mirror_J (s t : Pair ι) : J (mirror s) (mirror t) = J s t := by
  simp [J, mirror]

variable {s t : Pair ι}

private theorem mirror_ne (hs : J s s = 0) (hs0 : s ≠ 0) : J s (mirror s) ≠ 0 := by
  unfold J at hs
  intro hz
  simp [mirror, J] at hz
  exact hs0 (Prod.ext (dotProduct_self_eq_zero.mp (by linarith))
    (dotProduct_self_eq_zero.mp (by linarith)))

private theorem connecting (hs : J s s = 0) (ht : J t t = 0)
    (hs0 : s ≠ 0) (ht0 : t ≠ 0) (hst : J s t = 0) :
    ∃ u, J u u = 0 ∧ J s u ≠ 0 ∧ J t u ≠ 0 := by
  by_cases e : J s (mirror t) = 0
  · by_cases f : J t (mirror s) = 0
    · refine ⟨mirror s + mirror t, ?_, ?_, ?_⟩
      · simp only [← Jbilin_apply, map_add, LinearMap.add_apply]
        simp [Jbilin_apply, mirror_J, hs, ht, J_comm t s, hst]
      · rw [← Jbilin_apply, map_add, Jbilin_apply, Jbilin_apply, e, add_zero]
        exact mirror_ne hs hs0
      · rw [← Jbilin_apply, map_add, Jbilin_apply, Jbilin_apply, f, zero_add]
        exact mirror_ne ht ht0
    · exact ⟨mirror s, (mirror_J ..).trans hs, mirror_ne hs hs0, f⟩
  · exact ⟨mirror t, (mirror_J ..).trans ht, e, mirror_ne ht ht0⟩

private theorem null_shape (hs : J s s = 0) {q : Pair ι → ℝ} (hq : Quad q)
    (pos : ∀ t, 0 ≤ q t) (diag : q s = 0)
    (orth : ∀ t, s.1 ⬝ᵥ t.1 = 0 → s.2 ⬝ᵥ t.2 = 0 → q t = 0) :
    ∃ c, ∀ t, q t = c * J s t ^ 2 := by
  by_cases hs0 : s = 0
  · subst s
    exact ⟨0, fun t => by rw [orth t (by simp) (by simp), zero_mul]⟩
  have vanish (t) (ht : J s t = 0) : q t = 0 := by
    have hss : s.1 ⬝ᵥ s.1 = s.2 ⬝ᵥ s.2 := sub_eq_zero.mp hs
    have ss : s.1 ⬝ᵥ s.1 ≠ 0 := fun hz => hs0 <| Prod.ext (dotProduct_self_eq_zero.mp hz)
      (dotProduct_self_eq_zero.mp <| hss.symm.trans hz)
    rw [← shift hq pos t s diag (-(s.1 ⬝ᵥ t.1) / (s.1 ⬝ᵥ s.1))]
    apply orth
    · simp [dotProduct_add, dotProduct_smul, div_mul_cancel₀ _ ss]
    · simp [dotProduct_add, dotProduct_smul, ← hss, div_mul_cancel₀ _ ss, sub_eq_zero.mp ht]

  obtain ⟨u, hu⟩ : ∃ u, J s u = 1 := by
    refine ⟨(J s (mirror s))⁻¹ • mirror s, ?_⟩
    rw [← Jbilin_apply, map_smul, Jbilin_apply, smul_eq_mul, inv_mul_cancel₀ (mirror_ne hs hs0)]
  refine ⟨q u, fun t => ?_⟩
  have h : J s (t - (J s t) • u) = 0 := by
    rw [← Jbilin_apply, map_sub, map_smul, Jbilin_apply, Jbilin_apply, hu, smul_eq_mul, mul_one,
      sub_self]
  have e := shift hq pos ((J s t) • u) _ (vanish _ h) 1
  rwa [one_smul, add_sub_cancel, hq.map_smul, smul_eq_mul, mul_comm] at e

private theorem propagate_zero {q : Pair ι → ℝ} (hq : Quad q)
    (null : ∀ x, J x x = 0 → q x = 0) (h : J s s * J t t < 0) (hs : q s = 0) :
    q t = 0 := by
  -- On the line t + c s, q has degree ≤1 and at least two roots.
  have a : J s s ≠ 0 := left_ne_zero_of_mul h.ne
  let b := J (t+s) (t+s) - J t t - J s s
  have hd : 0 < discrim (J s s) b (J t t) := by
    unfold discrim
    nlinarith [sq_nonneg b]
  let d := Real.sqrt (discrim (J s s) b (J t t))
  let c := (-b+d) / (2 * J s s)
  let c' := (-b-d) / (2 * J s s)
  have diff : c - c' ≠ 0 := by
    dsimp only [c,c']
    rw [← sub_div]
    exact div_ne_zero (by linarith [show 0 < d from Real.sqrt_pos.mpr hd])
      (mul_ne_zero two_ne_zero a)
  have qc (x) (hx : x = c ∨ x = c') :
      q t + x * (q (t+s) - q t) = 0 := by
    suffices e : q (t + x • s) = 0 by simpa [hq.line, hs] using e
    apply null
    rw [show J (t + x • s) (t + x • s) = J t t + x * b + x ^ 2 * J s s
      from (Quad.diag Jbilin).line ..]
    linear_combination (quadratic_eq_zero_iff a (Real.mul_self_sqrt hd.le).symm x).mpr hx
  apply (mul_eq_zero.mp (_ : (c-c') * q t = 0)).resolve_left diff
  linear_combination c * qc c' (.inr rfl) - c' * qc c (.inl rfl)

private theorem determined_by_null (x y : Pair ι) (hx : J x x = 1) (hy : J y y = -1)
    {q : Pair ι → ℝ} (hq : Quad q) (null : ∀ t, J t t = 0 → q t = 0) (t) :
    q t = q x * J t t := by
  let r (u) := q u - q x * J u u
  have hr : Quad r := hq.sub ((Quad.diag Jbilin).const_mul _)
  have rn (u) (hu : J u u = 0) : r u = 0 := by simp [r, hu, null u hu]
  have rx : r x = 0 := by simp [r, hx]
  have ry : r y = 0 := propagate_zero hr rn (by rw [hx,hy]; norm_num) rx
  suffices r t = 0 from sub_eq_zero.mp this
  rcases lt_trichotomy (J t t) 0 with h | h | h
  · exact propagate_zero hr rn (by rw [hx]; linarith) rx
  · exact rn _ h
  · exact propagate_zero hr rn (by rw [hy]; linarith) ry

/-- Rigidity from pointwise sign, diagonal, and half-orthogonality constraints. -/
public theorem shape [Nonempty ι] (H : Pair ι → Pair ι → ℝ)
    (quad : ∀ s, Quad (H s))
    (symm : ∀ s t, H s t = H t s)
    (pos : ∀ s t, J s s = 0 → 0 ≤ H s t)
    (diag : ∀ s, J s s = 0 → H s s = 0)
    (orth : ∀ s t, J s s = 0 → s.1 ⬝ᵥ t.1 = 0 → s.2 ⬝ᵥ t.2 = 0 → H s t = 0) :
    ∃ u v, ∀ s t, H s t = u * J s t ^ 2 + v * J s s * J t t := by
  classical
  choose c hc using fun s hs =>
    null_shape hs (quad s) (fun t => pos s t hs) (diag s hs) (fun t => orth s t hs)
  have agree {s t} hs ht (hst : J s t ≠ 0) : c s hs = c t ht := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hst)
    rw [← hc, symm, J_comm s t, ← hc]
  let i := Classical.ofNonempty (α := ι)
  let e : ι → ℝ := Pi.single i 1
  let z := (e,e)
  let u := c z (J_diag ..)
  have zz : z ≠ 0 := by
    intro hz
    have h : e i = 0 := congrArg (fun p => p.1 i) hz
    simp [e] at h
  have uniform {s} (hs : J s s = 0) (hs0 : s ≠ 0) : c s hs = u := by
    by_cases h : J s z = 0
    · obtain ⟨t, ht, st, zt⟩ := connecting hs (J_diag ..) hs0 zz h
      exact (agree hs ht st).trans (agree _ ht zt).symm
    exact agree _ _ h
  have hnull (s t) (hs : J s s = 0) : H s t = u * J s t ^ 2 := by
    by_cases h0 : s = 0
    · rw [h0, symm, (quad _).map_zero]; simp [J]
    rw [hc s hs, uniform hs h0]
  let x : Pair ι := (e,0)
  let y : Pair ι := (0,e)
  have hx : J x x = 1 := by simp [J,x,e]
  have hy : J y y = -1 := by simp [J,y,e]
  let R (s t) := H s t - u * J s t ^ 2
  have hR (s t) : R s t = R s x * J t t := by
    apply determined_by_null x y hx hy
    · exact (quad s).sub ((Quad.sq (Jbilin s)).const_mul _)
    · intro v hv
      unfold R
      rw [symm, J_comm, hnull v s hv, sub_self]
  refine ⟨u, R x x, fun s t => ?_⟩
  suffices R s t = R x x * J s s * J t t by unfold R at *; linarith
  rw [hR s t, show R s x = R x s by simp [R, symm s x, J_comm s x], hR x s]

end Rigidity
end OAI.NumberTheory.BSD.GFrame
