module

public import OAI.NumberTheory.Langlands.Bose.Calls
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Support of a max-plus quote by a linear functional -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

/-! ## Extension lemma for consistent upper bounds -/

section

variable {V : Type} [AddCommGroup V] [Module ℝ V]

private theorem sep_full (U : V → ℝ → Prop)
    (zero : U 0 0)
    (add : ∀ {f g x y}, U f x → U g y → U (f+g) (x+y))
    (smul : ∀ {f x} (r : ℝ), 0 ≤ r → U f x → U (r • f) (r*x))
    (lo : ∀ {x}, U 0 x → 0 ≤ x) (total : ∀ f, ∃ x, U f x) :
    ∃ L : V →ₗ[ℝ] ℝ, ∀ {f x}, U f x → L f ≤ x := by
  let C : PointedCone ℝ (V × ℝ) := {
    carrier := {p | U p.1 p.2}
    zero_mem' := zero
    add_mem' := add
    smul_mem' := fun ⟨_, hr⟩ _ h => smul _ hr h
  }
  let S := LinearMap.ker (LinearMap.fst ℝ V ℝ)
  let f : (V × ℝ) →ₗ.[ℝ] ℝ := ⟨S, (LinearMap.snd ℝ V ℝ).comp S.subtype⟩
  have pos : ∀ p : f.domain, p.val ∈ C → 0 ≤ f p := by
    rintro ⟨⟨v, x⟩, h⟩
    change v = 0 at h
    subst v
    exact lo
  have dense : ∀ y : V × ℝ, ∃ x : f.domain, x.val + y ∈ C := by
    rintro ⟨v, x⟩
    obtain ⟨z, hz⟩ := total v
    refine ⟨⟨(0, z-x), rfl⟩, ?_⟩
    change U (0+v) (z-x+x)
    simpa
  obtain ⟨g, e, hg⟩ := riesz_extension C f pos dense
  refine ⟨-(g.comp (LinearMap.inl ℝ V ℝ)), ?_⟩
  intro v x hv
  have h := hg (v, x) hv
  have hx : g (0, x) = x := e ⟨_, rfl⟩
  rw [show (v, x) = (v, (0:ℝ)) + (0, x) by simp, map_add, hx] at h
  change -g (v, 0) ≤ x
  linarith

private theorem sep (U : V → ℝ → Prop)
    (zero : U 0 0)
    (add : ∀ {f g x y}, U f x → U g y → U (f+g) (x+y))
    (smul : ∀ {f x} (r : ℝ), 0 ≤ r → U f x → U (r • f) (r*x))
    (lo : ∀ {x}, U 0 x → 0 ≤ x) :
    ∃ L : V →ₗ[ℝ] ℝ, ∀ {f x y}, U f x → U (-f) y → L f ≤ x := by
  let S : Submodule ℝ V := {
    carrier := {f | ∃ x y, U f x ∧ U (-f) y}
    zero_mem' := ⟨_, _, zero, by rw [neg_zero]; exact zero⟩
    add_mem' := by
      rintro _ _ ⟨_, _, ha, ha'⟩ ⟨_, _, hb, hb'⟩
      exact ⟨_, _, add ha hb, by rw [neg_add]; exact add ha' hb'⟩
    smul_mem' := by
      rintro r f ⟨_, _, ha, ha'⟩
      rcases le_total 0 r with hr|hr
      · exact ⟨_, _, smul _ hr ha, by rw [← smul_neg]; exact smul _ hr ha'⟩
      · have hn := neg_nonneg.mpr hr
        exact ⟨_, _, by simpa using smul _ hn ha', by rw [← neg_smul]; exact smul _ hn ha⟩
  }
  obtain ⟨l, h⟩ := sep_full (fun f : S => U f) zero (fun hf hg => add hf hg)
    (fun r hr hf => smul r hr hf) lo
    (fun f => let ⟨x, _, hx, _⟩ := f.prop; ⟨x, hx⟩)
  obtain ⟨L, hL⟩ := l.exists_extend
  rw [← hL] at h
  exact ⟨L, fun {f} _ _ ha hb => h (f := ⟨f, _, _, ha, hb⟩) ha⟩

end

/-! ## Quotes consistent with segment gains -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An assignment Q of prices for some profiles. The gain from adding a positive-strike
hinge is known exactly. No assumption that arbitrary profiles add their prices. -/
public structure SegmentLaw (Q : (E → ℝ) → ℝ → Prop) (P : E → ℝ → ℝ) : Prop where
  zero : Q 0 0
  gain : ∀ {f a}, Q f a → ∀ (v : E) {c}, 0 < c →
    Q (f + hinge v c) (a + P v c)
  compare : ∀ {f g a b}, Q f a → Q g b → f ≤ g → a ≤ b
  scaling : ∀ (v : E) {c t}, 0 < c → 0 < t → P (t • v) (t*c) = t * P v c

namespace SegmentLaw

private def Shift (Q : (E → ℝ) → ℝ → Prop) (f : E → ℝ) (x : ℝ) :=
  ∀ (t : ℝ), 0 ≤ t → ∀ {g y}, Q g y → Q (g + t • f) (y + t*x)

variable {Q : (E → ℝ) → ℝ → Prop} {P : E → ℝ → ℝ}

section
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem sh_zero : Shift Q 0 0 :=
  fun _ _ _ _ h => by simpa

private theorem sh_add {f g x y} (hf : Shift Q f x) (hg : Shift Q g y) :
    Shift Q (f+g) (x+y) := by
  intro t ht _ _ h
  rw [smul_add, mul_add, ← add_assoc, ← add_assoc]
  exact hg t ht (hf t ht h)

private theorem sh_smul {f x} (hf : Shift Q f x) {r} (hr : 0 ≤ r) :
    Shift Q (r • f) (r*x) := by
  intro t ht _ _ h
  rw [smul_smul, ← mul_assoc]
  exact hf _ (mul_nonneg ht hr) h

private def U (Q : (E → ℝ) → ℝ → Prop) (F : E → ℝ) (a : ℝ) (v : E → ℝ) (z : ℝ) : Prop :=
  ∃ (r : ℝ) (f g : E → ℝ) (x y : ℝ), Shift Q f x ∧ Shift Q g y ∧
    v + g ≤ r • F + f ∧ z + y = r*a + x

private theorem u_zero {F a} : U Q F a 0 0 :=
  ⟨0, _, _, _, _, sh_zero, sh_zero, by simp, by simp⟩

private theorem u_add {F a v w x y} (hv : U Q F a v x) (hw : U Q F a w y) :
    U Q F a (v+w) (x+y) := by
  obtain ⟨r, _, _, _, _, hf, hg, h, e⟩ := hv
  obtain ⟨s, _, _, _, _, hf', hg', h', e'⟩ := hw
  refine ⟨r+s, _, _, _, _, sh_add hf hf', sh_add hg hg', ?_, ?_⟩
  · rw [add_smul, add_add_add_comm v w, add_add_add_comm (r • F)]
    exact add_le_add h h'
  · rw [add_mul, add_add_add_comm x y, e, e', add_add_add_comm]

private theorem u_smul {F a v x} (t : ℝ) (ht : 0 ≤ t) (hv : U Q F a v x) :
    U Q F a (t • v) (t*x) := by
  obtain ⟨r, _, _, _, _, hf, hg, h, e⟩ := hv
  refine ⟨t*r, _, _, _, _, sh_smul hf ht, sh_smul hg ht, ?_, ?_⟩
  · rw [mul_smul, ← smul_add, ← smul_add]
    exact fun z => mul_le_mul_of_nonneg_left (h z) ht
  · rw [← mul_add, e, mul_add, mul_assoc]

end

private theorem sh_hinge (H : SegmentLaw Q P) (v : E) {c} (hc : 0 < c) :
    Shift Q (hinge v c) (P v c) := by
  intro t ht _ _ h
  rcases ht.eq_or_lt with rfl|ht'
  · simpa
  rw [← hinge_smul v c ht, ← H.scaling v hc ht']
  exact H.gain h _ (by positivity)

private theorem u_pos (H : SegmentLaw Q P) {F a} (hF : Q F a)
    {z} (hz : U Q F a 0 z) : 0 ≤ z := by
  obtain ⟨r, f, g, x, y, hf, hg, h, e⟩ := hz
  rw [zero_add] at h
  have step : ∃ t : ℝ, 0 < t ∧ ∃ i j b c, Q i b ∧ Q j c ∧
      j + t • (r • F) = i ∧ c + t * (r*a) = b := by
    rcases lt_trichotomy r 0 with hr|rfl|hr
    · exact ⟨-r⁻¹, by simpa, 0, F, 0, a, H.zero, hF,
        by rw [smul_smul, neg_mul, inv_mul_cancel₀ hr.ne]; simp,
        by rw [← mul_assoc, neg_mul, inv_mul_cancel₀ hr.ne]; simp⟩
    · exact ⟨1, by norm_num, 0, 0, 0, 0, H.zero, H.zero, by simp, by simp⟩
    · exact ⟨r⁻¹, by positivity, F, 0, a, 0, hF, H.zero,
        by rw [smul_smul, inv_mul_cancel₀ hr.ne']; simp,
        by rw [← mul_assoc, inv_mul_cancel₀ hr.ne']; simp⟩
  obtain ⟨t, ht, i, j, b, c, hi, hj, hij, hbc⟩ := step
  have he : j + t • g ≤ i + t • f := by
    rw [← hij, add_assoc, ← smul_add]
    exact add_le_add le_rfl (fun z => mul_le_mul_of_nonneg_left (h z) ht.le)
  have hl := H.compare (hg t ht.le hj) (hf t ht.le hi) he
  apply nonneg_of_mul_nonneg_right _ ht
  linear_combination hl - hbc - t * e

private theorem sh_hedge [FiniteDimensional ℝ E] (H : SegmentLaw Q P) {c} (hc : 0 < c) :
    ∃ x, Shift Q (hedge E c) x := by
  unfold hedge
  dsimp only
  generalize (Finset.univ : Finset (Fin (Module.finrank ℝ E))) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨_, sh_zero⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨_, ih⟩ := ih
    exact ⟨_, sh_add (sh_smul (sh_add (H.sh_hinge _ hc) (H.sh_hinge _ hc)) (by norm_num)) ih⟩

end SegmentLaw

/-- Linear functional with minimal positivity: nonnegative on nonnegative
functions dominated by a hedge. -/
public structure Supported [FiniteDimensional ℝ E]
    (L : (E → ℝ) →ₗ[ℝ] ℝ) (P : E → ℝ → ℝ) : Prop where
  rate : ∀ v, ∀ {c : ℝ}, 0 < c → L (hinge v c) = P v c
  pos : ∀ {f} {c r : ℝ}, 0 < c → 0 ≤ r → 0 ≤ f → f ≤ r • hedge E c → 0 ≤ L f

namespace SegmentLaw

public theorem support [FiniteDimensional ℝ E] {Q : (E → ℝ) → ℝ → Prop}
    {P} (H : SegmentLaw Q P) {F a} (hF : Q F a) :
    ∃ L, Supported L P ∧ L F = a := by
  obtain ⟨L, h⟩ := sep (U Q F a) u_zero u_add u_smul (u_pos H hF)
  have eq {f x} (hf : U Q F a f x) (hn : U Q F a (-f) (-x)) : L f = x := by
    apply le_antisymm (h hf hn)
    rw [← neg_le_neg_iff, ← map_neg]
    exact h hn (by rw [neg_neg]; exact hf)
  refine ⟨L, ⟨?_, ?_⟩, ?_⟩
  · intro v c hc
    exact eq ⟨0, _, _, _, _, H.sh_hinge v hc, sh_zero, by simp, by simp⟩
      ⟨0, _, _, _, _, sh_zero, H.sh_hinge v hc, by simp, by simp⟩
  · intro f c r hc hr hn hf
    obtain ⟨x, hx⟩ := H.sh_hedge hc
    rw [← neg_nonpos, ← map_neg]
    apply h (y := r*x)
    · exact ⟨0, _, _, _, _, sh_zero, sh_zero, by simpa, by simp⟩
    · exact ⟨0, _, _, _, _, sh_smul hx hr, sh_zero, by simpa, by simp⟩
  · exact eq ⟨1, _, _, _, _, sh_zero, sh_zero, by simp, by simp⟩
      ⟨-1, _, _, _, _, sh_zero, sh_zero, by simp, by simp⟩

end SegmentLaw
end OAI.NumberTheory.Langlands.Bose
